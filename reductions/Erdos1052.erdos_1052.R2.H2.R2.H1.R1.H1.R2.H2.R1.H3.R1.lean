import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.Int.NatAbs

/-!
A semiprime obstruction for the doubly-even pure-seed branch.
If both odd shifts consist of disjoint squarefree products of Mersenne
primes, their unique least Mersenne exponent contradicts the seed equation.
A further semiprime profile leaves three uniform bounds as independent hypotheses.
For a=2^s*m with m>1 odd, m is prime, s is odd, and the smaller marked
prime is the Fermat number 2^(2^s)+1; purity also forces 3 not to divide c.
The mixed branch also forces an exponential selective core budget:
2^omega(2^s-1)-1 is at most the sum of core valuations at primes 2 modulo 3.
Each nontrivial squarefree cyclotomic index yields a distinct child 3 modulo 8;
its odd shift requires a core prime 2 modulo 3, with multiplicity capacity
limited by the unitary balance. This excludes the branch when that budget is zero.
The cyclotomic divisor/residue ingredients are adapted from OddCyclotomicSeeds
in Erdos1052.erdos_1052.R2.H2.R12. The two-level core argument follows the
Fermat core obstruction in the neighboring R1.H1.R1.H2.R1 reduction, and
its incoming valuation capacity follows @perturbedmuffin's TwoStepBudget.
The ambient seed-pair structure and parity implications are from the
parent reduction by @cole-dexter, building on @DPS0340.
Credit: @AlfredMelson
-/

namespace OMATerminalObstruction

private theorem prod_high {e : ℕ} (R : Finset ℕ)
    (high : ∀ x ∈ R, ∃ f : ℕ, e < f ∧ x + 1 = 2^f) :
    ((∏ x ∈ R, x : ℕ) : ZMod (2 * 2^e)) = (-1) ^ R.card := by
  push_cast
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun x hx => ?_
  obtain ⟨f, hef, hxf⟩ := high x hx
  have div : 2 * 2^e ∣ x + 1 := by
    rw [hxf, Nat.mul_comm, ← pow_succ]
    exact Nat.pow_dvd_pow 2 hef
  have hzero := (ZMod.natCast_eq_zero_iff (x+1) (2 * 2^e)).mpr div
  push_cast at hzero
  linear_combination hzero

private theorem routed_minimum_obstruction {a p r : ℕ} (P R : Finset ℕ)
    (p2 : 3 < p) (r2 : 3 < r)
    (pval : 1+p = 2 * ∏ x ∈ P, x) (rval : 1+r = 2 * ∏ x ∈ R, x)
    (Ep : Even P.card) (Er : Even R.card) (m e : ℕ) (hm : m ∈ P)
    (mform : m + 1 = 2^e) (mpos : 0 < m)
    (highP : ∀ x ∈ P.erase m, ∃ f : ℕ, e < f ∧ x + 1 = 2^f)
    (highR : ∀ x ∈ R, ∃ f : ℕ, e < f ∧ x + 1 = 2^f) :
    2^a+1 ≠ p*r := by
  intro hK
  let D := ∏ x ∈ P, x
  let E := ∏ x ∈ R, x
  change 1+p = 2*D at pval
  change 1+r = 2*E at rval
  have mDiv : m ∣ D := Finset.dvd_prod_of_mem (fun x : ℕ => x) hm
  have mLe := Nat.le_of_dvd (show 0 < D by omega) mDiv
  have large : 2^(e+1) < 2^a := by
    rw [pow_succ, ← mform]
    nlinarith [show (4:ℕ)*p ≤ r*p by gcongr; omega]
  have exp : e+1 < a := by
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) h)) large
  have powerdiv : 2 * 2^e ∣ 2^(a-1) := by
    rw [Nat.mul_comm, ← pow_succ]
    exact Nat.pow_dvd_pow 2 (by omega)
  have ha : 2^a = 2^(a-1)*2 := by
    conv_lhs => rw [show a = (a-1)+1 by omega, pow_succ]
  have ident : 2^(a-1) + D + E = 2*D*E := by
    nlinarith [congrArg (fun x : ℕ => x*(1+r)) pval,
      congrArg (fun x : ℕ => (2*D)*x) rval]
  have hzero : ((2^(a-1) : ℕ) : ZMod (2 * 2^e)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr powerdiv
  have hident := congrArg (fun x : ℕ => (x : ZMod (2 * 2^e))) ident
  push_cast at hident hzero
  have rcast : (E : ZMod (2 * 2^e)) = 1 := (prod_high R highR).trans Er.neg_one_pow
  have hcard : (P.erase m).card + 1 = P.card := Finset.card_erase_add_one hm
  have oddcard : Odd (P.erase m).card := by
    obtain ⟨w, hw⟩ := Ep
    exact ⟨w-1, by omega⟩
  have pcast : (D : ZMod (2 * 2^e)) = -(m : ZMod (2 * 2^e)) := by
    have hi := Finset.prod_erase_mul (s := P) (fun x : ℕ => x) hm
    change _ = D at hi
    rw [← hi, Nat.cast_mul, (prod_high _ highP).trans oddcard.neg_one_pow]
    ring
  rw [hzero, rcast, pcast] at hident
  have hmform : (m : ZMod (2 * 2^e)) + 1 = (2^e : ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun x : ℕ => (x : ZMod (2 * 2^e))) mform
  have zero : ((2^e : ℕ) : ZMod (2 * 2^e)) = 0 := by
    linear_combination hident - hmform
  have bad := (ZMod.natCast_eq_zero_iff _ _).mp zero
  have pos : 0 < 2^e := Nat.two_pow_pos _
  have := Nat.le_of_dvd pos bad
  omega

theorem semiprime_terminal_obstruction {a p r : ℕ} (P R : Finset ℕ)
    (p2 : 3 < p) (r2 : 3 < r)
    (pval : 1+p = 2 * ∏ x ∈ P, x) (rval : 1+r = 2 * ∏ x ∈ R, x)
    (Ep : Even P.card) (Er : Even R.card) (dis : Disjoint P R)
    (Pne : P.Nonempty)
    (mers : ∀ x ∈ P ∪ R, ∃ f : ℕ, x + 1 = 2^f)
    (positive : ∀ x ∈ P ∪ R, 0 < x) :
    2^a + 1 ≠ p*r := by
  have ne : (P ∪ R).Nonempty := Pne.mono Finset.subset_union_left
  let m := (P ∪ R).min' ne
  have hm : m ∈ P ∪ R := Finset.min'_mem _ _
  obtain ⟨e, he⟩ := mers m hm
  have high {x : ℕ} (hx : x ∈ P ∪ R) (hn : x ≠ m) :
      ∃ f : ℕ, e < f ∧ x + 1 = 2^f := by
    obtain ⟨f, hf⟩ := mers x hx
    refine ⟨f, ?_, hf⟩
    have hmx : m ≤ x := Finset.min'_le _ _ hx
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  rcases Finset.mem_union.mp hm with hmP | hmR
  · apply routed_minimum_obstruction P R p2 r2 pval rval Ep Er m e hmP he (positive m hm)
    · intro x hx
      obtain ⟨hn, hP⟩ := Finset.mem_erase.mp hx
      exact high (Finset.mem_union_left _ hP) hn
    · intro x hx
      exact high (Finset.mem_union_right _ hx) (fun h => Finset.disjoint_left.mp dis hmP (h ▸ hx))
  · rw [Nat.mul_comm p r]
    apply routed_minimum_obstruction R P r2 p2 rval pval Er Ep m e hmR he (positive m hm)
    · intro x hx
      obtain ⟨hn, hR⟩ := Finset.mem_erase.mp hx
      exact high (Finset.mem_union_right _ hR) hn
    · intro x hx
      exact high (Finset.mem_union_left _ hx) (fun h => Finset.disjoint_left.mp dis (h ▸ hx) hmR)

private theorem terminal_exponents {d : ℕ}
    (ht : ∏ q ∈ d.primeFactors, ordCompl[2] (1+q) = 1)
    {x : ℕ} (hx : x ∈ d.primeFactors) : ∃ f : ℕ, x + 1 = 2^f := by
  have hdvd := Finset.dvd_prod_of_mem (fun q : ℕ => ordCompl[2] (1+q)) hx
  rw [ht] at hdvd
  have one := Nat.dvd_one.mp hdvd
  have h := Nat.ordProj_mul_ordCompl_eq_self (1+x) 2
  rw [one, mul_one] at h
  exact ⟨(1+x).factorization 2, (Nat.add_comm x 1).trans h.symm⟩

theorem squarefree_terminal_obstruction {a p r d f : ℕ}
    (p2 : 3 < p) (r2 : 3 < r) (hd : 1 < d)
    (pval : 1+p = 2*d) (rval : 1+r = 2*f)
    (sq : Squarefree (d*f)) (cop : d.Coprime f)
    (Ep : Even d.primeFactors.card) (Er : Even f.primeFactors.card)
    (Tp : ∏ q ∈ d.primeFactors, ordCompl[2] (1+q) = 1)
    (Tr : ∏ q ∈ f.primeFactors, ordCompl[2] (1+q) = 1) :
    2^a+1 ≠ p*r := by
  have dp := Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd (dvd_mul_right d f))
  have df := Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd (dvd_mul_left f d))
  apply semiprime_terminal_obstruction d.primeFactors f.primeFactors p2 r2
    (by simpa only [dp] using pval) (by simpa only [df] using rval) Ep Er
    cop.disjoint_primeFactors (Nat.nonempty_primeFactors.mpr hd)
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact terminal_exponents Tp hx
    · exact terminal_exponents Tr hx
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Nat.prime_of_mem_primeFactors hx).pos
    · exact (Nat.prime_of_mem_primeFactors hx).pos

end OMATerminalObstruction

namespace OMAEvenIndex

private theorem proper_divisor_of_semiprime {p r f : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hd : f ∣ p*r) (pos : 1 < f) (small : f < p*r) : f=p ∨ f=r := by
  obtain ⟨u,v,hu,hv,h⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases (Nat.dvd_prime hp).mp hu with h₁ | h₁ <;> rcases (Nat.dvd_prime hr).mp hv with h₂ | h₂ <;>
    simp_all

private theorem odd_factor (x m : ℕ) (hm : Odd m) : x+1 ∣ x^m+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have zero := (ZMod.natCast_eq_zero_iff (x+1) (x+1)).mpr (dvd_refl _)
  push_cast at zero ⊢
  have hneg : (x : ZMod (x+1)) = -1 := by linear_combination zero
  rw [hneg, hm.neg_one_pow]
  exact neg_add_cancel 1

private theorem double_even_exp (k : ℕ) : ∃ j : ℕ, 2^(2*(k+1)) = 6*j+4 := by
  induction k with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨4*j+2, ?_⟩
    rw [show 2*(k+1+1) = 2*(k+1)+2 by omega, pow_add, hj]
    ring

private theorem square_divides_shift (s : ℕ) (hs : 0 < s) (he : Even s) :
    3*3 ∣ 2^(2^s-1)+1 := by
  obtain ⟨k, hk⟩ := he
  have sk : s = 2*((k-1)+1) := by omega
  obtain ⟨j,hj⟩ := double_even_exp (k-1)
  rw [← sk] at hj
  have exp : 2^s-1=6*j+3 := by omega
  rw [exp]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [pow_add, pow_mul, show (2:ZMod (3*3))^6 = 1 by decide, one_pow]
  decide

theorem semiprime_even_index_impossible {a s m p r d f : ℕ}
    (shape : a=2^s*m) (hs : 0<s) (he : Even s) (mo : Odd m) (m1 : 1 < m)
    (hp : p.Prime) (hr : r.Prime)
    (pval : 1+p=2*d) (rval : 1+r=2*f) (sq : Squarefree (d*f)) :
    2^a+1 ≠ p*r := by
  intro seed
  let F := 2^(2^s)+1
  have Fdiv : F ∣ p*r := by
    rw [← seed, shape, pow_mul]
    exact odd_factor _ _ mo
  have npos := Nat.two_pow_pos s
  have Fsmall : F < p*r := by
    rw [← seed, shape]
    dsimp [F]
    have lt : 2^s < 2^s*m := by nlinarith
    have hlt := Nat.pow_lt_pow_right (by decide : 1<2) lt
    omega
  have Fbig : 1 < F := by dsimp [F]; have := Nat.two_pow_pos (2^s); omega
  have exp : 2^(2^s) = 2^(2^s-1)*2 := by
    conv_lhs => rw [show 2^s = (2^s-1)+1 by omega, pow_succ]
  have hit : 3*3 ∣ 2^(2^s-1)+1 := square_divides_shift s hs he
  have bad := (Nat.squarefree_iff_prime_squarefree.mp sq) 3 Nat.prime_three
  rcases proper_divisor_of_semiprime hp hr Fdiv Fbig Fsmall with eq | eq
  · dsimp [F] at eq
    have left : d = 2^(2^s-1)+1 := by omega
    exact bad (dvd_mul_of_dvd_left (left ▸ hit) f)
  · dsimp [F] at eq
    have right : f = 2^(2^s-1)+1 := by omega
    exact bad (dvd_mul_of_dvd_right (right ▸ hit) d)

private theorem prime_odd_exponent {x m p r : ℕ} (hx : 1 < x) (hm : 1 < m)
    (ho : Odd m) (hp : p.Prime) (hr : r.Prime) (seed : x^m+1 = p*r) :
    m.Prime := by
  by_contra hn
  have hm2 : 2 ≤ m := by omega
  let w := m.minFac
  have hwl : w < m := (Nat.not_prime_iff_minFac_lt hm2).mp hn
  have hwp : w.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t,ht⟩ := Nat.minFac_dvd m
  change m = w*t at ht
  have how := (Nat.odd_mul.mp (ht ▸ ho)).1
  have hot := (Nat.odd_mul.mp (ht ▸ ho)).2
  let G := x^w+1
  have Gdiv : G ∣ p*r := by
    rw [← seed, ht, pow_mul]
    exact odd_factor _ _ hot
  have Gbig : 1 < G := by dsimp [G]; have hpos : 0 < x^w := Nat.pow_pos (by omega); omega
  have Gsmall : G < p*r := by
    rw [← seed]
    dsimp [G]
    exact Nat.add_lt_add_right (Nat.pow_lt_pow_right hx hwl) 1
  have Gprime : G.Prime := by
    rcases proper_divisor_of_semiprime hp hr Gdiv Gbig Gsmall with h | h
    · exact h ▸ hp
    · exact h ▸ hr
  have Fdiv : x+1 ∣ G := odd_factor x w how
  have smaller : x+1 < G := by
    dsimp [G]
    have hl := Nat.pow_lt_pow_right hx hwp.one_lt
    simpa using hl
  rcases (Nat.dvd_prime Gprime).mp Fdiv with h | h <;> omega

theorem semiprime_exponent_alternatives {a s m p r d f : ℕ}
    (shape : a=2^s*m) (hs : 0<s) (mo : Odd m) (hp : p.Prime) (hr : r.Prime)
    (pval : 1+p=2*d) (rval : 1+r=2*f) (sq : Squarefree (d*f))
    (seed : 2^a+1 = p*r) :
    m=1 ∨ (m.Prime ∧ Odd s ∧ (2^(2^s)+1=p ∨ 2^(2^s)+1=r)) := by
  by_cases h : m=1
  · exact Or.inl h
  have m1 : 1 < m := by have := mo.pos; omega
  have seed2 : (2^(2^s))^m+1=p*r := by simpa only [shape, pow_mul] using seed
  have xgt : 1 < 2^(2^s) := Nat.one_lt_two_pow (by positivity)
  have mp := prime_odd_exponent xgt m1 mo hp hr seed2
  have so : Odd s := Nat.not_even_iff_odd.mp (fun he =>
    semiprime_even_index_impossible shape hs he mo m1 hp hr pval rval sq seed)
  have FD : 2^(2^s)+1 ∣ p*r := seed2 ▸ odd_factor (2^(2^s)) m mo
  have Fl : 2^(2^s)+1 < p*r := by
    rw [← seed2]
    have powlt := Nat.pow_lt_pow_right xgt m1
    simpa using powlt
  exact Or.inr ⟨mp, so, proper_divisor_of_semiprime hp hr FD (by omega) Fl⟩

theorem semiprime_exact_smaller_root {a s m p r d f c : ℕ}
    (shape : a=2^s*m) (hs : 0<s) (mo : Odd m) (m1 : 1 < m)
    (hp : p.Prime) (hr : r.Prime) (pval : 1+p=2*d) (rval : 1+r=2*f)
    (sq : Squarefree (d*f)) (seed : 2^a+1 = p*r)
    (cp : (1+p).Coprime c) (cr : (1+r).Coprime c) :
    m.Prime ∧ Odd s ∧ min p r = 2^(2^s)+1 ∧ ¬3∣c := by
  obtain one | ⟨mpr,so,factors⟩ := semiprime_exponent_alternatives shape hs mo hp hr pval rval sq seed
  · omega
  let x := 2^(2^s)
  have xgt : 2 < x := by
    dsimp [x]
    have n2 : 1 < 2^s := Nat.one_lt_two_pow hs.ne'
    simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) n2
  have m3 : 3 ≤ m := by obtain ⟨j,hj⟩ := mo; omega
  have seed2 : x^m+1=p*r := by simpa only [x,shape,pow_mul] using seed
  have big : (x+1)^2 < p*r := by
    rw [← seed2]
    have bound := Nat.pow_le_pow_right (by omega : 0<x) m3
    have pol : (x+1)^2 < x^3+1 := by
      have hbig := Nat.mul_lt_mul_of_pos_left xgt (show 0<x*x by positivity)
      have hle := Nat.mul_le_mul_left x xgt.le
      nlinarith
    omega
  have xx : (x : ZMod 3) = 1 := by
    obtain ⟨t,rt⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    dsimp [x]
    rw [rt,pow_succ,Nat.mul_comm (2^t) 2,pow_mul]
    push_cast
    rw [show (4 : ZMod 3)=1 by decide, one_pow]
  have div : 3 ∣ 1+(x+1) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast; rw [xx]; decide
  change x+1=p ∨ x+1=r at factors
  rcases factors with h | h
  · have lt : p<r := by
      by_contra! h'
      have hj := Nat.mul_le_mul_left p h'
      nlinarith
    refine ⟨mpr,so,(min_eq_left lt.le).trans h.symm, ?_⟩
    intro hc
    have contradiction := Nat.dvd_gcd (h ▸ div) hc
    rw [cp] at contradiction
    exact (by decide : ¬3 ∣ 1) contradiction
  · have lt : r<p := by
      by_contra! h'
      have hj := Nat.mul_le_mul_right r h'
      nlinarith
    refine ⟨mpr,so,(min_eq_right lt.le).trans h.symm, ?_⟩
    intro hc
    have contradiction := Nat.dvd_gcd (h ▸ div) hc
    rw [cr] at contradiction
    exact (by decide : ¬3 ∣ 1) contradiction

theorem semiprime_registered_profile {a p r c : ℕ}
    (ha : 0<a) (h4 : 4 ∣ a) (hp : p.Prime) (hr : r.Prime)
    (ph : 1+p=2*ordCompl[2] (1+p)) (rh : 1+r=2*ordCompl[2] (1+r))
    (sq : Squarefree (ordCompl[2] (1+p) * ordCompl[2] (1+r)))
    (seed : 2^a+1 = p*r) (cp : (1+p).Coprime c) (cr : (1+r).Coprime c) :
    ordCompl[2] a=1 ∨ ((ordCompl[2] a).Prime ∧ Odd (a.factorization 2) ∧
      min p r = 2^(2^a.factorization 2)+1 ∧ ¬3∣c) := by
  by_cases one : ordCompl[2] a=1
  · exact Or.inl one
  have ho : Odd (ordCompl[2] a) := Nat.not_even_iff_odd.mp fun he =>
    Nat.not_dvd_ordCompl Nat.prime_two ha.ne' (even_iff_two_dvd.mp he)
  have hs := Nat.prime_two.factorization_pos_of_dvd ha.ne' ((by decide : 2∣4).trans h4)
  exact Or.inr (semiprime_exact_smaller_root (Nat.ordProj_mul_ordCompl_eq_self a 2).symm hs ho
    (by have := ho.pos; omega) hp hr ph rh sq seed cp cr)

end OMAEvenIndex

namespace OMAFermatIndexCount

open Polynomial Finset


theorem factor_product {n : ℕ} (hn : Odd n) :
    ∏ d ∈ n.divisors, ((cyclotomic d ℤ).eval (-2)).natAbs = 2^n+1 := by
  have h := congrArg (Polynomial.eval (-2 : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hn.pos ℤ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one, hn.neg_pow] at h
  have h' := congrArg Int.natAbs h
  change Int.natAbsHom (∏ d ∈ n.divisors, (cyclotomic d ℤ).eval (-2)) = _ at h'
  rw [map_prod] at h'
  rw [show -(2:ℤ)^n-1 = -((2:ℤ)^n+1) by ring, Int.natAbs_neg] at h'
  exact h'.trans (by exact_mod_cast (show (2^n+1:ℕ)=2^n+1 from rfl))

theorem index_count {N : ℕ} (hz : N≠0) :
    (N.divisors.filter Squarefree).card = 2^N.primeFactors.card := by
  have h := congrArg Multiset.card (Nat.divisors_filter_squarefree hz)
  change ((N.divisors.filter Squarefree).val).card = _
  simpa [Nat.factors_eq] using h

theorem squarefree_factor_residue (d : ℕ) (ho : Odd d) (hs : Squarefree d) :
    (((cyclotomic d ℤ).eval (-2)).natAbs : ZMod 8) = 3 := by
  let indexFactor := fun j : ℕ => ((cyclotomic j ℤ).eval (-2)).natAbs
  change (indexFactor d : ZMod 8)=3
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases one : d=1
    · subst d
      norm_num [indexFactor, cyclotomic_one]
    have large : 3≤d := by obtain ⟨w,hw⟩ := ho; omega
    have mem : d∈d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, ho.pos.ne'⟩
    have vals : ∀ t∈d.divisors.erase d, (indexFactor t : ZMod 8) = 3 := by
      intro t ht
      obtain ⟨ne,hm⟩ := mem_erase.mp ht
      have dv := Nat.dvd_of_mem_divisors hm
      have lt : t<d := lt_of_le_of_ne (Nat.le_of_dvd ho.pos dv) ne
      obtain ⟨v,hv⟩ := dv
      exact ih t lt ((Nat.odd_mul.mp (hv ▸ ho)).1) (hs.squarefree_of_dvd ⟨v,hv⟩)
    have card := index_count (N:=d) ho.pos.ne'
    rw [Nat.divisors_filter_squarefree_of_squarefree hs] at card
    have dc := Finset.card_erase_add_one mem
    have pne := Nat.nonempty_primeFactors.mpr (show 1<d by omega)
    have dp : 0<d.primeFactors.card := Finset.card_pos.mpr pne
    have even := dvd_pow_self 2 dp.ne'
    have eodd : Odd (d.divisors.erase d).card := ⟨(d.divisors.erase d).card/2,by omega⟩
    have er : (∏ t∈d.divisors.erase d, (indexFactor t : ZMod 8))=3 := by
      rw [Finset.prod_congr rfl vals, Finset.prod_const]
      obtain ⟨u,hu⟩ := eodd
      rw [hu,pow_add,pow_mul,show (3:ZMod 8)^2=1 by decide,one_pow,pow_one,one_mul]
    have hprod := congrArg (fun x : ℕ => (x:ZMod 8)) (factor_product ho)
    push_cast at hprod
    rw [← Finset.mul_prod_erase d.divisors (fun t => (indexFactor t:ZMod 8)) mem,er] at hprod
    have vanish : (2:ZMod 8)^d=0 := by
      rw [show d=3+(d-3) by omega, pow_add,show (2:ZMod 8)^3=0 by decide,zero_mul]
    rw [vanish,zero_add] at hprod
    have zero : (8:ZMod 8)=0 := by decide
    linear_combination 3*hprod - (indexFactor d : ZMod 8)*zero

theorem factor_not_one {k L : ℕ} (hk : k ≠ 0) (hn : (k : ZMod L) ≠ 1) :
    ∃ q ∈ k.primeFactors, (q : ZMod L) ≠ 1 := by
  by_contra! all
  have hprod := congrArg (fun x : ℕ => (x : ZMod L)) (Nat.prod_primeFactors_pow_factorization hk)
  push_cast at hprod
  apply hn
  rw [hprod]
  exact Finset.prod_eq_one fun q hq => by rw [all q hq, one_pow]


/-- Distinct nontrivial squarefree indices require distinct children 3 modulo 8. The seed being
squarefree makes the factor families for different divisor indices disjoint. -/
theorem charged_index_count {N D : ℕ} (ho : Odd N) (shape : D=2^N+1)
    (sf : Squarefree D)
    (mod8 : ∀ q, q.Prime → q ≠ 2 → q ∣ D → q%8=1 ∨ q%8=3) :
    2^N.primeFactors.card-1 ≤ (D.primeFactors.filter (fun q => q≠3 ∧ q%8=3)).card := by
  classical
  let indexFactor := fun j : ℕ => ((cyclotomic j ℤ).eval (-2)).natAbs
  let I := (N.divisors.filter Squarefree).erase 1
  let Q := D.primeFactors.filter (fun q => q≠3 ∧ q%8=3)
  have Dpos : 0<D := by rw [shape]; positivity
  have Dodd : Odd D := by
    rw [shape]
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero ho.pos.ne'
    rw [hj,pow_succ]
    exact ⟨2^j,by omega⟩
  have prod : ∏ d ∈ N.divisors, indexFactor d = D := (factor_product ho).trans shape.symm
  have incompatible {d e q : ℕ} (md : d∈N.divisors) (me : e∈N.divisors) (ne : d≠e)
      (qp : q.Prime) (qd : q∣indexFactor d) (qe : q∣indexFactor e) : False := by
    have mee : e∈N.divisors.erase d := Finset.mem_erase.mpr ⟨ne.symm,me⟩
    have two : q*q∣D := by
      rw [←prod,←Finset.mul_prod_erase _ indexFactor md,←Finset.mul_prod_erase _ indexFactor mee,←mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul qd qe) _
    exact (Nat.squarefree_iff_prime_squarefree.mp sf) q qp two
  have witness {d : ℕ} (hi : d∈I) : ∃ q∈Q, q∣indexFactor d := by
    obtain ⟨notone,hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨md,square⟩ := Finset.mem_filter.mp hi
    have dN := Nat.dvd_of_mem_divisors md
    obtain ⟨t,ht⟩ := dN
    have res := squarefree_factor_residue d ((Nat.odd_mul.mp (ht ▸ ho)).1) square
    change (indexFactor d : ZMod 8)=3 at res
    have nd : indexFactor d≠0 := by intro z; rw [z] at res; exact (by decide : (0:ZMod 8)≠3) res
    obtain ⟨q,hq,hnot⟩ := factor_not_one (L:=8) nd (by rw [res]; decide)
    have qp := Nat.prime_of_mem_primeFactors hq
    have qd := Nat.dvd_of_mem_primeFactors hq
    have qD : q∣D := qd.trans (prod ▸ Finset.dvd_prod_of_mem indexFactor md)
    have q2 : q≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr Dodd) (even_iff_two_dvd.mpr qD)
    have q8 : q%8=3 := by
      rcases mod8 q qp q2 qD with eq | eq
      · exact (hnot ((ZMod.natCast_eq_natCast_iff q 1 8).mpr eq)).elim
      · exact eq
    have q3 : q≠3 := by
      rintro rfl
      exact incompatible md (Nat.mem_divisors.mpr ⟨one_dvd _, ho.pos.ne'⟩) notone qp qd
        (show 3∣indexFactor 1 by norm_num [indexFactor,cyclotomic_one])
    exact ⟨q,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qD,Dpos.ne'⟩,q3,q8⟩,qd⟩
  let g : (i : ↥I) → ↥Q := fun i => ⟨(witness i.property).choose,(witness i.property).choose_spec.1⟩
  have inj : Function.Injective g := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    have mi := (Finset.mem_filter.mp (Finset.mem_erase.mp i.property).2).1
    have mj := (Finset.mem_filter.mp (Finset.mem_erase.mp j.property).2).1
    have qp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (g i).property).1
    have idiv : (g i).val ∣ indexFactor i.val := (witness i.property).choose_spec.2
    have jdiv : (g j).val ∣ indexFactor j.val := (witness j.property).choose_spec.2
    exact incompatible mi mj ne qp idiv (eq ▸ jdiv)
  have cc := Finset.card_le_card_of_injective inj
  have m1 : 1∈N.divisors.filter Squarefree :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,ho.pos.ne'⟩,squarefree_one⟩
  have ic : I.card=2^N.primeFactors.card-1 := by
    rw [show I.card=(N.divisors.filter Squarefree).card-1 from Finset.card_erase_of_mem m1,index_count ho.pos.ne']
  exact ic ▸ cc

end OMAFermatIndexCount

namespace OMAFermatCharge
open Finset

private theorem support_or_core {a c U q z : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime) (hbal : U * (∏ x ∈ S, (1+x)) = 2*(2^a*c)*(∏ x ∈ S, x))
    (hz : z∈S) (hq : q.Prime) (h2 : q≠2) (div : q ∣ 1+z) : q∣c ∨ q∈S := by
  have lhs : q ∣ U * (∏ x ∈ S, (1+x)) :=
    dvd_mul_of_dvd_right (div.trans (Finset.dvd_prod_of_mem (fun x : ℕ => 1+x) hz)) U
  rw [hbal] at lhs
  have not2 : ¬q∣2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  rcases hq.dvd_mul.mp lhs with hb | hsup
  · rcases hq.dvd_mul.mp hb with h | h
    · exact (not2 h).elim
    rcases hq.dvd_mul.mp h with h | h
    · exact (not2 (hq.dvd_of_dvd_pow h)).elim
    · exact Or.inl h
  · obtain ⟨t, ht, hqt⟩ := (hq.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hsup
    exact Or.inr (((hS t ht).dvd_iff_eq hq.ne_one).mp hqt ▸ ht)

private theorem charged_child {a c U F D N : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime) (hbal : U*(∏ x ∈ S, (1+x))=2*(2^a*c)*(∏ x ∈ S, x))
    (hFS : F∈S) (half : 1+F=2*D) (pure : (1+F).Coprime c)
    (shape : D=2^N+1) (ho : Odd N)
    (unique : ∀ x∈S, ∀ y∈S, 3∈S → 3∣1+x → 3∣1+y → x=y)
    {q : ℕ} (qp : q.Prime) (qd : q∣D) (q3 : q≠3) (q8 : q%8=3) :
    q∈S ∧ ∃ l : ℕ, l.Prime ∧ l%3=2 ∧ l∣c ∧ l≠2 ∧ l∣1+q := by
  have Dpos : 0<D := by rw [shape]; positivity
  have Dodd : Odd D := by
    rw [shape]
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero ho.pos.ne'
    rw [hj,pow_succ]
    exact ⟨2^j,by omega⟩
  have threeD : 3∣D := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [shape]
    push_cast
    rw [show (2:ZMod 3) = -1 by decide, ho.neg_one_pow]
    decide
  have child {q : ℕ} (qp : q.Prime) (qd : q∣D) : q∈S := by
    have q2 : q≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr Dodd) (even_iff_two_dvd.mpr qd)
    have div : q∣1+F := by rw [half]; exact dvd_mul_of_dvd_right qd _
    rcases support_or_core hS hbal hFS qp q2 div with hc | hs
    · have hj := Nat.dvd_gcd div hc
      rw [pure] at hj
      exact (qp.not_dvd_one hj).elim
    · exact hs
  have threeS := child Nat.prime_three threeD
  have threeF : 3∣1+F := by rw [half]; exact dvd_mul_of_dvd_right threeD _
  have onlyF {x : ℕ} (hx : x∈S) (hmod : x%3=2) : x=F :=
    unique x hx F hFS threeS (by omega) threeF
  have qlt : q<F := by have := Nat.le_of_dvd Dpos qd; omega
  have qs := child qp qd
  refine ⟨qs, ?_⟩
  have qmod : q%3=1 := by
    have n0 : q%3≠0 := fun h => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
    have n2 : q%3≠2 := fun h => (ne_of_lt qlt) (onlyF qs h)
    omega
  let j := (1+q)/4
  have qj : 1+q=4*j := by dsimp [j]; omega
  have jodd : j%2=1 := by dsimp [j]; omega
  have jmod : j%3=2 := by omega
  have jcast : (j:ZMod 3)=(2:ℕ) := (ZMod.natCast_eq_natCast_iff ..).mpr jmod
  obtain ⟨l,hl,ln⟩ := OMAFermatIndexCount.factor_not_one (L:=3) (k:=j) (by omega) (by rw [jcast]; decide)
  have lp := Nat.prime_of_mem_primeFactors hl
  have lj := Nat.dvd_of_mem_primeFactors hl
  have l2 : l≠2 := by rintro rfl; omega
  have lm : l%3=2 := by
    have n0 : l%3≠0 := by
      intro h
      have div := (Nat.dvd_of_mod_eq_zero h).trans lj
      omega
    have n1 : l%3≠1 := fun h => ln ((ZMod.natCast_eq_natCast_iff l 1 3).mpr (by exact h))
    omega
  have lshift : l∣1+q := qj ▸ dvd_mul_of_dvd_right lj _
  rcases support_or_core hS hbal qs lp l2 lshift with lc | ls
  · exact ⟨l,lp,lm,lc,l2,lshift⟩
  · have eq := onlyF ls lm
    have ljle := Nat.le_of_dvd (show 0<j by omega) lj
    omega

private theorem incoming {k c u p : ℕ} {S : Finset ℕ}
    (hc : 0<c) (hp : p.Prime) (p2 : p≠2)
    (pr : ∀ r∈S,r.Prime)
    (bal : u*(∏ r∈S,(1+r))=(2*(2^k*c))*(∏ r∈S,r)) :
    (S.filter (fun r => p∣1+r)).card ≤ c.factorization p + (if p ∈ S then 1 else 0) := by
  classical
  let P := S.filter (fun r => p∣1+r)
  have pd : p^P.card∣(∏ r∈S,(1+r)) := by
    rw [← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun r hr => (mem_filter.mp hr).2)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
  have dvd := pd.mul_left u
  rw [bal] at dvd
  have nz : ∀ r∈S,r≠0 := fun r hr => (pr r hr).ne_zero
  have sn := Finset.prod_ne_zero_iff.mpr nz
  have low := (hp.pow_dvd_iff_le_factorization (by positivity : (2*(2^k*c))*(∏r∈S,r) ≠0)).mp dvd
  have val : (∏ r∈S,r).factorization p = if p∈S then 1 else 0 := by
    rw [Nat.factorization_prod_apply nz]
    calc
      _ = ∑ r∈S, if r=p then 1 else 0 := by
        apply sum_congr rfl
        intro r hr
        rw [(pr r hr).factorization]
        by_cases e : r=p <;> simp [e]
      _ = _ := by simp
  have out2 : ¬p∣2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have cop : ¬p∣2*2^k := fun d =>
    (hp.dvd_mul.mp d).elim out2 (fun h => out2 (hp.dvd_of_dvd_pow h))
  rw [←Nat.mul_assoc 2 (2^k) c,Nat.factorization_mul (by positivity) sn,
    Finsupp.add_apply,val,Nat.factorization_mul (by positivity) hc.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd cop,zero_add] at low
  exact low


theorem core_charge_count {a c U F D N : ℕ} {S : Finset ℕ}
    (hc : 0<c) (hS : ∀ x ∈ S, x.Prime ∧ ¬x∣c)
    (hbal : U*(∏ x ∈ S, (1+x))=2*(2^a*c)*(∏ x ∈ S, x))
    (hFS : F∈S) (half : 1+F=2*D) (pure : (1+F).Coprime c)
    (shape : D=2^N+1) (ho : Odd N)
    (unique : ∀ x∈S, ∀ y∈S, 3∈S → 3∣1+x → 3∣1+y → x=y) :
    (D.primeFactors.filter (fun q => q≠3 ∧ q%8=3)).card ≤
      ∑ l∈c.primeFactors.filter (fun l => l%3=2), c.factorization l := by
  classical
  let E := c.primeFactors.filter (fun l => l%3=2 ∧ l≠2)
  let P := fun l => S.filter (fun q => l∣1+q)
  let Q := D.primeFactors.filter (fun q => q≠3 ∧ q%8=3)
  have cover : Q ⊆ E.biUnion P := by
    intro q hq
    obtain ⟨mq,q3,q8⟩ := Finset.mem_filter.mp hq
    obtain ⟨qs,l,lp,lmod,lc,l2,ld⟩ := charged_child
      (fun x hx => (hS x hx).1) hbal hFS half pure shape ho unique
      (Nat.prime_of_mem_primeFactors mq) (Nat.dvd_of_mem_primeFactors mq) q3 q8
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨lp,lc,hc.ne'⟩,lmod,l2⟩,Finset.mem_filter.mpr ⟨qs,ld⟩⟩
  have fibers : ∀ l∈E, (P l).card ≤ c.factorization l := by
    intro l hl
    obtain ⟨ml,_,l2⟩ := Finset.mem_filter.mp hl
    have noS : l∉S := fun hs => (hS l hs).2 (Nat.dvd_of_mem_primeFactors ml)
    exact (incoming hc (Nat.prime_of_mem_primeFactors ml) l2
      (fun x hx => (hS x hx).1) hbal).trans (by simp [noS])
  calc
    Q.card ≤ (E.biUnion P).card := Finset.card_le_card cover
    _ ≤ ∑ l∈E, (P l).card := Finset.card_biUnion_le
    _ ≤ ∑ l∈E, c.factorization l := Finset.sum_le_sum fibers
    _ ≤ _ := Finset.sum_le_sum_of_subset
      (fun l hl => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2.1⟩)

end OMAFermatCharge

namespace OMAFermatCharge

theorem registered_mixed_budget {a c p r : ℕ} {S : Finset ℕ}
    (ha : 0<a) (h4 : 4∣a) (hc : 0<c)
    (support : ∀ q∈S, q.Prime ∧ ¬q∣2^a*c)
    (balance : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q))
    (ps : p∈S) (rs : r∈S) (cp : (1+p).Coprime c) (cr : (1+r).Coprime c)
    (ph : 1+p=2*ordCompl[2] (1+p)) (rh : 1+r=2*ordCompl[2] (1+r))
    (sq : Squarefree (ordCompl[2] (1+p)*ordCompl[2] (1+r)))
    (hmin : min p r = 2^(2^a.factorization 2)+1) :
    (∃ l : ℕ, l.Prime ∧ l%3=2 ∧ l∣c) ∧
    2^(2^a.factorization 2-1).primeFactors.card-1 ≤
      ∑ l∈c.primeFactors.filter (fun l => l%3=2), c.factorization l := by
  let s := a.factorization 2
  have hs : 2 ≤ s := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp h4
  have low : 4 ≤ 2^s := Nat.pow_le_pow_right (by decide : 0<2) hs
  have even : 2∣2^s := dvd_pow_self 2 (by omega)
  have odd : Odd (2^s-1) := ⟨(2^s-1)/2,by omega⟩
  let F := min p r
  let D := ordCompl[2] (1+F)
  obtain ⟨mS,cpure,half,dfree⟩ : F∈S ∧ (1+F).Coprime c ∧ 1+F=2*D ∧ Squarefree D := by
    dsimp [D,F]
    rcases le_total p r with h | h
    · rw [min_eq_left h]
      exact ⟨ps,cp,ph,sq.squarefree_of_dvd (dvd_mul_right _ _)⟩
    · rw [min_eq_right h]
      exact ⟨rs,cr,rh,sq.squarefree_of_dvd (dvd_mul_left _ _)⟩
  have ex : 2^(2^s)=2^(2^s-1)*2 := by
    conv_lhs => rw [show 2^s = (2^s-1)+1 by omega,pow_succ]
  have hF : F=2^(2^s)+1 := hmin
  have shape : D=2^(2^s-1)+1 := by omega
  have allowed : ∀ q, q.Prime → q≠2 → q∣D → q%8=1 ∨ q%8=3 := by
    intro q qp q2 qd
    exact (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1.odd_seed_prime_mod_eight
      qp q2 odd (shape ▸ qd)).1
  have pay := core_charge_count hc (fun x hx => ⟨(support x hx).1,
    fun h => (support x hx).2 (dvd_mul_of_dvd_right h _)⟩) balance mS half cpure shape odd
    (fun x hx y hy h3S hx3 hy3 =>
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1.unique_support_parent
        ha support balance h3S hx hy hx3 hy3)
  have bound := (OMAFermatIndexCount.charged_index_count odd shape dfree allowed).trans pay
  refine ⟨?_,bound⟩
  have pos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega : 1<2^s-1))
  have twole := Nat.pow_le_pow_right (by decide : 0<2) pos
  by_contra! no
  have empty : c.primeFactors.filter (fun l => l%3=2) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l ml
    obtain ⟨mc,mod3⟩ := Finset.mem_filter.mp ml
    exact no l (Nat.prime_of_mem_primeFactors mc) mod3 (Nat.dvd_of_mem_primeFactors mc)
  rw [empty,Finset.sum_empty] at bound
  omega

end OMAFermatCharge

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1_H3_R1

/-- The seed has a nontrivial cofactor after removing the two marked primes. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ∣ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      2 ^ (a.factorization 2 + 1) ∣ p - 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 →
      1 + p = 2 * ordCompl[2] (1 + p) → 1 + r = 2 * ordCompl[2] (1 + r) →
      2 ^ (a.factorization 2) ∣ ordCompl[2] (1 + p) - 1 →
      2 ^ (a.factorization 2) ∣ ordCompl[2] (1 + r) - 1 →
      Nat.Coprime (1 + p) (2 ^ (2 ^ a.factorization 2) + 1) →
      Nat.Coprime (1 + r) (2 ^ (2 ^ a.factorization 2) + 1) →
      (∏ q ∈ (ordCompl[2] (1 + p)).primeFactors, ordCompl[2] (1 + q) = 1 →
        Even (ordCompl[2] (1 + p)).primeFactors.card) →
      (∏ q ∈ (ordCompl[2] (1 + r)).primeFactors, ordCompl[2] (1 + q) = 1 →
        Even (ordCompl[2] (1 + r)).primeFactors.card) →
      ((2^a + 1) / (p * r)) * (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) ∣
        c * ∏ q ∈ ((S.erase p).erase r) \ (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)).primeFactors, q →
      p * r < 2 ^ a + 1 →
      min p r ≤ B

/-- The exponent is a power of two and the semiprime seed has a non-Mersenne child. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ∣ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      2 ^ (a.factorization 2 + 1) ∣ p - 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 →
      1 + p = 2 * ordCompl[2] (1 + p) → 1 + r = 2 * ordCompl[2] (1 + r) →
      2 ^ (a.factorization 2) ∣ ordCompl[2] (1 + p) - 1 →
      2 ^ (a.factorization 2) ∣ ordCompl[2] (1 + r) - 1 →
      Nat.Coprime (1 + p) (2 ^ (2 ^ a.factorization 2) + 1) →
      Nat.Coprime (1 + r) (2 ^ (2 ^ a.factorization 2) + 1) →
      (∏ q ∈ (ordCompl[2] (1 + p)).primeFactors, ordCompl[2] (1 + q) = 1 →
        Even (ordCompl[2] (1 + p)).primeFactors.card) →
      (∏ q ∈ (ordCompl[2] (1 + r)).primeFactors, ordCompl[2] (1 + q) = 1 →
        Even (ordCompl[2] (1 + r)).primeFactors.card) →
      ((2^a + 1) / (p * r)) * (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) ∣
        c * ∏ q ∈ ((S.erase p).erase r) \ (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)).primeFactors, q →
      p * r = 2 ^ a + 1 →
      ((∏ q ∈ (ordCompl[2] (1 + p)).primeFactors, ordCompl[2] (1 + q)) ≠ 1 ∨
        (∏ q ∈ (ordCompl[2] (1 + r)).primeFactors, ordCompl[2] (1 + q)) ≠ 1) →
      ordCompl[2] a = 1 → min p r ≤ B

/-- In the mixed semiprime case, bound the odd index of the smaller Fermat prime. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ∣ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ,
      let x := ordCompl[2] (1+p)
      let y := ordCompl[2] (1+r)
      let s := a.factorization 2
      let m := ordCompl[2] a
      p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < x → 1 < y →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (x) (y) →
      Nat.Coprime (x * y) (2^a + 1) →
      Squarefree (x * y) →
      x * y ∣ ∏ q ∈ (S.erase p).erase r, q →
      2 ^ (s + 1) ∣ p - 1 → 2 ^ (s + 1) ∣ r - 1 →
      1 + p = 2 * x → 1 + r = 2 * y →
      2 ^ (s) ∣ x - 1 →
      2 ^ (s) ∣ y - 1 →
      Nat.Coprime (1 + p) (2 ^ (2 ^ s) + 1) →
      Nat.Coprime (1 + r) (2 ^ (2 ^ s) + 1) →
      (∏ q ∈ (x).primeFactors, ordCompl[2] (1 + q) = 1 →
        Even (x).primeFactors.card) →
      (∏ q ∈ (y).primeFactors, ordCompl[2] (1 + q) = 1 →
        Even (y).primeFactors.card) →
      ((2^a + 1) / (p * r)) * (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) ∣
        c * ∏ q ∈ ((S.erase p).erase r) \ (x * y).primeFactors, q →
      p * r = 2 ^ a + 1 →
      ((∏ q ∈ (x).primeFactors, ordCompl[2] (1 + q)) ≠ 1 ∨
        (∏ q ∈ (y).primeFactors, ordCompl[2] (1 + q)) ≠ 1) →
      1 < m → (m).Prime → Odd (s) →
      ¬3 ∣ c → (∃ l : ℕ, l.Prime ∧ l%3=2 ∧ l∣c) →
      2^(2^s-1).primeFactors.card-1 ≤
        ∑ l∈c.primeFactors.filter (fun l => l%3=2), c.factorization l →
      min p r = 2 ^ (2 ^ s) + 1 → s ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1.H3 := by
  intro hproper_bound hpure_power_bound hindex_bound c hc hpow
  obtain ⟨B₁, hB₁⟩ := hproper_bound c hc hpow
  obtain ⟨B₂, hB₂⟩ := hpure_power_bound c hc hpow
  obtain ⟨I, hI⟩ := hindex_bound c hc hpow
  let F := 2 ^ (2 ^ I) + 1
  refine ⟨max B₁ (max B₂ F), ?_⟩
  intro a S b u ha ha4 hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3 hdp hdr
    hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp_ord hr_ord hp_half hr_half
    hdp_cong hdr_cong hcop_pF hcop_rF hmers_p hmers_r hres
  by_cases hproper : p * r < 2 ^ a + 1
  · exact (hB₁ a S ha ha4 hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3
        hdp hdr hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp_ord hr_ord
        hp_half hr_half hdp_cong hdr_cong hcop_pF hcop_rF hmers_p hmers_r hres
        hproper).trans (le_max_left B₁ (max B₂ F))
  · have hle : p * r ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hpr
    have hequal : p * r = 2 ^ a + 1 := by omega
    have hnonterminal :
        (∏ q ∈ (ordCompl[2] (1 + p)).primeFactors, ordCompl[2] (1 + q)) ≠ 1 ∨
          (∏ q ∈ (ordCompl[2] (1 + r)).primeFactors, ordCompl[2] (1 + q)) ≠ 1 := by
      by_cases htp : (∏ q ∈ (ordCompl[2] (1 + p)).primeFactors, ordCompl[2] (1 + q)) = 1
      · by_cases htr : (∏ q ∈ (ordCompl[2] (1 + r)).primeFactors, ordCompl[2] (1 + q)) = 1
        · exact (OMATerminalObstruction.squarefree_terminal_obstruction (a := a)
            hp3 hr3 hdp hp_half hr_half hsq hcop_dr (hmers_p htp) (hmers_r htr)
            htp htr hequal.symm).elim
        · exact Or.inr htr
      · exact Or.inl htp
    have hprofile := OMAEvenIndex.semiprime_registered_profile (by omega : 0<a) ha4
      hp hr hp_half hr_half hsq hequal.symm hcop_pc hcop_rc
    rcases hprofile with hpower | ⟨hprime, hs, hmin, hthree⟩
    · have hbound := hB₂ a S ha ha4 hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3
        hdp hdr hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp_ord hr_ord
        hp_half hr_half hdp_cong hdr_cong hcop_pF hcop_rF hmers_p hmers_r hres
        hequal hnonterminal hpower
      exact hbound.trans ((le_max_left B₂ F).trans (le_max_right B₁ (max B₂ F)))
    · obtain ⟨hcharge,hbudget⟩ := OMAFermatCharge.registered_mixed_budget (by omega : 0<a) ha4 hc.pos hS heq
          hpS hrS hcop_pc hcop_rc hp_half hr_half hsq hmin
      have hindex := hI a S ha ha4 hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3
        hdp hdr hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp_ord hr_ord
        hp_half hr_half hdp_cong hdr_cong hcop_pF hcop_rF hmers_p hmers_r hres
        hequal hnonterminal hprime.one_lt hprime hs hthree hcharge hbudget hmin
      have hbound : min p r ≤ F := by
        rw [hmin]
        exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2)
          (Nat.pow_le_pow_right (by decide : 0<2) hindex)) 1
      exact hbound.trans ((le_max_right B₂ F).trans (le_max_right B₁ (max B₂ F)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1_H3_R1
