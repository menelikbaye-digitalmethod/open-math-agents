import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
# Prime or prime-square levels in the binary descent of Erdős 1052

In the stripped odd balance from PR 55352, put M=2^t−1. Applying the
all-divisor ternary budget gives tau(M)≤5. A Mersenne number of exponent
at least two cannot be a proper prime power, so M is prime or the product
of two distinct primes. If t is composite, the lower Mersenne numbers
of both factors are proper prime divisors of M. Distinct prime exponents
give coprime lower factors whose product is strictly smaller than M;
this rules out a product of distinct prime exponents. At t=p² the
lower Mersenne factor and its quotient must both be prime. A finite
kernel-checked certificate excludes every prime 23≤p≤521.

Source and credit: the all-divisor budget and Mersenne prime-power lemma
are from @sobrien032, PR 59740, original head 0ecd33a93f822ae336791945fb13e2c17814b0f1
(Apache-2.0). The bounded hypothesis in a separate branch is not
importable under the competition's one-upstream-import rule. Its proof
is reproduced below in a fresh namespace; the common ancestor still
supplies master_gen, one_add_le_B, and two_pow_of_no_odd_prime.
PR 61503 and PR 71063 give earlier bounds on the number of prime factors.
The exponent shape for Mersenne semiprimes was noted earlier by Charles
R. Greathouse IV (2013) and M. F. Hasler (2025) in OEIS A085724; see also
A395178. Greathouse records a wider computational cutoff. Here we certify
its application under this ternary balance in Lean, with reproducible
proper factors for the finite range stated above, not a record cutoff.
-/

namespace MersenneBudgetSource
namespace CyclotomicLayers
open Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen one_add_le_B two_pow_of_no_odd_prime)
private theorem quadruple_tail (L : Finset ℕ) (a : ℕ) (ha : 4 ≤ a)
    (minimum : ∀ q ∈ L, a ≤ q) (gap : ∀ q ∈ L, ∀ s ∈ L, q < s → 4*q+3 ≤ s) :
    (∏ q ∈ L, ((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((a:ℚ)+1)/((a:ℚ)-2) := by
  induction L using Finset.strongInductionOn generalizing a with
  | _ L ih =>
    have ha' : (4:ℚ) ≤ a := by exact_mod_cast ha
    rcases L.eq_empty_or_nonempty with rfl | hn
    · simp only [prod_empty,le_div_iff₀ (by linarith : (0:ℚ) < a-2)]
      linarith
    let m := L.min' hn
    have hm := L.min'_mem hn
    have ham := minimum m hm
    have hm' : (a:ℚ) ≤ m := by exact_mod_cast ham
    have big : 4 ≤ 4*m+3 := by omega
    have tail := ih (L.erase m) (Finset.erase_ssubset hm) (4*m+3) big
      (fun q h => gap m hm q (mem_of_mem_erase h)
        (lt_of_le_of_ne (L.min'_le _ (mem_of_mem_erase h)) (ne_of_mem_erase h).symm))
      (fun q hq s hs => gap q (mem_of_mem_erase hq) s (mem_of_mem_erase hs))
    rw [←Finset.mul_prod_erase L _ hm]
    have positive : (0:ℚ) ≤ ((m:ℚ)+1)/(m-1) := div_nonneg (by linarith) (by linarith)
    calc
      _ ≤ ((m:ℚ)+1)/(m-1) * ((((4*m+3:ℕ):ℚ)+1)/(((4*m+3:ℕ):ℚ)-2)) :=
        mul_le_mul_of_nonneg_left tail positive
      _ ≤ ((m:ℚ)+1)/(m-2) := by
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith [sq_nonneg (m:ℚ)]
      _ ≤ ((a:ℚ)+1)/(a-2) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

private theorem component_one_factor {r u : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S,p.Prime) (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) {m : ℕ} (hm : m ∈ S) :
    r*(m+1) ≤ 2^u*m := by
  have comp : (∏ p ∈ S.erase m,p) ≤ ∏ p ∈ S.erase m,(p+1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have pos : 0 < ∏ p ∈ S.erase m,p := Finset.prod_pos fun p h => (pr p (mem_of_mem_erase h)).pos
  rw [←Finset.mul_prod_erase S (fun p : ℕ => p+1) hm,←Finset.mul_prod_erase S (fun p : ℕ => p) hm] at bal
  apply Nat.le_of_mul_le_mul_right _ pos
  calc _ ≤ (r*(m+1))*(∏ p ∈ S.erase m,(p+1)) := Nat.mul_le_mul_left _ comp
       _ = _ := by simpa only [mul_assoc] using bal

/-- A charge-free isolated component forces a specific odd Mersenne index. -/
theorem zero_terminal {r u : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ 3 < p) (strict : r < 2^u)
    (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) :
    ∃ k : ℕ, k.Prime ∧ Odd k ∧ 2^k-1 ∈ S ∧
      2^u ≤ (2^u-r)*2^k ∧ (2^u-r)*2^k ≤ 3*2^u := by
  classical
  have p2 (p) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 := ⟨(pr p hp).1,by have := (pr p hp).2; omega⟩
  have clean : ∀ p : ℕ, p.Prime → p ∣ 2^u → p ∈ ({2} : Finset ℕ) := by
    intro p pp dv
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow dv))
  have identity : (2^0+1)*r*(∏ p ∈ S,(p+1))=2^(0+1)*(2^u)*(∏ p ∈ S,p) := by
    calc _ = 2*(r*(∏ p ∈ S,(p+1))) := by ring
         _ = _ := by rw [bal]; ring
  obtain ⟨L,sub,leaves,bound⟩ := master_gen p2 clean (by positivity) identity
    (fun q => ((q:ℚ)+1)/(q-1:ℚ)) (fun p hp => ⟨one_add_le_B (pr p hp).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ _ h => (h rfl).elim)
  have sq : (r:ℚ) < (2:ℚ)^u := by exact_mod_cast strict
  have scaled : (2:ℚ)^u ≤ r*(∏ q ∈ L,((q:ℚ)+1)/(q-1:ℚ)) := by
    norm_num only [pow_zero,div_one,one_add_one_eq_two,Nat.cast_pow,Nat.cast_ofNat] at bound
    field_simp at bound
    linarith
  have hn : L.Nonempty := by
    by_contra empty
    have eq := Finset.not_nonempty_iff_eq_empty.mp empty
    simp [eq] at scaled
    linarith
  have shape (q) (hq : q ∈ L) : ∃ k : ℕ, k.Prime ∧ Odd k ∧ q+1=2^k := by
    obtain ⟨k,hk⟩ := two_pow_of_no_odd_prime (M:=q+1) (by
      intro c pc c2 dv
      exact c2 (mem_singleton.mp (leaves q hq c pc c2 dv)))
    have eq : 2^k-1=q := by omega
    have kp : k.Prime := Nat.Prime.of_mersenne (by simpa only [mersenne,eq] using (pr q (sub hq)).1)
    refine ⟨k,kp,kp.odd_of_ne_two ?_,hk⟩
    rintro rfl
    have := (pr q (sub hq)).2
    norm_num at hk
    omega
  let m := L.min' hn
  have hm : m ∈ L := L.min'_mem hn
  have m4 : 4 ≤ m := (pr _ (sub hm)).2
  obtain ⟨k,kp,ko,mk⟩ := shape m hm
  have spread (q) (hq : q ∈ L) (s) (hs : s ∈ L) (lt : q < s) : 4*q+3 ≤ s := by
    obtain ⟨j,_,oj,ej⟩ := shape q hq
    obtain ⟨k,_,ok,ek⟩ := shape s hs
    have jk : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have skip : j+2 ≤ k := by obtain ⟨b,hb⟩ := oj; obtain ⟨c,hc⟩ := ok; omega
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) skip
    rw [pow_add] at power
    norm_num at power
    omega
  have tail := quadruple_tail L m m4 (fun q hq => L.min'_le _ hq) spread
  have one := component_one_factor (fun p h => (pr p h).1) bal (sub hm)
  have total := scaled.trans (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg r))
  have m4q : 4 ≤ (m:ℚ) := by exact_mod_cast m4
  rw [←mul_div_assoc,le_div_iff₀ (by linarith)] at total
  have weak : 2^u*(m-2) ≤ r*(m+1) := by
    exact_mod_cast (by simpa only [Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_ofNat] using total :
      (2:ℚ)^u*((m-2:ℕ):ℚ) ≤ r*(m+1))
  have rep := Nat.sub_add_cancel strict.le
  have cutoff := Nat.sub_add_cancel (show 2 ≤ m by omega)
  have placed : 2^k-1 = m := by omega
  refine ⟨k,kp,ko,(by rw [placed]; exact sub hm),?_,?_⟩
  · rw [←mk]
    nlinarith only [one,rep,congrArg (fun z : ℕ => z*(m+1)) rep]
  · rw [←mk]
    nlinarith only [weak,rep,congrArg (fun z : ℕ => z*(m+1)) rep,congrArg (fun z : ℕ => 2^u*z) cutoff]

private theorem root_expansion {d : ℕ} (od : Odd d) :
    ∃ s k : ℕ, Squarefree s ∧ Odd s ∧ Odd k ∧ (¬Squarefree d → 3≤k) ∧
      ∀ x : ℤ, (cyclotomic d ℤ).eval x=(cyclotomic s ℤ).eval (x^k) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases sq : Squarefree d
    · exact ⟨d,1,sq,od,by decide,fun h => (h sq).elim,by simp⟩
    obtain ⟨p,hp,pd⟩ : ∃ p : ℕ,p.Prime ∧ p*p∣d := by
      by_contra! all
      exact sq (Nat.squarefree_iff_prime_squarefree.mpr all)
    obtain ⟨v,eq⟩ := pd
    have repr : d=p*v*p := by rw [eq]; ring
    have vp : 0<v := by by_contra! z; have := od.pos; simp [show v=0 by omega] at eq; omega
    have pp := hp.pos
    have p2 := hp.two_le
    have vpos := Nat.mul_pos pp vp
    have lt : p*v<d := by rw [repr]; simpa only [Nat.mul_one] using (Nat.mul_lt_mul_of_pos_left hp.one_lt vpos)
    have od' := (Nat.odd_mul.mp (repr ▸ od : Odd (p*v*p)))
    obtain ⟨s,k,hs,os,ok,_,ev⟩ := ih (p*v) lt od'.1
    have p3 : 3≤p := by have := Nat.odd_iff.mp od'.2; omega
    refine ⟨s,p*k,hs,os,od'.2.mul ok,fun _ => (Nat.le_mul_of_pos_right p ok.pos).trans' p3,?_⟩
    intro x
    rw [repr,←cyclotomic_expand_eq_cyclotomic hp (dvd_mul_right p v) ℤ,expand_eval,ev,←pow_mul]

private theorem nat_abs_prod (S : Finset ℕ) (f : ℕ → ℤ) :
    (∏d∈S,f d).natAbs=∏d∈S,(f d).natAbs := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S old ih => rw [Finset.prod_insert old,Finset.prod_insert old,Int.natAbs_mul,ih]

/-- Möbius inversion after division by the leading monomial. -/
theorem normalized_cyclotomic {B s : ℕ} (b8 : 8≤B) (os : Odd s) :
    (((cyclotomic s ℤ).eval (-(B:ℤ))).natAbs : ℚ)/(B:ℚ)^s.totient =
      ∏ i ∈ s.divisors,(1+1/(B:ℚ)^i)^(μ (s/i)) := by
  let f := fun d : ℕ => (((cyclotomic d ℤ).eval (-(B:ℤ))).natAbs : ℚ)/(B:ℚ)^d.totient
  let g := fun d : ℕ => 1+1/(B:ℚ)^d
  have bp : 0<(B:ℚ) := by exact_mod_cast (by omega : 0<B)
  have pos {d : ℕ} (hd : 0<d) : (cyclotomic d ℤ).eval (-(B:ℤ))≠0 := by
    by_cases big : 2<d
    · exact (cyclotomic_pos big (-(B:ℤ))).ne'
    interval_cases d <;> norm_num [cyclotomic_one,cyclotomic_two] <;> omega
  have nf (d : ℕ) (hd : 0<d) : f d ≠ 0 := by
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (pos hd))) (pow_ne_zero _ bp.ne')
  have ng (d : ℕ) (_ : 0<d) : g d≠0 := by dsimp [g]; positivity
  have fac (d : ℕ) (hd : 0<d) (od : Odd d) : (∏i∈d.divisors,f i)=g d := by
    have val := congrArg (Polynomial.eval (-(B:ℤ))) (prod_cyclotomic_eq_X_pow_sub_one hd ℤ)
    simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one,od.neg_pow] at val
    have abs : (∏i∈d.divisors,((cyclotomic i ℤ).eval (-(B:ℤ))).natAbs)=B^d+1 := by
      rw [←nat_abs_prod,val,show -(B:ℤ)^d-1 = -((B:ℤ)^d+1) by ring,Int.natAbs_neg]
      exact_mod_cast (Int.natAbs_natCast (B^d+1))
    dsimp only [f,g]
    rw [Finset.prod_div_distrib,←Nat.cast_prod,abs,Finset.prod_pow_eq_pow_sum,Nat.sum_totient]
    push_cast
    field_simp
  have inv := (prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero (R:=ℚ) (s:={d : ℕ | Odd d})
    (fun _ _ hd ho => ho.of_dvd_nat hd) nf ng).mp fac s os.pos os
  rw [Nat.prod_divisorsAntidiagonal' (fun a b => g b^(μ a))] at inv
  exact inv.symm

/-- The aggregate omitted factors are controlled by the first remaining power B³. -/
private theorem product_tail (B : ℕ) (b8 : 8≤B) (E : Finset ℕ) (large : ∀ d∈E,3≤d) :
    (∏d∈E,(1+1/(B:ℚ)^d)) ≤ (((B:ℚ)^3+1)/((B:ℚ)^3-2)) := by
  classical
  let V := E.image (fun d => B^d)
  have inj := Nat.pow_right_injective (by omega : 2≤B)
  have low {d : ℕ} (dh : d∈E) := Nat.pow_le_pow_right (by omega : 0<B) (large d dh)
  have min (q : ℕ) (h : q∈V) : B^3≤q := by
    obtain ⟨d,dh,rfl⟩ := Finset.mem_image.mp h
    exact low dh
  have bp3 : 4≤B^3 := by nlinarith only [b8,Nat.mul_le_mul b8 b8,Nat.mul_le_mul (Nat.mul_le_mul b8 b8) b8]
  have gap (q : ℕ) (hq : q∈V) (r : ℕ) (hr : r∈V) (qr : q<r) : 4*q+3≤r := by
    obtain ⟨d,dh,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨e,eh,rfl⟩ := Finset.mem_image.mp hr
    have de : d<e := (Nat.pow_lt_pow_iff_right (by omega : 1<B)).mp qr
    have h := Nat.pow_le_pow_right (by omega : 0<B) (show d+1≤e by omega)
    rw [pow_succ] at h
    have hq : 4≤B^d := bp3.trans (low dh)
    nlinarith only [Nat.mul_le_mul_right (B^d) b8,h,hq]
  have cut := quadruple_tail V (B^3) bp3 min gap
  rw [Finset.prod_image (fun _ _ _ _ eq => inj eq)] at cut
  push_cast at cut
  apply le_trans _ cut
  apply Finset.prod_le_prod (fun d _ => by positivity)
  intro d dh
  have en : 4≤(B:ℚ)^d := by exact_mod_cast bp3.trans (low dh)
  rw [le_div_iff₀ (by linarith)]
  field_simp
  nlinarith

private theorem tail_numerics {b : ℚ} (hb : 8≤b) :
    1-1/b < (b/(b+1))*((b^3-2)/(b^3+1)) ∧
    (b/(b+1))*((b^3+1)/(b^3-2)) < 1-3/(4*b) ∧
    1 < ((b+1)/b)*((b^3-2)/(b^3+1)) ∧
    ((b+1)/b)*((b^3+1)/(b^3-2)) < 5/4 := by
  obtain ⟨v,hv,rfl⟩ : ∃ v : ℚ, 0≤v ∧ b=v+8 := ⟨b-8,by linarith,by ring⟩
  have bp : 0<v+8 := by positivity
  have hi : 0<(v+8)^3-2 := by
    ring_nf
    positivity
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> rw [←sub_pos] <;> ring_nf <;> positivity

/-- Every squarefree odd cyclotomic block at B≥8 lies just to one side of
its leading monomial, in two disjoint explicit intervals. -/
theorem squarefree_range {B s : ℕ} (b8 : 8≤B) (odd : Odd s) (sq : Squarefree s) :
    let X:=((cyclotomic s ℤ).eval (-(B:ℤ))).natAbs
    let M:=B^s.totient
    (M<X ∧ 4*X<5*M) ∨ (B*M<B*X+M ∧ 4*B*X+3*M<4*B*M) := by
  classical
  intro X M
  let b := (B:ℚ)
  let G := fun d : ℕ => 1+1/b^d
  let E := s.divisors.erase 1
  let H := (b^3+1)/(b^3-2)
  have bp : (8:ℚ)≤b := by dsimp [b]; exact_mod_cast b8
  have pos : 0<b := by linarith
  have hpos : 0<H := by
    apply div_pos (by positivity)
    nlinarith only [bp,show 0≤(b-8)^3 by positivity,show 0≤(b-8)^2 by positivity]
  have gge (d : ℕ) : 1≤G d := le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/b^d)
  have gpo (d : ℕ) : 0<G d := zero_lt_one.trans_le (gge d)
  have all (d : ℕ) (hd : d∈E) : 3≤d := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hd
    have od := odd.of_dvd_nat (Nat.dvd_of_mem_divisors mem)
    obtain ⟨t,e⟩ := od
    omega
  have above : (∏d∈E,G d)≤H := product_tail B b8 E all
  have lower : H⁻¹≤(∏d∈E,G d)⁻¹ := (inv_le_inv₀ hpos (Finset.prod_pos (fun d _ => gpo d))).mpr above
  have squeeze (d : ℕ) : (G d)⁻¹ ≤ (G d)^(μ (s/d)) ∧ (G d)^(μ (s/d))≤G d := by
    have gg := gge d
    have below : (G d)⁻¹ ≤ 1 := (inv_le_one₀ (gpo d)).mpr gg
    by_cases nz : μ (s/d)=0
    · rw [nz,zpow_zero]; exact ⟨below,gg⟩
    rcases (moebius_ne_zero_iff_eq_or.mp nz) with e|e
    · rw [e,zpow_one]; exact ⟨below.trans gg,le_rfl⟩
    · rw [e,zpow_neg_one]; exact ⟨le_rfl,below.trans gg⟩
  let V := ∏d∈E,(G d)^(μ (s/d))
  have bounds : H⁻¹≤V ∧ V≤H := by
    constructor
    · apply lower.trans
      rw [←Finset.prod_inv_distrib]
      exact Finset.prod_le_prod (fun d _ => (inv_pos.mpr (gpo d)).le) (fun d _ => (squeeze d).1)
    · exact (Finset.prod_le_prod (fun d _ => (zpow_pos (gpo d) _).le) (fun d _ => (squeeze d).2)).trans above
  have expression : (X:ℚ)/(M:ℚ)=(1+1/b)^(μ s)*V := by
    have t := normalized_cyclotomic b8 odd
    rw [←Finset.mul_prod_erase s.divisors _ (Nat.one_mem_divisors.mpr odd.pos.ne')] at t
    change (X:ℚ)/b^s.totient = (1+1/b^1)^(μ (s/1))*V at t
    simpa only [M,Nat.cast_pow,pow_one,Nat.div_one] using t
  have bn := tail_numerics bp
  have invH : H⁻¹=(b^3-2)/(b^3+1) := inv_div _ _
  have pos1 : 0 < 1+1/b := by positivity
  have lo := mul_le_mul_of_nonneg_left bounds.1 (zpow_pos pos1 (μ s)).le
  have hi := mul_le_mul_of_nonneg_left bounds.2 (zpow_pos pos1 (μ s)).le
  rw [←expression,invH] at lo
  rw [←expression] at hi
  have mpos : (0:ℚ)<M := by dsimp [M]; positivity
  have z := moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr sq)
  rcases z with z|z
  · rw [z,zpow_one,show 1+1/b=(b+1)/b by field_simp] at lo hi
    have l := (lt_div_iff₀ mpos).mp (bn.2.2.1.trans_le lo)
    have h := (div_lt_iff₀ mpos).mp (hi.trans_lt bn.2.2.2)
    exact Or.inl ⟨by exact_mod_cast (show (M:ℚ)<X by linarith),by exact_mod_cast (show (4:ℚ)*X<5*M by linarith)⟩
  · rw [z,zpow_neg_one,show (1+1/b)⁻¹=b/(b+1) by field_simp] at lo hi
    have l := (lt_div_iff₀ mpos).mp (bn.1.trans_le lo)
    have h := (div_lt_iff₀ mpos).mp (hi.trans_lt bn.2.1)
    field_simp at l h
    have nl : b*M<b*X+M := by linarith
    have nh : 4*b*X+3*M<4*b*M := by linarith
    dsimp only [b] at nl nh
    exact Or.inr ⟨by exact_mod_cast nl,by exact_mod_cast nh⟩

private theorem pure_contradiction {X k m u : ℕ} {S : Finset ℕ} (odd : Odd k) (k3 : 3≤k)
    (ranges : (2^m<X ∧ 4*X<5*2^m) ∨
      (2^k*2^m<2^k*X+2^m ∧ 4*2^k*X+3*2^m<4*2^k*2^m))
    (pr : ∀q∈S,q.Prime ∧ 3<q)
    (bal : X*(∏q∈S,(q+1))=2^u*(∏q∈S,q)) : False := by
  let B:=2^k
  let M:=2^m
  change (M<X ∧ 4*X<5*M) ∨ (B*M<B*X+M ∧ 4*B*X+3*M<4*B*M) at ranges
  have b8 : 8≤B := Nat.pow_le_pow_right (by decide : 0<2) k3
  have mp : 0<M := Nat.two_pow_pos m
  have den := Finset.prod_pos (s:=S) (f:=fun q : ℕ => q) (fun q h => (pr q h).1.pos)
  have more : (∏ q ∈ S,q) ≤ ∏ q ∈ S,(q+1) := Finset.prod_le_prod' (fun q _ => Nat.le_succ q)
  have leu := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left X more).trans bal.le) den
  have constraint (h : X<2^u) :
      ∃ j : ℕ, Odd j ∧ 2^u≤(2^u-X)*2^j ∧ (2^u-X)*2^j≤3*2^u ∧ 5*2^u≤8*X := by
    obtain ⟨j,pj,oj,_,lo,hi⟩ := zero_terminal pr h bal
    have j3 : 3≤j := by have two := pj.two_le; obtain ⟨i,ei⟩ := oj; omega
    have pow : 8≤2^j := Nat.pow_le_pow_right (by decide : 0<2) j3
    have mul := Nat.mul_le_mul_left (2^u-X) pow
    exact ⟨j,oj,lo,hi,by omega⟩
  rcases ranges with ⟨l,h⟩|⟨l,h⟩
  · have mu : m<u := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (l.trans_le leu)
    have big := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤u by omega)
    rw [pow_succ] at big
    change M*2≤2^u at big
    obtain ⟨_,_,_,_,viol⟩ := constraint (by omega)
    omega
  · have xm : X<M := by
      by_contra! rev
      have v := Nat.mul_le_mul_left (4*B) rev
      omega
    let D:=M-X
    have de : D+X=M := Nat.sub_add_cancel xm.le
    have v1 : B*D<M := by nlinarith only [l,congrArg (fun z : ℕ => B*z) de]
    have v2 : 3*M<4*B*D := by nlinarith only [h,congrArg (fun z : ℕ => 4*B*z) de]
    have small := Nat.mul_le_mul_right D b8
    have mu : m≤u := by
      by_contra! rev
      have big := Nat.pow_le_pow_right (by decide : 0<2) (show u+1 ≤ m by omega)
      rw [pow_succ] at big
      change 2^u*2≤M at big
      nlinarith only [small,v1,de,leu,big]
    have mm : M≤2^u := Nat.pow_le_pow_right (by decide : 0<2) mu
    obtain ⟨j,oj,lo,hi,gain⟩ := constraint (xm.trans_le mm)
    have um : u=m := by
      by_contra! ne
      have big := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤u by omega)
      rw [pow_succ] at big
      change M*2≤2^u at big
      omega
    subst u
    change M≤D*2^j at lo
    change D*2^j≤3*M at hi
    have kj : k<j := by
      by_contra! rev
      have x := Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by decide : 0<2) rev)
      change D*2^j≤D*B at x
      nlinarith only [v1,x,lo]
    have ju : k+2≤j := by obtain ⟨v,e⟩ := odd; obtain ⟨w,f⟩ := oj; omega
    have upper := Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by decide : 0<2) ju)
    rw [pow_add] at upper
    change D*(B*4)≤D*2^j at upper
    nlinarith only [upper,hi,v2]

/-- A nonsquarefree odd index forces a strictly positive ternary charge.
The proof allows arbitrary prime support above three, including seven. -/
theorem nonsquarefree_no_dyadic {d u : ℕ} {S : Finset ℕ} (odd : Odd d) (nsq : ¬Squarefree d)
    (pr : ∀q∈S,q.Prime ∧ 3<q)
    (balance : ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs*(∏q∈S,(q+1))=2^u*(∏q∈S,q)) : False := by
  obtain ⟨s,k,sq,os,ok,high,eq⟩ := root_expansion odd
  have k3 := high nsq
  have b8 : 8≤2^k := Nat.pow_le_pow_right (by decide : 0<2) k3
  have range := squarefree_range b8 os sq
  have ev := eq (-2)
  rw [ok.neg_pow] at ev
  rw [ev] at balance
  apply pure_contradiction (k:=k) (m:=k*s.totient) ok k3 _ pr balance
  simpa only [pow_mul,Nat.cast_pow,Nat.cast_ofNat] using range

end CyclotomicLayers
namespace SourcePartition
open Finset

theorem split_sources {X Y M : ℕ} (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ 3 < p)
    (bal : X*Y*(∏ p ∈ T,(p+1)) = M*(∏ p ∈ T,p)) :
    ∃ A ⊆ T, ∃ C ⊆ T, ∃ j k : ℕ, j*k=M ∧
      X*(∏ p ∈ A,(p+1))=j*(∏ p ∈ A,p) ∧ Y*(∏ p ∈ C,(p+1))=k*(∏ p ∈ C,p) := by
  classical
  induction T using Finset.strongInductionOn generalizing X Y with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hn
    · exact ⟨∅,Subset.rfl,∅,Subset.rfl,X,Y,by simpa using bal,by simp,by simp⟩
    let q := T.max' hn
    let D := T.erase q
    have hq : q ∈ T := T.max'_mem hn
    have pq := (pr q hq).1
    have small : D ⊂ T := Finset.erase_ssubset hq
    have unspent : ¬q ∣ ∏ p ∈ T,(p+1) := by
      intro hit
      obtain ⟨p,hp,dv⟩ := pq.prime.exists_mem_finset_dvd hit
      have upper : p ≤ q := T.le_max' p hp
      have low := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pq (by have := (pr q hq).2; omega)
        (pr p hp).1 (by have := (pr p hp).2; omega) dv
      have := pq.two_le
      omega
    have qright : q ∣ M*(∏ p ∈ T,p) := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq) _
    have parent : q ∣ X*Y := (pq.dvd_mul.mp (bal.symm ▸ qright)).resolve_right unspent
    have peel (c b : ℕ) (equation : (q*c)*b*(∏ p ∈ T,(p+1))=M*(∏ p ∈ T,p)) :
        ∃ A ⊆ T, ∃ C ⊆ T, ∃ j k : ℕ, j*k=M ∧
          (q*c)*(∏ p ∈ A,(p+1))=j*(∏ p ∈ A,p) ∧ b*(∏ p ∈ C,(p+1))=k*(∏ p ∈ C,p) := by
      have next : (c*(q+1))*b*(∏ p ∈ D,(p+1))=M*(∏ p ∈ D,p) := by
        apply Nat.eq_of_mul_eq_mul_left pq.pos
        calc _ = (q*c)*b*(∏ p ∈ T,(p+1)) := by rw [←Finset.mul_prod_erase T (fun p : ℕ => p+1) hq]; dsimp [D]; ring
             _ = _ := equation
             _ = _ := by rw [←Finset.mul_prod_erase T (fun p : ℕ => p) hq]; dsimp [D]; ring
      obtain ⟨A,aD,C,cD,j,k,cost,left,right⟩ := ih D small (fun p hp => pr p (small.le hp)) next
      have fresh : q ∉ A := by intro hit; exact (Finset.notMem_erase q T) (aD hit)
      refine ⟨insert q A,Finset.insert_subset_iff.mpr ⟨hq,aD.trans small.le⟩,C,cD.trans small.le,j,k,cost,?_,right⟩
      rw [Finset.prod_insert fresh,Finset.prod_insert fresh]
      linear_combination q*left
    rcases pq.dvd_mul.mp parent with ⟨c,eq⟩ | ⟨c,eq⟩
    · subst X
      exact peel c Y bal
    · subst Y
      obtain ⟨C,cT,A,aT,k,j,cost,right,left⟩ := peel c X (by simpa only [Nat.mul_comm X (q*c)] using bal)
      exact ⟨A,aT,C,cT,j,k,by simpa only [Nat.mul_comm] using cost,left,right⟩


end SourcePartition

/- Ternary cost of successive cyclotomic factors of the odd child of a Fermat prime. -/

namespace TernaryCost
open Finset

private theorem split_powers {x y a b : ℕ} (xy : x*y=2^a*3^b) :
    ∃ i j k l : ℕ, x=2^i*3^j ∧ y=2^k*3^l ∧ j+l=b := by
  have dx : x∣2^a*3^b := xy ▸ dvd_mul_right _ _
  obtain ⟨m,n,hm,hn,hx⟩ := exists_dvd_and_dvd_of_dvd_mul dx
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hn
  have product : (2^i*3^j)*(2^(a-i)*3^(b-j))=2^a*3^b := by
    calc _ = (2^i*2^(a-i))*(3^j*3^(b-j)) := by ac_rfl
         _ = _ := by rw [←pow_add,←pow_add,show i+(a-i)=a by omega,show j+(b-j)=b by omega]
  refine ⟨i,j,a-i,b-j,hx,?_,by omega⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0<2^i*3^j by positivity)
  rw [←hx] at product ⊢
  exact xy.trans product.symm

/-- Every block whose isolated balance cannot be purely dyadic costs one
unit of the total valuation at three. Indices of equal-valued blocks count
separately. -/
theorem list_budget {a b : ℕ} {S : Finset ℕ} (xs : List ℕ)
    (pr : ∀ q∈S, q.Prime ∧ 3<q)
    (paid : ∀ X∈xs, ∀ T : Finset ℕ, T⊆S → ∀ i : ℕ,
      X*(∏ q∈T,(q+1)) ≠ 2^i*(∏ q∈T,q))
    (bal : xs.prod*(∏ q∈S,(q+1))=(2^a*3^b)*(∏ q∈S,q)) :
    xs.length≤b := by
  induction xs generalizing a b S with
  | nil => simp
  | cons X ys ih =>
    rw [List.prod_cons] at bal
    obtain ⟨A,AS,C,CS,x,y,xy,HA,HC⟩ := SourcePartition.split_sources S pr bal
    obtain ⟨i,j,k,l,hx,hy,hl⟩ := split_powers xy
    have first : j≠0 := by
      intro zero
      rw [hx,zero,pow_zero,mul_one] at HA
      exact paid X (by simp) A AS i HA
    rw [hy] at HC
    have rest := ih (fun q hq => pr q (CS hq))
      (fun z hz T hT => paid z (List.mem_cons_of_mem _ hz) T (hT.trans CS)) HC
    simpa only [List.length_cons] using (show ys.length+1≤b by omega)


end TernaryCost

/- Each divisor of an odd binary exponent consumes a power of three. -/
namespace CyclotomicLayers
open Finset Polynomial

private theorem block_product {m : ℕ} (om : Odd m) :
    (∏d∈m.divisors,((cyclotomic d ℤ).eval (-2)).natAbs)=2^m+1 := by
  have E := congrArg (Polynomial.eval (-2 : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one om.pos ℤ)
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one,om.neg_pow] at E
  have abs := congrArg Int.natAbs E
  change Int.natAbsHom (∏i∈m.divisors,(cyclotomic i ℤ).eval (-2)) = _ at abs
  rw [map_prod] at abs
  change (∏i∈m.divisors,((cyclotomic i ℤ).eval (-2)).natAbs)=_ at abs
  rw [abs,show -(2:ℤ)^m-1 = -((2:ℤ)^m+1) by ring,Int.natAbs_neg]
  exact_mod_cast Int.natAbs_natCast (2^m+1)

private theorem three_product (A : Finset ℕ) (f : ℕ → ℕ) (coeff : ∀ d∈A,f d%4=3) :
    (∏d∈A,f d)%4=if A.card%2=0 then 1 else 3 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert q A fresh ih =>
    rw [Finset.prod_insert fresh,Nat.mul_mod,coeff q (mem_insert_self _ _),
      ih (fun d hd => coeff d (mem_insert_of_mem hd)),card_insert_of_notMem fresh]
    split_ifs <;> omega

/-- The squarefree layers are three modulo four, including the initial layer 3. -/
private theorem squarefree_residue {d : ℕ} (odd : Odd d) (sq : Squarefree d) :
    ((cyclotomic d ℤ).eval (-2)).natAbs%4=3 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d=1
    · subst d; norm_num [cyclotomic_one]
    have d0 := odd.pos.ne'
    obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd h1
    have even : 2∣d.divisors.card := by
      rw [Nat.card_divisors d0]
      have h := Finset.dvd_prod_of_mem (fun z => d.factorization z+1)
        (Nat.mem_primeFactors.mpr ⟨hr,dr,d0⟩)
      rwa [Nat.factorization_eq_one_of_squarefree sq hr dr] at h
    let A:=d.divisors.erase d
    let f:=fun i : ℕ => ((cyclotomic i ℤ).eval (-2)).natAbs
    have mem := Nat.mem_divisors_self d d0
    have ac : A.card+1=d.divisors.card := by
      dsimp [A]
      have del := Finset.card_erase_of_mem mem
      have size := Finset.card_pos.mpr (show d.divisors.Nonempty from ⟨d,mem⟩)
      omega
    have three := three_product A f (by
      intro v hv
      obtain ⟨ne,h⟩ := Finset.mem_erase.mp hv
      have dv := Nat.dvd_of_mem_divisors h
      exact ih v (lt_of_le_of_ne (Nat.le_of_dvd odd.pos dv) ne) (odd.of_dvd_nat dv) (sq.squarefree_of_dvd dv))
    rw [if_neg (by omega : A.card%2≠0)] at three
    have total := block_product odd
    change (∏d∈d.divisors,f d)=2^d+1 at total
    rw [←Finset.mul_prod_erase _ _ mem] at total
    change f d*(∏i∈A,f i)=2^d+1 at total
    have m := congrArg (fun n : ℕ => n%4) total
    change (f d*(∏i∈A,f i))%4=(2^d+1)%4 at m
    rw [Nat.mul_mod,three] at m
    have four : 4∣2^d := pow_dvd_pow 2 (by have := odd.pos; omega : 2≤d)
    change f d%4=3
    omega

private theorem list_one (a : ℕ) (ha : 1<a) (xs : List ℕ) (all : ∀p∈xs,p%a=1) : xs.prod%a=1 := by
  induction xs with
  | nil => exact Nat.mod_eq_of_lt ha
  | cons p xs ih =>
    rw [List.prod_cons,Nat.mul_mod,all p (by simp),ih (fun t ht => all t (List.mem_cons_of_mem _ ht))]
    simpa using Nat.mod_eq_of_lt ha

private theorem odd_binary_residue {m p : ℕ} (pm : p.Prime) (np : p≠2) (om : Odd m) (dv : p∣2^m+1) :
    p%8=1 ∨ p%8=3 := by
  let : Fact p.Prime := ⟨pm⟩
  apply (ZMod.exists_sq_eq_neg_two_iff np).mp
  obtain ⟨j,hj⟩ := om
  have z := (ZMod.natCast_eq_zero_iff (2^m+1) p).mpr dv
  push_cast at z
  refine ⟨(2 : ZMod p)^(j+1),?_⟩
  rw [←pow_add,show j+1+(j+1)=m+1 by omega,pow_succ]
  linear_combination -2*z

/-- A forced ordinary binary prime congruent to three modulo four cannot be
paid by a dyadic component. Its successor needs a prime in residue two modulo three. -/
private theorem squarefree_no_dyadic {d u : ℕ} {S : Finset ℕ} (odd : Odd d) (sq : Squarefree d)
    (pr : ∀q∈S,q.Prime ∧ 3<q)
    (balance : ((cyclotomic d ℤ).eval (-2)).natAbs*(∏q∈S,(q+1))=2^u*(∏q∈S,q)) : False := by
  let X:=((cyclotomic d ℤ).eval (-2)).natAbs
  change X*(∏q∈S,(q+1))=2^u*(∏q∈S,q) at balance
  have red : X%4=3 := squarefree_residue odd sq
  have dvd : X ∣ 2^d+1 := by
    rw [←block_product odd]
    exact Finset.dvd_prod_of_mem (fun j => ((cyclotomic j ℤ).eval (-2)).natAbs) (Nat.mem_divisors_self d odd.pos.ne')
  have mem {t : ℕ} (pt : t.Prime) (nt : t≠2) (dv : t ∣ X*(∏ p ∈ S,(p+1))) : t∈S := by
    rw [balance] at dv
    have d2 : ¬t ∣ 2^u := fun h => nt ((Nat.prime_dvd_prime_iff_eq pt Nat.prime_two).mp (pt.dvd_of_dvd_pow h))
    obtain ⟨p,hp,div⟩ := pt.prime.exists_mem_finset_dvd ((pt.dvd_mul.mp dv).resolve_left d2)
    exact (Nat.prime_dvd_prime_iff_eq pt (pr p hp).1).mp div ▸ hp
  have mod3 {p : ℕ} (hp : p∈S) : p%3=1 := by
    have neq : ¬3∣p := by
      intro dv
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p hp).1).mp dv
      have := (pr p hp).2
      omega
    have nplus : ¬3∣p+1 := by
      intro dv
      have three := mem Nat.prime_three (by decide) (dvd_mul_of_dvd_right
        (dv.trans (Finset.dvd_prod_of_mem (fun z : ℕ => z+1) hp)) _)
      have := (pr 3 three).2
      omega
    omega
  have source_one (r : ℕ) (rr : r∈X.primeFactorsList) : r%4=1 := by
    have rp := Nat.prime_of_mem_primeFactorsList rr
    have rd := Nat.dvd_of_mem_primeFactorsList rr
    have nt : r≠2 := by intro e; subst r; omega
    have sr := mem rp nt (dvd_mul_of_dvd_left rd _)
    rcases odd_binary_residue rp nt odd (rd.trans dvd) with good|bad
    · omega
    exfalso
    let z := (r+1)/4
    have ze : r+1=4*z := by dsimp [z]; omega
    have zo : z%2=1 := by dsimp [z]; omega
    have zc : z%3=2 := by have := mod3 sr; omega
    have pos : z ≠ 0 := by omega
    have one : ∀ p ∈ z.primeFactorsList,p%3=1 := by
      intro p hp
      have pp := Nat.prime_of_mem_primeFactorsList hp
      have dv := Nat.dvd_of_mem_primeFactorsList hp
      have ne : p ≠ 2 := by intro e; subst p; omega
      have divides : p ∣ r+1 := by rw [ze]; exact dvd_mul_of_dvd_right dv _
      exact mod3 (mem pp ne (dvd_mul_of_dvd_right
        (divides.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) sr)) _))
    have contra := list_one 3 (by decide) z.primeFactorsList one
    rw [Nat.prod_primeFactorsList pos] at contra
    omega
  have impossible := list_one 4 (by decide) X.primeFactorsList source_one
  rw [Nat.prod_primeFactorsList (by omega : X≠0)] at impossible
  omega

/-- All divisors, including nonsquarefree indices, cost at least one power of three apiece. -/
theorem divisor_budget {m k b : ℕ} {S : Finset ℕ} (odd : Odd m)
    (pr : ∀q∈S,q.Prime ∧ 3<q)
    (bal : (2^m+1)*(∏q∈S,(q+1))=2^k*3^b*(∏q∈S,q)) : m.divisors.card≤b := by
  classical
  let f := fun d : ℕ => ((cyclotomic d ℤ).eval (-2)).natAbs
  let xs := m.divisors.toList.map f
  have len : xs.length=m.divisors.card := by simp [xs]
  have amount : xs.prod=2^m+1 := (m.divisors.prod_map_toList f).trans (block_product odd)
  rw [←len]
  apply TernaryCost.list_budget xs pr _ (by simpa only [amount] using bal)
  intro X hX T sub u pure
  obtain ⟨d,dm,rfl⟩ := List.mem_map.mp hX
  have od := odd.of_dvd_nat (Nat.dvd_of_mem_divisors (Finset.mem_toList.mp dm))
  by_cases sq : Squarefree d
  · exact squarefree_no_dyadic od sq (fun q h => pr q (sub h)) pure
  · exact nonsquarefree_no_dyadic od sq (fun q h => pr q (sub h)) pure

end CyclotomicLayers

private theorem odd_geometric_quotient {b : ℕ} (hb : Odd b) (k : ℕ) :
    ∃ c : ℕ, b^(2*k+1)+1=(b+1)*(2*c+1) := by
  obtain ⟨h,rfl⟩ := hb
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨c,e⟩ := ih
    refine ⟨(2*h+1)^2*c+(2*h+1)*h,?_⟩
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
    nlinarith only [congrArg (fun n : ℕ => n*(2*h+1)^2) e]

/-- A prime power one below a power of two of exponent at least two is prime. -/
theorem prime_power_mersenne {u : ℕ} (hu : 2≤u) (power : IsPrimePow (2^u-1)) :
    (2^u-1).Prime := by
  obtain ⟨p,s,hp,hs,eq⟩ := (isPrimePow_nat_iff _).mp power
  have pp := hp.pos
  have evenU : 4 ∣ 2^u := by
    change 2^2 ∣ 2^u
    exact pow_dvd_pow 2 hu
  have ep : p^s+1=2^u := by rw [eq,Nat.sub_add_cancel Nat.one_le_two_pow]
  have p2 : p≠2 := by
    intro w
    subst p
    have evs := dvd_pow_self 2 hs.ne'
    omega
  have od := hp.odd_of_ne_two p2
  rcases Nat.even_or_odd s with hs0 | hs1
  · obtain ⟨k,ek⟩ := hs0
    have sqn : Odd (p^k) := od.pow
    obtain ⟨z,hz⟩ := sqn
    rw [ek,pow_add,hz] at ep
    have ev : (2*z+1)*(2*z+1)+1=4*(z*z+z)+2 := by ring
    omega
  · obtain ⟨k,ek⟩ := hs1
    obtain ⟨c,ec⟩ := odd_geometric_quotient od k
    rw [←ek,ep] at ec
    have dc : 2*c+1∣2^u := ec ▸ dvd_mul_left _ _
    obtain ⟨j,_,ej⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dc
    have zer : j=0 := by
      by_contra ne
      have twodiv := dvd_pow_self 2 ne
      omega
    rw [zer,pow_zero] at ej
    rw [ej,mul_one] at ec
    have same : p^s=p^1 := by simp only [pow_one]; omega
    have se := Nat.pow_right_injective hp.one_lt same
    rw [←eq,se,pow_one]
    exact hp
end MersenneBudgetSource


namespace MersenneShapes

open Finset ArithmeticFunction

private theorem prime_divisors_card {p : ℕ} (hp : p.Prime) :
    p.divisors.card = 2 := by
  simpa using congrArg Finset.card (Nat.divisors_prime_pow hp 1)

private theorem square_divisors_card {p : ℕ} (hp : p.Prime) :
    (p^2).divisors.card = 3 := by
  simpa using congrArg Finset.card (Nat.divisors_prime_pow hp 2)

/-- A number divisible by pqr, with p≠q, has at least six divisors;
the third prime is allowed to repeat either of the first two. -/
theorem six_divisors {N p q r : ℕ} (hN : 0<N) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p≠q) (hd : p*q*r ∣ N) : 6≤N.divisors.card := by
  have lower := Finset.card_le_card (Nat.divisors_subset_of_dvd hN.ne' hd)
  have cop := (Nat.coprime_primes hp hq).mpr hpq
  by_cases rp : r=p
  · subst r
    rw [show p*q*p=p^2*q by ring,(cop.pow_left 2).card_divisors_mul,
      square_divisors_card hp,prime_divisors_card hq] at lower
    exact lower
  by_cases rq : r=q
  · subst r
    rw [show p*q*q=p*q^2 by ring,(cop.pow_right 2).card_divisors_mul,
      prime_divisors_card hp,square_divisors_card hq] at lower
    exact lower
  have cpr := (Nat.coprime_primes hp hr).mpr (Ne.symm rp)
  have cqr := (Nat.coprime_primes hq hr).mpr (Ne.symm rq)
  have ct : (p*q).Coprime r := Nat.coprime_mul_iff_left.mpr ⟨cpr,cqr⟩
  rw [ct.card_divisors_mul,cop.card_divisors_mul,prime_divisors_card hp,
    prime_divisors_card hq,prime_divisors_card hr] at lower
  omega

/-- Outside prime powers, a divisor budget of five forces two distinct
prime factors, each to exponent exactly one. -/
theorem two_factors {N : ℕ} (hN : 2 ≤ N) (budget : N.divisors.card ≤ 5)
    (np : ¬IsPrimePow N) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ N=p*q := by
  obtain ⟨p,hp,q,hq,hpq⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hN).mp np
  have pp := Nat.prime_of_mem_primeFactors hp
  have qp := Nat.prime_of_mem_primeFactors hq
  obtain ⟨v,hv⟩ := Nat.Prime.dvd_mul_of_dvd_ne hpq pp qp
    (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
  by_cases h : v=1
  · exact ⟨p,q,pp,qp,hpq,by simpa [h] using hv⟩
  have rp := Nat.minFac_prime h
  obtain ⟨w, hw⟩ := Nat.minFac_dvd v
  have hd : p*q*v.minFac ∣ N := ⟨w, by rw [hv];nth_rw 1 [hw];ring⟩
  have bad := six_divisors (by omega) pp qp rp hpq hd
  omega

private theorem proper_factor_is_prime {N d : ℕ} (cnt : cardFactors N ≤ 2)
    (hd : d ∣ N) (hlo : 1<d) (hhi : d<N) : d.Prime := by
  obtain ⟨k,hk⟩ := hd
  have hkm : 1<k := by
    by_contra! hh
    interval_cases k <;> simp_all
  have v₁ := cardFactors_pos_iff_one_lt.mpr hlo
  have v₂ := cardFactors_pos_iff_one_lt.mpr hkm
  rw [hk,cardFactors_mul (by omega) (by omega)] at cnt
  exact cardFactors_eq_one_iff_prime.mp (by omega)

private theorem smooth_mersenne_dvd {h t : ℕ} (hd : h∣t) :
    mersenne h ∣ mersenne t := by
  obtain ⟨k,hk⟩ := hd
  rw [hk]
  change 2^h-1 ∣ 2^(h*k)-1
  rw [pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow (2^h) 1 k

private theorem product_below {p q : ℕ} (hp : 2≤p) (hq : 2≤q) :
    mersenne p * mersenne q < mersenne (p*q) := by
  have pp := succ_mersenne p
  have qq := succ_mersenne q
  have mpos := (one_lt_mersenne.mpr (show 1<p by omega))
  have npos := (one_lt_mersenne.mpr (show 1<q by omega))
  have plus : p+q ≤ p*q := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hp
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hq
    rw [hi,hj]
    nlinarith
  have power := Nat.pow_le_pow_right (by decide : 0<2) plus
  rw [pow_add,← pp,← qq,←succ_mersenne (p*q)] at power
  nlinarith

/-- If 2^t-1 has at most two prime factors counted with multiplicity,
the composite exponents t that remain are squares of primes. At a square
exponent both the lower Mersenne factor and its quotient must be prime. -/
theorem level_shape {t : ℕ} (ht : 2 ≤ t) (cnt : cardFactors (mersenne t) ≤ 2) :
    t.Prime ∨ ∃ p : ℕ, p.Prime ∧ t=p^2 ∧ (mersenne p).Prime ∧
      (mersenne t / mersenne p).Prime := by
  by_cases hp : t.Prime
  · exact Or.inl hp
  let p := t.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q,hq⟩ := Nat.minFac_dvd t
  change t=p*q at hq
  have qlo : 1<q := by
    by_contra! h
    interval_cases q
    · simp at hq; omega
    · simp only [mul_one] at hq; exact hp (hq ▸ pp)
  have plo := pp.one_lt
  have pl : p<t := by rw [hq];simpa using Nat.mul_lt_mul_of_pos_left qlo pp.pos
  have ql : q<t := by rw [hq];simpa using Nat.mul_lt_mul_of_pos_right plo (show 0<q by omega)
  have dp : p∣t := ⟨q,hq⟩
  have dq : q∣t := ⟨p,by rw [hq,mul_comm]⟩
  have mpp := proper_factor_is_prime cnt (smooth_mersenne_dvd dp) (one_lt_mersenne.mpr plo)
    (mersenne_lt_mersenne.mpr pl)
  have mqp := proper_factor_is_prime cnt (smooth_mersenne_dvd dq) (one_lt_mersenne.mpr qlo)
    (mersenne_lt_mersenne.mpr ql)
  have qp := mqp.of_mersenne
  have eq : p=q := by
    by_contra hh
    have co := (Nat.coprime_primes pp qp).mpr hh
    have mc : (mersenne p).Coprime (mersenne q) := by
      change Nat.gcd (2^p-1) (2^q-1) = 1
      rw [Nat.pow_sub_one_gcd_pow_sub_one,co.gcd_eq_one]
      decide
    have vd := mc.mul_dvd_of_dvd_of_dvd (smooth_mersenne_dvd dp) (smooth_mersenne_dvd dq)
    have hh : mersenne p * mersenne q < mersenne t := by
      rw [hq];exact product_below pp.two_le qp.two_le
    have hbig : 1 < mersenne p * mersenne q := by
      have hle := Nat.mul_le_mul mpp.two_le mqp.two_le
      omega
    have pr := proper_factor_is_prime cnt vd hbig hh
    rcases (Nat.dvd_prime pr).mp (dvd_mul_right (mersenne p) (mersenne q)) with h | h
    · exact mpp.ne_one h
    · have hlt := Nat.mul_lt_mul_of_pos_left mqp.one_lt mpp.pos
      simp only [mul_one] at hlt
      omega
  obtain ⟨r,hr⟩ := smooth_mersenne_dvd dp
  have rm : 1<r := by
    by_contra! h
    have hlt := mersenne_lt_mersenne.mpr pl
    interval_cases r <;> simp only [mul_zero,mul_one] at hr <;> omega
  have dr : r∣mersenne t := ⟨_,hr.trans (Nat.mul_comm _ _)⟩
  have rr : r < mersenne t := by
    rw [hr];simpa using Nat.mul_lt_mul_of_pos_right mpp.one_lt (show 0<r by omega)
  have pr := proper_factor_is_prime cnt dr rm rr
  have dv : mersenne t / mersenne p = r := by rw [hr,Nat.mul_div_cancel_left _ mpp.pos]
  exact Or.inr ⟨p,pp,by rw [hq,←eq,pow_two],mpp,dv ▸ pr⟩

/-- Independently checked numerical divisors dispose of every prime
square p² with 23 ≤ p ≤ 521. Each certificate rules out primality of the
lower Mersenne factor or its complementary quotient; the certifying divisor
does not need to be prime. -/
theorem square_prime_cutoff (p : ℕ) (hp : p.Prime) (h23 : 23 ≤ p)
    (lo : (mersenne p).Prime) (hi : (mersenne (p^2) / mersenne p).Prime) : 521 < p := by
  classical
  let W : List (ℕ × Bool × ℕ) :=
    [(23,false,47),
      (29,false,233),
      (31,true,280651416271709745866686729),
      (37,false,223),
      (41,false,13367),
      (43,false,431),
      (47,false,2351),
      (53,false,6361),
      (59,false,179951),
      (61,true,80730817),
      (67,false,193707721),
      (71,false,228479),
      (73,false,439),
      (79,false,2687),
      (83,false,167),
      (89,true,29123869433),
      (97,false,11447),
      (101,false,7432339208719),
      (103,false,2550183799),
      (107,true,1167799),
      (109,false,745988807),
      (113,false,3391),
      (127,true,14806423),
      (131,false,263),
      (137,false,32032215596496435569),
      (139,false,5625767248687),
      (149,false,86656268566282183151),
      (151,false,18121),
      (157,false,852133201),
      (163,false,150287),
      (167,false,2349023),
      (173,false,730753),
      (179,false,359),
      (181,false,43441),
      (191,false,383),
      (193,false,13821503),
      (197,false,7487),
      (199,false,164504919713),
      (211,false,15193),
      (223,false,18287),
      (227,false,26986333437777017),
      (229,false,1504073),
      (233,false,1399),
      (239,false,479),
      (241,false,22000409),
      (251,false,503),
      (257,false,535006138814359),
      (263,false,23671),
      (269,false,13822297),
      (271,false,15242475217),
      (277,false,1121297),
      (281,false,80929),
      (283,false,9623),
      (293,false,40122362455616221971122353),
      (307,false,14608903),
      (311,false,5344847),
      (313,false,10960009),
      (317,false,9511),
      (331,false,16937389168607),
      (337,false,18199),
      (347,false,14143189112952632419639),
      (349,false,1779973928671),
      (353,false,931921),
      (359,false,719),
      (367,false,12479),
      (373,false,25569151),
      (379,false,180818808679),
      (383,false,1440847),
      (389,false,56478911),
      (397,false,2383),
      (401,false,856971565399),
      (409,false,4480666067023),
      (419,false,839),
      (421,false,614002928307599),
      (431,false,863),
      (433,false,22086765417396827057),
      (439,false,104110607),
      (443,false,887),
      (449,false,1256303),
      (457,false,150327409),
      (461,false,2767),
      (463,false,11113),
      (467,false,121606801),
      (479,false,33385343),
      (487,false,4871),
      (491,false,983),
      (499,false,20959),
      (503,false,3213684984979279),
      (509,false,12619129),
      (521,true,8143231)]
  have checked : W.all (fun v =>
      let n := if v.2.1 then mersenne (v.1^2) / mersenne v.1 else mersenne v.1
      decide (1<v.2.2 ∧ v.2.2<n ∧ v.2.2 ∣ n)) = true := by decide +kernel
  have covers : ((Finset.Icc 23 521).filter Nat.Prime) ⊆ (W.map Prod.fst).toFinset := by
    decide +kernel
  by_contra! h
  have m := covers (show p ∈ (Finset.Icc 23 521).filter Nat.Prime from
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h23,h⟩,hp⟩)
  obtain ⟨⟨r,b,w⟩, hw, he⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  change r=p at he
  subst r
  have hv := List.all_eq_true.mp checked (p,b,w) hw
  have aux (n : ℕ) (pr : n.Prime) (prop : 1 < w ∧ w<n ∧ w∣n) : False := by
    obtain h | h := (Nat.dvd_prime pr).mp prop.2.2 <;> omega
  cases b
  · exact aux _ lo (by simpa using hv)
  · exact aux _ hi (by simpa using hv)


/-- A prime divisor of 2^h−1 sees a unit of order dividing h. -/
private theorem order_dvd_level {h r : ℕ} (hr : r.Prime) (_hh : 0<h)
    (hd : r ∣ mersenne h) : orderOf (2 : ZMod r) ∣ h := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.natCast_eq_zero_iff (mersenne h) r).2 hd
  have one : (2 : ZMod r)^h = 1 := by
    have cast := congrArg (fun a : ℕ => (a : ZMod r)) (succ_mersenne h)
    push_cast at cast
    rw [hz] at cast
    simpa using cast.symm
  exact orderOf_dvd_of_pow_eq_one one

theorem prime_level_order {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hd : r ∣ mersenne p) : orderOf (2 : ZMod r) = p := by
  let _ : Fact r.Prime := ⟨hr⟩
  rcases (Nat.dvd_prime hp).mp (order_dvd_level hr hp.pos hd) with bad | right
  · have h := pow_orderOf_eq_one (2 : ZMod r)
    rw [bad,pow_one] at h
    exact (one_ne_zero (show (1 : ZMod r)=0 by linear_combination h)).elim
  · exact right

/-- At a square level, the complementary prime has the full order p²:
it is too large to divide the lower Mersenne factor. -/
theorem square_level_order {p : ℕ} (hp : p.Prime)
    (hq : (mersenne (p^2) / mersenne p).Prime) :
    orderOf (2 : ZMod (mersenne (p^2) / mersenne p)) = p^2 := by
  let Q := mersenne (p^2) / mersenne p
  let _ : Fact Q.Prime := ⟨hq⟩
  have dp : p∣p^2 := by rw [pow_two];exact dvd_mul_right _ _
  have dv := smooth_mersenne_dvd dp
  have product : Q * mersenne p = mersenne (p^2) := Nat.div_mul_cancel dv
  have hQM : Q ∣ mersenne (p^2) := ⟨_,product.symm⟩
  have hgt : mersenne p < Q := by
    have lt := product_below hp.two_le hp.two_le
    rw [show mersenne (p*p) = mersenne (p^2) by rw [pow_two],←product] at lt
    exact Nat.lt_of_mul_lt_mul_right lt
  have hOrd : orderOf (2 : ZMod Q) ∣ p^2 := order_dvd_level hq (Nat.pow_pos hp.pos) hQM
  obtain ⟨k,hk,eq⟩ := (Nat.dvd_prime_pow hp).mp hOrd
  have hnot : ¬orderOf (2 : ZMod Q) ∣ p := by
    intro h
    have one : (2 : ZMod Q)^p=1 := by
      obtain ⟨j,hj⟩ := h
      rw [hj,pow_mul,pow_orderOf_eq_one,one_pow]
    have cast := congrArg (fun a : ℕ => (a : ZMod Q)) (succ_mersenne p)
    push_cast at cast
    rw [one] at cast
    have hz : ((mersenne p : ℕ) : ZMod Q)=0 := by linear_combination cast
    have d := (ZMod.natCast_eq_zero_iff _ _).1 hz
    exact (not_le_of_gt hgt) (Nat.le_of_dvd (mersenne_pos.mpr hp.pos) d)
  interval_cases k
  · exact (hnot (by simp [eq])).elim
  · exact (hnot (by simp [eq])).elim
  · exact eq


end MersenneShapes

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R2
open Finset

/-- Prime levels with Mersenne number prime or semiprime. -/
def H1 : Prop :=
  ∃B : ℕ, ∀t : ℕ, ∀P : Finset ℕ, 512≤t →
    (∀q∈P,q.Prime ∧ q≠2 ∧ q≠3) → 23∉P → 137∉P → 547∉P →
    (2^(2^t)+1).Prime → 2^(2^t)+1∉P →
    ¬((4∣t ∧ 13∈P) ∨ 6∣t ∨ 9∣t ∨ 14∣t ∨ 22∣t ∨ 5∣t ∨ (58∣t ∧ 13∈P) ∨ 69∣t) →
    let M:=2^t-1
    (2^M+1)*256*(∏q∈P,(q+1))=2^(M+1)*243*(∏q∈P,q) → t.Prime →
    (M.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ M = p*q) → t≤B

/-- Square levels with both lower and complementary Mersenne factors prime. -/
def H2 : Prop :=
  ∃B : ℕ, ∀t : ℕ, ∀P : Finset ℕ, 512≤t →
    (∀q∈P,q.Prime ∧ q≠2 ∧ q≠3) → 23∉P → 137∉P → 547∉P →
    (2^(2^t)+1).Prime → 2^(2^t)+1∉P →
    ¬((4∣t ∧ 13∈P) ∨ 6∣t ∨ 9∣t ∨ 14∣t ∨ 22∣t ∨ 5∣t ∨ (58∣t ∧ 13∈P) ∨ 69∣t) →
    let M:=2^t-1
    (2^M+1)*256*(∏q∈P,(q+1))=2^(M+1)*243*(∏q∈P,q) → ∀ p : ℕ, p.Prime → 521 < p → t = p^2 →
    (mersenne p).Prime → (M / mersenne p).Prime →
    orderOf (2 : ZMod (mersenne p)) = p →
    orderOf (2 : ZMod (M / mersenne p)) = p^2 → t≤B

theorem prime_count {t : ℕ} (ht : 2 ≤ t) (hcost : (mersenne t).divisors.card ≤ 5) :
    (mersenne t).Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ mersenne t=p*q := by
  by_cases h : IsPrimePow (mersenne t)
  · exact Or.inl (MersenneBudgetSource.prime_power_mersenne ht h)
  · exact Or.inr (MersenneShapes.two_factors (by have := one_lt_mersenne.mpr (show 1<t by omega);omega) hcost h)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨B₁,h₁⟩ ⟨B₂,h₂⟩
  refine ⟨max B₁ B₂,?_⟩
  intro t P ht hP e23 e137 e547 hF hFP forbidden
  dsimp only
  intro bal
  let M := mersenne t
  have hM8 : 7 ≤ M := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ t)
    change 7 ≤ 2^t-1
    norm_num at hh
    omega
  have hodd : Odd M := by
    have hd : 2 ∣ 2^t := dvd_pow_self 2 (by omega)
    apply Nat.odd_iff.mpr
    change (2^t-1)%2=1
    have := Nat.one_le_two_pow (n:=t)
    omega
  have pr : ∀ q ∈ P, q.Prime ∧ 3<q := by
    intro q hq
    obtain ⟨pp,h2,h3⟩ := hP q hq
    exact ⟨pp,by have := pp.two_le;omega⟩
  have cancel : (2^M+1)*(∏ p ∈ P, (p+1)) =
      2^(M-7)*3^5*(∏ p ∈ P,p) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<256)
    calc
      _ = (2^M+1)*256*(∏ p ∈ P,(p+1)) := by ring
      _ = 2^(M+1)*243*(∏ p ∈ P,p) := bal
      _ = _ := by rw [show M+1=(M-7)+8 by omega,pow_add];ring
  have cost := MersenneBudgetSource.CyclotomicLayers.divisor_budget hodd pr cancel
  have shape := prime_count (by omega : 2≤t) cost
  have count : ArithmeticFunction.cardFactors M ≤ 2 := by
    rcases shape with hp | ⟨p,q,hp,hq,_,he⟩
    · rw [ArithmeticFunction.cardFactors_apply_prime hp];decide
    · change ArithmeticFunction.cardFactors (mersenne t) ≤ 2
      rw [he,ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
        ArithmeticFunction.cardFactors_apply_prime hp,ArithmeticFunction.cardFactors_apply_prime hq]
  rcases MersenneShapes.level_shape (by omega : 2≤t) count with prime | ⟨p,hp,et,lo,hi⟩
  · exact (h₁ t P ht hP e23 e137 e547 hF hFP forbidden bal prime shape).trans (le_max_left _ _)
  · have h23 : 23 ≤ p := by
      by_contra! bad
      have small := Nat.pow_le_pow_left (by omega : p≤22) 2
      omega
    have large := MersenneShapes.square_prime_cutoff p hp h23 lo (et ▸ hi)
    have lower := MersenneShapes.prime_level_order hp lo (dvd_refl _)
    have upper : orderOf (2 : ZMod (M/mersenne p)) = p^2 := by
      change orderOf (2 : ZMod (mersenne t/mersenne p)) = p^2
      rw [et] at hi ⊢
      exact MersenneShapes.square_level_order hp hi
    exact (h₂ t P ht hP e23 e137 e547 hF hFP forbidden bal p hp large et lo hi lower upper).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R2
