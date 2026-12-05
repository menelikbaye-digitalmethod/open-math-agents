import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity

/-!
Three smaller ordinary-prime support problems for the Fermat-prime branch.
The number of all divisors of the Mersenne exponent is charged to the
available factors of three. For nonsquarefree indices this uses a normalized
cyclotomic estimate and the spacing of terminal Mersenne primes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1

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

namespace SuccessorLedger
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1
  (canonical_support valuation_mem sources_in_support right_depth reach)

theorem exact_component :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  ∀ {D : ℕ} (pos : 0<D)
    (simple : ∀r∈support D,(ledger D).factorization r≤1),
  ledger D = 2^(ledger D).factorization 2 * 3^(ledger D).factorization 3 *
        (∏q∈support D,q) := by
  intro support ledger D pos simple
  classical
  obtain ⟨pr,root,edge,least⟩ := canonical_support D pos
  change ∀q∈support D,q.Prime ∧ 3<q ∧ q≤D at pr
  have facts (q) (hq : q∈support D) : q.Prime ∧ 3<q := ⟨(pr q hq).1,(pr q hq).2.1⟩
  have nz : ledger D≠0 := mul_ne_zero pos.ne' (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q))
  apply Nat.eq_of_factorization_eq nz (mul_ne_zero (by positivity)
    (Finset.prod_ne_zero_iff.mpr (fun q hq => (pr q hq).1.ne_zero)))
  intro p
  rw [right_depth _ facts]
  by_cases two : p=2
  · subst p
    have no : 2∉support D := fun h => by have := (facts 2 h).2; omega
    simp [no]
  by_cases three : p=3
  · subst p
    have no : 3∉support D := fun h => (lt_irrefl _ (facts 3 h).2)
    simp [no]
  by_cases mem : p∈support D
  · have divides : p∣ledger D := valuation_mem least root edge mem
    have lower := (pr p mem).1.factorization_pos_of_dvd nz divides
    have upper := simple p mem
    simp [two,three,mem]; omega
  · have zero : (ledger D).factorization p=0 := by
      by_contra nonzero
      have pp := Nat.prime_of_mem_primeFactors
        (show p∈(ledger D).primeFactors from Finsupp.mem_support_iff.mpr nonzero)
      have := pp.two_le
      exact mem (sources_in_support root edge pos.ne' pp (by omega) (Nat.dvd_of_factorization_pos nonzero))
    simp [zero,two,three,mem]

private theorem abstract_fixed {D : ℕ} {S : Finset ℕ} (pos : 0<D)
    (div41 : 41∣D) (root : ∀r∈D.primeFactors, 3<r → r∈S)
    (edge : ∀q∈S,∀r∈(q+1).primeFactors, 3<r → r∈S) :
    7∈S ∧ 41∈S ∧ 1≤(D*∏q∈S,(q+1)).factorization 3 := by
  have h41 := root 41 (Nat.mem_primeFactors.mpr ⟨by decide,div41,pos.ne'⟩) (by decide)
  have h7 : 7∈S := reach edge h41 (by decide) (by decide) (by decide)
  have dv : 3∣D*∏q∈S,(q+1) := ((by decide : 3∣41+1).trans
    (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) h41)).mul_left D
  have nz : (D*∏q∈S,(q+1))≠0 := mul_ne_zero pos.ne' (Finset.prod_ne_zero_iff.mpr
    (fun q _ => Nat.succ_ne_zero q))
  exact ⟨h7,h41,Nat.prime_three.factorization_pos_of_dvd nz dv⟩

theorem fixed_abstract (B : ℕ) (pos : 0<B) (fortyone : 41∣B) :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  7∈support B ∧ 41∈support B ∧ 1≤(ledger B).factorization 3 := by
  intro support ledger
  obtain ⟨_,root,edge,_⟩ := canonical_support B pos
  exact abstract_fixed (S:=support B) pos fortyone root edge



/-- Exact elimination of the prime Fermat root; b records the actual ternary cost. -/
theorem strip_fermat :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  ∀ {m F : ℕ} (shape : F+1=2*(2^m+1)) (pf : F.Prime) (large : 3<F)
    (simple : ∀r∈support F,(ledger F).factorization r≤1),
  let S := (support F).erase F
      ∃ k : ℕ, (2^m+1)*(∏q∈S,(q+1)) =
        2^k * 3^(ledger F).factorization 3 * (∏q∈S,q) := by
  intro support ledger m F shape pf large simple
  classical
  obtain ⟨_,root,_,_⟩ := canonical_support F pf.pos
  have mem : F∈support F := root F (Nat.mem_primeFactors.mpr ⟨pf,dvd_rfl,pf.ne_zero⟩) large
  have dv : 2∣ledger F := ((show 2∣F+1 from ⟨_,shape⟩).trans
    (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) mem)).mul_left F
  have nz : ledger F≠0 := mul_ne_zero pf.ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q))
  have dpos := Nat.prime_two.factorization_pos_of_dvd nz dv
  obtain ⟨k,ek⟩ : ∃k, (ledger F).factorization 2=k+1 :=
    ⟨(ledger F).factorization 2-1,by omega⟩
  have whole := exact_component pf.pos simple
  change F*(∏q∈support F,(q+1))=_ at whole
  rw [←Finset.mul_prod_erase (support F) (fun q : ℕ => q+1) mem,
    ←Finset.mul_prod_erase (support F) (fun q : ℕ => q) mem,shape,ek,pow_succ] at whole
  refine ⟨k,Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pf.pos (by decide : 0<2)) ?_⟩
  calc F*2*((2^m+1)*(∏q∈(support F).erase F,(q+1))) = _ := by ac_rfl
       _ = _ := whole
       _ = (F*2)*(2^k*3^(ledger F).factorization 3*(∏q∈(support F).erase F,q)) := by ac_rfl

theorem div_three {m : ℕ} (hm : Odd m) : 3∣2^m+1 := by
  simpa using hm.nat_add_dvd_pow_add_pow 2 1

theorem peel_wagstaff {m W k b : ℕ} {S : Finset ℕ} (hm : 2 ≤ m) (w : 3*W=2^m+1)
    (mem : W∈S) (pw : W.Prime)
    (bal : (2^m+1)*(∏q∈S,(q+1))=2^k*3^b*(∏q∈S,q))
    (pr : ∀ q∈S,q.Prime ∧ 3<q) :
    ∃ l : ℕ, k=l+2 ∧ (2^(m-2)+1)*(∏q∈S.erase W,(q+1))=
      2^l*3^b*(∏q∈S.erase W,q) := by
  classical
  have unit : 3*(W+1)=4*(2^(m-2)+1) := by
    have power : 2^m=4*2^(m-2) := by
      calc 2^m = 2^(2+(m-2)) := congrArg (2^·) (by omega)
           _ = _ := by rw [pow_add]; rfl
    omega
  have old := bal
  rw [←Finset.mul_prod_erase S (fun q : ℕ => q+1) mem,
    ←Finset.mul_prod_erase S (fun q : ℕ => q) mem,←w] at old
  have eq : 4*((2^(m-2)+1)*(∏q∈S.erase W,(q+1))) =
      2^k*(3^b*(∏q∈S.erase W,q)) := by
    apply Nat.eq_of_mul_eq_mul_left pw.pos
    calc W*(4*((2^(m-2)+1)*(∏q∈S.erase W,(q+1)))) =
           (3*W)*((W+1)*(∏q∈S.erase W,(q+1))) := by rw [←mul_assoc 4,←unit]; ring
         _ = _ := old
         _ = _ := by ring
  have oddprod : Odd (3^b*(∏q∈S.erase W,q)) := (Odd.pow (by decide : Odd 3)).mul
    (Finset.prod_induction (fun n : ℕ => n) (fun n : ℕ => Odd n) (fun x y hx hy => hx.mul hy)
      (by decide) (fun q hq => (pr q (Finset.mem_of_mem_erase hq)).1.odd_of_ne_two
        (by have := (pr q (Finset.mem_of_mem_erase hq)).2;omega)))
  have big : 2≤k := by
    by_contra! small
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;>
      simp only [pow_zero,pow_one,one_mul] at eq <;>
      have h := Nat.odd_iff.mp oddprod <;> omega
  refine ⟨k-2,by omega,Nat.eq_of_mul_eq_mul_left (by decide : 0<4) ?_⟩
  calc 4*((2^(m-2)+1)*(∏q∈S.erase W,(q+1))) = _ := eq
       _ = _ := by
         have power : 2^k = 4*2^(k-2) := calc
           2^k = 2^(2+(k-2)) := congrArg (2^·) (by omega)
           _ = _ := by rw [pow_add]; rfl
         rw [power]; ring

end SuccessorLedger

namespace CyclotomicLayers
open Finset Polynomial

/-- The quotient of the two binary sources pays for every omitted divisor. -/
theorem quotient_divisor_budget {m d y k b : ℕ} {S : Finset ℕ} (om : Odd m)
    (div : d∣m) (source : (2^d+1)*y=2^m+1) (pr : ∀q∈S,q.Prime ∧ 3<q)
    (bal : y*(∏q∈S,(q+1))=2^k*3^b*(∏q∈S,q)) :
    m.divisors.card≤d.divisors.card+b := by
  classical
  let I := m.divisors \ d.divisors
  let f := fun i : ℕ => ((cyclotomic i ℤ).eval (-2)).natAbs
  let xs := I.toList.map f
  have sub := Nat.divisors_subset_of_dvd om.pos.ne' div
  have prod : ∏ i∈I,f i=y := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<2^d+1 by positivity)
    have h : (∏i∈I,f i)*(∏i∈d.divisors,f i) = ∏i∈m.divisors,f i := Finset.prod_sdiff sub
    rw [show (∏i∈d.divisors,f i)=2^d+1 from block_product (om.of_dvd_nat div),
      show (∏i∈m.divisors,f i)=2^m+1 from block_product om] at h
    rw [h,←source,Nat.mul_comm]
  have total : xs.prod=y := (I.prod_map_toList f).trans prod
  have cost := TernaryCost.list_budget xs pr (by
    intro X hx T subset u pure
    obtain ⟨e,eh,rfl⟩ := List.mem_map.mp hx
    have ode := om.of_dvd_nat (Nat.dvd_of_mem_divisors (Finset.mem_sdiff.mp (Finset.mem_toList.mp eh)).1)
    by_cases sq : Squarefree e
    · exact squarefree_no_dyadic ode sq (fun q h => pr q (subset h)) pure
    · exact nonsquarefree_no_dyadic ode sq (fun q h => pr q (subset h)) pure) (by simpa only [total] using bal)
  have len : xs.length=I.card := by simp [xs]
  have sum : I.card+d.divisors.card=m.divisors.card := Finset.card_sdiff_add_card_eq_card sub
  omega

/-- The second cubic factor has its own ternary budget, independent of the first factor. -/
theorem cubic_divisor_budget :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  ∀ {m d y : ℕ} (om : Odd m) (idx : m=3*d) (yp : 0<y)
    (source : (2^d+1)*y=2^m+1)
    (simple : ∀r∈support y,(ledger y).factorization r≤1),
  m.divisors.card≤d.divisors.card+(ledger y).factorization 3 := by
  intro support ledger m d y om idx yp source simple
  have div : d∣m := by rw [idx]; exact dvd_mul_left _ _
  have pr := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1.canonical_support y yp).1
  exact quotient_divisor_budget om div source
    (fun q hq => ⟨(pr q hq).1,(pr q hq).2.1⟩) (SuccessorLedger.exact_component yp simple)

end CyclotomicLayers

namespace CyclotomicLayers
open Finset Polynomial

/-- Any intact subcollection of binary cyclotomic blocks is paid by the
source that contains it, independently of the budget of the complementary source. -/
theorem selected_divisor_budget {m z k b : ℕ} {S I : Finset ℕ} (om : Odd m)
    (indices : I ⊆ m.divisors) (contained : (∏i∈I,((cyclotomic i ℤ).eval (-2)).natAbs)∣z)
    (pr : ∀q∈S,q.Prime ∧ 3<q) (bal : z*(∏q∈S,(q+1))=2^k*3^b*(∏q∈S,q)) :
    I.card≤b := by
  classical
  let f := fun i : ℕ => ((cyclotomic i ℤ).eval (-2)).natAbs
  let X:=∏i∈I,f i
  obtain ⟨v,shape⟩ := contained
  change z=X*v at shape
  obtain ⟨A,subA,_,_,x,y,total,first,_⟩ := SourcePartition.split_sources S pr (shape ▸ bal)
  obtain ⟨ui,bi,_,bj,xr,_,shared⟩ := TernaryCost.split_powers total
  let xs:=I.toList.map f
  have prod : xs.prod=X := I.prod_map_toList f
  have cap := TernaryCost.list_budget xs (fun q (hq : q∈A) => pr q (subA hq)) (by
    intro Y inBlocks T sub u pure
    obtain ⟨i,im,rfl⟩ := List.mem_map.mp inBlocks
    have oi := om.of_dvd_nat (Nat.dvd_of_mem_divisors (indices (Finset.mem_toList.mp im)))
    by_cases sq : Squarefree i
    · exact squarefree_no_dyadic oi sq (fun q h => pr q (subA (sub h))) pure
    · exact nonsquarefree_no_dyadic oi sq (fun q h => pr q (subA (sub h))) pure)
    (by simpa only [prod,xr] using first : xs.prod*(∏q∈A,(q+1))=2^ui*3^bi*(∏q∈A,q))
  have len : xs.length=I.card := by simp [xs]
  omega

theorem canonical_selected_divisors :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  ∀ {m z : ℕ} {I : Finset ℕ} (om : Odd m) (zp : 0<z)
    (indices : I⊆m.divisors) (contained : (∏i∈I,((cyclotomic i ℤ).eval (-2)).natAbs)∣z)
    (simple : ∀r∈support z,(ledger z).factorization r≤1),
  I.card≤(ledger z).factorization 3 := by
  intro support ledger m z I om zp indices contained simple
  have cs := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1.canonical_support z zp).1
  exact selected_divisor_budget om indices contained
    (fun q h => ⟨(cs q h).1,(cs q h).2.1⟩) (SuccessorLedger.exact_component zp simple)

/-- Deleting a single prime from a binary source leaves at least τ(m)-1
whole cyclotomic blocks on the complementary side. Primality alone suffices
for the factor that was removed. -/
theorem composite_divisor_budget :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  ∀ {m f z : ℕ} (om : Odd m) (prime : f.Prime) (zp : 0<z)
    (source : f*z=2^m+1) (simple : ∀r∈support z,(ledger z).factorization r≤1),
  m.divisors.card≤1+(ledger z).factorization 3 := by
  intro support ledger m f z om prime zp source simple
  classical
  let block := fun i : ℕ => ((cyclotomic i ℤ).eval (-2)).natAbs
  have fac : (∏i∈m.divisors,block i)=f*z := (block_product om).trans source.symm
  obtain ⟨i,im,div⟩ := prime.prime.exists_mem_finset_dvd (fac ▸ dvd_mul_right f z)
  obtain ⟨w,fw⟩ := div
  let I:=m.divisors.erase i
  have retained : (∏i∈I,block i)∣z := by
    refine ⟨w,Nat.eq_of_mul_eq_mul_left prime.pos ?_⟩
    calc f*z = ∏j∈m.divisors,block j := fac.symm
         _ = block i*(∏j∈I,block j) := (Finset.mul_prod_erase m.divisors block im).symm
         _ = f*((∏j∈I,block j)*w) := by rw [fw]; ring
  have cap := canonical_selected_divisors om zp (Finset.erase_subset i m.divisors) retained simple
  change (m.divisors.erase i).card≤(ledger z).factorization 3 at cap
  calc m.divisors.card = (m.divisors.erase i).card+1 := (Finset.card_erase_add_one im).symm
       _ ≤ _ := by simpa only [Nat.add_comm 1] using Nat.add_le_add_right cap 1

end CyclotomicLayers

namespace CyclotomicLayers

theorem prime_wagstaff_indices {u m W : ℕ} (om : Odd m) (large : 2 ≤ m) (index : m=2^u-1)
    (seed : 3*W=2^m+1) (prime : W.Prime) : u.Prime ∧ m.Prime := by
  have pm : m.Prime := by
    by_contra no
    obtain ⟨d,hdiv,d2,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt large).mp no
    obtain ⟨v,fac⟩ := hdiv
    obtain ⟨od,ov⟩ := Nat.odd_mul.mp (fac ▸ om)
    obtain ⟨z,hz⟩ : 3∣2^d+1 := by simpa only [one_pow] using od.nat_add_dvd_pow_add_pow 2 1
    have dv : 2^d+1∣2^m+1 := by
      rw [fac,pow_mul]
      simpa only [one_pow] using ov.nat_add_dvd_pow_add_pow (2^d) 1
    have wd : z∣W := (Nat.mul_dvd_mul_iff_left (by decide : 0<3)).mp (by rwa [←hz,seed])
    have d4 : 4≤2^d := Nat.pow_le_pow_right (by decide : 0<2) d2
    have below := Nat.pow_lt_pow_right (by decide : 1<2) lt
    rcases prime.eq_one_or_self_of_dvd z wd with small|large
    · omega
    · omega
  exact ⟨Nat.Prime.of_mersenne (by simpa only [mersenne,←index] using pm),pm⟩

end CyclotomicLayers

namespace SourceComponents
open Finset SuccessorLedger
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1
  (canonical_support canonical_pair support_from_completion least_ledger)

theorem support_sub :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  ∀ {X Y : ℕ} {S : Finset ℕ} (xp : 0<X) (dv : X∣Y)
    (pr : ∀q∈S,q.Prime ∧ 3<q) {k b : ℕ}
    (balance : Y*(∏q∈S,(q+1))∣2^k*3^b*(∏q∈S,q)),
  support X ⊆ S := by
  intro support X Y S xp dv pr k b balance
  have inner := (Nat.mul_dvd_mul_right dv (∏q∈S,(q+1)) : X*(∏q∈S,(q+1))∣Y*(∏q∈S,(q+1))).trans balance
  obtain ⟨root,edge⟩ := support_from_completion pr inner
  obtain ⟨_,_,_,least⟩ := canonical_support X xp
  exact least S root edge

theorem isolated_of_balance {fixed : ℕ} :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  let cost (x : ℕ) := (ledger x).factorization 3
  let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
  let isolated (x : ℕ) : Prop :=
    Disjoint (support x) (support fixed) ∧ cost x+cost fixed≤764 ∧ simple x ∧ simple fixed
  ∀ {X k b : ℕ} {S : Finset ℕ}
    (xp : 0<X) (pr : ∀q∈S,q.Prime ∧ 3<q) (dj : Disjoint S (support fixed))
    (sf : simple fixed) (costs : b+cost fixed≤764)
    (balance : X*(∏q∈S,(q+1))=2^k*3^b*(∏q∈S,q)),
  isolated X := by
  intro support ledger cost simple isolated X k b S xp pr dj sf costs balance
  have dv := dvd_of_eq balance
  have sub := support_sub (X:=X) xp dvd_rfl pr dv
  obtain ⟨prX,root,edge,least⟩ := canonical_support X xp
  have eq := least_ledger (b:=b) xp (fun q h => ⟨(prX q h).1,(prX q h).2.1⟩) root edge least
  obtain ⟨c,s⟩ := eq.mp ⟨S,pr,k,dv⟩
  change cost X≤b at c
  exact ⟨dj.mono_left sub,by omega,s,sf⟩

theorem pair_of_balance {fixed : ℕ} :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  let cost (x : ℕ) := (ledger x).factorization 3
  let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
  let pair (x y : ℕ) : Prop :=
    Disjoint (support x) (support y) ∧ Disjoint (support x) (support fixed) ∧
    Disjoint (support y) (support fixed) ∧ cost x+cost y+cost fixed≤764 ∧
    simple x ∧ simple y ∧ simple fixed
  ∀ {X Y k b : ℕ} {S : Finset ℕ} (xp : 0<X) (yp : 0<Y)
    (pr : ∀q∈S,q.Prime ∧ 3<q) (dj : Disjoint S (support fixed))
    (sf : simple fixed) (costs : b+cost fixed≤764)
    (balance : X*Y*(∏q∈S,(q+1))=2^k*3^b*(∏q∈S,q)),
  pair X Y := by
  intro support ledger cost simple pair X Y k b S xp yp pr dj sf costs balance
  have dv := dvd_of_eq balance
  have sx := support_sub xp (dvd_mul_right X Y) pr dv
  have sy := support_sub yp (dvd_mul_left Y X) pr dv
  obtain ⟨apart,c,xc,yc⟩ := (canonical_pair (b:=b) xp yp).mp ⟨S,pr,k,dv⟩
  change cost X+cost Y≤b at c
  exact ⟨apart,dj.mono_left sx,dj.mono_left sy,by omega,xc,yc,sf⟩

/-- For a prime whose successor has odd source X after the indicated
cancellation, removing that prime leaves the least successor support of X. -/
theorem support_root :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  ∀ {P X : ℕ} (hp : P.Prime) (p3 : 3<P) (xp : 0<X)
    (desc : ∀r : ℕ,r.Prime → 3<r → (r∣P+1 ↔ r∣X)),
  support P = insert P (support X) := by
  intro support P X hp p3 xp desc
  classical
  obtain ⟨_,rp,ep,lp⟩ := canonical_support P hp.pos
  obtain ⟨_,rx,ex,lx⟩ := canonical_support X xp
  have pm : P∈support P := rp _ (Nat.mem_primeFactors.mpr ⟨hp,dvd_rfl,hp.ne_zero⟩) p3
  have lower : support X⊆support P := lx _ (fun r hr big => by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hr
    exact ep P pm r (Nat.mem_primeFactors.mpr ⟨pr,(desc r pr big).mpr dv,by omega⟩) big) ep
  apply Finset.Subset.antisymm _ (Finset.insert_subset_iff.mpr ⟨pm,lower⟩)
  apply lp
  · intro r hr _
    exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) hp).mp (Nat.dvd_of_mem_primeFactors hr)))
  · intro q hq r hr big
    rcases Finset.mem_insert.mp hq with rfl|mem
    · obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hr
      exact Finset.mem_insert_of_mem (rx r (Nat.mem_primeFactors.mpr ⟨pr,(desc r pr big).mp dv,xp.ne'⟩) big)
    · exact Finset.mem_insert_of_mem (ex q mem r hr big)

theorem level_numbers (t : ℕ) :
    let u := t+3
    let m := 2^u-1
    let F := 2^(2^u)+1
    7 ≤ m ∧ Odd m ∧ F+1=2*(2^m+1) ∧ 3<F := by
  let u := t+3
  let m := 2^u-1
  have u3 : 3≤u := by dsimp [u];omega
  have size : 8 ≤ 2^u := Nat.pow_le_pow_right (by decide : 0<2) u3
  have even : Even (2^u) := (by decide : Even 2).pow_of_ne_zero (by omega)
  have lower : 7 ≤ m := by dsimp [m];omega
  have odd : Odd m := by
    obtain ⟨k,hk⟩ := even
    apply Nat.odd_iff.mpr
    dsimp [m]; omega
  have bit : m+1=2^u := by dsimp [m];omega
  have exp : 2^(2^u)=2^m*2 := by rw [←bit,pow_succ]
  have mag : 8≤2^(2^u) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤2^u)
  change 7 ≤ m ∧ Odd m ∧ 2^(2^u)+1+1=2*(2^m+1) ∧ 3<2^(2^u)+1
  exact ⟨lower,odd,by omega,by omega⟩

theorem cubic_factors {m : ℕ} (hm : Odd m) (large : 7 ≤ m) (triple : 3∣m) :
    ∃ d y : ℕ, m=3*d ∧ Odd d ∧ 3≤d ∧ 1<y ∧
      (2^d+1)*y=2^m+1 ∧ y+2^d=2^(2*d)+1 := by
  obtain ⟨d,h⟩ := triple
  have od := (Nat.odd_mul.mp (h ▸ hm)).2
  have dd : 3≤d := by omega
  let A := 2^d
  have abig : 8≤A := Nat.pow_le_pow_right (by decide : 0<2) dd
  have sq : A≤A^2 := by nlinarith
  let y := A^2+1-A
  have yy : y+A=A^2+1 := Nat.sub_add_cancel (by omega)
  have fac : (A+1)*y=A^3+1 := by nlinarith only [congrArg (fun z : ℕ => (A+1)*z) yy]
  have sy : 2^(2*d)=A^2 := by dsimp [A];rw [Nat.mul_comm,pow_mul]
  have cube : 2^m=A^3 := by rw [h,Nat.mul_comm,pow_mul]
  exact ⟨d,y,h,od,dd,by nlinarith,by rw [cube]; exact fac,by rw [sy]; exact yy⟩

theorem wagstaff_no_three {m W : ℕ} (om : Odd m) (nd : ¬3∣m)
    (seed : 3*W=2^m+1) : ¬3∣W := by
  intro three
  have per : 2^m%9=2^(m%6)%9 := by
    change 2^m ≡ 2^(m%6) [MOD 9]
    have z := ((by decide : 2^6 ≡ 1 [MOD 9]).pow (m/6)).mul_right (2^(m%6))
    simpa only [←pow_mul,←pow_add,Nat.div_add_mod,one_pow,one_mul] using z
  have oe := Nat.odd_iff.mp om
  rcases (show m%6=1 ∨ m%6=5 by omega) with h|h <;>
    rw [h] at per <;> norm_num at per <;> omega

end SourceComponents

namespace TernaryCost
open Finset SuccessorLedger
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1
  (canonical_support)

/-- If r lies between 2^v and three quarters of 2^(v+1), an ordinary
prime forest with dyadic terminal must contain seven. -/
theorem quarter_window {v r u : ℕ} {S : Finset ℕ} (lower : 2^v<r)
    (upper : 4*r<3*2^(v+1)) (pr : ∀q∈S,q.Prime ∧ 3<q) (seven : 7∉S)
    (bal : r*(∏q∈S,(q+1))=2^u*(∏q∈S,q)) : False := by
  have denom : 0<∏q∈S,q := Finset.prod_pos (fun q h => (pr q h).1.pos)
  have step : (∏q∈S,q)≤∏q∈S,(q+1) := Finset.prod_le_prod' fun q _ => Nat.le_succ q
  have high : r≤2^u := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left r step).trans bal.le) denom
  have size : v+1≤u := by
    by_contra! low
    have := Nat.pow_le_pow_right (by decide : 0<2) (show u≤v by omega)
    omega
  have relative := upper.trans_le (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0<2) size))
  obtain ⟨k,pk,odd,leaf,_,rise⟩ := CyclotomicLayers.zero_terminal pr (by omega : r<2^u) bal
  have large : 4≤k := by
    by_contra! small
    have lb := pk.two_le
    have eq : k=3 := by obtain ⟨w,hw⟩ := odd; omega
    rw [eq,show (2:ℕ)^3-1=7 by decide] at leaf
    exact seven leaf
  have amplify := Nat.mul_le_mul_left (2^u-r)
    (show 16≤2^k from Nat.pow_le_pow_right (by decide : 0<2) large)
  omega

theorem fixed_two_abstract (B : ℕ) (positive : 0<B) (fortyone : 41∣B)
    (cofactor : 82*(B/82)=B) (lower : 2^1209<32*(B/82))
    (upper : 4*(32*(B/82))<3*2^(1209+1)) :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  ∀ (simple : ∀r∈support B,(ledger B).factorization r≤1),
  2≤(ledger B).factorization 3 := by
  intro support ledger simple
  classical
  let S := ((support B).erase 41).erase 7
  obtain ⟨h7,h41,cost⟩ := SuccessorLedger.fixed_abstract B positive fortyone
  change 7∈support B at h7
  change 41∈support B at h41
  change 1≤(ledger B).factorization 3 at cost
  change 2≤(ledger B).factorization 3
  by_contra! small
  have one : (ledger B).factorization 3=1 := by omega
  have full := exact_component (D:=B) positive simple
  change B*(∏q∈support B,(q+1))=2^(ledger B).factorization 2*
    3^(ledger B).factorization 3*(∏q∈support B,q) at full
  have h7rest : 7∈(support B).erase 41 := Finset.mem_erase.mpr ⟨by decide,h7⟩
  rw [one,pow_one,←Finset.mul_prod_erase _ (fun q : ℕ => q+1) h41,
    ←Finset.mul_prod_erase _ (fun q : ℕ => q+1) h7rest,
    ←Finset.mul_prod_erase _ (fun q : ℕ => q) h41,
    ←Finset.mul_prod_erase _ (fun q : ℕ => q) h7rest] at full
  change B*(42*(8*(∏q∈S,(q+1))))=2^(ledger B).factorization 2*3*(41*(7*(∏q∈S,q))) at full
  have pure : (32*(B/82))*(∏q∈S,(q+1)) = 2^(ledger B).factorization 2*(∏q∈S,q) := by
    apply Nat.eq_of_mul_eq_mul_left (n:=3*41*7) (by decide)
    calc
      _ = (82*(B/82))*(42*(8*(∏q∈S,(q+1)))) := by ring
      _ = B*(42*(8*(∏q∈S,(q+1)))) := by rw [cofactor]
      _ = 2^(ledger B).factorization 2*3*(41*(7*(∏q∈S,q))) := full
      _ = _ := by ring
  have facts := (canonical_support B positive).1
  have pS (q) (hq : q∈S) : q.Prime ∧ 3<q := by
    have mem : q∈support B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
    exact ⟨(facts q mem).1,(facts q mem).2.1⟩
  exact quarter_window (v:=1209) lower upper
    pS (Finset.notMem_erase _ _) pure

end TernaryCost

namespace MersenneIndex
open Finset

/-- Multiplying the exponent by a prime produces a new prime divisor. -/
private theorem new_prime_layer {x p : ℕ} (hx : 1 < x) (he : 2 ∣ x) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ q ∣ x^p-1 ∧ ¬q ∣ x-1 := by
  classical
  let G := ∑ i ∈ range p, x^i
  have gp : p<G := by
    calc p = ∑ _i ∈ range p, (1:ℕ) := by simp
         _ < G := Finset.sum_lt_sum (fun i _ => one_le_pow₀ hx.le)
           ⟨1,mem_range.mpr hp.one_lt,by simpa using hx⟩
  have decomp : G*(x-1)=x^p-1 := geom_sum_mul_of_one_le hx.le p
  have gdiv : G∣x^p-1 := decomp ▸ dvd_mul_right G (x-1)
  by_contra! bad
  have old (q : ℕ) (hq : q.Prime) (h : q∣G) : q∣x-1 := bad q hq (h.trans gdiv)
  have only (q : ℕ) (hq : q.Prime) (h : q∣G) : q=p := by
    have : Fact q.Prime := ⟨hq⟩
    have one : (x : ZMod q)=1 := by
      have z := (ZMod.natCast_eq_zero_iff (x-1) q).mpr (old q hq h)
      rw [Nat.cast_sub hx.le,Nat.cast_one,sub_eq_zero] at z
      exact z
    have z := (ZMod.natCast_eq_zero_iff G q).mpr h
    have zp : (p:ZMod q)=0 := by simpa [G,one] using z
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff p q).mp zp)
  obtain ⟨q,hq,hqG⟩ := Nat.exists_prime_and_dvd (show G≠1 by have := hp.two_le; omega)
  have pg : p∣G := only q hq hqG ▸ hqG
  have prev := old p hp pg
  have px : ¬p∣x := by
    intro dd
    have D := Nat.dvd_sub dd prev
    rw [show x-(x-1)=1 by omega] at D
    exact hp.not_dvd_one D
  have : Fact p.Prime := ⟨hp⟩
  have odd := hp.odd_of_ne_two (fun h => px (h ▸ he))
  have val := padicValNat.pow_sub_pow (p:=p) (n:=p) odd hx prev px hp.ne_zero
  rw [one_pow,padicValNat_self] at val
  have nz : G≠0 := by omega
  have xn : x-1≠0 := by omega
  have ve := congrArg (fun a : ℕ => a.factorization p) decomp
  simp only [Nat.factorization_mul nz xn,Finsupp.add_apply,Nat.factorization_def _ hp] at ve
  have gv : G.factorization p=1 := by rw [Nat.factorization_def _ hp]; omega
  have dvd : G∣p := by
    apply (Nat.factorization_le_iff_dvd nz hp.ne_zero).mp
    intro r
    by_cases h : r.Prime ∧ r∣G
    · rw [only r h.1 h.2,gv,hp.factorization_self]
    · have hn : G.factorization r=0 := by
        by_cases pr : r.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd (fun dv => h ⟨pr,dv⟩)
        · exact Nat.factorization_eq_zero_of_not_prime _ pr
      simp [hn]
  exact (not_lt_of_ge (Nat.le_of_dvd hp.pos dvd)) gp

/-- Ω(u) ≤ ω(2^u−1), counting the exponent's factors with multiplicity. -/
theorem index_budget (u : ℕ) (h : 0<u) :
    u.primeFactorsList.length ≤ (2^u-1).primeFactors.card := by
  classical
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases one : u=1
    · simp [one]
    let p := u.minFac
    let k := u / p
    have hp : p.Prime := Nat.minFac_prime one
    have pk : k*p=u := Nat.div_mul_cancel (Nat.minFac_dvd u)
    have kp : 0<k := Nat.div_pos (Nat.le_of_dvd h (Nat.minFac_dvd u)) hp.pos
    have kl : k<u := pk ▸ lt_mul_of_one_lt_right kp hp.one_lt
    have inc := ih k kl kp
    have xgood : 1<(2:ℕ)^k := one_lt_pow₀ (by decide) kp.ne'
    obtain ⟨q,qr,dv,nodv⟩ := new_prime_layer xgood (dvd_pow_self 2 kp.ne') hp
    rw [←pow_mul,pk] at dv
    have nz : 2^u-1≠0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) h.ne')
    have sub : (2^k-1).primeFactors ⊆ (2^u-1).primeFactors :=
      Nat.primeFactors_mono (Nat.pow_sub_one_dvd_pow_sub_one (x:=2) ⟨p,pk.symm⟩) nz
    have big := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq =>
      nodv (Nat.dvd_of_mem_primeFactors (eq ▸ Nat.mem_primeFactors.mpr ⟨qr,dv,nz⟩))⟩)
    have len := (Nat.perm_primeFactorsList_mul kp.ne' hp.ne_zero).length_eq
    simp only [pk,List.length_append,Nat.primeFactorsList_prime hp,List.length_cons,List.length_nil] at len
    omega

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

/-- Precisely the prime Mersenne indices can have a singleton factor support. -/
theorem mersenne_dichotomy {u : ℕ} (hu : 2≤u) :
    (u.Prime ∧ (2^u-1).Prime) ∨ 2≤(2^u-1).primeFactors.card := by
  by_cases h : 2≤(2^u-1).primeFactors.card
  · exact Or.inr h
  have big : 1<2^u-1 := by have := Nat.pow_le_pow_right (by decide : 0<2) hu; omega
  have pos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr big)
  have p := prime_power_mersenne hu (isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega))
  exact Or.inl ⟨Nat.Prime.of_mersenne p,p⟩

open Polynomial

end MersenneIndex

/- Exact cyclotomic prime-divisor count for a Mersenne number. -/
namespace PrimitiveDivisors
open Finset Polynomial

private theorem characteristic_order {d p : ℕ} (hd : 0<d) (hp : p.Prime)
    (dv : p ∣ ((cyclotomic d ℤ).eval 2).natAbs) : ordCompl[p] d=orderOf (2:ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let e := ordCompl[p] d
  have : NeZero ((e : ℕ) : ZMod p) := NeZero.of_not_dvd _ (Nat.not_dvd_ordCompl hp hd.ne')
  have root : (cyclotomic d (ZMod p)).IsRoot 2 := by
    have ev := cyclotomic.eval_apply (2:ℤ) d (Int.castRingHom (ZMod p))
    simp only [eq_intCast,Int.cast_ofNat] at ev
    rw [IsRoot.def,ev,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr dv
  have ej : p^(d.factorization p)*e=d := Nat.ordProj_mul_ordCompl_eq_self d p
  exact ((isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p:=p) (k:=d.factorization p)
    (m:=e) (R:=ZMod p)).mp (by rw [ej]; exact root)).eq_orderOf

private theorem raw_dvd {d : ℕ} (_hd : 0<d) :
    ((cyclotomic d ℤ).eval 2).natAbs ∣ 2^d-1 := by
  have D := (cyclotomic.dvd_X_pow_sub_one (n:=d) ℤ)
  have ev := map_dvd (evalRingHom (2:ℤ)) D
  have eq : ((2^d-1:ℕ):ℤ)=2^d-1 := by rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
  have z : (cyclotomic d ℤ).eval 2 ∣ ((2^d-1:ℕ):ℤ) := by simpa [eq] using ev
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr z

private theorem odd_exception {p d : ℕ} (hp : p.Prime) (hd : 0<d) (pd : p∣d)
    (pv : p∣((cyclotomic d ℤ).eval 2).natAbs) :
    (((cyclotomic d ℤ).eval 2).natAbs).factorization p ≤ 1 ∧
    (∀ w : ℕ, w.Prime → w∣d → w≠p → w<p) := by
  have : Fact p.Prime := ⟨hp⟩
  have non : p≠2 := by
    intro eq
    subst p
    have vv := pv.trans (raw_dvd hd)
    have even := dvd_pow_self 2 hd.ne'
    have one : 1≤2^d := Nat.one_le_two_pow
    omega
  have e := characteristic_order hd hp pv
  have ord : ordCompl[p] d∣p-1 := by
    rw [e]
    apply ZMod.orderOf_dvd_card_sub_one
    exact (CharP.cast_eq_zero_iff _ _ _).not.mpr (fun h => non ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  refine ⟨?_,fun w hw wd hwp => ?_⟩
  · let k := d/p
    have mult : k*p=d := Nat.div_mul_cancel pd
    have kp : 0<k := Nat.div_pos (Nat.le_of_dvd hd pd) hp.pos
    have sm : k<d := mult ▸ lt_mul_of_one_lt_right kp hp.one_lt
    have kdiv : k∣d := ⟨p,mult.symm⟩
    have ordk : orderOf (2:ZMod p) ∣ k := by
      rw [←e,←Nat.ordCompl_div_of_dvd hp pd]
      exact Nat.ordCompl_dvd _ _
    let a := 2^k
    have ap : 1<a := one_lt_pow₀ (by decide) kp.ne'
    have av : p∣a-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_sub ap.le,Nat.cast_one,sub_eq_zero]; simpa [a] using orderOf_dvd_iff_pow_eq_one.mp ordk)
    have an : ¬p∣a := fun h => non ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    have v := padicValNat.pow_sub_pow (p:=p) (n:=p) (hp.odd_of_ne_two non) ap av an hp.ne_zero
    rw [one_pow,padicValNat_self] at v
    have pr := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ (Nat.mem_properDivisors.mpr ⟨kdiv,sm⟩)
    have v1 := map_dvd (evalRingHom (2:ℤ)) pr
    simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at v1
    have eqa : ((a-1:ℕ):ℤ)=2^k-1 := by rw [Nat.cast_sub ap.le]; simp [a]
    have eqb : ((a^p-1:ℕ):ℤ)=2^d-1 := by rw [Nat.cast_sub (one_le_pow₀ ap.le)]; simp [a,←pow_mul,mult]
    rw [←eqa,←eqb] at v1
    have v2 := Int.natAbs_dvd_natAbs.mpr v1
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at v2
    have vpos := sub_one_lt_natAbs_cyclotomic_eval (q:=2) (n:=d)
      (by have := Nat.le_of_dvd hd pd; have := hp.two_le; omega) (by decide)
    change 2-1 < ((cyclotomic d ℤ).eval 2).natAbs at vpos
    have vn : ((cyclotomic d ℤ).eval 2).natAbs≠0 := by omega
    have na : a-1≠0 := by omega
    have nb : a^p-1≠0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ ap hp.ne_zero)
    have bound := (Nat.factorization_le_iff_dvd (mul_ne_zero na vn) nb).mpr v2 p
    rw [Nat.factorization_mul na vn,Finsupp.add_apply,Nat.factorization_def (a-1) hp,
      Nat.factorization_def (a^p-1) hp,v] at bound
    omega
  · have cop : ¬p∣w := fun h => hwp ((Nat.prime_dvd_prime_iff_eq hp hw).mp h).symm
    have wd' := Nat.dvd_ordCompl_of_dvd_not_dvd (p:=p) wd cop
    have := Nat.le_of_dvd (by have := hp.two_le; omega : 0<p-1) (wd'.trans ord)
    omega

private theorem growth {p k : ℕ} (hp : 3≤p) (hk : 0<k) (h : p=3 → 2≤k) :
    (p:ℝ)*3^k < (2^p-1:ℝ)^k := by
  by_cases e : p=3
  · subst p
    obtain ⟨z,ez⟩ := Nat.exists_eq_add_of_le (h rfl)
    rw [ez,pow_add,pow_add]
    norm_num
    nlinarith [show (3:ℝ)^z ≤ 7^z from pow_le_pow_left₀ (by norm_num) (by norm_num) z, pow_pos (by norm_num : (0:ℝ)<3) z]
  · have grow (n : ℕ) (hn : 4≤n) : 3*n+1 < 2^n := by
      induction n,hn using Nat.le_induction with
      | base => decide
      | succ n hn ih => rw [pow_succ]; omega
    have tup : 3*p+1<2^p := grow p (by omega)
    have rt : 3*(p:ℝ)+1<2^p := by exact_mod_cast tup
    have key : 3*(p:ℝ)<2^p-1 := by linarith
    have ps : (3:ℝ)≤2^p-1 := by
      have pr : (3:ℝ)≤p := by exact_mod_cast hp
      linarith
    obtain ⟨z,ez⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [ez,pow_succ,pow_succ]
    have z0 : 0<(3:ℝ)^z := by positivity
    have zz := mul_lt_mul_of_pos_left key z0
    have mm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) ps z) (by linarith : 0≤(2:ℝ)^p-1)
    linarith

private theorem index_factor_large {d p : ℕ} (hd : 1<d) (exc : d≠6) (hp : p.Prime)
    (pd : p∣d) (pv : p∣((cyclotomic d ℤ).eval 2).natAbs) : p < ((cyclotomic d ℤ).eval 2).natAbs := by
  let m := d/p
  have mp : 0 < m := Nat.div_pos (Nat.le_of_dvd hd.le pd) hp.pos
  have em : m*p=d := Nat.div_mul_cancel pd
  have np : p≠2 := by
    intro eq
    subst p
    have vv := pv.trans (raw_dvd hd.le)
    have even := dvd_pow_self 2 hd.ne_zero
    have one : 1≤2^d := Nat.one_le_two_pow
    omega
  have p3 : 3≤p := by have := hp.two_le; omega
  have pt : 0 < m.totient := Nat.totient_pos.mpr mp
  have low := sub_one_pow_totient_le_cyclotomic_eval (q:=(2:ℝ)^p) (one_lt_pow₀ (by norm_num) hp.ne_zero) m
  by_contra! le
  have uz : (cyclotomic d ℤ).eval 2 ≤ (p:ℤ) := by
    have absZ : (cyclotomic d ℤ).eval 2≤(((cyclotomic d ℤ).eval 2).natAbs:ℤ) := by
      rw [Int.natCast_natAbs]; exact le_abs_self _
    exact absZ.trans (by exact_mod_cast le)
  have upper : (cyclotomic d ℝ).eval 2 ≤ (p:ℝ) := by
    have hc := cyclotomic.eval_apply (2:ℤ) d (Int.castRingHom ℝ)
    norm_num at hc
    rw [hc]
    exact_mod_cast uz
  by_cases mulp : p∣m
  · have jump := congrArg (Polynomial.eval (2:ℝ)) (cyclotomic_expand_eq_cyclotomic hp mulp ℝ)
    rw [expand_eval,em] at jump
    have x : p < 2^p-1 := by
      have grow (n : ℕ) (hn : 2≤n) : n+1 < 2^n := by
        induction n,hn using Nat.le_induction with
        | base => decide
        | succ n hn ih => rw [pow_succ]; omega
      have := grow p hp.two_le
      omega
    have xx : (p:ℝ)+1<2^p := by exact_mod_cast (show p+1<2^p by omega)
    have ww : 1≤(2:ℝ)^p-1 := by have := (show (3:ℝ)≤p by exact_mod_cast p3); linarith
    have w := le_self_pow₀ ww pt.ne'
    linarith
  · have jump := congrArg (Polynomial.eval (2:ℝ)) (cyclotomic_expand_eq_cyclotomic_mul hp mulp ℝ)
    rw [expand_eval,eval_mul,em] at jump
    have g := growth p3 pt (fun eq => by
      subst p
      have large : 3 ≤ m := by
        by_contra! h
        have cases : m=1 ∨ m=2 := by omega
        rcases cases with h1|h2
        · have ed : d=3 := by omega
          have w := pv.trans (raw_dvd hd.le)
          rw [ed] at w
          norm_num at w
        · omega
      by_contra! h
      have := Nat.le_of_dvd (by decide : 0<2) (Nat.dvd_two_of_totient_le_one mp (by omega))
      omega)
    have hat := cyclotomic_eval_le_add_one_pow_totient (q:=(2:ℝ)) (by norm_num) m
    norm_num only [Nat.reduceAdd,show (2:ℝ)+1=3 by norm_num] at hat
    have hz := (cyclotomic_pos' m (by norm_num : (1:ℝ)<2)).le
    have hb := mul_le_mul upper hat hz (Nat.cast_nonneg p : (0:ℝ)≤p)
    linarith

private theorem primitive_at {d : ℕ} (hd : 1<d) (exc : d≠6) :
    ∃ p : ℕ, p.Prime ∧ orderOf (2:ZMod p)=d := by
  let V := ((cyclotomic d ℤ).eval 2).natAbs
  have vb : 1<V := by simpa [V] using sub_one_lt_natAbs_cyclotomic_eval (q:=2) hd (by decide)
  by_contra! none
  have bad (p) (hp : p.Prime) (dv : p∣V) : p∣d := by
    by_contra missing
    apply none p hp
    have ord := characteristic_order hd.le hp dv
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd d hp).mpr (Or.inr missing)] at ord
    exact ord.symm
  obtain ⟨p,hp,pv⟩ := Nat.exists_prime_and_dvd vb.ne'
  have pd := bad p hp pv
  obtain ⟨simple,largest⟩ := odd_exception hp hd.le pd pv
  have only (q : ℕ) (hq : q.Prime) (qv : q∣V) : q=p := by
    by_contra ne
    have qd := bad q hq qv
    have lhs := largest q hq qd ne
    have rhs := (odd_exception hq hd.le qd qv).2 p hp pd (Ne.symm ne)
    omega
  have small : V∣p := by
    apply (Nat.factorization_le_iff_dvd vb.ne_zero hp.ne_zero).mp
    intro q
    by_cases h : q.Prime ∧ q∣V
    · rw [only q h.1 h.2,hp.factorization_self]; exact simple
    · by_cases hq : q.Prime
      · rw [Nat.factorization_eq_zero_of_not_dvd (fun dd => h ⟨hq,dd⟩)]; exact Nat.zero_le _
      · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  exact (not_lt_of_ge (Nat.le_of_dvd hp.pos small)) (index_factor_large hd exc hp pd pv)

/-- At most one missing nontrivial index can occur, for the exceptional index six. -/
theorem counted_orders {u : ℕ} (hu : 0<u) :
    u.divisors.card ≤ (2^u-1).primeFactors.card+1+(if 6∣u then 1 else 0) := by
  classical
  let O := fun q : ℕ => orderOf (2:ZMod q)
  have sub : (u.divisors.erase 1).erase 6 ⊆ (2^u-1).primeFactors.image O := by
    intro d hd
    obtain ⟨e6,hm⟩ := mem_erase.mp hd
    obtain ⟨e1,dm⟩ := mem_erase.mp hm
    have pd := Nat.pos_of_mem_divisors dm
    have du := Nat.dvd_of_mem_divisors dm
    obtain ⟨p,hp,ord⟩ := primitive_at (by omega) e6
    have dd : orderOf (2:ZMod p)∣u := ord ▸ du
    have dv : p∣2^u-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_sub Nat.one_le_two_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
        orderOf_dvd_iff_pow_eq_one.mp dd,sub_self])
    exact mem_image.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,dv,Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) hu.ne')⟩,ord⟩
  have sizes := (card_le_card sub).trans card_image_le
  have first := card_erase_add_one (a:=1) (s:=u.divisors) (Nat.mem_divisors.mpr ⟨one_dvd _,hu.ne'⟩)
  by_cases six : 6∣u
  · have h6 : 6∈u.divisors.erase 1 := mem_erase.mpr ⟨by decide,Nat.mem_divisors.mpr ⟨six,hu.ne'⟩⟩
    have sec := card_erase_add_one h6
    simp only [if_pos six]
    omega
  · have h6 : 6∉u.divisors.erase 1 := fun h => six (Nat.dvd_of_mem_divisors (mem_of_mem_erase h))
    rw [erase_eq_of_notMem h6] at sizes
    simp only [if_neg six,Nat.add_zero]
    omega

/-- The forbidden fourth and eighteenth periods round the exceptional divisor bound down, since τ(6k)=4τ(k) on that class. -/
theorem sharp_index {u : ℕ} (hu : 0<u) (h4 : ¬4∣u) (h18 : ¬18∣u)
    (count : (2^u-1).primeFactors.card≤9) :
    u.divisors.card≤10 ∧ (6∣u → u.divisors.card≤8 ∧ (u=6 ∨ ∃ p : ℕ, p.Prime ∧ u=6*p)) := by
  have bound := counted_orders hu
  by_cases six : 6∣u
  · rw [if_pos six] at bound
    obtain ⟨k,ek⟩ := six
    have kp : 0<k := by omega
    have cop : (6:ℕ).Coprime k := by
      change (2*3).Coprime k
      exact Nat.coprime_mul_iff_left.mpr ⟨Nat.prime_two.coprime_iff_not_dvd.mpr (by omega),
        Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)⟩
    have cards := cop.card_divisors_mul
    rw [←ek,show (6:ℕ).divisors.card=4 by decide] at cards
    refine ⟨by omega,fun _ => ⟨by omega,?_⟩⟩
    by_cases one : k=1
    · left; omega
    · right
      have p := Nat.minFac_prime one
      by_cases eq : k.minFac=k
      · exact ⟨k,eq ▸ p,ek⟩
      exfalso
      have sub : ({1,k.minFac,k} : Finset ℕ) ⊆ k.divisors := by
        intro j hj
        simp only [mem_insert,mem_singleton] at hj
        rcases hj with e|e|e
        · exact e ▸ Nat.mem_divisors.mpr ⟨one_dvd _,kp.ne'⟩
        · exact e ▸ Nat.mem_divisors.mpr ⟨Nat.minFac_dvd k,kp.ne'⟩
        · subst j; exact Nat.mem_divisors.mpr ⟨dvd_refl _,kp.ne'⟩
      have h3 : ({1,k.minFac,k} : Finset ℕ).card=3 := by simp [Ne.symm one,eq,Ne.symm p.ne_one]
      have := card_le_card sub
      omega
  · rw [if_neg six] at bound
    exact ⟨by omega,fun h => (six h).elim⟩

end PrimitiveDivisors

namespace Reconstruction
open Finset SuccessorLedger SourceComponents
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1
  (canonical_support sources_in_support)

private theorem support_pr :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  ∀ {x : ℕ} (hx : 0<x) {q : ℕ} (hq : q∈support x),
  q.Prime ∧ 3<q := by
  intro support x hx q hq
  have h := (canonical_support x hx).1 q hq
  exact ⟨h.1,h.2.1⟩

theorem pair_isolated {fixed : ℕ} :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  let cost (x : ℕ) := (ledger x).factorization 3
  let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
  let isolated (x : ℕ) : Prop :=
    Disjoint (support x) (support fixed) ∧ cost x+cost fixed≤764 ∧ simple x ∧ simple fixed
  let pair (x y : ℕ) : Prop :=
    Disjoint (support x) (support y) ∧ Disjoint (support x) (support fixed) ∧
    Disjoint (support y) (support fixed) ∧ cost x+cost y+cost fixed≤764 ∧
    simple x ∧ simple y ∧ simple fixed
  ∀ {x y : ℕ} (hx : 0<x) (hy : 0<y),
  pair x y ↔ isolated (x*y) := by
  intro support ledger cost simple isolated pair x y hx hy
  classical
  constructor
  · rintro ⟨dj,dx,dy,budget,sx,sy,sf⟩
    let A := support x
    let B := support y
    have ex := exact_component hx sx
    have ey := exact_component hy sy
    change x*(∏q∈A,(q+1))=2^(ledger x).factorization 2*3^cost x*(∏q∈A,q) at ex
    change y*(∏q∈B,(q+1))=2^(ledger y).factorization 2*3^cost y*(∏q∈B,q) at ey
    have primes (q) (hq : q∈A∪B) : q.Prime ∧ 3<q := by
      exact (Finset.mem_union.mp hq).elim (support_pr hx) (support_pr hy)
    apply isolated_of_balance (fixed:=fixed) (S:=A∪B) (k:=(ledger x).factorization 2+(ledger y).factorization 2)
      (b:=cost x+cost y) (Nat.mul_pos hx hy) primes (Finset.disjoint_union_left.mpr ⟨dx,dy⟩) sf budget
    rw [Finset.prod_union dj,Finset.prod_union dj,pow_add,pow_add]
    calc
      _ = (x*(∏q∈A,(q+1)))*(y*(∏q∈B,(q+1))) := by ring
      _ = _ := by rw [ex,ey]; ring
  · rintro ⟨dj,budget,sxy,sf⟩
    exact pair_of_balance hx hy (fun _ hq => support_pr (Nat.mul_pos hx hy) hq) dj sf budget
      (exact_component (Nat.mul_pos hx hy) sxy)

private theorem support_congr :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  ∀ {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (same : ∀ r : ℕ, r.Prime → 3<r → (r∣x ↔ r∣y)),
  support x=support y := by
  intro support x y hx hy same
  obtain ⟨_,rx,ex,lx⟩ := canonical_support x hx
  obtain ⟨_,ry,ey,ly⟩ := canonical_support y hy
  apply Finset.Subset.antisymm
  · apply lx _ _ ey
    intro r hr h3
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hr
    exact ry r (Nat.mem_primeFactors.mpr ⟨pr,(same r pr h3).mp dv,hy.ne'⟩) h3
  · apply ly _ _ ex
    intro r hr h3
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hr
    exact rx r (Nat.mem_primeFactors.mpr ⟨pr,(same r pr h3).mpr dv,hx.ne'⟩) h3

private theorem isolated_root {fixed : ℕ} :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  let cost (x : ℕ) := (ledger x).factorization 3
  let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
  let isolated (x : ℕ) : Prop :=
    Disjoint (support x) (support fixed) ∧ cost x+cost fixed≤764 ∧ simple x ∧ simple fixed
  ∀ {D P X k : ℕ} (hp : P.Prime) (p3 : 3<P)
    (hx : 0<X) (small : X<P) (off : P∉support fixed)
    (supp : support D=insert P (support X)) (de : ledger D=(2^k*P)*ledger X),
  isolated D ↔ isolated X := by
  intro support ledger cost simple isolated D P X k hp p3 hx small off supp de
  classical
  obtain ⟨pr,root,edge,_⟩ := canonical_support X hx
  have noP : P∉support X := fun h => (not_le.mpr small) (pr P h).2.2
  have noPd : ¬P∣ledger X := fun h => noP (sources_in_support root edge hx.ne' hp p3 h)
  have nz : ledger X≠0 := mul_ne_zero hx.ne' (Finset.prod_ne_zero_iff.mpr
    (fun q _ => Nat.succ_ne_zero q))
  have value {r : ℕ} (hr : r.Prime) (r2 : r≠2) :
      (ledger D).factorization r=(if r=P then 1 else 0)+(ledger X).factorization r := by
    have no : ¬ r∣2^k := fun h =>
      r2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    rw [de,Nat.factorization_mul (mul_ne_zero (by positivity) hp.ne_zero) nz,Finsupp.add_apply,
      Nat.factorization_mul (by positivity) hp.ne_zero,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd no,zero_add]
    by_cases eq : r=P
    · rw [eq,hp.factorization_self,if_pos rfl]
    · rw [Nat.factorization_eq_zero_of_not_dvd (n:=P)
        (fun h => eq ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)),if_neg eq]
  have costs : cost D=cost X := by
    have h := value Nat.prime_three (by decide)
    simpa only [if_neg (show 3≠P by omega),zero_add] using h
  have single : simple D ↔ simple X := by
    constructor
    · intro sd r hr
      have vp := value (pr r hr).1 (by have := (pr r hr).2.1; omega)
      have ne : r≠P := fun e => noP (e ▸ hr)
      rw [if_neg ne,zero_add] at vp
      rw [←vp]
      exact sd r (supp ▸ Finset.mem_insert_of_mem hr)
    · intro sx r hr
      rw [supp] at hr
      rcases Finset.mem_insert.mp hr with rfl|mem
      · rw [value hp (by omega),if_pos rfl,Nat.factorization_eq_zero_of_not_dvd noPd]
      · have ne : r≠P := fun e => noP (e ▸ mem)
        rw [value (pr r mem).1 (by have := (pr r mem).2.1; omega),if_neg ne,zero_add]
        exact sx r mem
  simp only [isolated,supp,Finset.disjoint_insert_left,off,not_false_eq_true,true_and,costs,single]

private theorem restore {fixed : ℕ} :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  let cost (x : ℕ) := (ledger x).factorization 3
  let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
  let isolated (x : ℕ) : Prop :=
    Disjoint (support x) (support fixed) ∧ cost x+cost fixed≤764 ∧ simple x ∧ simple fixed
  ∀ {D P X k : ℕ} (hp : P.Prime) (p3 : 3<P) (hd : 0<D)
    (hx : 0<X) (small : X<P) (off : P∉support fixed)
    (source : ∀r : ℕ,r.Prime → 3<r → (r∣D ↔ r∣P))
    (desc : ∀r : ℕ,r.Prime → 3<r → (r∣P+1 ↔ r∣X))
    (shift : D*(P+1)=(2^k*P)*X),
  isolated D ↔ isolated X := by
  intro support ledger cost simple isolated D P X k hp p3 hd hx small off source desc shift
  have supp := (support_congr hd hp.pos source).trans (support_root hp p3 hx desc)
  have fresh : P∉support X := fun h => (not_le.mpr small) ((canonical_support X hx).1 P h).2.2
  change support D = insert P (support X) at supp
  apply isolated_root (fixed:=fixed) (k:=k) hp p3 hx small off supp
  change D*(∏q∈support D,(q+1))=(2^k*P)*(X*(∏q∈support X,(q+1)))
  rw [supp,Finset.prod_insert fresh,←mul_assoc,shift,mul_assoc]

theorem fermat_restore {fixed : ℕ} :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  let cost (x : ℕ) := (ledger x).factorization 3
  let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
  let isolated (x : ℕ) : Prop :=
    Disjoint (support x) (support fixed) ∧ cost x+cost fixed≤764 ∧ simple x ∧ simple fixed
  ∀ {F X : ℕ} (hp : F.Prime) (p3 : 3<F) (small : X<F)
    (off : F∉support fixed) (shape : F+1=2*X),
  isolated F ↔ isolated X := by
  intro support ledger cost simple isolated F X hp p3 small off shape
  apply restore (fixed:=fixed) (P:=F) (k:=1) hp p3 hp.pos (by omega) small off (fun _ _ _ => Iff.rfl)
  · intro r pr h3
    rw [shape,pr.dvd_mul]
    have no : ¬r∣2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
    simp [no]
  · rw [shape,pow_one]; ring

theorem wagstaff_restore {fixed : ℕ} :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  let cost (x : ℕ) := (ledger x).factorization 3
  let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
  let isolated (x : ℕ) : Prop :=
    Disjoint (support x) (support fixed) ∧ cost x+cost fixed≤764 ∧ simple x ∧ simple fixed
  ∀ {W Y : ℕ} (hp : W.Prime) (p3 : 3<W) (small : Y<W)
    (off : W∉support fixed) (shape : 3*(W+1)=4*Y),
  isolated (3*W) ↔ isolated Y := by
  intro support ledger cost simple isolated W Y hp p3 small off shape
  apply restore (fixed:=fixed) (P:=W) (k:=2) hp p3 (by positivity) (by omega) small off
  · intro r pr h3
    rw [pr.dvd_mul]
    have no : ¬r∣3 := fun h => by have := Nat.le_of_dvd (by decide : 0<3) h; omega
    simp [no]
  · intro r pr h3
    have n3 : ¬r∣3 := fun h => by have := Nat.le_of_dvd (by decide : 0<3) h; omega
    have n4 : ¬r∣4 := by
      intro h
      have h2 := pr.dvd_of_dvd_pow (n:=2) (m:=2) h
      have := Nat.le_of_dvd (by decide : 0<2) h2
      omega
    calc r∣W+1 ↔ r∣3*(W+1) := by simp [pr.dvd_mul,n3]
         _ ↔ r∣4*Y := by rw [shape]
         _ ↔ r∣Y := by simp [pr.dvd_mul,n4]
  · calc _ = W*(3*(W+1)) := by ring
         _ = _ := by rw [shape]; ring

end Reconstruction

namespace IndexBounds
open Finset SuccessorLedger SourceComponents
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1 (canonical_support reach)

theorem dyadic_divisors {n : ℕ} (hn : n≠0) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn]
  calc 2^n.primeFactors.card = ∏ _q∈n.primeFactors,(2:ℕ) := by simp
       _ ≤ _ := Finset.prod_le_prod' (fun q hq => by
         have hh := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)
         omega)

theorem canonical_divisors :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  let cost (x : ℕ) := (ledger x).factorization 3
  let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
  ∀ {h : ℕ} (oh : Odd h) (s : simple (2^h+1)),
  h.divisors.card ≤ cost (2^h+1) := by
  intro support ledger cost simple h oh s
  have pos : 0<2^h+1 := by positivity
  have eq := exact_component pos s
  have pr := (canonical_support (2^h+1) pos).1
  exact CyclotomicLayers.divisor_budget oh (fun q hq => ⟨(pr q hq).1,(pr q hq).2.1⟩) eq

theorem prime_data :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  ∀ {X : ℕ} (px : X.Prime) (xp : 3<X),
  X∈support X := by
  intro support X px xp
  exact (canonical_support X px.pos).2.1 X (Nat.mem_primeFactors.mpr ⟨px,dvd_rfl,px.ne_zero⟩) xp

end IndexBounds

open Finset SuccessorLedger SourceComponents IndexBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1 (canonical_support reach)

/-- The Mersenne exponent is divisible by three. Its two explicit cubic
factors have disjoint successor supports and independently bounded costs. -/
def H1 : Prop :=
  let fixed : ℕ := 3^764+1
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  let cost (x : ℕ) := (ledger x).factorization 3
  let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
  let pair (x y : ℕ) : Prop :=
    Disjoint (support x) (support y) ∧ Disjoint (support x) (support fixed) ∧
    Disjoint (support y) (support fixed) ∧ cost x+cost y+cost fixed≤764 ∧
    simple x ∧ simple y ∧ simple fixed
  let periods : Finset ℕ := {4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}
  let m (t : ℕ) := 2^(t+3)-1
  let fermat (t : ℕ) := 2^(2^(t+3))+1
  let indexConditions (t : ℕ) : Prop :=
    (fermat t).Prime ∧ (∀ k∈periods, ¬k∣t+3) ∧ fermat t∉support fixed ∧
    2≤cost fixed ∧ (m t).divisors.card+cost fixed≤764 ∧
    (t+3).divisors.card≤10 ∧
    (6∣t+3 → (t+3).divisors.card≤8 ∧ (t+3=6 ∨ ∃ p : ℕ, p.Prime ∧ t+3=6*p)) ∧
    (t+3).primeFactorsList.length≤(m t).primeFactors.card ∧ (m t).primeFactors.card≤9 ∧
    (((t+3).Prime ∧ (m t).Prime) ∨ 2≤(m t).primeFactors.card)
  ∃ T : ℕ, ∀ t d y : ℕ, indexConditions t → m t=3*d → Odd d → 3≤d →
    (2^d+1)*y=2^(m t)+1 → y+2^d=2^(2*d)+1 → 1<y →
    pair (2^d+1) y → d.divisors.card≤cost (2^d+1) →
    (m t).divisors.card≤d.divisors.card+cost y → t≤T

/-- A prime Wagstaff quotient permits a second descent. The new exponent
is two less than the Mersenne exponent, and its full divisor count is charged. -/
def H2 : Prop :=
  let fixed : ℕ := 3^764+1
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  let cost (x : ℕ) := (ledger x).factorization 3
  let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
  let isolated (x : ℕ) : Prop :=
    Disjoint (support x) (support fixed) ∧ cost x+cost fixed≤764 ∧ simple x ∧ simple fixed
  let periods : Finset ℕ := {4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}
  let m (t : ℕ) := 2^(t+3)-1
  let fermat (t : ℕ) := 2^(2^(t+3))+1
  let indexConditions (t : ℕ) : Prop :=
    (fermat t).Prime ∧ (∀ k∈periods, ¬k∣t+3) ∧ fermat t∉support fixed ∧
    2≤cost fixed ∧ (m t).divisors.card+cost fixed≤764 ∧
    (t+3).divisors.card≤10 ∧
    (6∣t+3 → (t+3).divisors.card≤8 ∧ (t+3=6 ∨ ∃ p : ℕ, p.Prime ∧ t+3=6*p)) ∧
    (t+3).primeFactorsList.length≤(m t).primeFactors.card ∧ (m t).primeFactors.card≤9 ∧
    (((t+3).Prime ∧ (m t).Prime) ∨ 2≤(m t).primeFactors.card)
  ∃ T : ℕ, ∀ t W : ℕ, indexConditions t → ¬3∣m t → 3*W=2^(m t)+1 →
    W.Prime → (t+3).Prime → (m t).Prime → W∉support fixed → isolated (2^(m t-2)+1) →
    (m t-2).divisors.card≤cost (2^(m t-2)+1) → t≤T

/-- With composite Wagstaff quotient and a nonternary index, its least
prime factor and its complementary factor give two nonempty disjoint supports. -/
def H3 : Prop :=
  let fixed : ℕ := 3^764+1
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  let cost (x : ℕ) := (ledger x).factorization 3
  let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
  let pair (x y : ℕ) : Prop :=
    Disjoint (support x) (support y) ∧ Disjoint (support x) (support fixed) ∧
    Disjoint (support y) (support fixed) ∧ cost x+cost y+cost fixed≤764 ∧
    simple x ∧ simple y ∧ simple fixed
  let periods : Finset ℕ := {4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}
  let m (t : ℕ) := 2^(t+3)-1
  let fermat (t : ℕ) := 2^(2^(t+3))+1
  let indexConditions (t : ℕ) : Prop :=
    (fermat t).Prime ∧ (∀ k∈periods, ¬k∣t+3) ∧ fermat t∉support fixed ∧
    2≤cost fixed ∧ (m t).divisors.card+cost fixed≤764 ∧
    (t+3).divisors.card≤10 ∧
    (6∣t+3 → (t+3).divisors.card≤8 ∧ (t+3=6 ∨ ∃ p : ℕ, p.Prime ∧ t+3=6*p)) ∧
    (t+3).primeFactorsList.length≤(m t).primeFactors.card ∧ (m t).primeFactors.card≤9 ∧
    (((t+3).Prime ∧ (m t).Prime) ∨ 2≤(m t).primeFactors.card)
  ∃ T : ℕ, ∀ t W f g : ℕ, indexConditions t → ¬3∣m t → 3*W=2^(m t)+1 →
    f=W.minFac → f.Prime → 3<f → 1<g → f*g=W →
    pair f (3*g) → (m t).divisors.card≤1+cost (3*g) → (∃ r∈support (3*g), r.Prime ∧ r∣g ∧ r≠f) → t≤T

/-- Classify the variable seed over any companion whose ordinary-prime ledger
needs two powers of three. Keeping the companion symbolic avoids constructing
the fixed integer's finite powerset in arithmetic tactics. -/
theorem classify (fixed : ℕ) :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  let cost (x : ℕ) := (ledger x).factorization 3
  let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
  let isolated (x : ℕ) : Prop :=
    Disjoint (support x) (support fixed) ∧ cost x+cost fixed≤764 ∧ simple x ∧ simple fixed
  let pair (x y : ℕ) : Prop :=
    Disjoint (support x) (support y) ∧ Disjoint (support x) (support fixed) ∧
    Disjoint (support y) (support fixed) ∧ cost x+cost y+cost fixed≤764 ∧
    simple x ∧ simple y ∧ simple fixed
  let periods : Finset ℕ := {4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}
  let m (t : ℕ) := 2^(t+3)-1
  let fermat (t : ℕ) := 2^(2^(t+3))+1
  let indexConditions (t : ℕ) : Prop :=
    (fermat t).Prime ∧ (∀ k∈periods, ¬k∣t+3) ∧ fermat t∉support fixed ∧
    2≤cost fixed ∧ (m t).divisors.card+cost fixed≤764 ∧
    (t+3).divisors.card≤10 ∧
    (6∣t+3 → (t+3).divisors.card≤8 ∧ (t+3=6 ∨ ∃ p : ℕ, p.Prime ∧ t+3=6*p)) ∧
    (t+3).primeFactorsList.length≤(m t).primeFactors.card ∧ (m t).primeFactors.card≤9 ∧
    (((t+3).Prime ∧ (m t).Prime) ∨ 2≤(m t).primeFactors.card)
  (simple fixed → 2≤cost fixed) →
  (∃ T : ℕ, ∀ t d y : ℕ, indexConditions t → m t=3*d → Odd d → 3≤d →
    (2^d+1)*y=2^(m t)+1 → y+2^d=2^(2*d)+1 → 1<y →
    pair (2^d+1) y → d.divisors.card≤cost (2^d+1) →
    (m t).divisors.card≤d.divisors.card+cost y → t≤T) →
  (∃ T : ℕ, ∀ t W : ℕ, indexConditions t → ¬3∣m t → 3*W=2^(m t)+1 →
    W.Prime → (t+3).Prime → (m t).Prime → W∉support fixed → isolated (2^(m t-2)+1) →
    (m t-2).divisors.card≤cost (2^(m t-2)+1) → t≤T) →
  (∃ T : ℕ, ∀ t W f g : ℕ, indexConditions t → ¬3∣m t → 3*W=2^(m t)+1 →
    f=W.minFac → f.Prime → 3<f → 1<g → f*g=W →
    pair f (3*g) → (m t).divisors.card≤1+cost (3*g) → (∃ r∈support (3*g), r.Prime ∧ r∣g ∧ r≠f) → t≤T) →
  ∃ T : ℕ, ∀ t : ℕ, (fermat t).Prime → (∀k∈periods,¬k∣t+3) →
    Disjoint (support (fermat t)) (support fixed) → cost (fermat t)+cost fixed≤764 →
    simple (fermat t) → simple fixed → t≤T := by
  intro support ledger cost simple isolated pair periods m fermat indexConditions fixedCost
  classical
  rintro ⟨T1,h1⟩ ⟨T2,h2⟩ ⟨T3,h3⟩
  refine ⟨max T1 (max T2 T3),?_⟩
  intro t
  intro prime old dj budget ordinary fixedOrd
  let M := m t
  let F := fermat t
  obtain ⟨m7,om,source,f3⟩ := level_numbers t
  change 7 ≤ M at m7
  change Odd M at om
  change F+1=2*(2^M+1) at source
  change 3<F at f3
  have positive : 0<2^M+1 := by positivity
  let S := (support F).erase F
  have fm := prime_data prime f3
  have outside := Finset.disjoint_left.mp dj fm
  have remain : Disjoint S (support fixed) := dj.mono_left (Finset.erase_subset F (support F))
  obtain ⟨k,bal⟩ := strip_fermat source prime f3 ordinary
  change (2^M+1)*(∏q∈S,(q+1))=2^k*3^(cost F)*(∏q∈S,q) at bal
  obtain ⟨orig,_,edge,_⟩ := canonical_support F prime.pos
  have pr : ∀q∈S,q.Prime ∧ 3<q := fun q hq =>
    ⟨(orig q (Finset.mem_of_mem_erase hq)).1,(orig q (Finset.mem_of_mem_erase hq)).2.1⟩
  have c2 := fixedCost fixedOrd
  change 2≤cost fixed at c2
  have cap := CyclotomicLayers.divisor_budget om pr bal
  have pairs := dyadic_divisors (n:=M) (by omega)
  have count : M.primeFactors.card≤9 := by
    by_contra! more
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤M.primeFactors.card)
    change 1024 ≤ 2^M.primeFactors.card at this
    change cost F+cost fixed≤764 at budget
    omega
  have sharp := PrimitiveDivisors.sharp_index (by omega : 0<t+3) (old 4 (by decide))
    (old 18 (by decide)) count
  have restriction : indexConditions t := ⟨prime,old,outside,c2,by
    change M.divisors.card+cost fixed≤764
    change cost F+cost fixed≤764 at budget
    omega,sharp.1,sharp.2,MersenneIndex.index_budget (t+3) (by omega),count,MersenneIndex.mersenne_dichotomy (by omega : 2≤t+3)⟩
  by_cases tri : 3∣M
  · obtain ⟨d,y,idx,od,ds,yp,xy,yq⟩ := cubic_factors om m7 tri
    have joint := pair_of_balance (fixed:=fixed) (by positivity : 0<2^d+1) (by omega : 0<y) pr remain fixedOrd budget
      (by rwa [xy] : (2^d+1)*y*(∏q∈S,(q+1))=2^k*3^(cost F)*(∏q∈S,q))
    exact (h1 t d y restriction idx od ds xy yq yp joint
      (canonical_divisors od joint.2.2.2.2.1) (CyclotomicLayers.cubic_divisor_budget om idx (by omega) xy joint.2.2.2.2.2.1)).trans (le_max_left _ _)
  obtain ⟨W,ew⟩ := div_three om
  have seed := ew.symm
  have grow : 128≤2^M := Nat.pow_le_pow_right (by decide : 0<2) m7
  have wbig : 3<W := by omega
  by_cases pw : W.Prime
  · have wm : W∈support F := by
      apply reach edge fm pw wbig
      rw [source,ew]
      exact (dvd_mul_left W 3).mul_left 2
    have wf : W≠F := by omega
    have ws : W∈S := Finset.mem_erase.mpr ⟨wf,wm⟩
    obtain ⟨l,_,removed⟩ := peel_wagstaff (by omega : 2 ≤ M) seed ws pw bal pr
    have sub : Disjoint (S.erase W) (support fixed) := remain.mono_left (Finset.erase_subset W S)
    have side := isolated_of_balance (fixed:=fixed) (by positivity : 0<2^(M-2)+1)
      (fun q hq => pr q (Finset.mem_of_mem_erase hq)) sub fixedOrd budget removed
    have reducedOdd : Odd (M-2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp om;omega)
    have indices := CyclotomicLayers.prime_wagstaff_indices om (by omega) (show M=2^(t+3)-1 from rfl) seed pw
    exact (h2 t W restriction tri seed pw indices.1 indices.2 (Finset.disjoint_left.mp dj wm) side
      (canonical_divisors reducedOdd side.2.2.1)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · let f := W.minFac
    have pf : f.Prime := Nat.minFac_prime (by omega)
    have low := pf.two_le
    have proper : f<W := (Nat.not_prime_iff_minFac_lt (by omega)).mp pw
    obtain ⟨g,wg⟩ : f∣W := Nat.minFac_dvd W
    have posg : 1<g := by
      by_contra! small
      have := Nat.mul_le_mul_left f small
      omega
    have w3 := wagstaff_no_three om tri seed
    have w2 : ¬2∣W := by
      have even : Even (2^M) := (by decide : Even 2).pow_of_ne_zero (by omega)
      obtain ⟨i,hi⟩ := even
      omega
    have bigF : 3<f := by
      have f2 : f≠2 := fun e => w2 (e ▸ (show f∣W from ⟨g,wg⟩))
      have f3' : f≠3 := fun e => w3 (e ▸ (show f∣W from ⟨g,wg⟩))
      omega
    have product : f*(3*g)=2^M+1 := by rw [ew,wg];ring
    have group := pair_of_balance pf.pos (by omega : 0<3*g) pr remain fixedOrd budget
      (by rwa [product] : f*(3*g)*(∏q∈S,(q+1)) = 2^k*3^(cost F)*(∏q∈S,q))
    obtain ⟨r,rp,rg⟩ := Nat.exists_prime_and_dvd (by omega : g≠1)
    have rw' : r∣W := wg ▸ rg.mul_left f
    have r2 : r≠2 := fun e => w2 (e ▸ rw')
    have r3 : r≠3 := fun e => w3 (e ▸ rw')
    have r4 : 3<r := by have := rp.two_le;omega
    have rm : r∈support (3*g) := (canonical_support _ (by omega : 0<3*g)).2.1 r
      (Nat.mem_primeFactors.mpr ⟨rp,rg.mul_left 3,by omega⟩) r4
    have different : r≠f := by
      rintro rfl
      exact (Finset.disjoint_left.mp group.1 (prime_data pf bigF)) rm
    exact (h3 t W f g restriction tri seed rfl pf bigF posg wg.symm group
      (CyclotomicLayers.composite_divisor_budget om pf (by omega) product group.2.2.2.2.2.1) ⟨r,rm,rp,rg,different⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))

open Reconstruction

/-- The reverse implication restores the removed roots with the same bound in
all three cases. -/
private theorem restore_cases (fixed : ℕ) :
  let support (D : ℕ) : Finset ℕ :=
    let U := (Icc 4 D).filter Nat.Prime
    U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
  let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
  let cost (x : ℕ) := (ledger x).factorization 3
  let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
  let isolated (x : ℕ) : Prop :=
    Disjoint (support x) (support fixed) ∧ cost x+cost fixed≤764 ∧ simple x ∧ simple fixed
  let pair (x y : ℕ) : Prop :=
    Disjoint (support x) (support y) ∧ Disjoint (support x) (support fixed) ∧
    Disjoint (support y) (support fixed) ∧ cost x+cost y+cost fixed≤764 ∧
    simple x ∧ simple y ∧ simple fixed
  let periods : Finset ℕ := {4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}
  let m (t : ℕ) := 2^(t+3)-1
  let fermat (t : ℕ) := 2^(2^(t+3))+1
  let indexConditions (t : ℕ) : Prop :=
    (fermat t).Prime ∧ (∀ k∈periods, ¬k∣t+3) ∧ fermat t∉support fixed ∧
    2≤cost fixed ∧ (m t).divisors.card+cost fixed≤764 ∧
    (t+3).divisors.card≤10 ∧
    (6∣t+3 → (t+3).divisors.card≤8 ∧ (t+3=6 ∨ ∃ p : ℕ, p.Prime ∧ t+3=6*p)) ∧
    (t+3).primeFactorsList.length≤(m t).primeFactors.card ∧ (m t).primeFactors.card≤9 ∧
    (((t+3).Prime ∧ (m t).Prime) ∨ 2≤(m t).primeFactors.card)
  (∃ T : ℕ, ∀ t : ℕ, (fermat t).Prime → (∀k∈periods,¬k∣t+3) →
    Disjoint (support (fermat t)) (support fixed) → cost (fermat t)+cost fixed≤764 →
    simple (fermat t) → simple fixed → t≤T) →
  (∃ T : ℕ, ∀ t d y : ℕ, indexConditions t → m t=3*d → Odd d → 3≤d →
    (2^d+1)*y=2^(m t)+1 → y+2^d=2^(2*d)+1 → 1<y →
    pair (2^d+1) y → d.divisors.card≤cost (2^d+1) →
    (m t).divisors.card≤d.divisors.card+cost y → t≤T) ∧
  (∃ T : ℕ, ∀ t W : ℕ, indexConditions t → ¬3∣m t → 3*W=2^(m t)+1 →
    W.Prime → (t+3).Prime → (m t).Prime → W∉support fixed → isolated (2^(m t-2)+1) →
    (m t-2).divisors.card≤cost (2^(m t-2)+1) → t≤T) ∧
  (∃ T : ℕ, ∀ t W f g : ℕ, indexConditions t → ¬3∣m t → 3*W=2^(m t)+1 →
    f=W.minFac → f.Prime → 3<f → 1<g → f*g=W →
    pair f (3*g) → (m t).divisors.card≤1+cost (3*g) → (∃ r∈support (3*g), r.Prime ∧ r∣g ∧ r≠f) → t≤T) := by
  intro support ledger cost simple isolated pair periods m fermat indexConditions original
  obtain ⟨T,parentBound⟩ := original
  have ht (t : ℕ) (ix : indexConditions t) (seed : isolated (2^(m t)+1)) : t≤T := by
    obtain ⟨_,_,shape,large⟩ := level_numbers t
    change fermat t+1=2*(2^(m t)+1) at shape
    change 3<fermat t at large
    have restore := (fermat_restore (fixed:=fixed) ix.1 large (by omega) ix.2.2.1 shape).mpr seed
    exact parentBound t ix.1 ix.2.1 restore.1 restore.2.1 restore.2.2.1 restore.2.2.2
  refine ⟨⟨T,?_⟩,⟨T,?_⟩,⟨T,?_⟩⟩
  · intro t d y ix _ _ _ seed _ yl joint _ _
    apply ht t ix
    rw [←seed]
    exact (pair_isolated (fixed:=fixed) (by positivity) (by omega)).mp joint
  · intro t W ix _ eq pr _ _ off sub _
    obtain ⟨m7,_,_,_⟩ := level_numbers t
    change 7 ≤ m t at m7
    have power : 2^(m t)=4*2^(m t-2) := by
      calc 2^(m t) = 2^(2+(m t-2)) := congrArg (2^·) (by omega)
           _ = _ := by rw [pow_add]; rfl
    have large : 128≤2^(m t) := Nat.pow_le_pow_right (by decide : 0<2) m7
    have form : 3*(W+1)=4*(2^(m t-2)+1) := by omega
    apply ht t ix
    rw [←eq]
    exact (wagstaff_restore (fixed:=fixed) pr (by omega) (by omega) off form).mpr sub
  · intro t W f g ix _ eq _ pr _ gl prod joint _ _
    have seed : f*(3*g)=2^(m t)+1 := by calc
      f*(3*g) = 3*(f*g) := by ring
      _ = _ := by rw [prod,eq]
    apply ht t ix
    rw [←seed]
    exact (pair_isolated (fixed:=fixed) pr.pos (by omega)).mp joint


/-- Specialize the symbolic estimates to the public statements. -/
private theorem transfer (companion : ℕ) (positive : 0<companion) (divisor : 41∣companion) (quotient : 82*(companion/82)=companion)
    (lower : 2^1209<32*(companion/82)) (upper : 4*(32*(companion/82))<3*2^(1209+1)) :
  (
    let fixed : ℕ := companion
    let support (D : ℕ) : Finset ℕ :=
      let U := (Icc 4 D).filter Nat.Prime
      U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
        (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
    let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
    let cost (x : ℕ) := (ledger x).factorization 3
    let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
    let pair (x y : ℕ) : Prop :=
      Disjoint (support x) (support y) ∧ Disjoint (support x) (support fixed) ∧
      Disjoint (support y) (support fixed) ∧ cost x+cost y+cost fixed≤764 ∧
      simple x ∧ simple y ∧ simple fixed
    let periods : Finset ℕ := {4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}
    let m (t : ℕ) := 2^(t+3)-1
    let fermat (t : ℕ) := 2^(2^(t+3))+1
    let indexConditions (t : ℕ) : Prop :=
      (fermat t).Prime ∧ (∀ k∈periods, ¬k∣t+3) ∧ fermat t∉support fixed ∧
      2≤cost fixed ∧ (m t).divisors.card+cost fixed≤764 ∧
      (t+3).divisors.card≤10 ∧
      (6∣t+3 → (t+3).divisors.card≤8 ∧ (t+3=6 ∨ ∃ p : ℕ, p.Prime ∧ t+3=6*p)) ∧
      (t+3).primeFactorsList.length≤(m t).primeFactors.card ∧ (m t).primeFactors.card≤9 ∧
      (((t+3).Prime ∧ (m t).Prime) ∨ 2≤(m t).primeFactors.card)
    ∃ T : ℕ, ∀ t d y : ℕ, indexConditions t → m t=3*d → Odd d → 3≤d →
      (2^d+1)*y=2^(m t)+1 → y+2^d=2^(2*d)+1 → 1<y →
      pair (2^d+1) y → d.divisors.card≤cost (2^d+1) →
      (m t).divisors.card≤d.divisors.card+cost y → t≤T) →
  (
    let fixed : ℕ := companion
    let support (D : ℕ) : Finset ℕ :=
      let U := (Icc 4 D).filter Nat.Prime
      U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
        (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
    let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
    let cost (x : ℕ) := (ledger x).factorization 3
    let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
    let isolated (x : ℕ) : Prop :=
      Disjoint (support x) (support fixed) ∧ cost x+cost fixed≤764 ∧ simple x ∧ simple fixed
    let periods : Finset ℕ := {4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}
    let m (t : ℕ) := 2^(t+3)-1
    let fermat (t : ℕ) := 2^(2^(t+3))+1
    let indexConditions (t : ℕ) : Prop :=
      (fermat t).Prime ∧ (∀ k∈periods, ¬k∣t+3) ∧ fermat t∉support fixed ∧
      2≤cost fixed ∧ (m t).divisors.card+cost fixed≤764 ∧
      (t+3).divisors.card≤10 ∧
      (6∣t+3 → (t+3).divisors.card≤8 ∧ (t+3=6 ∨ ∃ p : ℕ, p.Prime ∧ t+3=6*p)) ∧
      (t+3).primeFactorsList.length≤(m t).primeFactors.card ∧ (m t).primeFactors.card≤9 ∧
      (((t+3).Prime ∧ (m t).Prime) ∨ 2≤(m t).primeFactors.card)
    ∃ T : ℕ, ∀ t W : ℕ, indexConditions t → ¬3∣m t → 3*W=2^(m t)+1 →
      W.Prime → (t+3).Prime → (m t).Prime → W∉support fixed → isolated (2^(m t-2)+1) →
      (m t-2).divisors.card≤cost (2^(m t-2)+1) → t≤T) →
  (
    let fixed : ℕ := companion
    let support (D : ℕ) : Finset ℕ :=
      let U := (Icc 4 D).filter Nat.Prime
      U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
        (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
    let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
    let cost (x : ℕ) := (ledger x).factorization 3
    let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
    let pair (x y : ℕ) : Prop :=
      Disjoint (support x) (support y) ∧ Disjoint (support x) (support fixed) ∧
      Disjoint (support y) (support fixed) ∧ cost x+cost y+cost fixed≤764 ∧
      simple x ∧ simple y ∧ simple fixed
    let periods : Finset ℕ := {4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}
    let m (t : ℕ) := 2^(t+3)-1
    let fermat (t : ℕ) := 2^(2^(t+3))+1
    let indexConditions (t : ℕ) : Prop :=
      (fermat t).Prime ∧ (∀ k∈periods, ¬k∣t+3) ∧ fermat t∉support fixed ∧
      2≤cost fixed ∧ (m t).divisors.card+cost fixed≤764 ∧
      (t+3).divisors.card≤10 ∧
      (6∣t+3 → (t+3).divisors.card≤8 ∧ (t+3=6 ∨ ∃ p : ℕ, p.Prime ∧ t+3=6*p)) ∧
      (t+3).primeFactorsList.length≤(m t).primeFactors.card ∧ (m t).primeFactors.card≤9 ∧
      (((t+3).Prime ∧ (m t).Prime) ∨ 2≤(m t).primeFactors.card)
    ∃ T : ℕ, ∀ t W f g : ℕ, indexConditions t → ¬3∣m t → 3*W=2^(m t)+1 →
      f=W.minFac → f.Prime → 3<f → 1<g → f*g=W →
      pair f (3*g) → (m t).divisors.card≤1+cost (3*g) → (∃ r∈support (3*g), r.Prime ∧ r∣g ∧ r≠f) → t≤T) →
  (
    let C := fun D : ℕ =>
      let U := (Finset.Icc 4 D).filter Nat.Prime
      U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
        (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
    let B := companion
    let L := fun D : ℕ => D*∏q∈C D,(q+1)
    ∃ T : ℕ, ∀ t : ℕ, let F := 2^(2^(t+3))+1
      F.Prime → (∀ k∈({4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}:Finset ℕ), ¬k∣t+3) →
      Disjoint (C F) (C B) → (L F).factorization 3+(L B).factorization 3≤764 →
      (∀ r∈C F,(L F).factorization r≤1) → (∀ r∈C B,(L B).factorization r≤1) → t≤T) := by
  exact classify companion (TernaryCost.fixed_two_abstract companion positive divisor quotient lower upper)

private theorem restore_bound (companion : ℕ) :
  (
    let C := fun D : ℕ =>
      let U := (Finset.Icc 4 D).filter Nat.Prime
      U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
        (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
    let B := companion
    let L := fun D : ℕ => D*∏q∈C D,(q+1)
    ∃ T : ℕ, ∀ t : ℕ, let F := 2^(2^(t+3))+1
      F.Prime → (∀ k∈({4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}:Finset ℕ), ¬k∣t+3) →
      Disjoint (C F) (C B) → (L F).factorization 3+(L B).factorization 3≤764 →
      (∀ r∈C F,(L F).factorization r≤1) → (∀ r∈C B,(L B).factorization r≤1) → t≤T) →
  (
    let fixed : ℕ := companion
    let support (D : ℕ) : Finset ℕ :=
      let U := (Icc 4 D).filter Nat.Prime
      U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
        (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
    let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
    let cost (x : ℕ) := (ledger x).factorization 3
    let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
    let pair (x y : ℕ) : Prop :=
      Disjoint (support x) (support y) ∧ Disjoint (support x) (support fixed) ∧
      Disjoint (support y) (support fixed) ∧ cost x+cost y+cost fixed≤764 ∧
      simple x ∧ simple y ∧ simple fixed
    let periods : Finset ℕ := {4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}
    let m (t : ℕ) := 2^(t+3)-1
    let fermat (t : ℕ) := 2^(2^(t+3))+1
    let indexConditions (t : ℕ) : Prop :=
      (fermat t).Prime ∧ (∀ k∈periods, ¬k∣t+3) ∧ fermat t∉support fixed ∧
      2≤cost fixed ∧ (m t).divisors.card+cost fixed≤764 ∧
      (t+3).divisors.card≤10 ∧
      (6∣t+3 → (t+3).divisors.card≤8 ∧ (t+3=6 ∨ ∃ p : ℕ, p.Prime ∧ t+3=6*p)) ∧
      (t+3).primeFactorsList.length≤(m t).primeFactors.card ∧ (m t).primeFactors.card≤9 ∧
      (((t+3).Prime ∧ (m t).Prime) ∨ 2≤(m t).primeFactors.card)
    ∃ T : ℕ, ∀ t d y : ℕ, indexConditions t → m t=3*d → Odd d → 3≤d →
      (2^d+1)*y=2^(m t)+1 → y+2^d=2^(2*d)+1 → 1<y →
      pair (2^d+1) y → d.divisors.card≤cost (2^d+1) →
      (m t).divisors.card≤d.divisors.card+cost y → t≤T) ∧
  (
    let fixed : ℕ := companion
    let support (D : ℕ) : Finset ℕ :=
      let U := (Icc 4 D).filter Nat.Prime
      U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
        (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
    let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
    let cost (x : ℕ) := (ledger x).factorization 3
    let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
    let isolated (x : ℕ) : Prop :=
      Disjoint (support x) (support fixed) ∧ cost x+cost fixed≤764 ∧ simple x ∧ simple fixed
    let periods : Finset ℕ := {4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}
    let m (t : ℕ) := 2^(t+3)-1
    let fermat (t : ℕ) := 2^(2^(t+3))+1
    let indexConditions (t : ℕ) : Prop :=
      (fermat t).Prime ∧ (∀ k∈periods, ¬k∣t+3) ∧ fermat t∉support fixed ∧
      2≤cost fixed ∧ (m t).divisors.card+cost fixed≤764 ∧
      (t+3).divisors.card≤10 ∧
      (6∣t+3 → (t+3).divisors.card≤8 ∧ (t+3=6 ∨ ∃ p : ℕ, p.Prime ∧ t+3=6*p)) ∧
      (t+3).primeFactorsList.length≤(m t).primeFactors.card ∧ (m t).primeFactors.card≤9 ∧
      (((t+3).Prime ∧ (m t).Prime) ∨ 2≤(m t).primeFactors.card)
    ∃ T : ℕ, ∀ t W : ℕ, indexConditions t → ¬3∣m t → 3*W=2^(m t)+1 →
      W.Prime → (t+3).Prime → (m t).Prime → W∉support fixed → isolated (2^(m t-2)+1) →
      (m t-2).divisors.card≤cost (2^(m t-2)+1) → t≤T) ∧
  (
    let fixed : ℕ := companion
    let support (D : ℕ) : Finset ℕ :=
      let U := (Icc 4 D).filter Nat.Prime
      U.filter (fun p => ∀ S∈U.powerset, D.primeFactors.filter (3<·) ⊆ S →
        (∀ q∈S,(q+1).primeFactors.filter (3<·) ⊆ S) → p∈S)
    let ledger (D : ℕ) : ℕ := D*(∏q∈support D,(q+1))
    let cost (x : ℕ) := (ledger x).factorization 3
    let simple (x : ℕ) : Prop := ∀p∈support x,(ledger x).factorization p≤1
    let pair (x y : ℕ) : Prop :=
      Disjoint (support x) (support y) ∧ Disjoint (support x) (support fixed) ∧
      Disjoint (support y) (support fixed) ∧ cost x+cost y+cost fixed≤764 ∧
      simple x ∧ simple y ∧ simple fixed
    let periods : Finset ℕ := {4,10,18,22,29,35,42,55,82,94,102,106,114,121,135,138,178,194}
    let m (t : ℕ) := 2^(t+3)-1
    let fermat (t : ℕ) := 2^(2^(t+3))+1
    let indexConditions (t : ℕ) : Prop :=
      (fermat t).Prime ∧ (∀ k∈periods, ¬k∣t+3) ∧ fermat t∉support fixed ∧
      2≤cost fixed ∧ (m t).divisors.card+cost fixed≤764 ∧
      (t+3).divisors.card≤10 ∧
      (6∣t+3 → (t+3).divisors.card≤8 ∧ (t+3=6 ∨ ∃ p : ℕ, p.Prime ∧ t+3=6*p)) ∧
      (t+3).primeFactorsList.length≤(m t).primeFactors.card ∧ (m t).primeFactors.card≤9 ∧
      (((t+3).Prime ∧ (m t).Prime) ∨ 2≤(m t).primeFactors.card)
    ∃ T : ℕ, ∀ t W f g : ℕ, indexConditions t → ¬3∣m t → 3*W=2^(m t)+1 →
      f=W.minFac → f.Prime → 3<f → 1<g → f*g=W →
      pair f (3*g) → (m t).divisors.card≤1+cost (3*g) → (∃ r∈support (3*g), r.Prime ∧ r∣g ∧ r≠f) → t≤T) := by
  exact restore_cases companion

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1.H1 := by
  delta H1 H2 H3 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1.H1
  exact transfer (3^764+1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Restoring the sources recovers each of the three branch bounds. -/
theorem steps_necessary : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1.H1 → H1 ∧ H2 ∧ H3 := by
  delta H1 H2 H3 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1.H1
  exact restore_bound (3^764+1)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1
