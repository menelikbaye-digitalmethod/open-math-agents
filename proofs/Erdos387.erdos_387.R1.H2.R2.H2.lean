import OMAReductions.R_Erdos387_erdos_387_R1_H2_R2
import Mathlib

/-! Upper sieve bounds for divisor switching and close prime pairs. -/

open Finset
open scoped Classical ArithmeticFunction.Moebius

namespace OMA.Erdos387H2Upper

noncomputable section

open _root_.Nat hiding log
open Real
open scoped ArithmeticFunction.Omega ArithmeticFunction.zeta

/-- adapted from `gQ` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma progression_prefix_count (M r:ℕ)(a:0<M)(j:r<M):∀N:ℕ,((Finset.Ico 0 N).filter (fun n=>n % M=r)).card=(N+M-1-r)/M:=by intro N;induction N with
 | zero=>simp only[Finset.Ico_self,Finset.filter_empty,Finset.card_empty];symm;exact Nat.div_eq_of_lt (by omega)
 | succ N ih=>
  have f:Finset.Ico 0 (N+1)=insert N (Finset.Ico 0 N):=by grind
  rw[f,Finset.filter_insert];have b:N∉(Finset.Ico 0 N).filter (fun n=>n % M=r):=by simp
  have h:N+1+M-1-r=(N+M-1-r)+1:=by omega
  rw[h];have i:=Nat.div_add_mod N M;split_ifs with hmod
  ·rw[Finset.card_insert_of_notMem b,ih];have c:(N+M-1-r)+1=M*(N/M+1):=by rw[Nat.mul_add,mul_one];omega
   have d:N+M-1-r=M*(N/M)+(M-1):=by omega
   rw[c,Nat.mul_div_right _ a,d,Nat.mul_add_div a,Nat.div_eq_of_lt (by omega:M-1<M),add_zero]
  ·rw[ih];have g:=Nat.mod_lt N a;by_cases hcmp:N % M<r
   ·have c:(N+M-1-r)+1=M*(N/M)+(N % M+M-r):=by omega
    have d:N+M-1-r=M*(N/M)+(N % M+M-1-r):=by omega
    rw[c,d,Nat.mul_add_div a,Nat.mul_add_div a,Nat.div_eq_of_lt (by omega:N % M+M-r<M),Nat.div_eq_of_lt (by omega:N % M+M-1-r<M)]
   ·have e:r<N % M:=by omega
    have c:(N+M-1-r)+1=M*(N/M+1)+(N % M-r):=by rw[Nat.mul_add,mul_one];omega
    have d:N+M-1-r=M*(N/M+1)+(N % M-1-r):=by rw[Nat.mul_add,mul_one];omega
    rw[c,d,Nat.mul_add_div a,Nat.mul_add_div a,Nat.div_eq_of_lt (by omega:N % M-r<M),Nat.div_eq_of_lt (by omega:N % M-1-r<M)]

/-- adapted from `lw` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma progression_count_error (x M r:ℕ)(b:0<M):
 |(((Finset.Ioc x (2*x)).filter (fun n=>n≡r [MOD M])).card:ℝ)-(x:ℝ)/(M:ℝ)|<=1:=by
 let a:=r % M;have e:=Nat.mod_lt r b;have l:(Finset.Ioc x (2*x)).filter (fun n=>n≡r [MOD M])=(Finset.Ico 0 (2*x+1)).filter (fun n=>n % M=a) \ (Finset.Ico 0 (x+1)).filter (fun n=>n % M=a):=by ext n;rw[Finset.mem_filter,Finset.mem_Ioc,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_filter,Finset.mem_Ico,Finset.mem_Ico];dsimp only[Nat.ModEq,a];omega
 have c:(Finset.Ico 0 (x+1)).filter (fun n=>n % M=a)⊆(Finset.Ico 0 (2*x+1)).filter (fun n=>n % M=a):=by grind
 rw[l,Finset.card_sdiff_of_subset c,progression_prefix_count M a b e (2*x+1),progression_prefix_count M a b e (x+1)];let u:=x+M-a;have f:x+1+M-1-a=u:=by omega
 have g:2*x+1+M-1-a=u+x:=by omega
 rw[f,g];have d:u/M<=(u+x)/M:=Nat.div_le_div_right (Nat.le_add_right u x);rw[Nat.cast_sub d];have o:(0:ℝ)<M:=mod_cast b;have i:((u+x)/M:ℕ)*M+(u+x) % M=u+x:=by linarith[Nat.div_add_mod (u+x) M]
 have h:(u/M:ℕ)*M+u % M=u:=by linarith[Nat.div_add_mod u M]
 have j:=by have:=congrArg (fun n:ℕ=>(n:ℝ)) i;simpa only[Nat.cast_add,Nat.cast_mul] using this
 have k:=by have:=congrArg (fun n:ℕ=>(n:ℝ)) h;simpa only[Nat.cast_add,Nat.cast_mul] using this
 have m:((((u+x)/M:ℕ):ℝ)-((u/M:ℕ):ℝ)-(x:ℝ)/(M:ℝ))*(M:ℝ)=((u % M:ℕ):ℝ)-(((u+x) % M:ℕ):ℝ):=by field_simp;linarith
 have q:(0:ℝ)<=((u % M:ℕ):ℝ)∧((u % M:ℕ):ℝ)<(M:ℝ):=⟨by positivity,mod_cast Nat.mod_lt u b⟩;have p:(0:ℝ)<=(((u+x) % M:ℕ):ℝ)∧(((u+x) % M:ℕ):ℝ)<(M:ℝ):=⟨by positivity,mod_cast Nat.mod_lt (u+x) b⟩;rw[abs_le];constructor
 ·nlinarith
 ·nlinarith

/-- adapted from `aA` in Erdos387.erdos_387.R1.H2.lean. -/
private noncomputable def localDensity (k : ℕ) (d : ℕ) : ℝ :=
  ∏ p ∈ Nat.primeFactors d, (k : ℝ) / (p : ℝ)

/-- adapted from `mm` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma progression_forbidden_count_error_list (x a b k : ℕ) (ha : 0 < a)
    (primes : List ℕ) (hnd : primes.Nodup)
    (hprimes : ∀ p ∈ primes, Nat.Prime p ∧ k < p ∧ a.Coprime p) :
    |(((Ioc x (2 * x)).filter (fun n =>
      n ≡ b [MOD a] ∧ ∀ p ∈ primes, n % p < k)).card : ℝ) -
        ((x : ℝ) / a) * (∏ p ∈ primes.toFinset, (k : ℝ) / p)| ≤
      (k : ℝ)^primes.length := by
  induction primes generalizing a b with
  | nil => simpa using progression_count_error x a b ha
  | cons p ps ih =>
    obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
    obtain ⟨hp, hkp, hap⟩ := hprimes p (List.mem_cons_self ..)
    let residue (r : ℕ) := Nat.chineseRemainder hap b r
    let F (r : ℕ) := (Ioc x (2 * x)).filter fun n =>
      n ≡ (residue r).val [MOD a * p] ∧ ∀ q ∈ ps, n % q < k
    have hspec (n r : ℕ) :
        n ≡ (residue r).val [MOD a * p] ↔ n ≡ b [MOD a] ∧ n ≡ r [MOD p] := by
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hap]
      refine ⟨fun h => ⟨h.1.trans (residue r).prop.1, h.2.trans (residue r).prop.2⟩,
        fun h => ⟨h.1.trans (residue r).prop.1.symm, h.2.trans (residue r).prop.2.symm⟩⟩
    have hdecomp :
        (Ioc x (2 * x)).filter (fun n =>
          n ≡ b [MOD a] ∧ ∀ q ∈ p :: ps, n % q < k) = (range k).biUnion F := by
      ext n
      simp only [F, mem_filter, mem_biUnion, mem_range, List.mem_cons, forall_eq_or_imp, hspec]
      constructor
      · rintro ⟨hn, hb, hmod, htail⟩
        exact ⟨n % p, hmod, hn, ⟨hb, (Nat.mod_modEq n p).symm⟩, htail⟩
      · rintro ⟨r, hr, hn, ⟨hb, hmod⟩, htail⟩
        have heq : n % p = r := (show n % p = r % p from hmod).trans (Nat.mod_eq_of_lt (hr.trans hkp))
        exact ⟨hn, hb, heq ▸ hr, htail⟩
    have hdisjoint : (↑(range k) : Set ℕ).PairwiseDisjoint F := by
      intro r hr s hs hrs
      change Disjoint (F r) (F s)
      rw [Finset.disjoint_left]
      intro n hnr hns
      have hrp : r < p := (mem_range.mp hr).trans hkp
      have hsp : s < p := (mem_range.mp hs).trans hkp
      have hnr' := ((hspec n r).mp (mem_filter.mp hnr).2.1).2
      have hns' := ((hspec n s).mp (mem_filter.mp hns).2.1).2
      have heq : r % p = s % p := hnr'.symm.trans hns'
      rw [Nat.mod_eq_of_lt hrp, Nat.mod_eq_of_lt hsp] at heq
      exact hrs heq
    let mass : ℝ := ((x : ℝ) / ((a * p : ℕ) : ℝ)) * ∏ q ∈ ps.toFinset, (k : ℝ) / q
    have hmass :
        ((x : ℝ) / a) * (∏ q ∈ (p :: ps).toFinset, (k : ℝ) / q) = ∑ _r ∈ range k, mass := by
      rw [List.toFinset_cons, prod_insert (by simpa using hnot), sum_const, card_range, nsmul_eq_mul]
      dsimp [mass]
      push_cast
      ring
    rw [hdecomp, card_biUnion hdisjoint, Nat.cast_sum, hmass, ← sum_sub_distrib]
    calc
      _ ≤ ∑ r ∈ range k, |((F r).card : ℝ) - mass| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ range k, (k : ℝ)^ps.length := by
        apply sum_le_sum
        intro r _
        apply ih (a * p) (residue r).val (Nat.mul_pos ha hp.pos) hrest
        intro q hq
        have h := hprimes q (List.mem_cons_of_mem p hq)
        exact ⟨h.1, h.2.1, h.2.2.mul_left
          ((Nat.coprime_primes hp h.1).mpr (fun heq => hnot (heq ▸ hq)))⟩
      _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, List.length_cons, pow_succ, mul_comm]

/-- adapted from `gR` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma progression_forbidden_count_error (x c m k d:ℕ)(g:0<c)(_i:1<=k)(j:∀p∈Nat.primeFactors d,Nat.Prime p∧k<p∧Nat.Coprime c p):
 |(((Finset.Ioc x (2*x)).filter (fun n=>n≡m [MOD c]∧∀p∈Nat.primeFactors d,n % p<k)).card:ℝ) - ((x:ℝ)/(c:ℝ))*localDensity k d|<=(k:ℝ)^d.primeFactors.card:=by
 let b:=d.primeFactors.toList;have h:b.Nodup:=Finset.nodup_toList _;have a:∀p,p∈b↔p∈Nat.primeFactors d:=fun p=>Finset.mem_toList;have e:List.length b=d.primeFactors.card:=Finset.length_toList _;have f:b.toFinset=Nat.primeFactors d:=by ext p;simp[b]
 have l:(Finset.Ioc x (2*x)).filter (fun n=>n≡m [MOD c]∧∀p∈Nat.primeFactors d,n % p<k)=(Finset.Ioc x (2*x)).filter (fun n=>n≡m [MOD c]∧∀p∈b,n % p<k):=by ext n;simp[a]
 rw[l,<-e,show localDensity k d=∏p∈b.toFinset,(k:ℝ)/(p:ℝ) by rw[f];rfl];exact progression_forbidden_count_error_list x c m k g b h (fun p hp=>j p ((a p).mp hp))

/-- adapted from `vo` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma prime_sum_div_log_le_factorial_log (t:ℕ):∑p∈(range (t+1)).filter Nat.Prime,((t/p:ℕ):ℝ)*Real.log p <=Real.log (t.factorial):=by
 rw[Real.log_nat_eq_sum_factorization,Finsupp.sum];refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s:=(range (t+1)).filter Nat.Prime) ?_ ?_)
 ·apply Finset.sum_le_sum;intro p hp;have a:=(Finset.mem_filter.mp hp).2;have b:=Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1);apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p);rw[Nat.factorization_factorial a (Nat.lt_succ_of_le (Nat.log_le_self p t))];have c:1∈Finset.Ico 1 (t+1):=by simp only[Finset.mem_Ico];have:=a.two_le;omega
  have:=Finset.single_le_sum (f:=fun i=>t/p^i) (fun _ _=>Nat.zero_le _) c;simp only[pow_one] at this;exact_mod_cast this
 ·intro p hp;have a:=(Finset.mem_filter.mp hp).2;have b:=Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1);rw[Nat.support_factorization,Nat.mem_primeFactors];exact⟨a,Nat.dvd_factorial a.pos b,Nat.factorial_ne_zero t⟩
 ·intro p _ _;exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

/-- adapted from `mL` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma eventual_prime_counting_bound:∃C:ℝ,0<C∧∃N:ℕ,∀t:ℕ,N<=t->(Nat.primeCounting t:ℝ)<=C*t/Real.log t:=by
 obtain⟨x,hx⟩:=Filter.eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε:=(1:ℝ)) (by norm_num));obtain⟨N,hxN⟩:=exists_nat_ge x;refine⟨Real.log 4+1,?_,N,?_⟩
 ·positivity
 ·intro t hNt;simpa only[Nat.floor_natCast] using hx (t:ℝ) (hxN.trans (mod_cast hNt))

/-- adapted from `gx` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma prime_counting_le_self (t:ℕ):Nat.primeCounting t<=t:=by rw[<-Nat.primesLE_card_eq_primeCounting];calc _<=(Finset.Icc 1 t).card:=by apply Finset.card_le_card;intro p hp;exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_lt.le,(Nat.mem_primesLE.mp hp).1⟩
 _<=t:=by simp

/-- adapted from `hU` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma prime_counting_bound:∃C:ℝ,0<C∧∀t:ℕ,2<=t->(Nat.primeCounting t:ℝ)<=C*t/Real.log t:=by
 obtain⟨C,hC,N,ba⟩:=eventual_prime_counting_bound;let a:=C+Real.log (N+1:ℕ)+1;have d:0<a:=by positivity
 refine⟨a,d,?_⟩;intro t ht;have e:0<Real.log t:=(Real.log_pos (by exact_mod_cast(show 1<t by omega)))
 by_cases hNt:N<=t
 ·have c:C<=a:=by dsimp[a];have b:=Real.log_natCast_nonneg (N+1);linarith
  exact(ba t hNt).trans (by apply(div_le_div_iff_of_pos_right e).2;exact mul_le_mul_of_nonneg_right c (by positivity))
 ·have h:t<=N:=by omega
  have i:Real.log t<=Real.log (N+1:ℕ):=by
   apply Real.strictMonoOn_log.monotoneOn
   ·exact Set.mem_Ioi.mpr (by positivity)
   ·exact Set.mem_Ioi.mpr (by positivity)
   ·exact_mod_cast(show t<=N+1 by omega)
  have j:Real.log t<=a:=by dsimp[a];linarith
  have f:(Nat.primeCounting t:ℝ)<=t:=mod_cast prime_counting_le_self t;refine f.trans ?_;apply(le_div_iff₀ e).2;nlinarith

/-- adapted from `aq` in Erdos387.erdos_387.R1.H2.lean. -/
private def primeLogBlock (z j : ℕ) : Finset ℕ := by
  exact (Nat.primesLE z).filter fun p => Nat.log 2 p = j

/-- adapted from `vC` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma reciprocal_block_of_card (z j:ℕ):(∑p∈primeLogBlock z j,(1:ℝ)/p)<=(primeLogBlock z j).card/(2:ℝ)^j:=by
 calc
  (∑p∈primeLogBlock z j,(1:ℝ)/p)<=∑_p∈primeLogBlock z j,(1:ℝ)/(2:ℝ)^j:=by
   apply Finset.sum_le_sum;intro p hp;have b:=Finset.mem_filter.mp (show p∈(Nat.primesLE z).filter (fun q=>Nat.log 2 q=j) by simpa[primeLogBlock] using hp);have d:2^j<=p:=by rw[<-b.2];exact Nat.pow_log_le_self 2 ((Nat.prime_of_mem_primesLE b.1).ne_zero)
   exact one_div_le_one_div_of_le (by positivity) (mod_cast d)
  _=(primeLogBlock z j).card/(2:ℝ)^j:=by simp[div_eq_mul_inv]

/-- adapted from `lF` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma prime_log_block_card (z j:ℕ):(primeLogBlock z j).card<=Nat.primeCounting (2^(j+1)):=by rw[<-Nat.primesLE_card_eq_primeCounting];apply Finset.card_le_card;intro p hp;rw[primeLogBlock,Finset.mem_filter] at hp;rw[Nat.mem_primesLE];refine⟨?_,Nat.prime_of_mem_primesLE hp.1⟩;have a:p<2^(Nat.log 2 p).succ:=Nat.lt_pow_succ_log_self (by omega) p;grind

/-- adapted from `vD` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma prime_reciprocal_block (z j:ℕ):(∑p∈primeLogBlock z j,(1:ℝ)/p)<=(Nat.primeCounting (2^(j+1)):ℝ)/(2:ℝ)^j:=by
 refine(reciprocal_block_of_card z j).trans ?_;apply div_le_div_of_nonneg_right
 ·exact_mod_cast prime_log_block_card z j
 ·positivity

/-- adapted from `ue` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma prime_counting_dyadic_bound {C:ℝ}(g:0<C)(c:∀t:ℕ,2<=t->(Nat.primeCounting t:ℝ)<=C*t/Real.log t){j:ℕ}(e:1<=j):(Nat.primeCounting (2^(j+1)):ℝ)/(2:ℝ)^j<=(2*C/Real.log 2)*(j:ℝ)⁻¹:=by
 have f:0<Real.log 2:=Real.log_pos (by norm_num)
 have h:(0:ℝ)<j+1:=by positivity
 have b:=c (2^(j+1)) (by grind);calc _<=(C*(2^(j+1):ℕ)/Real.log (2^(j+1):ℕ))/(2:ℝ)^j:=by apply div_le_div_of_nonneg_right b;positivity
  _=(2*C/Real.log 2)*((j+1:ℕ):ℝ)⁻¹:=by rw[show ((2^(j+1):ℕ):ℝ)=(2:ℝ)^(j+1) by norm_cast,Real.log_pow,pow_succ];push_cast;field_simp
  _<=(2*C/Real.log 2)*(j:ℝ)⁻¹:=by
   apply mul_le_mul_of_nonneg_left
   ·exact inv_anti₀ (mod_cast (show 0<j by omega)) (by norm_num)
   ·positivity

/-- adapted from `dT` in Erdos387.erdos_387.R1.H2.lean. -/
private def closePrimePairs (b a medium : ℕ) : Finset (ℕ × ℕ) := by
  exact
    ((Nat.primesLE medium).product (Nat.primesLE medium)).filter fun qr =>
      b < qr.2 ∧ qr.2 < qr.1 ∧ qr.1 < a * qr.2

/-- adapted from `bY` in Erdos387.erdos_387.R1.H2.lean. -/
private noncomputable def closePrimeMass (b a medium : ℕ) : ℝ :=
  ∑ qr ∈ closePrimePairs b a medium, (1 : ℝ) / (qr.1 * qr.2 : ℕ)

/-- adapted from `mf` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma close_prime_mass_iterated (c b medium:ℕ):closePrimeMass c b medium=∑q∈Nat.primesLE medium,(1:ℝ)/q*∑r∈(Nat.primesLE medium).filter (fun r=>c<r∧r<q∧q<b*r),(1:ℝ)/r:=by
 unfold closePrimeMass closePrimePairs;rw[Finset.sum_filter];rw[show (∑a∈(Nat.primesLE medium).product (Nat.primesLE medium),if c<a.2∧a.2<a.1∧a.1<b*a.2 then (1:ℝ)/(a.1*a.2:ℕ) else 0)=∑q∈Nat.primesLE medium,∑r∈Nat.primesLE medium,if c<r∧r<q∧q<b*r then (1:ℝ)/(q*r:ℕ) else 0 by exact Finset.sum_product _ _ _];apply Finset.sum_congr rfl;intro q hq;rw[Finset.mul_sum];rw[Finset.sum_filter];apply Finset.sum_congr rfl;intro r hr;by_cases h:c<r∧r<q∧q<b*r
 ·simp only[if_pos h];push_cast;field_simp
 ·simp[h]

/-- adapted from `kc` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma prime_log_blocks_disjoint (z:ℕ)(J:Finset ℕ):(↑J:Set ℕ).PairwiseDisjoint (primeLogBlock z):=by intro i hi j hj hij;change Disjoint (primeLogBlock z i) (primeLogBlock z j);rw[Finset.disjoint_left];intro p hpi hpj;rw[primeLogBlock,Finset.mem_filter] at hpi hpj;omega

/-- adapted from `kF` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma prime_reciprocal_log_block {C:ℝ}(b:0<C)(c:∀t:ℕ,2<=t->(Nat.primeCounting t:ℝ)<=C*t/Real.log t){z j:ℕ}(a:1<=j):(∑p∈primeLogBlock z j,(1:ℝ)/p)<=(2*C/Real.log 2)*(j:ℝ)⁻¹:=(prime_reciprocal_block z j).trans (prime_counting_dyadic_bound b c a)

/-- adapted from `cl` in Erdos387.erdos_387.R1.H2.lean. -/
private def closeLogBlock (R G a:ℕ):Finset ℕ:=(Finset.Icc R a).filter fun jr=>a<=jr+G+1

/-- adapted from `lx` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma close_log_block_card (R G a:ℕ):(closeLogBlock R G a).card<=G+2:=by calc _<=(Finset.Icc (a-(G+1)) a).card:=by apply Finset.card_le_card;intro jr hjr;rw[closeLogBlock,Finset.mem_filter,Finset.mem_Icc] at hjr;grind
 _<=G+2:=by simp;omega

/-- adapted from `mc` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma inner_prime_subset_log_blocks {e b medium R G q:ℕ}(k:2^R<=e)(g:b<=2^G):(Nat.primesLE medium).filter (fun r=>e<r∧r<q∧q<b*r)⊆(closeLogBlock R G (Nat.log 2 q)).biUnion (primeLogBlock medium):=by
 intro r hr;rw[Finset.mem_filter] at hr;have n:=(Nat.prime_of_mem_primesLE hr.1).ne_zero;let a:=Nat.log 2 r;let f:=Nat.log 2 q;have l:a<=f:=Nat.log_mono_right (Nat.le_of_lt hr.2.2.1);have i:=by calc q<b*r:=hr.2.2.2
   _<=2^G*r:=Nat.mul_le_mul_right r g
   _<2^G*2^(a+1):=(Nat.mul_lt_mul_left (show 0<2^G by positivity)).2 (by simpa[a] using Nat.lt_pow_succ_log_self (by norm_num:1<2) r)
   _=2^(G+(a+1)):=(pow_add 2 G (a+1)).symm
 have d:f<=a+G+1:=by have j:=Nat.log_lt_of_lt_pow' (by omega:G+(a+1)≠0) i;omega
 rw[Finset.mem_biUnion];refine⟨a,?_,?_⟩
 ·rw[closeLogBlock,Finset.mem_filter,Finset.mem_Icc];exact⟨⟨(by apply Nat.le_log_of_pow_le (by norm_num);exact k.trans (Nat.le_of_lt hr.2.1)),l⟩,d⟩
 ·rw[primeLogBlock,Finset.mem_filter];exact⟨hr.1,rfl⟩

/-- adapted from `mb` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma inner_prime_reciprocal_bound {C:ℝ}(j:0<C)(o:∀t:ℕ,2<=t->(Nat.primeCounting t:ℝ)<=C*t/Real.log t){d b medium R G q:ℕ}(f:1<=R)(w:2*(G+1)<=R)(k:2^R<=d)(i:b<=2^G)(e:R<=Nat.log 2 q):(∑r∈(Nat.primesLE medium).filter (fun r=>d<r∧r<q∧q<b*r),(1:ℝ)/r)<=2*(2*C/Real.log 2)*(G+2:ℕ)*(Nat.log 2 q:ℝ)⁻¹:=by
 let a:=Nat.log 2 q;let J:=closeLogBlock R G a;let A:ℝ:=2*C/Real.log 2;have y:(0:ℝ)<a:=mod_cast (f.trans e)
 calc _<=∑r∈J.biUnion (primeLogBlock medium),(1:ℝ)/r:=Finset.sum_le_sum_of_subset_of_nonneg (by simpa[J,a] using inner_prime_subset_log_blocks k i) (by intro r _ _;positivity)
  _=∑jr∈J,∑r∈primeLogBlock medium jr,(1:ℝ)/r:=by rw[Finset.sum_biUnion (prime_log_blocks_disjoint medium J)]
  _<=∑jr∈J,A*(jr:ℝ)⁻¹:=by
   apply Finset.sum_le_sum;intro jr hjr;have g:R<=jr∧jr<=a∧a<=jr+G+1:=by dsimp[J] at hjr;rw[closeLogBlock,Finset.mem_filter,Finset.mem_Icc] at hjr;omega
   simpa[A] using prime_reciprocal_log_block j o (f.trans g.1)
  _<=∑_jr∈J,2*A*(a:ℝ)⁻¹:=by
   apply Finset.sum_le_sum;intro jr hjr;have g:R<=jr∧jr<=a∧a<=jr+G+1:=by dsimp[J] at hjr;rw[closeLogBlock,Finset.mem_filter,Finset.mem_Icc] at hjr;omega
   have x:(0:ℝ)<jr:=mod_cast (f.trans g.1);have c:=by
    have v:=by exact(div_le_iff₀ (by norm_num:(0:ℝ)<2)).2 (by
      have:(a:ℝ)<=2*(jr:ℝ):=mod_cast (by omega)
      simpa[mul_comm] using this)
    calc _<=((a:ℝ)/2)⁻¹:=inv_anti₀ (by positivity) v
     _=2*(a:ℝ)⁻¹:=by field_simp
   calc _<=A*(2*(a:ℝ)⁻¹):=mul_le_mul_of_nonneg_left c (by dsimp[A];positivity)
    _=2*A*(a:ℝ)⁻¹:=by ring
  _=(J.card:ℝ)*(2*A*(a:ℝ)⁻¹):=by simp
  _<=(G+2:ℕ)*(2*A*(a:ℝ)⁻¹):=by gcongr;exact_mod_cast close_log_block_card R G a
  _=2*(2*C/Real.log 2)*(G+2:ℕ)*(Nat.log 2 q:ℝ)⁻¹:=by dsimp[A,a];ring

/-- adapted from `me` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma close_prime_mass_restricted (b a medium:ℕ):closePrimeMass b a medium=∑q∈(Nat.primesLE medium).filter (b< ·),(1:ℝ)/q*∑r∈(Nat.primesLE medium).filter (fun r=>b<r∧r<q∧q<a*r),(1:ℝ)/r:=by
 rw[close_prime_mass_iterated,Finset.sum_filter];apply Finset.sum_congr rfl;intro q hq;by_cases hsecondQ:b<q
 ·simp only[if_pos hsecondQ]
 ·have c:(Nat.primesLE medium).filter (fun r=>b<r∧r<q∧q<a*r)= ∅:=by grind
  rw[c];simp[hsecondQ]

/-- adapted from `md` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma outer_prime_subset_log_blocks {c medium R Q:ℕ}(d:2^R<=c)(e:medium<=2^Q):(Nat.primesLE medium).filter (c< ·)⊆(Finset.Icc R Q).biUnion (primeLogBlock medium):=by
 intro q hq;rw[Finset.mem_filter] at hq;have f:=Nat.prime_of_mem_primesLE hq.1;have b:R<=Nat.log 2 q:=by apply Nat.le_log_of_pow_le (by norm_num);exact d.trans (Nat.le_of_lt hq.2)
 have a:Nat.log 2 q<=Q:=by calc _<=Nat.log 2 (2^Q):=Nat.log_mono_right ((Nat.mem_primesLE.mp hq.1).1.trans e)
   _=Q:=Nat.log_pow (by norm_num) Q
 rw[Finset.mem_biUnion];refine⟨Nat.log 2 q,Finset.mem_Icc.mpr ⟨b,a⟩,?_⟩;rw[primeLogBlock,Finset.mem_filter];exact⟨hq.1,rfl⟩

/-- adapted from `mg` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma close_prime_mass_bound {C:ℝ}(i:0<C)(l:∀t:ℕ,2<=t->(Nat.primeCounting t:ℝ)<=C*t/Real.log t){e c medium R G Q:ℕ}(g:1<=R)(p:2*(G+1)<=R)(k:2^R<=e)(o:c<=2^G)(w:medium<=2^Q):closePrimeMass e c medium<=4*(2*C/Real.log 2)^2*(G+2:ℕ)/R:=by
 let A:ℝ:=2*C/Real.log 2;let J:=Finset.Icc R Q;let b:=(Nat.primesLE medium).filter (e< ·);let a:=fun q=>∑r∈(Nat.primesLE medium).filter (fun r=>e<r∧r<q∧q<c*r),(1:ℝ)/r;let F:=fun q=>(1:ℝ)/q*a q;have y:0<=A:=by dsimp[A];positivity
 have v:=by simpa[b,J] using outer_prime_subset_log_blocks k w
 have z:(∑j∈J,(((j:ℝ)^2)⁻¹))<=2/(R:ℝ):=by
  have s:J=Finset.Ioo (R-1) (Q+1):=by grind
  rw[s];have d:(((R-1:ℕ):ℝ)+1)=(R:ℝ):=by rw[Nat.cast_sub g];norm_num
  simpa[d] using (sum_Ioo_inv_sq_le (α:=ℝ) (R-1) (Q+1))
 rw[close_prime_mass_restricted];change(∑q∈b,F q)<=_;calc _<=∑q∈J.biUnion (primeLogBlock medium),F q:=Finset.sum_le_sum_of_subset_of_nonneg v (by intro q _ _;dsimp[F,a];positivity)
  _=∑jq∈J,∑q∈primeLogBlock medium jq,F q:=by rw[Finset.sum_biUnion (prime_log_blocks_disjoint medium J)]
  _<=∑jq∈J,2*A^2*(G+2:ℕ)*(((jq:ℝ)^2)⁻¹):=by
   apply Finset.sum_le_sum;intro jq hjq;have n:=by dsimp[J] at hjq;exact Finset.mem_Icc.mp hjq
   have u:=g.trans n.1;have x:∀q∈primeLogBlock medium jq,a q<=2*A*(G+2:ℕ)*(jq:ℝ)⁻¹:=by
    intro q hq;have m:=by rw[primeLogBlock,Finset.mem_filter] at hq;exact hq.2
    have f:R<=Nat.log 2 q:=by simpa[m] using n.1
    have h:=inner_prime_reciprocal_bound i l (medium:=medium) g p k o f;dsimp[a];rw[m] at h;simpa[A] using h
   calc
    (∑q∈primeLogBlock medium jq,F q)<=∑q∈primeLogBlock medium jq,(1:ℝ)/q*(2*A*(G+2:ℕ)*(jq:ℝ)⁻¹):=by apply Finset.sum_le_sum;intro q hq;dsimp[F];exact mul_le_mul_of_nonneg_left (x q hq) (by positivity)
    _=(∑q∈primeLogBlock medium jq,(1:ℝ)/q)*(2*A*(G+2:ℕ)*(jq:ℝ)⁻¹):=by rw[Finset.sum_mul]
    _<=(A*(jq:ℝ)⁻¹)*(2*A*(G+2:ℕ)*(jq:ℝ)⁻¹):=by gcongr;simpa[A] using prime_reciprocal_log_block i l u
    _=2*A^2*(G+2:ℕ)*(((jq:ℝ)^2)⁻¹):=by rw[<-inv_pow];ring
  _=(2*A^2*(G+2:ℕ))*(∑jq∈J,(((jq:ℝ)^2)⁻¹)):=by rw[Finset.mul_sum]
  _<=(2*A^2*(G+2:ℕ))*(2/(R:ℝ)):=by gcongr
  _=4*(2*C/Real.log 2)^2*(G+2:ℕ)/R:=by dsimp[A];ring

/-- adapted from `log_succ_le_harmonic` in Erdos387.erdos_387.R1.H1.lean. -/
private lemma log_succ_le_harmonic (N : ℕ) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have hstep : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div hm2.ne' hm1.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm2 hm1)
      have hval : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hm1.ne']; ring
      linarith
    linarith

/-- adapted from `harmonic_le_one_add_log` in Erdos387.erdos_387.R1.H1.lean. -/
private lemma harmonic_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
        rw [Real.log_div hmpos.ne' hm1pos.ne'] at hlog
        have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hm1pos.ne']; ring
        linarith
      linarith [ih hm]

/-- adapted from `bh` in Erdos387.erdos_387.R1.H2.lean. -/
private def Rough (z m:ℕ):Prop:=∀p:ℕ,Nat.Prime p->p<z->¬p∣m

/-- adapted from `ck` in Erdos387.erdos_387.R1.H2.lean. -/
private def roughInterval (z T : ℕ) : Finset ℕ := by exact (Finset.Icc 1 T).filter (Rough z)

/-- adapted from `dK` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma mem_roughInterval {z T m:ℕ}:m∈roughInterval z T↔0< m∧m<=T∧Rough z m:=by rw[roughInterval,Finset.mem_filter,Finset.mem_Icc];grind

/-- adapted from `dR` in Erdos387.erdos_387.R1.H2.lean. -/
private noncomputable def roughReciprocalSum (z T : ℕ) : ℝ :=
  ∑ m ∈ roughInterval z T, (1 : ℝ) / m

/-- adapted from `dx` in Erdos387.erdos_387.R1.H2.lean. -/
private def shortRoughInterval (z A U : ℕ) : Finset ℕ := by exact (Finset.Ioc A U).filter (Rough z)

/-- adapted from `dJ` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma mem_shortRoughInterval {z A U m:ℕ}:m∈shortRoughInterval z A U↔A< m∧m<=U∧Rough z m:=by simp[shortRoughInterval,and_assoc]

/-- adapted from `dN` in Erdos387.erdos_387.R1.H2.lean. -/
private def roughPairs (z U:ℕ) : Finset (ℕ×ℕ):=by exact(roughInterval z (U/z)).biUnion fun a=>((Nat.primesLE (U/a)).filter fun p=>z<=p).image fun p=>(a,p)

/-- adapted from `sS` in Erdos387.erdos_387.R1.H2.lean. -/
private theorem rough_pair_of_minFac {z A U m:ℕ}(l:0< z)(o:1<=A)(h:m∈shortRoughInterval z A U):(m/Nat.minFac m,Nat.minFac m)∈roughPairs z U:=by
 rw[mem_shortRoughInterval] at h;obtain⟨hAm,hmU,aC⟩:=h;have n:m≠1:=by omega
 have k:0< m:=by omega
 let p:=Nat.minFac m;let a:=m/p;have g:=Nat.minFac_prime n;have b:=Nat.minFac_dvd m;have f:=Nat.div_mul_cancel b;have e:z<=p:=by by_contra hnot;exact aC p g (Nat.lt_of_not_ge hnot) b
 have i:=Nat.div_pos (Nat.le_of_dvd k b) g.pos;have d:a<=U/z:=by
  apply(Nat.le_div_iff_mul_le l).2;calc a*z<=a*p:=Nat.mul_le_mul_left a e
   _=m:=f
   _<=U:=hmU
 have j:Rough z a:=by intro q hq hqz hqa;exact aC q hq hqz (hqa.trans (Nat.div_dvd_of_dvd b))
 have c:p<=U/a:=by apply(Nat.le_div_iff_mul_le i).2;grind
 change(a,p)∈roughPairs z U;rw[roughPairs,Finset.mem_biUnion];refine⟨a,?_,?_⟩
 ·rw[mem_roughInterval];exact⟨i,d,j⟩
 ·rw[Finset.mem_image];refine⟨p,?_,rfl⟩;rw[Finset.mem_filter,Nat.mem_primesLE];exact⟨⟨c,g⟩,e⟩

/-- adapted from `sT` in Erdos387.erdos_387.R1.H2.lean. -/
private theorem rough_pair_injective {z A U:ℕ}(e:1<=A):Set.InjOn (fun m:ℕ=>(m/Nat.minFac m,Nat.minFac m)) (shortRoughInterval z A U:Set ℕ):=by
 intro m hm n hn heq;have f:=(mem_shortRoughInterval.mp hm);have c:=(mem_shortRoughInterval.mp hn);have g:m≠1:=by omega
 have d:n≠1:=by omega
 calc m=(m/Nat.minFac m)*Nat.minFac m:=(Nat.div_mul_cancel (Nat.minFac_dvd m)).symm
  _=(n/Nat.minFac n)*Nat.minFac n:=by grind
  _=n:=Nat.div_mul_cancel (Nat.minFac_dvd n)

/-- adapted from `lH` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma rough_count_by_minFac {z A U:ℕ}(e:0<z)(b:1<=A):(shortRoughInterval z A U).card<=∑a∈roughInterval z (U/z),((Nat.primesLE (U/a)).filter fun p=>z<=p).card:=by
 let f:ℕ->ℕ×ℕ:=fun m=>(m/Nat.minFac m,Nat.minFac m);have d:((shortRoughInterval z A U).image f).card=(shortRoughInterval z A U).card:=Finset.card_image_of_injOn (rough_pair_injective b);have c:(shortRoughInterval z A U).image f⊆roughPairs z U:=by intro ap hap;rw[Finset.mem_image] at hap;obtain⟨m,hm,rfl⟩:=hap;exact rough_pair_of_minFac e b hm
 calc (shortRoughInterval z A U).card=((shortRoughInterval z A U).image f).card:=d.symm
  _<=(roughPairs z U).card:=Finset.card_le_card c
  _<=∑a∈roughInterval z (U/z),(((Nat.primesLE (U/a)).filter fun p=>z<=p).image fun p=>(a,p)).card:=(Finset.card_biUnion_le)
  _=∑a∈roughInterval z (U/z),((Nat.primesLE (U/a)).filter fun p=>z<=p).card:=by apply Finset.sum_congr rfl;intro a ha;rw[Finset.card_image_of_injective];intro p q hpq;exact congrArg Prod.snd hpq

/-- adapted from `lE` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma prime_count_for_cofactor {C:ℝ}{N z U a:ℕ}(c:0<C)(m:∀t:ℕ,N<=t->(Nat.primeCounting t:ℝ)<=C*t/Real.log t)(b:N<=z)(n:2<=z)(o:0<a):((((Nat.primesLE (U/a)).filter fun p=>z<=p).card:ℕ):ℝ)<=C*((U:ℝ)/a)/Real.log z:=by
 by_cases hzt:z<=U/a
 ·have l:((Nat.primesLE (U/a)).filter fun p=>z<=p).card<=Nat.primeCounting (U/a):=by calc ((Nat.primesLE (U/a)).filter fun p=>z<=p).card<=(Nat.primesLE (U/a)).card:=Finset.card_filter_le _ _
    _=Nat.primeCounting (U/a):=Nat.primesLE_card_eq_primeCounting _
  have f:((((Nat.primesLE (U/a)).filter fun p=>z<=p).card:ℕ):ℝ)<=(Nat.primeCounting (U/a):ℝ):=mod_cast l
  have g:=m (U/a) (b.trans hzt);have d:0<Real.log (z:ℝ):=by apply Real.log_pos;exact_mod_cast(show 1<z by omega)
  have i:Real.log (z:ℝ)<=Real.log (U/a:ℕ):=by gcongr
  have h:((U/a:ℕ):ℝ)<=(U:ℝ)/a:=Nat.cast_div_le;have j:C*(U/a:ℕ)/Real.log (U/a:ℕ)<=C*(U/a:ℕ)/Real.log z:=(div_le_div_of_nonneg_left (mul_nonneg c.le (by positivity)) d i)
  have k:C*(U/a:ℕ)/Real.log z<=C*((U:ℝ)/a)/Real.log z:=by apply(div_le_div_iff_of_pos_right d).2;exact mul_le_mul_of_nonneg_left h c.le
  exact f.trans (g.trans (j.trans k))
 ·have e:(Nat.primesLE (U/a)).filter (fun p=>z<=p)= ∅:=by ext p;simp only[Finset.mem_filter,Finset.notMem_empty,iff_false];rintro⟨hp,hzp⟩;exact hzt (hzp.trans (Nat.mem_primesLE.mp hp).1)
  rw[e];simp only[Finset.card_empty,Nat.cast_zero];positivity

/-- adapted from `lI` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma rough_count_in_short_interval {C:ℝ}{N z A U:ℕ}(e:0<C)(i:∀t:ℕ,N<=t->(Nat.primeCounting t:ℝ)<=C*t/Real.log t)(b:N<=z)(f:2<=z)(d:1<=A):((shortRoughInterval z A U).card:ℝ)<=(C*(U:ℝ)/Real.log z)*roughReciprocalSum z (U/z):=by
 let R:=roughInterval z (U/z);have h:=rough_count_by_minFac (z:=z) (A:=A) (U:=U) (by omega) d
 calc _<=∑a∈R,((((Nat.primesLE (U/a)).filter fun p=>z<=p).card:ℕ):ℝ):=(mod_cast h)
  _<=∑a∈R,C*((U:ℝ)/a)/Real.log z:=by apply Finset.sum_le_sum;intro a haR;exact prime_count_for_cofactor e i b f ((mem_roughInterval.mp haR).1)
  _=(C*(U:ℝ)/Real.log z)*roughReciprocalSum z (U/z):=by unfold roughReciprocalSum;change(∑a∈R,C*((U:ℝ)/a)/Real.log z)=(C*(U:ℝ)/Real.log z)*∑a∈R,(1:ℝ)/a;rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro a ha;ring

/-- adapted from `eM` in Erdos387.erdos_387.R1.H2.lean. -/
private noncomputable def shortRoughReciprocalSum (z A U : ℕ) : ℝ :=
  ∑ m ∈ shortRoughInterval z A U, (1 : ℝ) / m

/-- adapted from `uR` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma short_rough_reciprocal_of_card {z A U:ℕ}(b:1<=A):shortRoughReciprocalSum z A U<=((shortRoughInterval z A U).card:ℝ)/A:=by unfold shortRoughReciprocalSum;calc _<=∑_m∈shortRoughInterval z A U,(1:ℝ)/A:=by apply Finset.sum_le_sum;intro m hm;have a:=(mem_shortRoughInterval.mp hm).1.le;gcongr
 _=((shortRoughInterval z A U).card:ℝ)/A:=by simp only[Finset.sum_const,nsmul_eq_mul];ring

/-- adapted from `uS` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma short_rough_reciprocal_bound {C:ℝ}{N z A U:ℕ}(e:0<C)(h:∀t:ℕ,N<=t->(Nat.primeCounting t:ℝ)<=C*t/Real.log t)(a:N<=z)(f:2<=z)(b:1<=A):shortRoughReciprocalSum z A U<=(C*((U:ℝ)/A)/Real.log z)*roughReciprocalSum z (U/z):=by
 have c:=rough_count_in_short_interval (U:=U) e h a f b;have g:=short_rough_reciprocal_of_card (z:=z) (U:=U) b;have i:0<(A:ℝ):=mod_cast (show 0<A by omega)
 have d:=(div_le_div_iff_of_pos_right i).2 c;grind

/-- adapted from `kA` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma coprime_of_lt_rough {a b z : ℕ} (e : 0 < a) (c : a < z) (d : Rough z b) :
    Nat.Coprime a b :=
  Nat.coprime_of_dvd fun p hp hpa hpb => d p hp ((Nat.le_of_dvd e hpa).trans_lt c) hpb

/-- adapted from `uO` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma rough_harmonic_mul_le (z T : ℕ) :
    (harmonic (z - 1) : ℝ) * roughReciprocalSum z T ≤ (harmonic ((z - 1) * T) : ℝ) := by
  let A := Icc 1 (z - 1)
  let B := roughInterval z T
  let P := A ×ˢ B
  let multiply (v : ℕ × ℕ) := v.1 * v.2
  have hinj : Set.InjOn multiply (P : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨hc, hd⟩ := mem_product.mp hcd
    obtain ⟨ha, haz⟩ := mem_Icc.mp ha
    obtain ⟨hc, hcz⟩ := mem_Icc.mp hc
    have hbr := (mem_roughInterval.mp hb).2.2
    have hdr := (mem_roughInterval.mp hd).2.2
    change a * b = c * d at heq
    have had : Nat.Coprime a d := coprime_of_lt_rough ha (by omega) hdr
    have hcb : Nat.Coprime c b := coprime_of_lt_rough hc (by omega) hbr
    have hac : a ∣ c := had.dvd_of_dvd_mul_right (heq ▸ Nat.dvd_mul_right a b)
    have hca : c ∣ a := hcb.dvd_of_dvd_mul_right (heq.symm ▸ Nat.dvd_mul_right c d)
    obtain rfl := Nat.dvd_antisymm hac hca
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha heq)
  have hsub : P.image multiply ⊆ Icc 1 ((z - 1) * T) := by
    intro n hn
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hn
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨ha, haz⟩ := mem_Icc.mp ha
    obtain ⟨hb, hbT, _⟩ := mem_roughInterval.mp hb
    exact mem_Icc.mpr ⟨Nat.mul_pos ha hb, Nat.mul_le_mul haz hbT⟩
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    roughReciprocalSum, one_div]
  change (∑ a ∈ A, (a : ℝ)⁻¹) * (∑ b ∈ B, (b : ℝ)⁻¹) ≤ _
  calc
    _ = ∑ v ∈ P, ((multiply v : ℕ) : ℝ)⁻¹ := by
      rw [sum_mul]
      simp [P, multiply, sum_product, mul_sum, mul_comm]
    _ = ∑ n ∈ P.image multiply, (n : ℝ)⁻¹ := (sum_image (f := fun n : ℕ => (n : ℝ)⁻¹) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- adapted from `uQ` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma rough_reciprocal_bound_log (z T : ℕ) (hz : 2 ≤ z) :
    roughReciprocalSum z T ≤ (1 + Real.log ((z - 1) * T : ℕ)) / Real.log z :=
  by
  apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < z by omega)))).2
  have h := log_succ_le_harmonic (z - 1)
  rw [show z - 1 + 1 = z by omega] at h
  have h' : Real.log z ≤ (harmonic (z - 1) : ℝ) := by
    simpa [harmonic_eq_sum_Icc, Rat.cast_sum] using h
  rw [mul_comm]
  refine
    ((mul_le_mul_of_nonneg_right h' (sum_nonneg fun _ _ => by positivity)).trans
          (rough_harmonic_mul_le z T)).trans
      ?_
  by_cases hzero : (z - 1) * T = 0
  · simp [hzero]
  ·
    simpa [harmonic_eq_sum_Icc, Rat.cast_sum] using
      (harmonic_le_one_add_log (M := (z - 1) * T) (by omega))

/-- adapted from `yH` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma rough_reciprocal_bounded_by_power (z Y a:ℕ)(f:3<=z)(g:Y<=z^a):roughReciprocalSum z Y<=2+(a:ℝ):=by
 have d:1<=Real.log (z:ℝ):=by
  apply(le_log_iff_exp_le (by positivity)).mpr;have e:(3:ℝ)<=z:=mod_cast f
  exact exp_one_lt_d9.le.trans (by linarith)
 apply(rough_reciprocal_bound_log _ _ (by omega)).trans;apply(div_le_iff₀ (by linarith)).mpr;by_cases h:(z-1)*Y=0
 ·rw[h];simp;nlinarith[mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (by linarith:0<=Real.log (z:ℝ))]
 ·
  have b:=Real.log_le_log (mod_cast Nat.pos_of_ne_zero h:0<(((z-1)*Y:ℕ):ℝ)) (mod_cast (by rw[pow_succ,mul_comm (z^a)];exact Nat.mul_le_mul (Nat.sub_le ..) g):(((z-1)*Y:ℕ):ℝ)<=(z:ℝ)^(a+1));rw[Real.log_pow] at b;push_cast at b ⊢;nlinarith

/-- adapted from `ys` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma rough_reciprocal_near_bound:∃C:ℝ,0<C∧∀(z D g a:ℕ),3<=z->0<g->8*g<=D->D<=z^a->(∑m∈(Finset.Icc 1 D).filter (fun m=>Rough z m∧D<=2*g*m),(1:ℝ)/m)<=C*g*(2+(a:ℝ))/log z:=by
 obtain⟨H,hH,ao⟩:=prime_counting_bound;refine⟨8*H,by positivity,?_⟩;intro z D g a hz hg hgD hD;let A:=D/(4*g);have j:0<4*g:=by omega
 have i:1<=A:=(Nat.le_div_iff_mul_le j).mpr (by omega);have c:(Finset.Icc 1 D).filter (fun m=>Rough z m∧D<=2*g*m)⊆shortRoughInterval z A D:=by intro m hm;obtain⟨h,hr,hmD⟩:=Finset.mem_filter.mp hm;refine mem_shortRoughInterval.mpr ⟨(Nat.div_lt_iff_lt_mul j).mpr ?_,(Finset.mem_Icc.mp h).2,hr⟩;nlinarith[Nat.mul_pos hg ((Finset.mem_Icc.mp h).1)]
 have r:(D:ℝ)/A<=8*g:=by apply(div_le_iff₀ (mod_cast i:(0:ℝ)<A)).mpr;have k:=Nat.mod_lt D j;have e:=Nat.mod_add_div D (4*g);change D % (4*g)+4*g*A=D at e;exact_mod_cast(by nlinarith[Nat.mul_le_mul_left (4*g) i]:D<=8*g*A)
 have p:1<=Real.log (z:ℝ):=by
  apply Real.le_log_iff_exp_le (by positivity) |>.mpr;have o:(3:ℝ)<=z:=mod_cast hz
  exact Real.exp_one_lt_d9.le.trans (by linarith)
 have q:roughReciprocalSum z (D/z)<=2+(a:ℝ):=by
  apply(rough_reciprocal_bound_log _ _ (by omega)).trans;apply(div_le_iff₀ (by linarith:0<Real.log (z:ℝ))).mpr
  by_cases bH:(z-1)*(D/z)=0
  ·rw[bH];simp;nlinarith[mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (by linarith:0<=Real.log (z:ℝ))]
  ·have b:=Real.log_le_log (show (0:ℝ)<((z-1)*(D/z):ℕ) by exact_mod_cast Nat.pos_of_ne_zero bH) (show (((z-1)*(D/z):ℕ):ℝ)<=(z:ℝ)^(a+1) by exact_mod_cast(by rw[pow_succ,mul_comm (z^a) z];exact Nat.mul_le_mul (by omega) ((Nat.div_le_self _ _).trans hD)));rw[Real.log_pow] at b;push_cast at b ⊢;linarith
 apply(Finset.sum_le_sum_of_subset_of_nonneg (f:=fun m:ℕ=>(1:ℝ)/m) c (by intros;positivity)).trans;apply(short_rough_reciprocal_bound (N:=2) (U:=D) (A:=A) hH ao (by omega:2<=z) (by omega) i).trans;calc
  _<=(H*(8*g)/log z)*(2+(a:ℝ)):=by gcongr;exact sum_nonneg (fun _ _=>by positivity)
  _=_:=by ring

/-- adapted from `ly` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma divisor_card_le_pow_cardFactors {n:ℕ}(a:n≠0):n.divisors.card<=2^ArithmeticFunction.cardFactors n:=by rw[Nat.card_divisors a,ArithmeticFunction.cardFactors_eq_sum_factorization];calc
 ∏p∈Nat.primeFactors n,(Nat.factorization n p+1)<=∏p∈Nat.primeFactors n,2^(Nat.factorization n) p:=by
  apply Finset.prod_le_prod
  ·intro p hp;omega
  ·intro p hp;exact Nat.succ_le_iff.mpr (Nat.factorization n p).lt_two_pow_self
 _=2^n.factorization.sum (fun _ e=>e):=by rw[Finsupp.sum];exact Finset.prod_pow_eq_pow_sum (Nat.primeFactors n) (fun p=>Nat.factorization n p) 2

/-- adapted from `vN` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma rough_pow_cardFactors_le {z n:ℕ}(b:n≠0)(c:Rough z n):z^ArithmeticFunction.cardFactors n<=n:=by rw[ArithmeticFunction.cardFactors_apply];calc _<=n.primeFactorsList.prod:=by apply List.pow_card_le_prod;intro p hp;by_contra hpz;exact c p (Nat.prime_of_mem_primeFactorsList hp) (Nat.lt_of_not_ge hpz) (Nat.dvd_of_mem_primeFactorsList hp)
 _=n:=Nat.prod_primeFactorsList b

/-- adapted from `lv` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma rough_cardFactors_le {z n L:ℕ}(d:1<z)(c:n≠0)(e:Rough z n)(f:n<z^(L+1)):ArithmeticFunction.cardFactors n<=L:=by
 by_contra hnot;have a:L+1<=ArithmeticFunction.cardFactors n:=by omega
 have b:=Nat.pow_le_pow_right d.le a;have g:=rough_pow_cardFactors_le c e;omega

/-- adapted from `gK` in Erdos387.erdos_387.R1.H2.lean. -/
private lemma rough_divisor_card_bound {z n L:ℕ}(c:1<z)(a:n≠0)(d:Rough z n)(b:n<z^(L+1)):n.divisors.card<=2^L:=((divisor_card_le_pow_cardFactors a).trans (Nat.pow_le_pow_right (by omega) (rough_cardFactors_le c a d b)))

open ArithmeticFunction BoundingSieve

/-- adapted from `selberg_upper_bound` in Erdos387.erdos_387.R1.H1.lean. -/
private theorem selberg_upper_bound (s : BoundingSieve) {Z : ℕ} (hZ : 1 ≤ Z)
    (R : ℕ → ℝ) (_hR_nn : ∀ d, 0 ≤ R d)
    (hrem : ∀ d1 ∈ (divisors s.prodPrimes).filter (· ≤ Z),
            ∀ d2 ∈ (divisors s.prodPrimes).filter (· ≤ Z),
              |s.rem (d1.lcm d2)| ≤ R d1 * R d2) :
    s.siftedSum ≤
      s.totalMass / (∑ l ∈ (divisors s.prodPrimes).filter (· ≤ Z), s.selbergTerms l) +
      (∑ d ∈ (divisors s.prodPrimes).filter (· ≤ Z), R d) ^ 2 := by
  classical
  let P := s.prodPrimes
  have hP0 : P ≠ 0 := s.prodPrimes_ne_zero
  let D := (divisors P).filter (· ≤ Z)
  let S_sel : ℝ := ∑ l ∈ D, s.selbergTerms l
  have h1D : 1 ∈ D := mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hP0, hZ⟩
  have hS_pos : 0 < S_sel := by
    have h1 : 0 < s.selbergTerms 1 := s.selbergTerms_pos (one_dvd P)
    have hle : s.selbergTerms 1 ≤ S_sel :=
      Finset.single_le_sum (fun l hl => (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hl).1)).le) h1D
    linarith
  let y : ℕ → ℝ := fun l => if l ∈ D then s.selbergTerms l / S_sel else 0
  let w : ℕ → ℝ := fun d =>
    if d ∈ D then ((μ d : ℝ) / s.nu d) * ∑ l ∈ D.filter (d ∣ ·), y l else 0
  have hw1 : w 1 = 1 := by
    dsimp only [w]
    rw [if_pos h1D, ArithmeticFunction.moebius_apply_one, Int.cast_one, s.nu_mult.map_one, div_one, one_mul]
    have hfilt : D.filter (1 ∣ ·) = D := by ext l; simp
    rw [hfilt]
    have hsum : ∑ l ∈ D, y l = ∑ l ∈ D, s.selbergTerms l / S_sel :=
      sum_congr rfl fun l hl => if_pos hl
    rw [hsum, ← Finset.sum_div, div_self hS_pos.ne']
  -- Key Möbius identity: for every l ∣ P, ∑_{d ∣ P, l ∣ d} nu d * w d = μ l * y l
  have hdiag : ∀ l ∈ divisors P,
      (∑ d ∈ divisors P, if l ∣ d then s.nu d * w d else 0) = (μ l : ℝ) * y l := by
    intro l hl
    have hlP : l ∣ P := Nat.dvd_of_mem_divisors hl
    have hl_sq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
    have hl_pos : 0 < l := Nat.pos_of_ne_zero hl_sq.ne_zero
    have h1 : (∑ d ∈ divisors P, if l ∣ d then s.nu d * w d else 0) =
        ∑ d ∈ D.filter (l ∣ ·), s.nu d * w d := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_subset
        (fun d hd => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hd).1).1, (mem_filter.mp hd).2⟩) ?_
      intro d hd hd_not
      have hd_notD : d ∉ D := fun hdD => hd_not (mem_filter.mpr ⟨hdD, (mem_filter.mp hd).2⟩)
      dsimp only [w]; rw [if_neg hd_notD, mul_zero]
    rw [h1]
    have h2 : ∑ d ∈ D.filter (l ∣ ·), s.nu d * w d =
        ∑ d ∈ D.filter (l ∣ ·), (μ d : ℝ) * ∑ m ∈ D.filter (d ∣ ·), y m := by
      refine sum_congr rfl fun d hd => ?_
      have hdD : d ∈ D := (mem_filter.mp hd).1
      have hdP : d ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hdD).1
      dsimp only [w]; rw [if_pos hdD]
      have hnu : s.nu d ≠ 0 := s.nu_ne_zero hdP
      field_simp [hnu]
    rw [h2]
    -- Swap sums over d and m:
    have hswap : (∑ d ∈ D.filter (l ∣ ·), (μ d : ℝ) * ∑ m ∈ D.filter (d ∣ ·), y m) =
        ∑ m ∈ D.filter (l ∣ ·), y m * ∑ d ∈ m.divisors.filter (l ∣ ·), (μ d : ℝ) := by
      calc ∑ d ∈ D.filter (l ∣ ·), (μ d : ℝ) * ∑ m ∈ D.filter (d ∣ ·), y m
          = ∑ d ∈ D.filter (l ∣ ·), ∑ m ∈ D.filter (l ∣ ·), if d ∣ m then (μ d : ℝ) * y m else 0 := by
            refine sum_congr rfl fun d hd => ?_
            have hld : l ∣ d := (mem_filter.mp hd).2
            rw [Finset.mul_sum, ← Finset.sum_filter]
            refine sum_congr ?_ fun _ _ => rfl
            ext m; simp only [mem_filter]
            exact ⟨fun ⟨hmD, hdm⟩ => ⟨⟨hmD, hld.trans hdm⟩, hdm⟩, fun ⟨⟨hmD, _⟩, hdm⟩ => ⟨hmD, hdm⟩⟩
        _ = ∑ m ∈ D.filter (l ∣ ·), ∑ d ∈ D.filter (l ∣ ·), if d ∣ m then (μ d : ℝ) * y m else 0 := Finset.sum_comm
        _ = ∑ m ∈ D.filter (l ∣ ·), y m * ∑ d ∈ m.divisors.filter (l ∣ ·), (μ d : ℝ) := by
            refine sum_congr rfl fun m hm => ?_
            have hmD : m ∈ D := (mem_filter.mp hm).1
            have hmP : m ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hmD).1
            have hmZ : m ≤ Z := (mem_filter.mp hmD).2
            have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hmP
            rw [← Finset.sum_filter, Finset.mul_sum]
            have hset : (D.filter (l ∣ ·)).filter (· ∣ m) = m.divisors.filter (l ∣ ·) := by
              ext d; simp only [mem_filter, Nat.mem_divisors, D]
              constructor
              · rintro ⟨⟨⟨_, _⟩, hld⟩, hdm⟩; exact ⟨⟨hdm, hm0⟩, hld⟩
              · rintro ⟨⟨hdm, _⟩, hld⟩
                exact ⟨⟨⟨⟨hdm.trans hmP, hP0⟩, (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm).trans hmZ⟩, hld⟩, hdm⟩
            rw [hset]
            exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [hswap]
    have hinner : ∀ m ∈ D.filter (l ∣ ·),
        ∑ d ∈ m.divisors.filter (l ∣ ·), (μ d : ℝ) = if m = l then (μ l : ℝ) else 0 := by
      intro m hm
      have hmD : m ∈ D := (mem_filter.mp hm).1
      have hlm : l ∣ m := (mem_filter.mp hm).2
      have hmP : m ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hmD).1
      have hm_sq : Squarefree m := s.squarefree_of_dvd_prodPrimes hmP
      have hm0 : m ≠ 0 := hm_sq.ne_zero
      let k := m / l
      have hlk : l * k = m := Nat.mul_div_cancel' hlm
      have hcop : Nat.Coprime l k := (Nat.squarefree_mul_iff.mp (hlk.symm ▸ hm_sq)).1
      have hbij : ∑ d ∈ m.divisors.filter (l ∣ ·), (μ d : ℝ) = ∑ t ∈ k.divisors, (μ (l * t) : ℝ) := by
        refine Finset.sum_bij (fun d _ => d / l) ?_ ?_ ?_ ?_
        · intro d hd
          obtain ⟨hdm, hld⟩ := mem_filter.mp hd
          have hdm' := (Nat.mem_divisors.mp hdm).1
          have htk : d / l ∣ k := (mul_dvd_mul_iff_left hl_pos.ne').mp (by rw [Nat.mul_div_cancel' hld, hlk]; exact hdm')
          exact Nat.mem_divisors.mpr ⟨htk, by intro hk0; rw [hk0, mul_zero] at hlk; exact hm0 hlk.symm⟩
        · intro d1 hd1 d2 hd2 heq
          have h1 := Nat.mul_div_cancel' (mem_filter.mp hd1).2
          have h2 := Nat.mul_div_cancel' (mem_filter.mp hd2).2
          rw [← h1, ← h2, heq]
        · intro t ht
          have htk := (Nat.mem_divisors.mp ht).1
          refine ⟨l * t, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨by rw [← hlk]; exact mul_dvd_mul_left l htk, hm0⟩, dvd_mul_right l t⟩,
            Nat.mul_div_cancel_left t hl_pos⟩
        · intro d hd; rw [Nat.mul_div_cancel' (mem_filter.mp hd).2]
      rw [hbij]
      have hmul_mu : ∀ t ∈ k.divisors, (μ (l * t) : ℝ) = (μ l : ℝ) * (μ t : ℝ) := by
        intro t ht
        have hlt_cop : Nat.Coprime l t := hcop.coprime_dvd_right (Nat.mem_divisors.mp ht).1
        have := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hlt_cop
        exact_mod_cast this
      rw [sum_congr rfl hmul_mu, ← Finset.mul_sum]
      have hmob : ∑ t ∈ k.divisors, (μ t : ℝ) = if k = 1 then 1 else 0 := by
        have h : ((μ : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)) k = (1 : ArithmeticFunction ℤ) k :=
          congrArg (fun F => F k) ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.coe_mul_zeta_apply] at h
        have hR : ∑ t ∈ k.divisors, (μ t : ℝ) = (((1 : ArithmeticFunction ℤ) k : ℤ) : ℝ) := by exact_mod_cast h
        rw [hR]
        by_cases hk1 : k = 1
        · rw [hk1]; simp
        · simp [hk1, ArithmeticFunction.one_apply_ne hk1]
      rw [hmob]
      have hiff : m = l ↔ k = 1 := by
        constructor
        · intro hml; subst hml; exact Nat.div_self hl_pos
        · intro hk1; rw [← hlk, hk1, mul_one]
      by_cases hml : m = l
      · have hk1 : k = 1 := hiff.mp hml
        simp [hml, hk1]
      · have hk1 : k ≠ 1 := fun h => hml (hiff.mpr h)
        simp [hml, hk1]
    rw [sum_congr rfl (fun m hm => by rw [hinner m hm])]
    by_cases hlD : l ∈ D
    · have hl_mem : l ∈ D.filter (l ∣ ·) := mem_filter.mpr ⟨hlD, dvd_rfl⟩
      rw [Finset.sum_eq_single l]
      · simp; ring
      · intro m _ hml; simp [hml]
      · intro hnot; exact False.elim (hnot hl_mem)
    · have hzero : ∀ m ∈ D.filter (l ∣ ·), y m * (if m = l then (μ l : ℝ) else 0) = 0 := by
        intro m hm
        have hmne : m ≠ l := fun h => hlD (h ▸ (mem_filter.mp hm).1)
        simp [hmne]
      rw [Finset.sum_eq_zero hzero]
      dsimp only [y]; rw [if_neg hlD, mul_zero]
  -- Evaluate mainSum (lambdaSquared w) = 1 / S_sel
  have hmain : s.mainSum (lambdaSquared w) = 1 / S_sel := by
    rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w]
    have hrew : ∑ l ∈ divisors P, (s.selbergTerms l)⁻¹ *
          (∑ d ∈ divisors P, if l ∣ d then s.nu d * w d else 0) ^ 2 =
        ∑ l ∈ divisors P, (s.selbergTerms l)⁻¹ * ((μ l : ℝ) * y l) ^ 2 :=
      sum_congr rfl fun l hl => by rw [hdiag l hl]
    rw [hrew]
    have hmu_sq : ∀ l ∈ divisors P, ((μ l : ℝ) * y l) ^ 2 = (y l) ^ 2 := by
      intro l hl
      have hsq : Squarefree l := s.squarefree_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hl)
      rw [mul_pow, ArithmeticFunction.moebius_apply_of_squarefree hsq]
      have : (((-1 : ℤ) ^ cardFactors l : ℤ) : ℝ) ^ 2 = 1 := by
        push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this, one_mul]
    rw [sum_congr rfl fun l hl => by rw [hmu_sq l hl]]
    have hD_sub : D ⊆ divisors P := filter_subset _ _
    have hsum_D : ∑ l ∈ divisors P, (s.selbergTerms l)⁻¹ * (y l) ^ 2 =
        ∑ l ∈ D, s.selbergTerms l / S_sel ^ 2 := by
      rw [← Finset.sum_subset hD_sub (fun l _ hlD => by dsimp only [y]; rw [if_neg hlD]; simp)]
      refine sum_congr rfl fun l hlD => ?_
      dsimp only [y]; rw [if_pos hlD]
      have hg0 : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hlD).1)).ne'
      field_simp [hg0, hS_pos.ne']
    rw [hsum_D, ← Finset.sum_div]
    change S_sel / S_sel ^ 2 = 1 / S_sel
    field_simp [hS_pos.ne']
  -- Prove |w d| ≤ 1 for all d
  have hw_abs : ∀ d, |w d| ≤ 1 := by
    intro d
    dsimp only [w]
    split_ifs with hdD
    · have hdP : d ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hdD).1
      have hdZ : d ≤ Z := (mem_filter.mp hdD).2
      have hd_sq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sq.ne_zero
      have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hdP
      have hmu_abs : |(μ d : ℝ)| = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sq]; push_cast; simp
      have hsum_nn : 0 ≤ ∑ l ∈ D.filter (d ∣ ·), y l := sum_nonneg fun l hl => by
        dsimp only [y]; rw [if_pos (mem_filter.mp hl).1]
        exact div_nonneg (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_filter.mp hl).1).1)).le hS_pos.le
      rw [abs_mul, abs_div, hmu_abs, abs_of_pos hnu_pos, abs_of_nonneg hsum_nn]
      have hsum_eq : ∑ l ∈ D.filter (d ∣ ·), y l =
          (s.selbergTerms d / S_sel) * ∑ m ∈ ((divisors P).filter (fun m => Nat.Coprime m d ∧ m ≤ Z / d)), s.selbergTerms m := by
        have h1 : ∑ l ∈ D.filter (d ∣ ·), y l =
            (∑ l ∈ D.filter (d ∣ ·), s.selbergTerms l) / S_sel := by
          rw [Finset.sum_div]; refine sum_congr rfl fun l hl => by dsimp only [y]; rw [if_pos (mem_filter.mp hl).1]
        rw [h1]
        have hbij : ∑ l ∈ D.filter (d ∣ ·), s.selbergTerms l =
            s.selbergTerms d * ∑ m ∈ (divisors P).filter (fun m => Nat.Coprime m d ∧ m ≤ Z / d), s.selbergTerms m := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun l _ => l / d) ?_ ?_ ?_ ?_
          · intro l hl
            obtain ⟨hlD, hdl⟩ := mem_filter.mp hl
            obtain ⟨hlP', hlZ⟩ := mem_filter.mp hlD
            have hlP : l ∣ P := Nat.dvd_of_mem_divisors hlP'
            have hl_sq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
            have hmul : d * (l / d) = l := Nat.mul_div_cancel' hdl
            have hcop : Nat.Coprime d (l / d) := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hl_sq)).1
            refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hdl).trans hlP, hP0⟩, hcop.symm, ?_⟩
            exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, hmul]; exact hlZ)
          · intro l1 hl1 l2 hl2 heq
            have h1 := Nat.mul_div_cancel' (mem_filter.mp hl1).2
            have h2 := Nat.mul_div_cancel' (mem_filter.mp hl2).2
            rw [← h1, ← h2, heq]
          · intro m hm
            obtain ⟨hmP', hcop, hmZd⟩ := mem_filter.mp hm
            have hmP : m ∣ P := Nat.dvd_of_mem_divisors hmP'
            have hdmP : d * m ∣ P := hcop.symm.mul_dvd_of_dvd_of_dvd hdP hmP
            have hdmZ : d * m ≤ Z := by
              have := (Nat.le_div_iff_mul_le hd_pos).mp hmZd; linarith
            exact ⟨d * m, mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdmP, hP0⟩, hdmZ⟩, dvd_mul_right d m⟩,
              Nat.mul_div_cancel_left m hd_pos⟩
          · intro l hl
            obtain ⟨hlD, hdl⟩ := mem_filter.mp hl
            have hl_sq : Squarefree l := s.squarefree_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors (mem_filter.mp hlD).1)
            have hmul : d * (l / d) = l := Nat.mul_div_cancel' hdl
            have hcop : Nat.Coprime d (l / d) := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hl_sq)).1
            conv_lhs => rw [← hmul]
            exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
        rw [hbij]; ring
      rw [hsum_eq]
      -- Use sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv:
      -- (selbergTerms d / nu d) = ∑ k ∣ d, selbergTerms k
      have hdiv_g : s.selbergTerms d / s.nu d = ∑ k ∈ d.divisors, s.selbergTerms k := by
        have h := (s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP).symm
        rw [div_eq_mul_inv, h, ← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP0 hdP]
      have hprod_le : (∑ k ∈ d.divisors, s.selbergTerms k) *
          (∑ m ∈ (divisors P).filter (fun m => Nat.Coprime m d ∧ m ≤ Z / d), s.selbergTerms m) ≤ S_sel := by
        let Mset := (divisors P).filter (fun m => Nat.Coprime m d ∧ m ≤ Z / d)
        rw [Finset.sum_mul]
        have hrew2 : (∑ k ∈ d.divisors, s.selbergTerms k * ∑ m ∈ Mset, s.selbergTerms m) =
            ∑ x ∈ d.divisors ×ˢ Mset, s.selbergTerms (x.1 * x.2) := by
          rw [Finset.sum_product]
          refine sum_congr rfl fun k hk => ?_
          rw [Finset.mul_sum]
          refine sum_congr rfl fun m hm => ?_
          have hkd : k ∣ d := Nat.dvd_of_mem_divisors hk
          have hcop : Nat.Coprime k m := ((mem_filter.mp hm).2.1.symm).coprime_dvd_left hkd
          exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop).symm
        rw [hrew2]
        have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((d.divisors ×ˢ Mset : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro x hx y hy heq
          obtain ⟨hxk, hxm⟩ := mem_product.mp (Finset.mem_coe.mp hx)
          obtain ⟨hyk, hym⟩ := mem_product.mp (Finset.mem_coe.mp hy)
          have hkd1 : x.1 ∣ d := Nat.dvd_of_mem_divisors hxk
          have hkd2 : y.1 ∣ d := Nat.dvd_of_mem_divisors hyk
          have hcm1 : Nat.Coprime x.2 d := (mem_filter.mp hxm).2.1
          have hcm2 : Nat.Coprime y.2 d := (mem_filter.mp hym).2.1
          have hgcd1 : Nat.gcd (x.1 * x.2) d = x.1 := by
            rw [Nat.Coprime.gcd_mul_right_cancel x.1 hcm1, Nat.gcd_eq_left hkd1]
          have hgcd2 : Nat.gcd (y.1 * y.2) d = y.1 := by
            rw [Nat.Coprime.gcd_mul_right_cancel y.1 hcm2, Nat.gcd_eq_left hkd2]
          dsimp only at heq
          have hx1 : x.1 = y.1 := by rw [← hgcd1, heq, hgcd2]
          have hx1_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos hkd1 hd_pos
          have hx2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (by rw [← hx1] at heq; exact heq)
          exact Prod.ext hx1 hx2
        have hmaps : (d.divisors ×ˢ Mset).image (fun x => x.1 * x.2) ⊆ D := by
          intro n hn
          obtain ⟨⟨k, m⟩, hkm, rfl⟩ := mem_image.mp hn
          obtain ⟨hk, hm⟩ := mem_product.mp hkm
          have hkd : k ∣ d := Nat.dvd_of_mem_divisors hk
          obtain ⟨hmP', hcop, hmZd⟩ := mem_filter.mp hm
          have hmP : m ∣ P := Nat.dvd_of_mem_divisors hmP'
          have hkmP : k * m ∣ P := ((hcop.symm).coprime_dvd_left hkd).mul_dvd_of_dvd_of_dvd (hkd.trans hdP) hmP
          have hk_le : k ≤ d := Nat.le_of_dvd hd_pos hkd
          have hkmZ : k * m ≤ Z := by
            calc k * m ≤ d * m := Nat.mul_le_mul_right m hk_le
              _ ≤ d * (Z / d) := Nat.mul_le_mul_left d hmZd
              _ ≤ Z := Nat.mul_div_le Z d
          exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hkmP, hP0⟩, hkmZ⟩
        calc ∑ x ∈ d.divisors ×ˢ Mset, s.selbergTerms (x.1 * x.2)
            = ∑ n ∈ (d.divisors ×ˢ Mset).image (fun x => x.1 * x.2), s.selbergTerms n :=
              (Finset.sum_image (f := s.selbergTerms) hinj).symm
          _ ≤ ∑ n ∈ D, s.selbergTerms n := sum_le_sum_of_subset_of_nonneg hmaps
              fun n hn _ => (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hn).1)).le
      have hlhs_eq : 1 / s.nu d * (s.selbergTerms d / S_sel *
            ∑ m ∈ (divisors P).filter (fun m => Nat.Coprime m d ∧ m ≤ Z / d), s.selbergTerms m) =
          (s.selbergTerms d / s.nu d *
            ∑ m ∈ (divisors P).filter (fun m => Nat.Coprime m d ∧ m ≤ Z / d), s.selbergTerms m) / S_sel := by ring
      rw [hlhs_eq, hdiv_g, div_le_one hS_pos]
      exact hprod_le
    · simp
  -- Bound errSum (lambdaSquared w) ≤ (∑ d ∈ D, R d) ^ 2
  have herr : s.errSum (lambdaSquared w) ≤ (∑ d ∈ D, R d) ^ 2 := by
    rw [errSum]
    have hstep1 : ∀ d ∈ divisors P,
        |lambdaSquared w d| * |s.rem d| ≤
          ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 := by
      intro d hd
      rw [lambdaSquared]
      have htri : |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = d1.lcm d2 then w d1 * w d2 else 0| ≤
          ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
      have hmul := mul_le_mul_of_nonneg_right htri (abs_nonneg (s.rem d))
      refine hmul.trans ?_
      rw [Finset.sum_mul]
      have hrew_in : (∑ d1 ∈ d.divisors, (∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0|) * |s.rem d|) =
          ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 := by
        refine sum_congr rfl fun d1 _ => ?_
        rw [Finset.sum_mul]
        refine sum_congr rfl fun d2 _ => ?_
        split_ifs with heq
        · rw [heq, abs_mul]
        · simp
      rw [hrew_in]
      -- Terms with d1 ∉ D or d2 ∉ D vanish since w d1 = 0 or w d2 = 0
      have hdP : d ∣ P := Nat.dvd_of_mem_divisors hd
      have hsub1 : ∀ d1 ∈ d.divisors,
          (∑ d2 ∈ d.divisors, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0) ≤
          ∑ d2 ∈ D, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 := by
        intro d1 _
        have h1 : (∑ d2 ∈ d.divisors, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0) =
            ∑ d2 ∈ d.divisors.filter (· ∈ D), if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 := by
          symm; refine Finset.sum_filter_of_ne fun d2 _ hne => ?_
          by_contra hnot; exact hne (by dsimp only [w]; rw [if_neg hnot]; simp)
        rw [h1]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2) fun _ _ _ => by split_ifs <;> positivity
      calc (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, (if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0))
          ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ D, (if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0) :=
            sum_le_sum hsub1
        _ = ∑ d1 ∈ d.divisors.filter (· ∈ D), ∑ d2 ∈ D, (if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0) := by
            symm; refine Finset.sum_filter_of_ne fun d1 _ hne => ?_
            by_contra hnot
            exact hne (Finset.sum_eq_zero fun d2 _ => by dsimp only [w]; rw [if_neg hnot]; simp)
        _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, (if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0) :=
            sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2) fun _ _ _ =>
              sum_nonneg fun _ _ => by split_ifs <;> positivity
    calc ∑ d ∈ divisors P, |lambdaSquared w d| * |s.rem d|
        ≤ ∑ d ∈ divisors P, ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 :=
          sum_le_sum hstep1
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ d ∈ divisors P, if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem (d1.lcm d2)| else 0 := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun d1 _ => Finset.sum_comm
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, |w d1| * |w d2| * |s.rem (d1.lcm d2)| := by
          refine sum_congr rfl fun d1 hd1 => sum_congr rfl fun d2 hd2 => ?_
          have hlcm : d1.lcm d2 ∈ divisors P := Nat.mem_divisors.mpr
            ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd1).1) (Nat.dvd_of_mem_divisors (mem_filter.mp hd2).1), hP0⟩
          rw [Finset.sum_ite_eq_of_mem' (divisors P) (d1.lcm d2) _ hlcm]
      _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, R d1 * R d2 := by
          refine sum_le_sum fun d1 hd1 => sum_le_sum fun d2 hd2 => ?_
          have h1 : |w d1| * |w d2| ≤ 1 := by
            calc |w d1| * |w d2| ≤ 1 * 1 := mul_le_mul (hw_abs d1) (hw_abs d2) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc |w d1| * |w d2| * |s.rem (d1.lcm d2)|
              ≤ 1 * (R d1 * R d2) := mul_le_mul h1 (hrem d1 hd1 d2 hd2) (abs_nonneg _) zero_le_one
            _ = R d1 * R d2 := one_mul _
      _ = (∑ d ∈ D, R d) ^ 2 := by
          rw [sq, Finset.sum_mul]
          exact sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have hsift := s.siftedSum_le_mainSum_errSum_of_upperMoebius (lambdaSquared w) (upperMoebius_lambdaSquared w hw1)
  rw [hmain, mul_one_div] at hsift
  linarith


private def sievePrimes (k t : ℕ) : Finset ℕ := (Ioo k t).filter Nat.Prime

private noncomputable def sieveDensity (k t : ℕ) : ℝ :=
  ∏ p ∈ sievePrimes k t, (1 - (k : ℝ) / p)

private def siftedProgression (x Q b k t : ℕ) : Finset ℕ :=
  (Ioc x (2 * x)).filter fun n =>
    n ≡ b [MOD Q] ∧ ∀ p ∈ sievePrimes k t, k ≤ n % p

private lemma mem_sievePrimes {p k t : ℕ} :
    p ∈ sievePrimes k t ↔ k < p ∧ p < t ∧ Nat.Prime p := by
  simp [sievePrimes, and_assoc]

private lemma prod_primes_squarefree {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    Squarefree (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hprime := hP p (mem_insert_self _ _)
    rw [prod_insert hp, Nat.squarefree_mul_iff]
    exact ⟨Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hprime (hP q (mem_insert_of_mem hq))).mpr
        (fun heq => hp (heq ▸ hq)), hprime.squarefree,
      ih fun q hq => hP q (mem_insert_of_mem hq)⟩

private lemma density_pos {k t : ℕ} : 0 < sieveDensity k t := by
  apply Finset.prod_pos
  intro p hp
  have h := mem_sievePrimes.mp hp
  exact sub_pos.mpr ((div_lt_one (by exact_mod_cast h.2.2.pos)).mpr (by exact_mod_cast h.1))

private lemma prime_log_reciprocal_sum {t : ℕ} (ht : 2 ≤ t) :
    ∑ p ∈ t.primesLE, Real.log p / (p : ℝ) ≤ 2 * Real.log t := by
  have htR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hfac := prime_sum_div_log_le_factorial_log t
  rw [← Nat.primesLE_eq_filter_range] at hfac
  have hlog :=
    Real.log_le_log (show (0 : ℝ) < (t.factorial : ℝ) by positivity)
      (show (t.factorial : ℝ) ≤ (t : ℝ)^t by exact_mod_cast Nat.factorial_le_pow t)
  rw [Real.log_pow] at hlog
  have hterm (p : ℕ) (hp : p ∈ t.primesLE) :
      (t : ℝ) * (Real.log p / p) ≤ 2 * ((t / p : ℕ) : ℝ) * Real.log p := by
    have hp' := Nat.mem_primesLE.mp hp
    have hdiv : 1 ≤ t / p := (Nat.le_div_iff_mul_le hp'.2.pos).2 (by simpa using hp'.1)
    have hle : t ≤ 2 * (t / p) * p := by
      have hm := Nat.mod_lt t hp'.2.pos
      have h := Nat.div_add_mod t p
      have h' := Nat.mul_le_mul_left p hdiv
      nlinarith
    have hleR : (t : ℝ) ≤ 2 * ((t / p : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast hle
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp'.2.pos
    calc
      (t : ℝ) * (Real.log p / p) = ((t : ℝ) / p) * Real.log p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hpR).2 hleR)
        (Real.log_natCast_nonneg p)
  apply le_of_mul_le_mul_left _ htR
  calc
    (t : ℝ) * (∑ p ∈ t.primesLE, Real.log p / (p : ℝ)) =
        ∑ p ∈ t.primesLE, (t : ℝ) * (Real.log p / p) := mul_sum .. 
    _ ≤ ∑ p ∈ t.primesLE, 2 * ((t / p : ℕ) : ℝ) * Real.log p := sum_le_sum hterm
    _ = 2 * (∑ p ∈ t.primesLE, ((t / p : ℕ) : ℝ) * Real.log p) := by
      rw [mul_sum]
      exact sum_congr rfl fun p hp => by ring
    _ ≤ (t : ℝ) * (2 * Real.log t) := by nlinarith only [hfac, hlog]

private lemma powerset_log_moment (P : Finset ℕ) (f v : ℕ → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) :
    (∑ A ∈ P.powerset, (∏ p ∈ A, f p) * ∑ p ∈ A, v p) =
      (∏ p ∈ P, (1 + f p)) * ∑ p ∈ P, v p * (f p / (1 + f p)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hdisj : Disjoint P.powerset (P.powerset.image (insert p)) := by
      rw [Finset.disjoint_left]
      intro A hA hA'
      obtain ⟨T, _, rfl⟩ := mem_image.mp hA'
      exact hp (mem_powerset.mp hA (mem_insert_self _ _))
    have hinj : Set.InjOn (insert p) (P.powerset : Set (Finset ℕ)) := by
      intro A hA D hD heq
      have hA' : p ∉ A := fun h => hp (mem_powerset.mp hA h)
      have hD' : p ∉ D := fun h => hp (mem_powerset.mp hD h)
      have h := congrArg (fun T : Finset ℕ => T.erase p) heq
      simpa [erase_insert hA', erase_insert hD'] using h
    rw [powerset_insert, sum_union hdisj, sum_image hinj, prod_insert hp, sum_insert hp]
    have hpA : ∀ A ∈ P.powerset, p ∉ A := fun A hA h => hp (mem_powerset.mp hA h)
    have hsplit :
        (∑ A ∈ P.powerset, (∏ q ∈ insert p A, f q) * ∑ q ∈ insert p A, v q) =
          (f p * v p) * (∑ A ∈ P.powerset, ∏ q ∈ A, f q) +
          f p * (∑ A ∈ P.powerset, (∏ q ∈ A, f q) * ∑ q ∈ A, v q) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro A hA
      rw [prod_insert (hpA A hA), sum_insert (hpA A hA)]
      ring
    rw [hsplit, ← prod_one_add, ih (fun q hq => hf q (mem_insert_of_mem hq))]
    have hne : 1 + f p ≠ 0 := by linarith [hf p (mem_insert_self p P)]
    field_simp
    ring

private lemma sum_divisors_eq_powerset {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (f : ℕ → ℝ) :
    (∑ d ∈ (∏ p ∈ P, p).divisors, f d) =
      ∑ A ∈ P.powerset, f (∏ p ∈ A, p) := by
  have hsq := prod_primes_squarefree hP
  symm
  refine sum_bij (fun A _ => ∏ p ∈ A, p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro A hA
    exact Nat.mem_divisors.mpr
      ⟨Finset.prod_dvd_prod_of_subset _ _ id (mem_powerset.mp hA), hsq.ne_zero⟩
  · intro A hA D hD heq
    simpa only [Nat.primeFactors_prod (fun p hp => hP p (mem_powerset.mp hA hp)),
      Nat.primeFactors_prod (fun p hp => hP p (mem_powerset.mp hD hp))] using
      congrArg Nat.primeFactors heq
  · intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    refine ⟨d.primeFactors, mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree
      (hsq.squarefree_of_dvd hdvd)⟩
    rw [← Nat.primeFactors_prod hP]
    exact Nat.primeFactors_mono hdvd hsq.ne_zero

/-- The first logarithmic moment of the Selberg terms bounds the contribution of
divisors above the sieve level. -/
private lemma selberg_denominator (s : BoundingSieve) {k t e : ℕ}
    (ht : 2 ≤ t) (he : 4 * k ≤ e) (he0 : 0 < e)
    (hP : s.prodPrimes = ∏ p ∈ sievePrimes k t, p)
    (hnu : ∀ p ∈ sievePrimes k t, s.nu p = (k : ℝ) / p) :
    (sieveDensity k t)⁻¹ ≤
      2 * ∑ d ∈ s.prodPrimes.divisors.filter (· ≤ t ^ e), s.selbergTerms d := by
  let P := sievePrimes k t
  let f : ℕ → ℝ := fun p => s.nu p * (1 - s.nu p)⁻¹
  have hpP : ∀ p ∈ P, Nat.Prime p := fun p hp => (mem_sievePrimes.mp hp).2.2
  have hterm (p : ℕ) (hp : p ∈ P) : 0 < s.nu p ∧ s.nu p < 1 := by
    have hd : p ∣ s.prodPrimes := hP ▸ Finset.dvd_prod_of_mem (fun q => q) hp
    exact ⟨s.nu_pos_of_prime p (hpP p hp) hd, s.nu_lt_one_of_prime p (hpP p hp) hd⟩
  have hf (p : ℕ) (hp : p ∈ P) : 0 ≤ f p := by
    have h := hterm p hp
    exact (mul_pos h.1 (inv_pos.mpr (sub_pos.mpr h.2))).le
  have hadd (p : ℕ) (hp : p ∈ P) : 1 + f p = (1 - s.nu p)⁻¹ := by
    have hn := (sub_pos.mpr (hterm p hp).2).ne'
    dsimp [f]
    field_simp
    ring
  have hratio (p : ℕ) (hp : p ∈ P) : f p / (1 + f p) = (k : ℝ) / p := by
    rw [hadd p hp, hnu p hp]
    have hn := (sub_pos.mpr (hterm p hp).2).ne'
    dsimp [f]
    rw [hnu p hp] at hn ⊢
    field_simp
  have hmass : (∏ p ∈ P, (1 + f p)) = (sieveDensity k t)⁻¹ := by
    rw [sieveDensity, ← Finset.prod_inv_distrib]
    exact prod_congr rfl fun p hp => (hadd p hp).trans (by rw [hnu p hp])
  have hsubset (A : Finset ℕ) (hA : A ⊆ P) :
      s.selbergTerms (∏ p ∈ A, p) = ∏ p ∈ A, f p := by
    dsimp only [f]
    rw [s.selbergTerms_apply, Nat.primeFactors_prod (fun p hp => hpP p (hA hp)),
      Finset.prod_mul_distrib]
    congr 1
    have hd : (∏ p ∈ A, p) ∣ s.prodPrimes := by
      rw [hP]
      exact Finset.prod_dvd_prod_of_subset _ _ id hA
    simpa only [Nat.primeFactors_prod fun p hp => hpP p (hA hp)] using
      (s.prod_primeFactors_nu hd).symm
  have hlog (A : Finset ℕ) (hA : A ⊆ P) :
      Real.log ((∏ p ∈ A, p : ℕ) : ℝ) = ∑ p ∈ A, Real.log p := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hpP p (hA hp)).ne_zero
  have htot : (∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d) =
      (sieveDensity k t)⁻¹ := by
    rw [hP, sum_divisors_eq_powerset hpP, ← hmass, Finset.prod_one_add]
    exact sum_congr rfl fun A hA => hsubset A (mem_powerset.mp hA)
  have hmoment :
      (∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d * Real.log d) ≤
        (sieveDensity k t)⁻¹ * (2 * k * Real.log t) := by
    have hs :
        (∑ p ∈ P, Real.log p * ((k : ℝ) / p)) ≤ 2 * k * Real.log t := by
      have hsub : P ⊆ t.primesLE := fun p hp =>
        Nat.mem_primesLE.mpr ⟨(mem_sievePrimes.mp hp).2.1.le, (hpP p hp)⟩
      calc
        _ = (k : ℝ) * (∑ p ∈ P, Real.log p / p) := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ (k : ℝ) * (2 * Real.log t) := by
          exact mul_le_mul_of_nonneg_left
            ((sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity).trans
              (prime_log_reciprocal_sum ht)) (by positivity)
        _ = _ := by ring
    rw [hP, sum_divisors_eq_powerset hpP]
    calc
      _ = ∑ A ∈ P.powerset, (∏ p ∈ A, f p) * ∑ p ∈ A, Real.log p :=
        sum_congr rfl fun A hA => by
          rw [hsubset A (mem_powerset.mp hA), hlog A (mem_powerset.mp hA)]
      _ = (sieveDensity k t)⁻¹ * ∑ p ∈ P, Real.log p * ((k : ℝ) / p) := by
        rw [powerset_log_moment P f (fun p => Real.log p) hf, hmass]
        congr 1
        exact sum_congr rfl fun p hp => by rw [hratio p hp]
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (density_pos (k := k) (t := t)).le)
  let D := s.prodPrimes.divisors
  let Z := t ^ e
  have hlogZ : Real.log (Z : ℝ) = (e : ℝ) * Real.log t := by
    simp [Z, Real.log_pow]
  have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hlogZpos : 0 < Real.log (Z : ℝ) := by rw [hlogZ]; positivity
  have htail : Real.log (Z : ℝ) * (∑ d ∈ D.filter (fun d => ¬ d ≤ Z), s.selbergTerms d) ≤
      ∑ d ∈ D, s.selbergTerms d * Real.log d := by
    let T := D.filter (fun d => ¬ d ≤ Z)
    change Real.log (Z : ℝ) * (∑ d ∈ T, s.selbergTerms d) ≤ _
    rw [mul_sum]
    calc
      _ ≤ ∑ d ∈ T, s.selbergTerms d * Real.log d := by
        apply sum_le_sum
        intro d hd
        have hgt : Z < d := lt_of_not_ge (mem_filter.mp hd).2
        have hpos : (0 : ℝ) < Z := by dsimp [Z]; positivity
        have hle : (Z : ℝ) ≤ d := by exact_mod_cast hgt.le
        rw [mul_comm (Real.log (Z : ℝ))]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle)
          (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d hd _ =>
        mul_nonneg (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
          (Real.log_natCast_nonneg d)
  have hhalf : (∑ d ∈ D.filter (fun d => ¬ d ≤ Z), s.selbergTerms d) ≤
      (sieveDensity k t)⁻¹ / 2 := by
    have hbound : (sieveDensity k t)⁻¹ * (2 * k * Real.log t) ≤
        Real.log (Z : ℝ) * ((sieveDensity k t)⁻¹ / 2) := by
      rw [hlogZ]
      have hke : (4 : ℝ) * k ≤ e := by exact_mod_cast he
      have h := mul_le_mul_of_nonneg_right hke
        (mul_nonneg (inv_nonneg.mpr (density_pos (k := k) (t := t)).le) hlogt.le)
      nlinarith only [h]
    exact le_of_mul_le_mul_left (htail.trans (hmoment.trans hbound)) hlogZpos
  have hsplit := sum_filter_add_sum_filter_not D (fun d => d ≤ Z) s.selbergTerms
  change (∑ d ∈ D.filter (· ≤ Z), s.selbergTerms d) +
      (∑ d ∈ D.filter (fun d => ¬ d ≤ Z), s.selbergTerms d) = _ at hsplit
  rw [htot] at hsplit
  linarith


private lemma sum_progression_fibers (A : Finset ℕ) (f : ℕ → ℕ) (C : ℕ → Prop)
    [DecidablePred C] :
    (∑ d ∈ A.image f, if C d then (((A.filter (fun n => f n = d)).card : ℕ) : ℝ) else 0)
      = ((A.filter (fun n => C (f n))).card : ℝ) := by
  simp_rw [← Finset.sum_filter]
  have himage : (A.image f).filter C = (A.filter (fun n => C (f n))).image f := by
    ext d
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨n, hn, rfl⟩, hc⟩
      exact ⟨n, ⟨hn, hc⟩, rfl⟩
    · rintro ⟨n, ⟨hn, hc⟩, rfl⟩
      exact ⟨⟨n, hn, rfl⟩, hc⟩
  rw [himage, ← Nat.cast_sum, Nat.cast_inj]
  convert (Finset.card_eq_sum_card_fiberwise
    (s := A.filter (fun n => C (f n))) (t := (A.filter (fun n => C (f n))).image f)
    (fun n hn => mem_image_of_mem f hn)).symm using 1
  apply sum_congr rfl
  intro d hd
  have hc : C d := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hd
    exact (mem_filter.mp hn).2
  congr 1
  ext n
  simp only [mem_filter]
  grind

/-- The upper sieve in one residue class retains the full Euler-product density
when the progression modulus is coprime to the sieve primes. -/
private lemma sifted_progression_bound (x Q b k t e : ℕ) (hQ : 0 < Q)
    (hk : 1 ≤ k) (ht : 2 ≤ t) (he : 4 * k ≤ e)
    (hcop : ∀ p ∈ sievePrimes k t, Q.Coprime p) :
    ((siftedProgression x Q b k t).card : ℝ) ≤
      2 * ((x : ℝ) / Q) * sieveDensity k t + ((t ^ e : ℕ) : ℝ)^4 := by
  let P := sievePrimes k t
  let m := ∏ p ∈ P, p
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp => (mem_sievePrimes.mp hp).2.2
  have hm := prod_primes_squarefree hP
  have hpf : m.primeFactors = P := Nat.primeFactors_prod hP
  let A := (Ioc x (2 * x)).filter fun n => n ≡ b [MOD Q]
  let badProd : ℕ → ℕ := fun n => ∏ p ∈ P.filter (fun p => n % p < k), p
  have hbad (n : ℕ) : (badProd n).primeFactors = P.filter (fun p => n % p < k) :=
    Nat.primeFactors_prod fun p hp => hP p (mem_filter.mp hp).1
  have hbad0 (n : ℕ) : badProd n ≠ 0 :=
    (prod_primes_squarefree fun p hp => hP p (mem_filter.mp hp).1).ne_zero
  let nu : ArithmeticFunction ℝ := ArithmeticFunction.prodPrimeFactors (fun p => (k : ℝ) / p)
  have hnu (d : ℕ) (hd : d ≠ 0) : nu d = localDensity k d :=
    ArithmeticFunction.prodPrimeFactors_apply hd
  have hnuPrime (p : ℕ) (hp : Nat.Prime p) : nu p = (k : ℝ) / p := by
    rw [hnu p hp.ne_zero, localDensity, hp.primeFactors, prod_singleton]
  let s : BoundingSieve := {
    support := A.image badProd
    prodPrimes := m
    prodPrimes_squarefree := hm
    weights := fun d => ((A.filter (fun n => badProd n = d)).card : ℝ)
    weights_nonneg := fun _ => by positivity
    totalMass := (x : ℝ) / Q
    nu := nu
    nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
    nu_pos_of_prime := fun p hp _ => by
      rw [hnuPrime p hp]
      exact div_pos (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hp.pos)
    nu_lt_one_of_prime := fun p hp hpd => by
      have hmem : p ∈ P := by rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hp, hpd, hm.ne_zero⟩
      rw [hnuPrime p hp]
      exact (div_lt_one (by exact_mod_cast hp.pos)).2 (by exact_mod_cast (mem_sievePrimes.mp hmem).1)
  }
  have hnu' (p : ℕ) (hp : p ∈ P) : s.nu p = (k : ℝ) / p := hnuPrime p (hP p hp)
  have hcount : s.siftedSum = ((siftedProgression x Q b k t).card : ℝ) := by
    change (∑ d ∈ A.image badProd, if m.Coprime d then _ else 0) = _
    rw [sum_progression_fibers]
    congr 1
    congr 1
    ext n
    simp only [siftedProgression, A, mem_filter]
    have hcond : m.Coprime (badProd n) ↔ ∀ p ∈ P, k ≤ n % p := by
      constructor
      · intro hc p hp
        by_contra! h
        have hdiv : p ∣ badProd n := by
          exact Nat.dvd_of_mem_primeFactors (by rw [hbad n]; exact mem_filter.mpr ⟨hp, h⟩)
        have hd : p ∣ m := Finset.dvd_prod_of_mem (fun q => q) hp
        exact (hP p hp).not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd hdiv)
      · intro h
        have hempty : P.filter (fun p => n % p < k) = ∅ :=
          filter_eq_empty_iff.mpr (fun p hp => not_lt_of_ge (h p hp))
        simp [badProd, hempty]
    simp only [hcond, and_assoc, P]
  have hmult (d : ℕ) (hd : d ∣ m) :
      s.multSum d = (((Ioc x (2 * x)).filter (fun n =>
        n ≡ b [MOD Q] ∧ ∀ p ∈ d.primeFactors, n % p < k)).card : ℝ) := by
    change (∑ j ∈ A.image badProd, if d ∣ j then _ else 0) = _
    rw [sum_progression_fibers]
    congr 1
    congr 1
    ext n
    simp only [A, mem_filter, and_assoc]
    have hsub : d.primeFactors ⊆ P := hpf ▸ Nat.primeFactors_mono hd hm.ne_zero
    have hsq := hm.squarefree_of_dvd hd
    have hiff : d ∣ badProd n ↔ ∀ p ∈ d.primeFactors, n % p < k := by
      constructor
      · intro hd' p hp
        have hmem := Nat.primeFactors_mono hd' (hbad0 n) hp
        rw [hbad n] at hmem
        exact (mem_filter.mp hmem).2
      · intro hh
        rw [← Nat.prod_primeFactors_of_squarefree hsq]
        exact Finset.prod_dvd_prod_of_subset _ _ id fun p hp => mem_filter.mpr ⟨hsub hp, hh p hp⟩
    rw [hiff]
  have hrem (d : ℕ) (hd : d ∣ m) : |s.rem d| ≤ (d : ℝ) := by
    have hd0 := (hm.squarefree_of_dvd hd).ne_zero
    have hsub : d.primeFactors ⊆ P := hpf ▸ Nat.primeFactors_mono hd hm.ne_zero
    have h := progression_forbidden_count_error x Q b k d hQ hk fun p hp =>
      ⟨hP p (hsub hp), (mem_sievePrimes.mp (hsub hp)).1, hcop p (hsub hp)⟩
    rw [BoundingSieve.rem, hmult d hd]
    change |_ - nu d * ((x : ℝ) / Q)| ≤ _
    rw [hnu d hd0, mul_comm (localDensity k d)]
    refine h.trans ?_
    calc
      (k : ℝ)^d.primeFactors.card = ∏ _ ∈ d.primeFactors, (k : ℝ) := by simp
      _ ≤ ∏ p ∈ d.primeFactors, (p : ℝ) :=
        prod_le_prod (fun _ _ => by positivity) fun p hp =>
          by exact_mod_cast (mem_sievePrimes.mp (hsub hp)).1.le
      _ = (d : ℝ) := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hm.squarefree_of_dvd hd)]
  let Z := t ^ e
  let D := m.divisors.filter (· ≤ Z)
  have hZ : 1 ≤ Z := Nat.one_le_pow _ _ (by omega)
  have hden : (sieveDensity k t)⁻¹ ≤ 2 * ∑ d ∈ D, s.selbergTerms d :=
    selberg_denominator s ht he (by omega) rfl hnu'
  have hD : D ⊆ Icc 1 Z := fun d hd => mem_Icc.mpr
    ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hm.ne_zero (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)),
      (mem_filter.mp hd).2⟩
  have herr : (∑ d ∈ D, (d : ℝ)) ^ 2 ≤ ((Z : ℕ) : ℝ) ^ 4 := by
    have hc : D.card ≤ Z := (card_le_card hD).trans (by simp)
    have hs : (∑ d ∈ D, (d : ℝ)) ≤ (Z : ℝ)^2 := by
      calc
        _ ≤ ∑ _ ∈ D, (Z : ℝ) := sum_le_sum fun d hd => by exact_mod_cast (mem_Icc.mp (hD hd)).2
        _ = (D.card : ℝ) * Z := by simp
        _ ≤ _ := by have h := mul_le_mul_of_nonneg_right (show (D.card : ℝ) ≤ Z by exact_mod_cast hc)
                        (show (0 : ℝ) ≤ Z by positivity)
                    nlinarith only [h]
    have := pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hs 2
    nlinarith only [this]
  have hmain : s.totalMass / (∑ d ∈ D, s.selbergTerms d) ≤
      2 * ((x : ℝ) / Q) * sieveDensity k t := by
    have hv : 0 < sieveDensity k t := density_pos
    have hsum : 0 < ∑ d ∈ D, s.selbergTerms d := by linarith [inv_pos.mpr hv]
    apply (div_le_iff₀ hsum).2
    change (x : ℝ) / Q ≤ 2 * ((x : ℝ) / Q) * _ * _
    have h := mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀' hv).mp hden)
                (show 0 ≤ (x : ℝ) / Q by positivity)
    nlinarith only [h]
  rw [← hcount]
  refine (selberg_upper_bound s hZ (fun d => (d : ℝ)) (fun _ => by positivity)
    (fun d hd j hj => ?_)).trans (add_le_add hmain herr)
  have hdvd : d.lcm j ∣ m := Nat.lcm_dvd
    (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) (Nat.dvd_of_mem_divisors (mem_filter.mp hj).1)
  refine (hrem _ hdvd).trans ?_
  exact_mod_cast Nat.le_of_dvd
    (Nat.mul_pos (mem_Icc.mp (hD hd)).1 (mem_Icc.mp (hD hj)).1) (Nat.lcm_dvd_mul d j)

private lemma all_integer_product {k n : ℕ} (hkn : k ≤ n) :
    ∏ p ∈ Ioc k n, (1 - (k : ℝ) / p) = ((n.choose k : ℕ) : ℝ)⁻¹ := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.prod_Ioc_succ_top hn, ih]
    have h := Nat.choose_mul_succ_eq n k
    have hR : (n.choose k : ℝ) * ((n : ℝ) + 1) =
        ((n + 1).choose k : ℝ) * ((n : ℝ) + 1 - k) := by
      have hl := congrArg (fun m : ℕ => (m : ℝ)) h
      push_cast [Nat.cast_sub (show k ≤ n + 1 by omega)] at hl
      exact hl
    have hn' : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hn
    have hs' : ((n + 1).choose k : ℝ) ≠ 0 :=
      by exact_mod_cast Nat.choose_ne_zero (hn.trans (Nat.le_succ n))
    push_cast
    field_simp
    linarith only [hR]

private lemma density_lower {k t : ℕ} (hkt : k < t) (ht : 1 ≤ t) :
    ((t : ℝ)^k)⁻¹ ≤ sieveDensity k t := by
  have hsub : sievePrimes k t ⊆ Ioc k (t - 1) := by
    intro p hp
    have h := mem_sievePrimes.mp hp
    exact mem_Ioc.mpr ⟨h.1, by omega⟩
  have hall : (∏ p ∈ Ioc k (t - 1), (1 - (k : ℝ) / p)) ≤ sieveDensity k t := by
    exact prod_le_prod_of_subset_of_le_one hsub
      (fun p hp => sub_nonneg.mpr ((div_le_one (by exact_mod_cast (show 0 < p from Nat.zero_lt_of_lt (mem_Ioc.mp hp).1))).2
        (by exact_mod_cast (mem_Ioc.mp hp).1.le))) (fun p _ _ => by
        have h : (0 : ℝ) ≤ (k : ℝ) / p := by positivity
        linarith)
  rw [all_integer_product (show k ≤ t - 1 by omega)] at hall
  refine (inv_anti₀ (by exact_mod_cast Nat.choose_pos (show k ≤ t - 1 by omega)) ?_).trans hall
  exact_mod_cast (Nat.choose_le_pow (t - 1) k).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)


private lemma close_prime_power_mass_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (k t : ℕ), 3 ≤ k → 2 ≤ t →
    closePrimeMass (t ^ (300 * k ^ 99)) (t ^ (600 * k ^ 96)) (t ^ (202 * k ^ 100))
      ≤ C / (k : ℝ)^3 := by
  obtain ⟨H, hH, hπ⟩ := prime_counting_bound
  let A : ℝ := 4 * (2 * H / Real.log 2)^2
  refine ⟨5 * A, by dsimp [A]; positivity, ?_⟩
  intro k t hk ht
  let N := Nat.log 2 t
  let J := N * (300 * k ^ 96)
  let R := N * (300 * k ^ 99)
  let G := (N + 1) * (600 * k ^ 96)
  let Q := (N + 1) * (202 * k ^ 100)
  have hN : 1 ≤ N := Nat.le_log_of_pow_le (by decide) (by simpa using ht)
  have low : 2 ^ N ≤ t := Nat.pow_log_le_self 2 (by omega)
  have high : t ≤ 2 ^ (N + 1) := (Nat.lt_pow_succ_log_self (by decide) t).le
  have hJ : 2 ≤ J := by
    have hp : 1 ≤ k ^ 96 := Nat.one_le_pow _ _ (by omega)
    dsimp [J]
    nlinarith
  have hR : R = J * k ^ 3 := by dsimp [R, J]; ring
  have hG : G ≤ 4 * J := by
    dsimp [G, J]
    nlinarith only [Nat.mul_le_mul_right (600 * k ^ 96) (show N + 1 ≤ 2 * N by omega)]
  have hk3 : 27 ≤ k ^ 3 := by exact Nat.pow_le_pow_left hk 3
  have hRbound : 2 * (G + 1) ≤ R := by rw [hR]; nlinarith
  have hlow : 2 ^ R ≤ t ^ (300 * k ^ 99) := by
    dsimp [R]
    rw [pow_mul]
    exact Nat.pow_le_pow_left low _
  have hhigh : t ^ (600 * k ^ 96) ≤ 2 ^ G := by
    change t ^ (600 * k ^ 96) ≤ 2 ^ ((N + 1) * (600 * k ^ 96))
    rw [pow_mul 2]
    exact Nat.pow_le_pow_left high _
  have hhigh' : t ^ (202 * k ^ 100) ≤ 2 ^ Q := by
    change t ^ (202 * k ^ 100) ≤ 2 ^ ((N + 1) * (202 * k ^ 100))
    rw [pow_mul 2]
    exact Nat.pow_le_pow_left high _
  refine (close_prime_mass_bound hH hπ (by omega) hRbound hlow hhigh hhigh').trans ?_
  rw [hR]
  change A * ((G + 2 : ℕ) : ℝ) / ((J * k ^ 3 : ℕ) : ℝ) ≤ _
  have hJ' : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h : ((G + 2 : ℕ) : ℝ) ≤ 5 * (J : ℝ) := by exact_mod_cast (show G + 2 ≤ 5 * J by omega)
  push_cast
  apply (div_le_div_iff₀ (mul_pos hJ' (pow_pos hk' _)) (pow_pos hk' _)).2
  push_cast at h
  nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hA (pow_nonneg hk'.le 3))]

private lemma modEq_of_dvd_sub {n i d : ℕ} (hi : i ≤ n) (hd : d ∣ n - i) :
    n ≡ i [MOD d] := ((Nat.modEq_iff_dvd' hi).2 hd).symm

private lemma prime_dvd_choose_of_mod_lt {n k p : ℕ} (hp : Nat.Prime p) (hkp : k < p) (hmod : n % p < k) : p ∣ n.choose k := by
  have hi : n % p ≤ n := Nat.mod_le _ _
  have hcong : n % p ≡ n [MOD p] := Nat.mod_modEq n p
  have hdiv : p ∣ n - n % p := (Nat.modEq_iff_dvd' hi).1 hcong
  have hprod : p ∣ n.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    exact hdiv.trans (dvd_prod_of_mem (fun i => n - i) (mem_range.mpr hmod))
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod
  exact (hp.dvd_mul.mp hprod).resolve_left (fun h => hkp.not_ge ((hp.dvd_factorial).1 h))

/-- Each pair of primes and each pair of shifts determines a progression.
The reciprocal prime-pair sum controls the sum of these progression densities. -/
private lemma count_close_pairs (S : Finset ℕ) {x M a k t e W V U : ℕ}
    (hS : S ⊆ siftedProgression x M a k t)
    (hM : 0 < M) (hk : 1 ≤ k) (ht : 2 ≤ t) (he : 4 * k ≤ e)
    (hcM : ∀ p, p.Prime → k < p → M.Coprime p) (hkt : k ≤ t) (hWt : t ≤ W) :
    let E := S.filter fun n => ∃ i j : Fin k, i ≠ j ∧ ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ W < q ∧ q < p ∧ p < V * q ∧ p ≤ U ∧
        n ≡ i.val [MOD p] ∧ n ≡ j.val [MOD q]
    (E.card : ℝ) ≤
      (k : ℝ)^2 * (2 * ((x : ℝ) / M * sieveDensity k t) * closePrimeMass W V U +
        (U : ℝ)^2 * (((t ^ e : ℕ) : ℝ)^4)) := by
  intro E
  let P := closePrimePairs W V U
  let I : Finset (Fin k × Fin k) := univ
  let C (pq : ℕ × ℕ) (ij : Fin k × Fin k) := S.filter fun n =>
    n ≡ ij.1.val [MOD pq.1] ∧ n ≡ ij.2.val [MOD pq.2]
  let A : ℝ := 2 * ((x : ℝ) / M * sieveDensity k t)
  let R : ℝ := ((t ^ e : ℕ) : ℝ)^4
  have hcover : E ⊆ P.biUnion fun pq => I.biUnion (C pq) := by
    intro n hn
    obtain ⟨hn, i, j, _, p, q, hp, hq, hWq, hqp, hVp, hUp, hnp, hnq⟩ := mem_filter.mp hn
    have hpq : (p, q) ∈ P := mem_filter.mpr ⟨mem_product.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hUp, hp⟩, Nat.mem_primesLE.mpr ⟨hqp.le.trans hUp, hq⟩⟩,
      hWq, hqp, hVp⟩
    exact mem_biUnion.mpr ⟨(p, q), hpq,
      mem_biUnion.mpr ⟨(i, j), mem_univ _, mem_filter.mpr ⟨hn, hnp, hnq⟩⟩⟩
  have hbound (pq : ℕ × ℕ) (hpq : pq ∈ P) (ij : Fin k × Fin k) :
      ((C pq ij).card : ℝ) ≤ A * (1 / ((pq.1 * pq.2 : ℕ) : ℝ)) + R := by
    obtain ⟨hpq, hWq, hqp, _⟩ := mem_filter.mp hpq
    have hp := (Nat.mem_primesLE.mp (mem_product.mp hpq).1).2
    have hq := (Nat.mem_primesLE.mp (mem_product.mp hpq).2).2
    have hpqcop := (Nat.coprime_primes hp hq).2 hqp.ne'
    have hMc := (hcM _ hp (by omega)).mul_right (hcM _ hq (by omega))
    let c := Nat.chineseRemainder hpqcop ij.1.val ij.2.val
    let b := Nat.chineseRemainder hMc a c.val
    have hsub : C pq ij ⊆ siftedProgression x (M * (pq.1 * pq.2)) b.val k t := by
      intro n hn
      obtain ⟨hnS, hnp, hnq⟩ := mem_filter.mp hn
      obtain ⟨hI, hnM, hrough⟩ := mem_filter.mp (hS hnS)
      have hnc : n ≡ c.val [MOD pq.1 * pq.2] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hpqcop).mp
          ⟨hnp.trans c.property.1.symm, hnq.trans c.property.2.symm⟩
      exact mem_filter.mpr ⟨hI, (Nat.modEq_and_modEq_iff_modEq_mul hMc).mp
        ⟨hnM.trans b.property.1.symm, hnc.trans b.property.2.symm⟩, hrough⟩
    have hc (r : ℕ) (hr : r ∈ sievePrimes k t) :
        (M * (pq.1 * pq.2)).Coprime r := by
      have hr' := mem_sievePrimes.mp hr
      exact (hcM r hr'.2.2 hr'.1).mul_left
        (((Nat.coprime_primes hp hr'.2.2).mpr (by omega)).mul_left
          ((Nat.coprime_primes hq hr'.2.2).mpr (by omega)))
    refine (show ((C pq ij).card : ℝ) ≤ _ by exact_mod_cast card_le_card hsub).trans
      ((sifted_progression_bound x _ b.val k t e (Nat.mul_pos hM (Nat.mul_pos hp.pos hq.pos))
        hk ht he hc).trans_eq ?_)
    dsimp [A, R]
    push_cast
    ring
  have hcardP : P.card ≤ U ^ 2 := by
    calc
      P.card ≤ (U.primesLE ×ˢ U.primesLE).card := card_filter_le _ _
      _ = U.primeCounting * U.primeCounting := by
        rw [Finset.card_product, Nat.primesLE_card_eq_primeCounting]
      _ ≤ U ^ 2 := by
        simpa [pow_two] using Nat.mul_le_mul (prime_counting_le_self U) (prime_counting_le_self U)
  have hcard : E.card ≤ ∑ pq ∈ P, ∑ ij ∈ I, (C pq ij).card :=
    (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum fun pq _ => card_biUnion_le))
  calc
    (E.card : ℝ) ≤ ∑ pq ∈ P, ∑ ij ∈ I, ((C pq ij).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ pq ∈ P, ∑ _ij ∈ I, (A * (1 / ((pq.1 * pq.2 : ℕ) : ℝ)) + R) :=
      sum_le_sum fun pq hpq => sum_le_sum fun ij _ => hbound pq hpq ij
    _ = (k : ℝ)^2 * (A * closePrimeMass W V U + P.card * R) := by
      simp only [I, sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      simp only [pow_two, closePrimeMass, P, Nat.cast_mul]
    _ ≤ _ := by
      have hP : (P.card : ℝ) ≤ (U : ℝ)^2 := by exact_mod_cast hcardP
      dsimp only [A, R] at *
      gcongr


private lemma mem_shift_modulus_prime {k p : ℕ}
    (hp : Nat.Prime p)
    (hd : p ∣ ∏ q ∈ (range (k + 1)).filter Nat.Prime, q ^ (Nat.log q k + 1)) :
    p ≤ k := by
  obtain ⟨q, hq, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have hq' := mem_filter.mp hq
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq'.2).1 (hp.dvd_of_dvd_pow hdiv)
  have := mem_range.mp hq'.1
  omega

private lemma coprime_of_rough_and_small {M d k t : ℕ} (hkt : k < t)
    (hm : ∀ p, p.Prime → p ∣ M → p ≤ k) (hd : Rough t d) : M.Coprime d := by
  apply Nat.coprime_of_dvd
  intro p hp hm' hd'
  exact hd p hp ((hm p hp hm').trans_lt hkt) hd'

private lemma rough_of_dvd {t d n : ℕ} (hn : Rough t n) (hd : d ∣ n) : Rough t d :=
  fun p hp hpt hpd => hn p hp hpt (hpd.trans hd)

private lemma rough_lower {t d : ℕ} (hd : 1 < d) (hr : Rough t d) : t ≤ d := by
  have hpr := Nat.minFac_prime (n := d) (by omega)
  have hdiv := Nat.minFac_dvd d
  have hlow : t ≤ d.minFac := le_of_not_gt fun hlt => hr _ hpr hlt hdiv
  exact hlow.trans (Nat.le_of_dvd (by omega) hdiv)

private lemma modEq_prod_of_pairwise {ι : Type*} [DecidableEq ι] (T : Finset ι)
    {w : ι → ℕ} {a b : ℕ}
    (hc : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (w i).Coprime (w j))
    (hm : ∀ i ∈ T, a ≡ b [MOD w i]) : a ≡ b [MOD ∏ i ∈ T, w i] := by
  induction T using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert j T hj ih =>
    rw [prod_insert hj, ← Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.prod_right ?_)]
    · exact ⟨hm j (mem_insert_self _ _), ih
        (fun i hi l hl => hc i (mem_insert_of_mem hi) l (mem_insert_of_mem hl))
        (fun i hi => hm i (mem_insert_of_mem hi))⟩
    · exact fun l hl => hc j (mem_insert_self _ _) l (mem_insert_of_mem hl)
        (fun heq => hj (heq ▸ hl))

private lemma count_shift_progression (S : Finset ℕ) {x M a k t e : ℕ} (w : Fin k → ℕ)
    (hS : S ⊆ siftedProgression x M a k t) (hM : 0 < M)
    (hMsmall : ∀ p, p.Prime → p ∣ M → p ≤ k)
    (hk : 1 ≤ k) (ht : 2 ≤ t) (hkt : k < t) (he : 4 * k ≤ e)
    (hw : ∀ i, 0 < w i) (hcop : ∀ i j, i ≠ j → (w i).Coprime (w j))
    (hrough : Rough t (∏ i, w i)) :
    (((S.filter fun n => ∀ i : Fin k, n ≡ i.val [MOD w i]).card : ℕ) : ℝ) ≤
      2 * ((x : ℝ) / M * sieveDensity k t) / ((∏ i, w i : ℕ) : ℝ) +
        ((t ^ e : ℕ) : ℝ)^4 := by
  let d := ∏ i, w i
  have hd : 0 < d := prod_pos fun i _ => hw i
  have hc : M.Coprime d := coprime_of_rough_and_small hkt hMsmall hrough
  have hpair : ((univ : Finset (Fin k)) : Set (Fin k)).Pairwise (fun i j => (w i).Coprime (w j)) :=
    fun i _ j _ hij => hcop i j hij
  let c := Nat.chineseRemainderOfFinset Fin.val w univ (fun i _ => (hw i).ne') hpair
  let b := Nat.chineseRemainder hc a c.val
  have hsub : (S.filter fun n => ∀ i : Fin k, n ≡ i.val [MOD w i]) ⊆
      siftedProgression x (M * d) b.val k t := by
    intro n hn
    obtain ⟨hnS, hnw⟩ := mem_filter.mp hn
    obtain ⟨hI, hnM, hnR⟩ := mem_filter.mp (hS hnS)
    have hnc : n ≡ c.val [MOD d] :=
      modEq_prod_of_pairwise univ (fun i _ j _ => hcop i j)
        (fun i hi => (hnw i).trans (c.property i hi).symm)
    exact mem_filter.mpr ⟨hI, (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨hnM.trans b.property.1.symm, hnc.trans b.property.2.symm⟩, hnR⟩
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  refine (sifted_progression_bound x (M * d) b.val k t e (Nat.mul_pos hM hd) hk ht he
    (fun p hp => ?_)).trans_eq ?_
  · have hp' := mem_sievePrimes.mp hp
    have hleft : M.Coprime p := (hp'.2.2.coprime_iff_not_dvd.2
      (fun hpM => hp'.1.not_ge (hMsmall p hp'.2.2 hpM))).symm
    have hright : d.Coprime p := (hp'.2.2.coprime_iff_not_dvd.2
      (hrough p hp'.2.2 hp'.2.1)).symm
    exact hleft.mul_left hright
  · change 2 * ((x : ℝ) / ((M * d : ℕ) : ℝ)) * sieveDensity k t + _ =
      2 * ((x : ℝ) / M * sieveDensity k t) / (d : ℝ) + _
    push_cast
    ring

private def divisorAllocations {k : ℕ} (D v t : ℕ) (i : Fin k) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun j : Fin k => if j = i then {v} else D.divisors).filter fun w =>
    (∏ j, w j) = v * D ∧ (∀ j l, j ≠ l → (w j).Coprime (w l)) ∧
      Rough t (∏ j, w j)

private lemma card_divisor_allocations {k D v t a : ℕ} {i : Fin k}
    (ht : 1 < t) (hD : 0 < D) (hDr : Rough t D) (hDpow : D ≤ t ^ a) :
    (divisorAllocations D v t i).card ≤ (2 ^ a) ^ k := by
  have hdiv := rough_divisor_card_bound ht hD.ne' hDr
    (hDpow.trans_lt (Nat.pow_lt_pow_right ht (Nat.lt_succ_self a)))
  calc
    _ ≤ (Fintype.piFinset fun j : Fin k => if j = i then {v} else D.divisors).card :=
      card_filter_le _ _
    _ = ∏ j : Fin k, (if j = i then {v} else D.divisors : Finset ℕ).card :=
      Fintype.card_piFinset _
    _ ≤ ∏ _j : Fin k, 2 ^ a := by
      apply Finset.prod_le_prod'
      intro j hj
      split_ifs with h
      · simpa using (Nat.one_le_pow a 2 (by decide))
      · exact hdiv
    _ = _ := by simp

private def switchCofactors (t Y : ℕ) : Finset ℕ := (Icc 2 Y).filter (Rough t)

private def switchWindow (t D g : ℕ) : Finset ℕ :=
  (Icc 1 D).filter fun v => Rough t v ∧ D ≤ 2 * g * v

private lemma count_switch_congruences (S : Finset ℕ) {x M a k t e Y A₀ : ℕ}
    (g : Fin k → ℕ) (hS : S ⊆ siftedProgression x M a k t)
    (hM : 0 < M) (hMsmall : ∀ p, p.Prime → p ∣ M → p ≤ k)
    (hk : 1 ≤ k) (ht : 3 ≤ t) (hkt : k < t) (he : 4 * k ≤ e)
    (hg : ∀ i, 0 < g i ∧ 8 * g i ≤ t)
    (hY : Y ≤ t ^ A₀) (C : ℝ) (hC : 0 < C)
    (hwindow : ∀ (z D g a : ℕ), 3 ≤ z → 0 < g → 8 * g ≤ D → D ≤ z ^ a →
      (∑ v ∈ switchWindow z D g, (1 : ℝ) / v) ≤ C * g * (2 + (a : ℝ)) / Real.log z) :
    let E := S.filter fun n => ∃ i : Fin k, ∃ D ∈ switchCofactors t Y, ∃ v ∈ switchWindow t D (g i),
      ∃ w ∈ divisorAllocations D v t i, ∀ j : Fin k, n ≡ j.val [MOD w j]
    (E.card : ℝ) ≤
      2 * ((x : ℝ) / M * sieveDensity k t) *
        ((((2 : ℝ) ^ A₀) ^ k) * C * (2 + (A₀ : ℝ))^2 * (∑ i, (g i : ℝ)) / Real.log t) +
      (((2 : ℝ) ^ A₀) ^ k) * (k : ℝ) * (Y : ℝ)^2 * (((t ^ e : ℕ) : ℝ)^4) := by
  intro E
  let P := switchCofactors t Y
  let J (i : Fin k) (D : ℕ) := switchWindow t D (g i)
  let A (i : Fin k) (D v : ℕ) := divisorAllocations D v t i
  let N (w : Fin k → ℕ) := S.filter fun n => ∀ j : Fin k, n ≡ j.val [MOD w j]
  let L : ℝ := (x : ℝ) / M * sieveDensity k t
  let R : ℝ := (((t ^ e : ℕ) : ℝ)^4)
  let K : ℝ := ((2 : ℝ) ^ A₀) ^ k
  let B (i : Fin k) : ℝ := C * g i * (2 + (A₀ : ℝ)) / Real.log t
  have hL : 0 ≤ L := mul_nonneg (by positivity) density_pos.le
  have hB (i : Fin k) : 0 ≤ B i := by dsimp [B]; positivity
  have hcover : E ⊆ (univ : Finset (Fin k)).biUnion fun i =>
      P.biUnion fun D => (J i D).biUnion fun v => (A i D v).biUnion N := by
    intro n hn
    obtain ⟨hn, i, D, hD, v, hv, w, hw, hcond⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr ⟨D, hD, mem_biUnion.mpr
      ⟨v, hv, mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨hn, hcond⟩⟩⟩⟩⟩
  have hcard : E.card ≤ ∑ i : Fin k, ∑ D ∈ P, ∑ v ∈ J i D, ∑ w ∈ A i D v, (N w).card :=
    (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum fun i _ =>
      card_biUnion_le.trans (sum_le_sum fun D _ =>
        card_biUnion_le.trans (sum_le_sum fun v _ => card_biUnion_le))))
  have hpiece (i : Fin k) (D : ℕ) (hD : D ∈ P) (v : ℕ) (hv : v ∈ J i D) :
      (∑ w ∈ A i D v, ((N w).card : ℝ)) ≤ K * (2 * L / (D : ℝ) / v + R) := by
    have hposD : 0 < D := by have := (mem_Icc.mp (mem_filter.mp hD).1).1; omega
    have hposv := (mem_Icc.mp (mem_filter.mp hv).1).1
    have hcardA : ((A i D v).card : ℝ) ≤ K := by
      dsimp [A, K]
      exact_mod_cast card_divisor_allocations (i := i) (by omega) hposD (mem_filter.mp hD).2
        ((mem_Icc.mp (mem_filter.mp hD).1).2.trans hY)
    have hcount (w : Fin k → ℕ) (hw : w ∈ A i D v) :
        ((N w).card : ℝ) ≤ 2 * L / (D : ℝ) / v + R := by
      obtain ⟨hw, hprod, hcop, hrough⟩ := mem_filter.mp hw
      have hpos (j : Fin k) : 0 < w j := by
        have hj := Fintype.mem_piFinset.mp hw j
        by_cases hj' : j = i
        · have heq : w j = v := by simpa [hj'] using hj
          omega
        · have hj'' := Nat.mem_divisors.mp (by simpa [hj'] using hj : w j ∈ D.divisors)
          exact Nat.pos_of_dvd_of_pos hj''.1 hposD
      have h := count_shift_progression S w hS hM hMsmall hk (by omega) hkt he hpos hcop hrough
      change ((N w).card : ℝ) ≤ _ at h
      rw [hprod] at h
      push_cast at h
      simpa [L, R, div_div, mul_comm (v : ℝ) D] using h
    calc
      _ ≤ ∑ _w ∈ A i D v, (2 * L / (D : ℝ) / v + R) := sum_le_sum hcount
      _ = ((A i D v).card : ℝ) * (2 * L / (D : ℝ) / v + R) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcardA (by positivity)
  have hsumD (i : Fin k) (D : ℕ) (hD : D ∈ P) :
      (∑ v ∈ J i D, K * (2 * L / (D : ℝ) / v + R)) ≤
        K * ((2 * L * B i) * (1 / (D : ℝ)) + (Y : ℝ) * R) := by
    have hD' := mem_filter.mp hD
    have hDlo := rough_lower (by have := (mem_Icc.mp hD'.1).1; omega) hD'.2
    have hWin := hwindow t D (g i) A₀ ht (hg i).1 ((hg i).2.trans hDlo)
      ((mem_Icc.mp hD'.1).2.trans hY)
    have hwinCard : (J i D).card ≤ Y :=
      ((card_filter_le _ _).trans (by simp)).trans (mem_Icc.mp hD'.1).2
    calc
      _ = K * ((2 * L / (D : ℝ)) * (∑ v ∈ J i D, (1 : ℝ) / v) +
          ((J i D).card : ℝ) * R) := by
        simp_rw [div_eq_mul_inv, one_mul]
        rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ K * ((2 * L / (D : ℝ)) * B i + (Y : ℝ) * R) := by
        have hc : ((J i D).card : ℝ) ≤ Y := by exact_mod_cast hwinCard
        gcongr
      _ = _ := by ring
  have hsum (i : Fin k) :
      (∑ D ∈ P, K * ((2 * L * B i) * (1 / (D : ℝ)) + (Y : ℝ) * R)) ≤
        K * ((2 * L * B i) * (2 + (A₀ : ℝ)) + (Y : ℝ)^2 * R) := by
    have hsub : P ⊆ roughInterval t Y := by
      intro D hD
      obtain ⟨hI, hrough⟩ := mem_filter.mp hD
      exact mem_roughInterval.mpr ⟨by have := (mem_Icc.mp hI).1; omega, (mem_Icc.mp hI).2, hrough⟩
    have hcardP : P.card ≤ Y :=
      (card_le_card (fun D hD => (mem_filter.mp hD).1 : P ⊆ Icc 2 Y)).trans (by simp)
    have hmass :
        (∑ D ∈ P, (1 : ℝ) / D) ≤ 2 + (A₀ : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (rough_reciprocal_bounded_by_power t Y A₀ ht hY)
    calc
      _ = K * ((2 * L * B i) * (∑ D ∈ P, (1 : ℝ) / D) + (P.card : ℝ) * ((Y : ℝ) * R)) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ K * ((2 * L * B i) * (2 + (A₀ : ℝ)) + (Y : ℝ) * ((Y : ℝ) * R)) := by
        have hc : (P.card : ℝ) ≤ Y := by exact_mod_cast hcardP
        gcongr
      _ = _ := by ring
  have hsplitB : (∑ i : Fin k, B i) = C * (2 + (A₀ : ℝ)) / Real.log t * ∑ i, (g i : ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by dsimp [B]; ring
  calc
    (E.card : ℝ) ≤ ∑ i : Fin k, ∑ D ∈ P, ∑ v ∈ J i D, ∑ w ∈ A i D v, ((N w).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ∑ i : Fin k, ∑ D ∈ P, ∑ v ∈ J i D, K * (2 * L / (D : ℝ) / v + R) :=
      sum_le_sum fun i _ => sum_le_sum fun D hD => sum_le_sum fun v hv => hpiece i D hD v hv
    _ ≤ ∑ i : Fin k, ∑ D ∈ P, K * ((2 * L * B i) * (1 / (D : ℝ)) + (Y : ℝ) * R) :=
      sum_le_sum fun i _ => sum_le_sum fun D hD => hsumD i D hD
    _ ≤ ∑ i : Fin k, K * ((2 * L * B i) * (2 + (A₀ : ℝ)) + (Y : ℝ)^2 * R) :=
      sum_le_sum fun i _ => hsum i
    _ = _ := by
      simp_rw [← mul_sum, sum_add_distrib, mul_comm (2 * L * _), mul_assoc, ← mul_sum, hsplitB,
        sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [L, K, R]
      ring

/-- The two window inequalities put the switched divisor between
`D / (2 * g i)` and `D`, where `D` is the product over the other shifts. -/
private lemma switched_subset (S : Finset ℕ) {B k t : ℕ} (g : Fin k → ℕ)
    (hB : 3 ≤ B) (hg : ∀ i, B ≤ g i) (hprod : ∏ i, g i = k.factorial)
    (hkt : k < t)
    (hS : ∀ n ∈ S, 2 * k ≤ n ∧ k < n ∧ Rough t (n.choose k) ∧ ∀ i : Fin k, g i ∣ n - i) :
    (S.filter fun n => ∃ i : Fin k, ∃ v : ℕ, ∃ u : Fin k → ℕ,
      v ∣ (n - i) / g i ∧ 1 ≤ v ∧ v < t ^ (297 * k ^ 100) ∧
      (∀ l, l ≠ i → u l ∣ (n - l) / g l ∧ 1 ≤ u l) ∧
      (∏ l ∈ univ.erase i, u l) < 2 * t ^ (297 * k ^ 100) ∧
      g i * v < B * (∏ l ∈ univ.erase i, u l) ∧
      (n - i) * (∏ l ∈ univ.erase i, u l) ≤ n * (g i * v)) ⊆
    (S.filter fun n => ∃ i : Fin k, ∃ D ∈ switchCofactors t (2 * t ^ (297 * k ^ 100)),
      ∃ v ∈ switchWindow t D (g i), ∃ w ∈ divisorAllocations D v t i,
        ∀ j : Fin k, n ≡ j.val [MOD w j]) := by
  intro n hn
  obtain ⟨hnS, i, v, u, hvd, hvpos, _, hud, hDlt, hgv, hwindow⟩ := mem_filter.mp hn
  obtain ⟨hn2, hkn, hnR, hgd⟩ := hS n hnS
  let D := ∏ l ∈ univ.erase i, u l
  let w : Fin k → ℕ := fun l => if l = i then v else u l
  have hDpos : 0 < D := prod_pos fun l hl => (hud l (mem_erase.mp hl).1).2
  have hgi : 0 < g i := by have := hg i; omega
  have hvl : v < D := by
    have h := lt_of_lt_of_le hgv (Nat.mul_le_mul_right D (hg i))
    exact Nat.lt_of_mul_lt_mul_left h
  have hDlo : D ≤ 2 * g i * v := by
    have hi : (i : ℕ) < k := i.isLt
    have hni : n ≤ 2 * (n - i) := by omega
    have h := Nat.mul_le_mul_right (g i * v) hni
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n - (i : ℕ) by omega)
    calc
      (n - (i : ℕ)) * D ≤ n * (g i * v) := hwindow
      _ ≤ 2 * (n - (i : ℕ)) * (g i * v) := h
      _ = (n - (i : ℕ)) * (2 * g i * v) := by ring
  have hwpos (l : Fin k) : 0 < w l := by
    by_cases hl : l = i
    · simpa [w, hl] using (show 0 < v by omega)
    · simpa [w, hl] using (show 0 < u l from (hud l hl).2)
  have hwd (l : Fin k) : w l ∣ (n - l) / g l := by
    by_cases hl : l = i
    · subst l; simpa [w] using hvd
    · simpa [w, hl] using (hud l hl).1
  have hwprod : ∏ l, w l = v * D := by
    rw [← Finset.mul_prod_erase univ w (mem_univ i)]
    congr 1
    · simp [w]
    · exact prod_congr rfl fun l hl => if_neg (mem_erase.mp hl).1
  have hprod_dvd : (∏ l, w l) ∣ n.choose k := by
    rw [OMA.R_Erdos387_erdos_387_R1.cofactorization n k g hprod hgd]
    exact prod_dvd_prod_of_dvd _ _ fun l _ => hwd l
  have hprodR := rough_of_dvd hnR hprod_dvd
  have hDR : Rough t D := rough_of_dvd hprodR (hwprod ▸ dvd_mul_left D v)
  have hvR : Rough t v := rough_of_dvd hprodR (hwprod ▸ dvd_mul_right v D)
  have hwd' (l : Fin k) : w l ∣ n - l := (hwd l).trans (Nat.div_dvd_of_dvd (hgd l))
  have hcop (l j : Fin k) (hlj : l ≠ j) : (w l).Coprime (w j) := by
    apply Nat.coprime_of_dvd
    intro p hp hpl hpj
    have hpt : t ≤ p := le_of_not_gt fun hlt =>
      hprodR p hp hlt (hpl.trans (dvd_prod_of_mem w (mem_univ l)))
    exact hlj (OMA.R_Erdos387_erdos_387_R1.distinct_shift hkn.le
      (hkt.le.trans hpt) l j (hpl.trans (hwd' l)) (hpj.trans (hwd' j)))
  have hwA : w ∈ divisorAllocations D v t i := by
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, hwprod, hcop, hprodR⟩
    intro l
    by_cases hl : l = i
    · simp [hl, w]
    · simpa [hl, w] using Nat.mem_divisors.mpr
        ⟨dvd_prod_of_mem u (mem_erase.mpr ⟨hl, mem_univ _⟩), hDpos.ne'⟩
  exact mem_filter.mpr ⟨hnS, i, D,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hDlt.le⟩, hDR⟩, v,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hvpos, hvl.le⟩, hvR, hDlo⟩, w, hwA,
    fun l => modEq_of_dvd_sub (by have := l.isLt; omega) (hwd' l)⟩

/-- The sieve errors have exponent at most `598 * k^100`, and the reciprocal of a
binomial coefficient gives a lower bound for the Euler product. -/
private lemma error_lt_benchmark {k t M : ℕ} {F : ℝ} (hk : 3 ≤ k) (hkt : k < t)
    (hM : 0 < M) (htF : 32 * F * M < (t : ℝ)) :
    F * (t : ℝ) ^ (598 * k ^ 100) <
      (((t ^ (600 * k ^ 100) : ℕ) : ℝ) / M * sieveDensity k t) / 32 := by
  let s := k ^ 100
  have hs : k ≤ s := by
    dsimp [s]
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 1 ≤ 100))
  have ht : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hpow : (0 : ℝ) < (t : ℝ)^(598*s) := pow_pos (by linarith) _
  have hmain : (t : ℝ) * (t : ℝ)^(598*s) ≤
      (t : ℝ)^(600*s) * sieveDensity k t := by
    calc
      _ = (t : ℝ)^(1 + 598*s) := by rw [pow_add, pow_one]
      _ ≤ (t : ℝ)^(600*s - k) := pow_le_pow_right₀ ht (by omega)
      _ = (t : ℝ)^(600*s) * ((t : ℝ)^k)⁻¹ := pow_sub₀ _ (by linarith) (by omega)
      _ ≤ _ := mul_le_mul_of_nonneg_left (density_lower hkt (by omega)) (by positivity)
  have hfirst := mul_lt_mul_of_pos_right htF hpow
  have hlast := hfirst.trans_le hmain
  rw [Nat.cast_pow]
  change F * (t : ℝ)^(598*s) < _
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 32), div_mul_eq_mul_div]
  apply (lt_div_iff₀ hM').2
  convert hlast using 1
  ring

end

end OMA.Erdos387H2Upper

open OMA.Erdos387H2Upper

theorem OMA.solution : OMA.R_Erdos387_erdos_387_R1_H2_R2.H2 := by
  intro B hB
  obtain ⟨Cpair, hCpair, hpair⟩ := close_prime_power_mass_bound
  obtain ⟨K, hK⟩ := exists_nat_gt (64 * Cpair)
  obtain ⟨Cwindow, hCwindow, hwin⟩ := rough_reciprocal_near_bound
  refine ⟨K, ?_⟩
  intro k hk a g M hg hprod hprog
  have hk3 : 3 ≤ k := (le_max_left _ _).trans hk
  have hkK : K ≤ k := (le_max_right _ _).trans hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlargek : 64 * Cpair < (k : ℝ) := hK.trans_le (by exact_mod_cast hkK)
  let s := k ^ 100
  have hs : 4 * k ≤ s := by
    have h := Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 3 ≤ 100)
    have htwo : 4 ≤ k ^ 2 := by nlinarith
    have hthree : 4 * k ≤ k ^ 3 := by
      calc
        4 * k ≤ k ^ 2 * k := Nat.mul_le_mul_right _ htwo
        _ = k ^ 3 := by ring
    exact hthree.trans h
  let A := 297 * s + 1
  let F : ℝ := ((2 : ℝ) ^ A)^k
  let J : ℝ := F * Cwindow * (2 + (A : ℝ))^2 * ∑ i, (g i : ℝ)
  let E : ℝ := 4 * F * (k : ℝ) + (k : ℝ)^2
  have hM : 0 < M := prod_pos fun p hp => Nat.pow_pos (mem_filter.mp hp).2.pos
  have hMsmall (p : ℕ) (hp : p.Prime) (hpd : p ∣ M) : p ≤ k := mem_shift_modulus_prime hp hpd
  have hcM (p : ℕ) (hp : p.Prime) (hpk : k < p) : M.Coprime p :=
    (hp.coprime_iff_not_dvd.2 (fun hd => hpk.not_ge (hMsmall p hp hd))).symm
  have hgb (i : Fin k) : g i ≤ k.factorial :=
    Nat.le_of_dvd k.factorial_pos (hprod ▸ dvd_prod_of_mem g (mem_univ i))
  have hJ : 0 ≤ J := by dsimp [J, F]; positivity
  obtain ⟨tE, htE⟩ := exists_nat_gt (32 * E * (M : ℝ))
  obtain ⟨tJ, htJ⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (64 * J))
  refine ⟨max (max tE tJ) (max (8 * k.factorial) (k + 1)), ?_⟩
  intro t ht X L S
  have htk : k < t := by omega
  have ht3 : 3 ≤ t := by omega
  have htJ' : 64 * J < Real.log (t : ℝ) := htJ t (by omega)
  have htE' : 32 * E * (M : ℝ) < (t : ℝ) :=
    htE.trans_le (by exact_mod_cast (show tE ≤ t by omega))
  have hnlo : 2 * k ≤ X := by
    calc
      2 * k ≤ t ^ 2 := by nlinarith
      _ ≤ X := Nat.pow_le_pow_right (by omega) (by dsimp [s] at hs; omega)
  have hL : 0 < L := mul_pos (div_pos
    (by exact_mod_cast (show 0 < X by have := hnlo; omega)) (by exact_mod_cast hM)) density_pos
  have hcontext (n : ℕ) (hn : n ∈ S) :
      2 * k ≤ n ∧ k < n ∧ Rough t (n.choose k) ∧ ∀ i : Fin k, g i ∣ n - i := by
    obtain ⟨hnI, hnM, hnR⟩ := mem_filter.mp hn
    have hnX := (mem_Ioc.mp hnI).1
    have hkn : k < n := by omega
    exact ⟨by omega, hkn, fun p hp hpt hd => hpt.not_ge (hnR p hp hd), (hprog n hkn hnM).1⟩
  have hS : S ⊆ siftedProgression X M a k t := by
    intro n hn
    obtain ⟨hnI, hnM, hnR⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hnI, hnM, fun p hp => ?_⟩
    obtain ⟨hkp, hpt, hpr⟩ := mem_sievePrimes.mp hp
    exact le_of_not_gt fun hlt => hpt.not_ge (hnR p hpr
      (prime_dvd_choose_of_mod_lt hpr hkp hlt))
  have herror := error_lt_benchmark hk3 htk hM htE'
  change E * (t : ℝ)^(598*s) < L / 32 at herror
  let Y := 2 * t ^ (297 * s)
  have hY : Y ≤ t ^ A := by
    dsimp [Y, A]
    rw [pow_succ, mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have h8g (i : Fin k) : 0 < g i ∧ 8 * g i ≤ t := by
    have := hg i
    exact ⟨by omega, (Nat.mul_le_mul_left 8 (hgb i)).trans (by omega)⟩
  have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  constructor
  · refine lt_of_le_of_lt (Nat.cast_le.mpr
      (card_le_card (switched_subset S g hB hg hprod htk hcontext))) ?_
    have hcount := count_switch_congruences (e := s) (Y := Y) (A₀ := A)
      S g hS hM hMsmall (by omega) ht3 htk hs h8g hY Cwindow hCwindow hwin
    refine hcount.trans_lt ?_
    have hmain : 2 * L * (J / Real.log (t : ℝ)) ≤ L / 32 := by
      have h : J / Real.log (t : ℝ) ≤ 1 / 64 :=
        (div_le_iff₀ hlog).2 (by linarith only [htJ'])
      nlinarith only [mul_le_mul_of_nonneg_left h hL.le]
    have heq : F * (k : ℝ) * (Y : ℝ)^2 * (((t ^ s : ℕ) : ℝ)^4) =
        (4 * F * (k : ℝ)) * (t : ℝ)^(598*s) := by
      dsimp [Y]
      push_cast
      rw [mul_pow, ← pow_mul, ← pow_mul]
      calc
        _ = (4 * F * (k : ℝ)) * ((t : ℝ)^(297*s*2) * (t : ℝ)^(s*4)) := by ring
        _ = _ := by rw [← pow_add]; congr 2; omega
    have herr : F * (k : ℝ) * (Y : ℝ)^2 * (((t ^ s : ℕ) : ℝ)^4) < L / 32 := by
      rw [heq]
      exact (mul_le_mul_of_nonneg_right (show 4 * F * (k : ℝ) ≤ E by
        dsimp [E]; exact le_add_of_nonneg_right (by positivity)) (by positivity)).trans_lt herror
    change 2 * L * (J / Real.log (t : ℝ)) +
      F * (k : ℝ) * (Y : ℝ)^2 * (((t ^ s : ℕ) : ℝ)^4) < L / 16
    linarith only [hmain, herr]
  · let W := t ^ (300 * k ^ 99)
    let V := t ^ (600 * k ^ 96)
    let U := t ^ (202 * s)
    let T := S.filter fun n => ∃ i j : Fin k, i ≠ j ∧ ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ W < q ∧ q < p ∧ p < V * q ∧ p ≤ U ∧
        n ≡ i.val [MOD p] ∧ n ≡ j.val [MOD q]
    have hWt : t ≤ W := by
      have h := Nat.one_le_pow 99 k (by omega)
      simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < t)
        (by omega : 1 ≤ 300 * k ^ 99))
    have hsub : (S.filter fun n => ∃ i j : Fin k, i ≠ j ∧ ∃ p q : ℕ,
        p.Prime ∧ q.Prime ∧ W < q ∧ q < p ∧ p < V * q ∧ p ≤ U ∧
          p ∣ (n - i) / g i ∧ q ∣ (n - j) / g j) ⊆ T := by
      intro n hn
      obtain ⟨hnS, i, j, hij, p, q, hp, hq, hWq, hqp, hVp, hUp, hdp, hdq⟩ := mem_filter.mp hn
      have hn' := hcontext n hnS
      exact mem_filter.mpr ⟨hnS, i, j, hij, p, q, hp, hq, hWq, hqp, hVp, hUp,
        modEq_of_dvd_sub (by have := i.isLt; omega) (hdp.trans (Nat.div_dvd_of_dvd (hn'.2.2.2 i))),
        modEq_of_dvd_sub (by have := j.isLt; omega) (hdq.trans (Nat.div_dvd_of_dvd (hn'.2.2.2 j)))⟩
    refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card hsub)) ?_
    have hcount := count_close_pairs (e := s) (V := V) (U := U) S hS hM
      (by omega) (by omega) hs hcM htk.le hWt
    refine hcount.trans_lt ?_
    have hmass : closePrimeMass W V U ≤ Cpair / (k : ℝ)^3 := hpair k t hk3 (by omega)
    have hmain : (k : ℝ)^2 * (2 * L * closePrimeMass W V U) ≤ L / 32 := by
      calc
        _ ≤ (k : ℝ)^2 * (2 * L * (Cpair / (k : ℝ)^3)) := by gcongr
        _ = 2 * L * (Cpair / (k : ℝ)) := by field_simp
        _ ≤ _ := by
          have h := (div_le_iff₀ hkR).2 (show Cpair ≤ 1/64 * (k : ℝ) by linarith only [hlargek])
          nlinarith only [mul_le_mul_of_nonneg_left h hL.le]
    have herr : (k : ℝ)^2 * ((U : ℝ)^2 * (((t ^ s : ℕ) : ℝ)^4)) < L / 32 := by
      have hU : (U : ℝ)^2 * (((t ^ s : ℕ) : ℝ)^4) ≤ (t : ℝ)^(598*s) := by
        dsimp [U]
        push_cast
        rw [← pow_mul, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ t by omega)) (by omega)
      refine (mul_le_mul_of_nonneg_left hU (by positivity)).trans_lt
        ((mul_le_mul_of_nonneg_right ?_ (by positivity)).trans_lt herror)
      dsimp [E]
      linarith [show 0 ≤ 4 * F * (k : ℝ) by positivity]
    change (k : ℝ)^2 * (2 * L * closePrimeMass W V U +
      (U : ℝ)^2 * (((t ^ s : ℕ) : ℝ)^4)) < L / 8
    rw [mul_add]
    linarith only [hmain, herr, hL]
