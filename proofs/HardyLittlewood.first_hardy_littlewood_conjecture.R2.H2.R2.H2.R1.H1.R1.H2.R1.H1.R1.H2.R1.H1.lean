import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Problem: HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @inhuszar


/- Quantitative PNT in arithmetic progressions kit for fixed modulus.
   Reuses Apache-2.0 verified excerpts from:
   - proofs/Erdos1100.erdos_1100.variants.normal_order.R1.H1.lean (classical zero-free region and quantitative PNT)
   - proofs/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.R1.H2.R1.H1.lean
     (Perron formula and Dirichlet L-function zero-free box, adapted from Whidden, PrimeNumberTheoremAnd, Robin1984, openai/math). -/

section Erdos1100QuantPNT
/-! Proof of Erdos1100.erdos_1100.variants.normal_order.R1.H1. -/namespace Erdos1100H1Proof
private abbrev mL:=@mul_le_mul_of_nonneg_left
private abbrev mR:=@mul_le_mul_of_nonneg_right
private abbrev dL:=@div_le_div_of_nonneg_left
private abbrev dR:=@div_le_div_of_nonneg_right
private abbrev pL:=@pow_le_pow_left₀
private noncomputable abbrev vM:=ArithmeticFunction.vonMangoldt
private abbrev pM:=@Nat.prime_of_mem_primeFactors
private abbrev nP:=@Nat.pos_of_ne_zero
private abbrev nL:=Nat.primesLE
private abbrev eP:=Real.exp_pos
private abbrev lL:=@Real.log_le_log
private abbrev aE:=Real.add_one_le_exp
section P1
open Real Finset Filter
open scoped BigOperators
lemma qR (N:ℕ) :
  ∑ n∈Icc 2 N,(1:ℝ)/((n:ℝ)*((n:ℝ)-1))≤1:=by
 rcases Nat.lt_or_ge N 2 with hN | hN
 ·
  have:Icc 2 N = ∅:=Icc_eq_empty (by omega)
  simp[this]
 ·
  have ho:∀ m:ℕ,1≤ m → ∑ n∈Icc 2 m,(1:ℝ)/((n:ℝ)*((n:ℝ)-1))=1-1/(m:ℝ):=by
   intro m hm
   induction m,hm using Nat.le_induction with
   | base=>simp
   | succ j hj ihj =>
    have hs:Icc 2 (j+1)=insert (j+1) (Icc 2 j):=(by ext x;simp only[mem_Icc,mem_insert];omega);have hnm:j+1∉Icc 2 j:=by simp
    rw[hs,sum_insert hnm,ihj];have hj0:(j:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega);have hj1:(j:ℝ)+1≠0:=by positivity
    push_cast;field_simp[hj0,hj1];ring
  rw[ho N (by omega)]
  have:(0:ℝ)≤1/(N:ℝ):=by positivity
  linarith
lemma vF (N:ℕ) :
  ∑ n∈Icc 2 N,(1:ℝ)/((n:ℝ)^2)≤1:=by
 refine le_trans (sum_le_sum fun n hn=>?_) (qR N);have hn2:(2:ℝ)≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
 apply one_div_le_one_div_of_le (by nlinarith);nlinarith
lemma ja (N:ℕ) :
  ∑ n∈Icc 2 N,log (n:ℝ)/((n:ℝ)*((n:ℝ)-1))≤8:=by
 rcases Nat.lt_or_ge N 2 with hN | hN
 ·
  have:Icc 2 N = ∅:=Icc_eq_empty (by omega)
  simp[this]
 have h1:∀ n∈Icc 2 N,log (n:ℝ)/((n:ℝ)*((n:ℝ)-1)) ≤ 8*(1/sqrt ((n:ℝ)-1)-1/sqrt (n:ℝ)):=by
  intro n hn;have hn2:(2:ℝ)≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
  have hG:(0:ℝ)<(n:ℝ)-1:=by linarith
  have ho:(0:ℝ)<(n:ℝ):=by linarith
  have hW:log (n:ℝ)≤2*sqrt (n:ℝ):=(by have h:=log_le_rpow_div ho.le (show (0:ℝ)<1/2 by norm_num);rw[← sqrt_eq_rpow] at h;linarith);have hs1:0< sqrt (n:ℝ):=sqrt_pos.mpr ho;have hs2:0< sqrt ((n:ℝ)-1):=sqrt_pos.mpr hG;have hV:sqrt (n:ℝ)*sqrt (n:ℝ)=n:=mul_self_sqrt ho.le;have hX:sqrt ((n:ℝ)-1)*sqrt ((n:ℝ)-1)=(n:ℝ)-1:=
   mul_self_sqrt hG.le
  have hH:0< sqrt (n:ℝ)+sqrt ((n:ℝ)-1):=by linarith
  have hK:1/sqrt ((n:ℝ)-1)-1/sqrt (n:ℝ) =1/(sqrt ((n:ℝ)-1)*sqrt (n:ℝ) *(sqrt (n:ℝ)+sqrt ((n:ℝ)-1))):=by
   have h00:(sqrt (n:ℝ)-sqrt ((n:ℝ)-1)) *(sqrt (n:ℝ)+sqrt ((n:ℝ)-1))=1:=(by nlinarith[hV,hX]);field_simp[hs1.ne',hs2.ne',hH.ne'];linarith
  rw[hK,mul_one_div];have hO:0< sqrt ((n:ℝ)-1)*sqrt (n:ℝ) *(sqrt (n:ℝ)+sqrt ((n:ℝ)-1)):=by positivity
  have hZ:sqrt ((n:ℝ)-1)≤ sqrt (n:ℝ):=
   sqrt_le_sqrt (by linarith)
  calc log (n:ℝ)/((n:ℝ)*((n:ℝ)-1))
      ≤ (2*sqrt (n:ℝ))/((n:ℝ)*((n:ℝ)-1)):=
        dR hW (by nlinarith)
    _≤8/(sqrt ((n:ℝ)-1)*sqrt (n:ℝ) *(sqrt (n:ℝ)+sqrt ((n:ℝ)-1))):=by
        rw[div_le_div_iff₀ (by nlinarith) hO];have hA:sqrt ((n:ℝ)-1)*sqrt (n:ℝ)≤ n:=by nlinarith[hV]
        have hB:sqrt (n:ℝ)*(sqrt (n:ℝ)+sqrt ((n:ℝ)-1))≤2*n:=(by nlinarith[hV]);have hC:sqrt ((n:ℝ)-1)*sqrt (n:ℝ) *(sqrt (n:ℝ)*(sqrt (n:ℝ)+sqrt ((n:ℝ)-1)))≤2*n*n:=by
          have:=mul_le_mul hA hB (by positivity) (by positivity)
          nlinarith
        have hD:(n:ℝ)≤2*((n:ℝ)-1):=by linarith
        nlinarith
 have hY:∀ m:ℕ,1≤ m → ∑ n∈Icc 2 m,(1/sqrt ((n:ℝ)-1)-1/sqrt (n:ℝ)) =1-1/sqrt (m:ℝ):=by
  intro m hm
  induction m,hm using Nat.le_induction with
  | base=>simp
  | succ j hj ihj =>
   have hs:Icc 2 (j+1)=insert (j+1) (Icc 2 j):=(by ext x;simp only[mem_Icc,mem_insert];omega);have hnm:j+1∉Icc 2 j:=by simp
   rw[hs,sum_insert hnm,ihj];push_cast;ring
 calc ∑ n∈Icc 2 N,log (n:ℝ)/((n:ℝ)*((n:ℝ)-1))
     ≤ ∑ n∈Icc 2 N,8*(1/sqrt ((n:ℝ)-1)-1/sqrt (n:ℝ)):=
       sum_le_sum h1
   _=8 * ∑ n∈Icc 2 N,(1/sqrt ((n:ℝ)-1)-1/sqrt (n:ℝ)):=by rw[← mul_sum]
   _=8*(1-1/sqrt (N:ℝ)):=by rw[hY N (by omega)]
   _≤8:=by
       have:(0:ℝ)≤1/sqrt (N:ℝ):=by positivity
       linarith
lemma qO (N:ℕ) :
  log (N.factorial:ℝ) =∑ p∈nL N,((N.factorial.factorization p:ℕ):ℝ)*log (p:ℝ):=by
 rw[log_nat_eq_sum_factorization];apply Finsupp.sum_of_support_subset
 ·
  intro p hp
  rw[Nat.support_factorization,Nat.mem_primeFactors] at hp;rw[Nat.mem_primesLE];exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1,hp.1⟩
 ·
  intro p _
  simp
lemma vg (N:ℕ):log (N.factorial:ℝ)≤(N:ℝ)*log (N:ℝ):=by
 rcases Nat.eq_zero_or_pos N with rfl | hN
 · simp
 rw[← log_pow];apply lL (by exact_mod_cast Nat.factorial_pos N);exact_mod_cast Nat.factorial_le_pow N
lemma vf (N:ℕ):(N:ℝ)*log (N:ℝ)-(N:ℝ)≤ log (N.factorial:ℝ):=by
 rcases Nat.eq_zero_or_pos N with rfl | hN
 · simp
 have h:=pow_div_factorial_le_exp (N:ℝ) (Nat.cast_nonneg N) N;have hf:(0:ℝ)<(N.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos N
 have hNp:(0:ℝ)<(N:ℝ)^N:=by positivity
 have h2:=lL (by positivity) h;rw[log_exp,log_div hNp.ne' hf.ne',log_pow] at h2;linarith
lemma j8 {p:ℕ} (hp:p.Prime) (N:ℕ) :
  (N:ℝ)/(p:ℝ)-1≤((N.factorial.factorization p:ℕ):ℝ):=by
 have ho:N/p≤ N.factorial.factorization p:=by
  rcases lt_or_ge N p with h | h
  · simp[Nat.div_eq_of_lt h]
  rw[Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))];have h1:1∈Ico 1 (Nat.log p N+1):=by
   simp only[mem_Ico,le_refl,true_and]
   have:=Nat.log_pos hp.one_lt h
   omega
  simpa using single_le_sum (f:=fun i=>N/p^i) (fun _ _=>Nat.zero_le _) h1
 have hlt:N<(N/p)*p+p:=Nat.lt_div_mul_add hp.pos;have hpR:(0:ℝ)<(p:ℝ):=by exact_mod_cast hp.pos
 have hG:(N:ℝ)<((N/p:ℕ):ℝ)*(p:ℝ)+(p:ℝ):=by exact_mod_cast hlt
 have h1:(N:ℝ)/(p:ℝ)-1≤((N/p:ℕ):ℝ):=(by rw[div_sub_one hpR.ne',div_le_iff₀ hpR];linarith);exact h1.trans (by exact_mod_cast ho)
lemma j4 {p:ℕ} (hp:p.Prime) (N:ℕ) :
  ((N.factorial.factorization p:ℕ):ℝ) ≤ (N:ℝ)/(p:ℝ)+(N:ℝ)/((p:ℝ)*((p:ℝ)-1)):=by
 rw[Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))];set L:=Nat.log p N;have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have hV:((∑ i∈Ico 1 (L+1),N/p^i:ℕ):ℝ) ≤ ∑ i∈Ico 1 (L+1),(N:ℝ)/(p:ℝ)^i:=by
  rw[Nat.cast_sum];apply sum_le_sum;intro i _;have hK:(0:ℝ)<(p:ℝ)^i:=by positivity
  rw[le_div_iff₀ hK];exact_mod_cast Nat.div_mul_le_self N (p^i)
 have hW:∑ i∈Ico 1 (L+1),(N:ℝ)/(p:ℝ)^i ≤ (N:ℝ)/((p:ℝ)-1):=by
  have hG:∑ i∈Ico 1 (L+1),(N:ℝ)/(p:ℝ)^i =((N:ℝ)/(p:ℝ)) * ∑ k∈range L,((p:ℝ)⁻¹)^k:=by
   rw[mul_sum];refine sum_bij (fun i _=>i-1) ?_ ?_ ?_ ?_
   · intro i hi;simp only[mem_Ico] at hi;simp only[mem_range];omega
   · intro i₁ hi₁ i₂ hi₂ h;simp only[mem_Ico] at hi₁ hi₂;omega
   ·
    intro k hk;simp only[mem_range] at hk
    exact ⟨k+1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
   ·
    intro i hi
    simp only[mem_Ico] at hi;obtain ⟨k,rfl⟩ : ∃ k,i=k+1:=⟨i-1,by omega⟩;simp only[Nat.add_sub_cancel,pow_succ',inv_pow,div_eq_mul_inv];ring
  rw[hG];have ho:(p:ℝ)⁻¹ < 1:=by rw[inv_lt_one_iff₀];right;linarith
  have hgs:∑ k∈range L,((p:ℝ)⁻¹)^k≤(1-(p:ℝ)⁻¹)⁻¹:=by
   rw[geom_sum_eq ho.ne];have hO:0<1-(p:ℝ)⁻¹:=by linarith
   rw[div_eq_mul_inv,show ((p:ℝ)⁻¹ - 1)⁻¹ = -(1-(p:ℝ)⁻¹)⁻¹ by
    rw[show (p:ℝ)⁻¹ - 1=-(1-(p:ℝ)⁻¹) by ring,inv_neg]]
   have hH:0≤((p:ℝ)⁻¹)^L:=by positivity
   have:(1-((p:ℝ)⁻¹)^L)*(1-(p:ℝ)⁻¹)⁻¹≤1*(1-(p:ℝ)⁻¹)⁻¹:=
    mR (by linarith) (inv_nonneg.mpr hO.le)
   linarith
  calc ((N:ℝ)/(p:ℝ)) * ∑ k∈range L,((p:ℝ)⁻¹)^k
      ≤ ((N:ℝ)/(p:ℝ))*(1-(p:ℝ)⁻¹)⁻¹:=
        mL hgs (by positivity)
    _=(N:ℝ)/((p:ℝ)-1):=by
        have hp0:(p:ℝ)≠0:=by linarith
        have hp1:(p:ℝ)-1≠0:=by linarith
        field_simp[hp0,hp1]
 have heq:(N:ℝ)/((p:ℝ)-1)=(N:ℝ)/(p:ℝ)+(N:ℝ)/((p:ℝ)*((p:ℝ)-1)):=by
  have hp0:(p:ℝ)≠0:=by linarith
  have hp1:(p:ℝ)-1≠0:=by linarith
  field_simp[hp0,hp1];ring
 linarith
lemma jZ (N:ℕ) (hN:1≤ N) :
  |∑ p∈nL N,log (p:ℝ)/(p:ℝ)-log (N:ℝ)|≤9:=by
 have hG:(0:ℝ)<(N:ℝ):=by exact_mod_cast hN
 have hH:∑ p∈nL N,log (p:ℝ)/(p:ℝ)≤ log (N:ℝ)+log 4:=by
  have hK:∑ p∈nL N,log (p:ℝ)*((N:ℝ)/(p:ℝ)-1) ≤ log (N.factorial:ℝ):=(by rw[qO];apply sum_le_sum;intro p hp;have hpp:=(Nat.mem_primesLE.mp hp).2;have hl:0≤ log (p:ℝ):=log_nonneg (by exact_mod_cast hpp.one_lt.le);rw[mul_comm];exact mR (j8 hpp N) hl);have ho:∑ p∈nL N,log (p:ℝ)*((N:ℝ)/(p:ℝ)-1) =(N:ℝ) * ∑ p∈nL N,log (p:ℝ)/(p:ℝ)-Chebyshev.theta (N:ℝ):=(by rw[Chebyshev.theta_eq_sum_primesLE_log,mul_sum,← sum_sub_distrib];apply sum_congr rfl;intro p _;ring);have hth:Chebyshev.theta (N:ℝ)≤ log 4*(N:ℝ):=
   Chebyshev.theta_le_log4_mul_x hG.le
  have hO:=vg N;nlinarith
 have hV:log (N:ℝ)-9≤∑ p∈nL N,log (p:ℝ)/(p:ℝ):=by
  have hK:log (N.factorial:ℝ) ≤ ∑ p∈nL N,((N:ℝ)/(p:ℝ)+(N:ℝ)/((p:ℝ)*((p:ℝ)-1)))*log (p:ℝ):=(by rw[qO];apply sum_le_sum;intro p hp;have hpp:=(Nat.mem_primesLE.mp hp).2;have hl:0≤ log (p:ℝ):=log_nonneg (by exact_mod_cast hpp.one_lt.le);exact mR (j4 hpp N) hl);have ho:∑ p∈nL N,((N:ℝ)/(p:ℝ)+(N:ℝ)/((p:ℝ)*((p:ℝ)-1)))*log (p:ℝ) =(N:ℝ) * ∑ p∈nL N,log (p:ℝ)/(p:ℝ) +(N:ℝ) * ∑ p∈nL N,log (p:ℝ)/((p:ℝ)*((p:ℝ)-1)):=(by rw[mul_sum,mul_sum,← sum_add_distrib];apply sum_congr rfl;intro p _;ring);have hW:nL N⊆Icc 2 N:=(by intro p hp;have ⟨hle,hpp⟩:=Nat.mem_primesLE.mp hp;exact mem_Icc.mpr ⟨hpp.two_le,hle⟩);have hY:∑ p∈nL N,log (p:ℝ)/((p:ℝ)*((p:ℝ)-1))≤8:=by
   refine le_trans (sum_le_sum_of_subset_of_nonneg hW fun n hn _=>?_) (ja N);have hn2:(2:ℝ)≤(n:ℝ):=by exact_mod_cast (mem_Icc.mp hn).1
   apply div_nonneg (log_nonneg (by linarith)) (by nlinarith)
  have hO:=vf N;nlinarith
 have hX:log 4≤9:=by
  have h4:(4:ℝ)≤ exp 9:=(by have:=aE (9:ℝ);linarith)
  have:=lL (by norm_num) h4
  rwa[log_exp] at this
 rw[abs_le];constructor <;> linarith
lemma vA (f g:ℕ→ ℝ) {a b:ℕ} (hab:a≤ b) :
  ∑ n∈Ioc a b,(f n-f (n-1))*g n =f b*g b-f a*g a + ∑ n∈Ico a b,f n*(g n-g (n+1)):=by
 induction b,hab using Nat.le_induction with
 | base=>simp
 | succ k hk ihk =>
  have ho:Ioc a (k+1)=insert (k+1) (Ioc a k):=(by ext x;simp only[mem_Ioc,mem_insert];omega);have hG:Ico a (k+1)=insert k (Ico a k):=(by ext x;simp only[mem_Ico,mem_insert];omega);rw[ho,sum_insert (by simp),hG,sum_insert (by simp),ihk];simp only[Nat.add_sub_cancel];ring
lemma v0 (f:ℕ→ ℝ) {a b:ℕ} (hab:a≤ b) :
  ∑ n∈Ioc a b,(f n-f (n-1))=f b-f a:=by
 induction b,hab using Nat.le_induction with
 | base=>simp
 | succ k hk ihk =>
  have ho:Ioc a (k+1)=insert (k+1) (Ioc a k):=(by ext x;simp only[mem_Ioc,mem_insert];omega);rw[ho,sum_insert (by simp),ihk];simp only[Nat.add_sub_cancel];ring
lemma vw (f:ℕ→ ℝ) {a b:ℕ} (hab:a≤ b) :
  ∑ n∈Ico a b,(f n-f (n+1))=f a-f b:=by
 induction b,hab using Nat.le_induction with
 | base=>simp
 | succ k hk ihk =>
  have ho:Ico a (k+1)=insert k (Ico a k):=(by ext x;simp only[mem_Ico,mem_insert];omega);rw[ho,sum_insert (by simp),ihk];ring
lemma zf {a b:ℕ} (ha:2≤ a) (hab:a≤ b) :
  |∑ p∈(nL b).filter (fun p=>a< p),(1:ℝ)/(p:ℝ) -
   log (log (b:ℝ)/log (a:ℝ))|≤20/log (a:ℝ):=by
 let M:ℕ→ ℝ:=fun n=>∑ p∈nL n,log (p:ℝ)/(p:ℝ);let E:ℕ→ ℝ:=fun n=>M n-log (n:ℝ);have hE:∀ n,1≤ n→|E n|≤9:=fun n hn=>jZ n hn;have h07:∀ n:ℕ,2≤ n → M n-M (n-1)=if n.Prime then log (n:ℝ)/(n:ℝ) else 0:=by
  intro n hn;have h08:nL n=if n.Prime then insert n (nL (n-1)) else nL (n-1):=by
   ext p
   by_cases hnp:n.Prime
   ·
    simp only[if_pos hnp,mem_insert,Nat.mem_primesLE];constructor
    ·
     rintro ⟨hle,hp⟩
     rcases eq_or_lt_of_le hle with rfl | hlt
     · exact Or.inl rfl
     · exact Or.inr ⟨by omega,hp⟩
    ·
     rintro (rfl | ⟨hle,hp⟩)
     · exact ⟨le_rfl,hnp⟩
     · exact ⟨by omega,hp⟩
   ·
    simp only[if_neg hnp,Nat.mem_primesLE];constructor
    ·
     rintro ⟨hle,hp⟩
     have hne:p≠n:=fun h=>hnp (h ▸ hp);exact ⟨by omega,hp⟩
    · rintro ⟨hle,hp⟩;exact ⟨by omega,hp⟩
  dsimp only[M];rw[h08]
  split_ifs with hnp
  ·
   have hnm:n∉nL (n-1):=by
    simp only[Nat.mem_primesLE,not_and];intro h;omega
   rw[sum_insert hnm];ring
  · ring
 have hX:∑ p∈(nL b).filter (fun p=>a< p),(1:ℝ)/(p:ℝ) =∑ n∈Ioc a b,(M n-M (n-1))/log (n:ℝ):=by
  have h1:∑ n∈Ioc a b,(M n-M (n-1))/log (n:ℝ) =∑ n∈(Ioc a b).filter Nat.Prime,(1:ℝ)/(n:ℝ):=by
   rw[sum_filter];apply sum_congr rfl;intro n hn;have hn2:2≤ n:=by have:=(mem_Ioc.mp hn).1;omega
   rw[h07 n hn2]
   split_ifs with hnp
   ·
    have hY:log (n:ℝ)≠0:=
     (log_pos (by exact_mod_cast hnp.one_lt)).ne'
    field_simp[hY]
   · simp
  rw[h1];apply sum_congr _ (fun _ _=>rfl);ext p;simp only[mem_filter,Nat.mem_primesLE,mem_Ioc]
  tauto
 have h09:∑ n∈Ioc a b,(M n-M (n-1))/log (n:ℝ) =∑ n∈Ioc a b,(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) +E b/log (b:ℝ)-E a/log (a:ℝ) +∑ n∈Ico a b,E n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by
  have hZ:∀ n∈Ioc a b,(M n-M (n-1))/log (n:ℝ) =(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) +(E n-E (n-1))*(1/log (n:ℝ)):=(by intro n _;dsimp only[E];ring);rw[sum_congr rfl hZ,sum_add_distrib,vA E (fun n=>1/log (n:ℝ)) hab];ring
 rw[hX,h09];have ho:0< log (a:ℝ):=log_pos (by exact_mod_cast (by omega:1< a));have hG:0< log (b:ℝ):=log_pos (by exact_mod_cast (by omega:1< b));have hK:∀ n∈Ioc a b,log (log (n:ℝ))-log (log ((n-1:ℕ):ℝ)) ≤ (log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ) ∧(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) ≤ log (log (n:ℝ))-log (log ((n-1:ℕ):ℝ)):=by
  intro n hn;have hna:a< n:=(mem_Ioc.mp hn).1;have h0h:2≤ n-1:=by omega
  have hl1:0< log ((n-1:ℕ):ℝ):=log_pos (by exact_mod_cast (by omega:1< n-1));have hl2:0< log (n:ℝ):=log_pos (by exact_mod_cast (by omega:1< n));have h05:log (log (n:ℝ))-log (log ((n-1:ℕ):ℝ)) =log (log (n:ℝ)/log ((n-1:ℕ):ℝ)):=(by rw[log_div hl2.ne' hl1.ne']);rw[h05];constructor
  ·
   have h1:=log_le_sub_one_of_pos (div_pos hl2 hl1)
   have h2:log (n:ℝ)/log ((n-1:ℕ):ℝ)-1 =(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ):=(by field_simp[hl1.ne']);linarith
  ·
   have h1:=one_sub_inv_le_log_of_pos (div_pos hl2 hl1)
   have h2:1-(log (n:ℝ)/log ((n-1:ℕ):ℝ))⁻¹ =(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ):=(by field_simp[hl1.ne',hl2.ne']);linarith
 have hH:∑ n∈Ioc a b,(log (log (n:ℝ))-log (log ((n-1:ℕ):ℝ))) =log (log (b:ℝ)/log (a:ℝ)):=(by rw[log_div hG.ne' ho.ne'];exact v0 (fun n=>log (log (n:ℝ))) hab);have h02 :
   ∑ n∈Ioc a b,(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) ≤ log (log (b:ℝ)/log (a:ℝ)):=by
  rw[← hH];exact sum_le_sum fun n hn=>(hK n hn).2
 have h03 :
   log (log (b:ℝ)/log (a:ℝ))-2/log (a:ℝ) ≤ ∑ n∈Ioc a b,(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ):=by
  have h0i:∑ n∈Ioc a b,((log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ) -
     (log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ)) ≤ 2/log (a:ℝ):=by
   have h0a:∀ n∈Ioc a b,(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ) -
     (log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) ≤ 2*(1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ)):=by
    intro n hn;have hna:a< n:=(mem_Ioc.mp hn).1;have h0h:2≤ n-1:=by omega
    have hl1:0< log ((n-1:ℕ):ℝ):=log_pos (by exact_mod_cast (by omega:1< n-1));have hl2:0< log (n:ℝ):=log_pos (by exact_mod_cast (by omega:1< n));have hle:log ((n-1:ℕ):ℝ)≤ log (n:ℝ):=
     lL (by exact_mod_cast (by omega:0< n-1)) (by exact_mod_cast (by omega:n-1≤ n))
    have h0b:log (n:ℝ)-log ((n-1:ℕ):ℝ)≤2:=by
     have hr:(n:ℝ)/((n-1:ℕ):ℝ)≤2:=by
      rw[div_le_iff₀ (by exact_mod_cast (by omega:0< n-1))]
      have:n≤2*(n-1):=by omega
      exact_mod_cast this
     have h0c:log (n:ℝ)-log ((n-1:ℕ):ℝ) =log ((n:ℝ)/((n-1:ℕ):ℝ)):=
      (log_div (by exact_mod_cast (by omega:n≠0))
       (by exact_mod_cast (by omega:n-1≠0))).symm
     rw[h0c];have h00:(0:ℝ)<(n:ℝ):=by exact_mod_cast (by omega:0< n)
     have hO:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast (by omega:0< n-1)
     have h1:=log_le_sub_one_of_pos (div_pos h00 hO);linarith
    have h0j:(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ) -
      (log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) =(log (n:ℝ)-log ((n-1:ℕ):ℝ)) *(1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ)):=by ring
    rw[h0j];have hV:0≤1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ):=by
     have:=one_div_le_one_div_of_le hl1 hle
     linarith
    exact mR h0b hV
   have hW:∑ n∈Ioc a b,(1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ)) =1/log (a:ℝ)-1/log (b:ℝ):=by
    have h:=v0 (fun n=>-(1/log (n:ℝ))) hab;have h1:∀ n∈Ioc a b,1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ) =-(1/log (n:ℝ)) - -(1/log ((n-1:ℕ):ℝ)):=fun _ _=>by ring
    rw[sum_congr rfl h1,h];ring
   calc ∑ n∈Ioc a b,((log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ) -
          (log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ))
       ≤ ∑ n∈Ioc a b,2*(1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ)):=
         sum_le_sum h0a
     _=2*(1/log (a:ℝ)-1/log (b:ℝ)):=by rw[← mul_sum,hW]
     _≤2/log (a:ℝ):=by
         have:(0:ℝ)≤2/log (b:ℝ):=by positivity
         have:2*(1/log (a:ℝ)-1/log (b:ℝ)) =2/log (a:ℝ)-2/log (b:ℝ):=by ring
         linarith
  have h0e:log (log (b:ℝ)/log (a:ℝ)) ≤ ∑ n∈Ioc a b,(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ):=(by rw[← hH];exact sum_le_sum fun n hn=>(hK n hn).1);rw[sum_sub_distrib] at h0i;linarith
 have h06:|∑ n∈Ico a b,E n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))| ≤ 9*(1/log (a:ℝ)-1/log (b:ℝ)):=by
  have h0d:∑ n∈Ico a b,(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)) =1/log (a:ℝ)-1/log (b:ℝ):=
   vw (fun n=>1/log (n:ℝ)) hab
  calc |∑ n∈Ico a b,E n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))|
      ≤ ∑ n∈Ico a b,|E n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))|:=
        abs_sum_le_sum_abs _ _
    _≤∑ n∈Ico a b,9*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by
        apply sum_le_sum;intro n hn;have hna:a≤ n:=(mem_Ico.mp hn).1;have hl1:0< log (n:ℝ):=log_pos (by exact_mod_cast (by omega:1< n));have hle:log (n:ℝ)≤ log ((n+1:ℕ):ℝ):=
          lL (by exact_mod_cast (by omega:0< n)) (by exact_mod_cast (by omega:n≤ n+1))
        have h04:0≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=(by have:=one_div_le_one_div_of_le hl1 hle;linarith);rw[abs_mul,abs_of_nonneg h04];exact mR (hE n (by omega)) h04
    _=9*(1/log (a:ℝ)-1/log (b:ℝ)):=by rw[← mul_sum,h0d]
 have hEb:|E b/log (b:ℝ)|≤9/log (b:ℝ):=(by rw[abs_div,abs_of_pos hG];exact dR (hE b (by omega)) hG.le);have hEa:|E a/log (a:ℝ)|≤9/log (a:ℝ):=(by rw[abs_div,abs_of_pos ho];exact dR (hE a (by omega)) ho.le);have h0f:=abs_le.mp h06;have h0k:=abs_le.mp hEb;have h0l:=abs_le.mp hEa;have h0g:9*(1/log (a:ℝ)-1/log (b:ℝ))+9/log (b:ℝ) +9/log (a:ℝ)+2/log (a:ℝ)=20/log (a:ℝ):=by ring
 rw[abs_le];constructor <;> linarith
lemma z5 (N:ℕ) (hN:2≤ N) :
  |∑ p∈nL N,(1:ℝ)/(p:ℝ)-log (log (N:ℝ))|≤32:=by
 have hV:∑ p∈nL N,(1:ℝ)/(p:ℝ) =(1:ℝ)/2 + ∑ p∈(nL N).filter (fun p=>2< p),(1:ℝ)/(p:ℝ):=by
  have hW:2∈nL N:=Nat.mem_primesLE.mpr ⟨hN,Nat.prime_two⟩;rw[← add_sum_erase _ _ hW];have h1:(1:ℝ)/((2:ℕ):ℝ)=(1:ℝ)/2:=by push_cast;rfl
  rw[h1];congr 1;apply sum_congr _ (fun _ _=>rfl);ext p;simp only[mem_erase,mem_filter,Nat.mem_primesLE];constructor
  · rintro ⟨hne,hle,hp⟩;exact ⟨⟨hle,hp⟩,by have:=hp.two_le;omega⟩
  · rintro ⟨⟨hle,hp⟩,hgt⟩;exact ⟨by omega,hle,hp⟩
 have hZ:=zf (le_refl 2) hN;have ho:0< log 2:=log_pos (by norm_num);have hX:(2/3:ℝ)≤ log 2:=by
  have h1:exp (2/3)≤(2:ℝ):=by
   have he1:exp 1<2.72:=by linarith[exp_one_lt_d9]
   have he2:exp 2<8:=by
    have:exp 2=exp 1*exp 1:=by rw[← exp_add];norm_num
    nlinarith[eP 1]
   have hc:exp (2/3)^3=exp 2:=(by rw[← exp_nat_mul];congr 1;norm_num)
   by_contra hlt
   push Not at hlt
   have:(2:ℝ)^3≤ exp (2/3)^3:=pL (by norm_num) hlt.le 3
   norm_num at this;linarith
  have:=lL (eP _) h1
  rwa[log_exp] at this
 have hK:log 2≤1:=(by have h:=log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num);linarith);have hG:|log (log 2)|≤1:=by
  rw[abs_le];have h1:log (log 2)≤0:=log_nonpos ho.le hK;have h2 : -1≤ log (log 2):=by
   have:=one_sub_inv_le_log_of_pos ho
   have:(log 2)⁻¹≤3/2:=by rw[inv_le_iff_one_le_mul₀ ho];linarith
   linarith
  exact ⟨h2,by linarith⟩
 have h20:20/log 2≤30:=(by rw[div_le_iff₀ ho];linarith);have hH:0< log (N:ℝ):=log_pos (by exact_mod_cast (by omega:1< N));have hO:log (log (N:ℝ)/log 2) =log (log (N:ℝ))-log (log 2):=
  log_div hH.ne' ho.ne'
 rw[hV];have hY:|∑ p∈(nL N).filter (fun p=>2< p),(1:ℝ)/(p:ℝ) -
   (log (log (N:ℝ))-log (log 2))|≤20/log 2:=by
  simpa only [Nat.cast_ofNat,hO] using hZ
 have h00:=abs_le.mp hY;have h02:=abs_le.mp hG;rw[abs_le];constructor <;> linarith
lemma j2 (S:Finset ℕ) (hS:∀ p∈S,p.Prime) :
  (1/2:ℝ)≤∏ p∈S,(1-1/(p:ℝ)^2):=by
 let M:=S.sup id+2;have hH:S⊆Icc 2 M:=(by intro p hp;exact mem_Icc.mpr ⟨(hS p hp).two_le,le_trans (le_sup (f:=id) hp) (by omega)⟩);have hK:∀ m:ℕ,1≤ m → ∏ k∈Icc 2 m,(1-1/(k:ℝ)^2)=((m:ℝ)+1)/(2*(m:ℝ)):=by
  intro m hm
  induction m,hm using Nat.le_induction with
  | base=>simp
  | succ j hj ihj =>
   have hs:Icc 2 (j+1)=insert (j+1) (Icc 2 j):=(by ext x;simp only[mem_Icc,mem_insert];omega);rw[hs,prod_insert (by simp),ihj];have hj0:(j:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega);have hj1:((j+1:ℕ):ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega);push_cast;field_simp[hj0,hj1];ring
 have ho:∏ k∈Icc 2 M,(1-1/(k:ℝ)^2)≤∏ p∈S,(1-1/(p:ℝ)^2):=by
  rw[← prod_sdiff hH];have hG:∏ k∈Icc 2 M \ S,(1-1/(k:ℝ)^2)≤1:=by
   apply prod_le_one
   ·
    intro k hk
    have hk2:(2:ℝ)≤ k:=by exact_mod_cast (mem_Icc.mp (mem_sdiff.mp hk).1).1
    have:1/(k:ℝ)^2≤1:=by rw[div_le_one (by positivity)];nlinarith
    linarith
   ·
    intro k hk
    have:(0:ℝ)≤1/(k:ℝ)^2:=by positivity
    linarith
  have hO:0≤∏ p∈S,(1-1/(p:ℝ)^2):=by
   apply prod_nonneg;intro p hp;have hp2:(2:ℝ)≤ p:=by exact_mod_cast (hS p hp).two_le
   have:1/(p:ℝ)^2≤1:=by rw[div_le_one (by positivity)];nlinarith
   linarith
  nlinarith
 have hM1:1≤ M:=by omega
 have hX:=hK M hM1;have hV:(0:ℝ)<(M:ℝ):=by exact_mod_cast hM1
 have hW:(1/2:ℝ)≤((M:ℝ)+1)/(2*(M:ℝ)):=(by rw[div_le_div_iff₀ (by norm_num) (by positivity)];linarith);linarith
lemma vv (N:ℕ) (hN:2≤ N) :
  exp (-33)/log (N:ℝ)≤∏ p∈nL N,(1-1/(p:ℝ)) ∧∏ p∈nL N,(1-1/(p:ℝ))≤ exp 32/log (N:ℝ):=by
 have hG:0< log (N:ℝ):=log_pos (by exact_mod_cast (by omega:1< N));have hm2:=abs_le.mp (z5 N hN);have ho:∀ p∈nL N,0<1-1/(p:ℝ):=by
  intro p hp;have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  have:1/(p:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) hp2
  linarith
 have hH:0<∏ p∈nL N,(1-1/(p:ℝ)):=prod_pos ho;have hK:log (∏ p∈nL N,(1-1/(p:ℝ))) =∑ p∈nL N,log (1-1/(p:ℝ)):=
  log_prod fun p hp=>(ho p hp).ne'
 constructor
 ·
  have hX : -(∑ p∈nL N,(1:ℝ)/(p:ℝ))-1 ≤ ∑ p∈nL N,log (1-1/(p:ℝ)):=by
   have hW:∀ p∈nL N,-(1/(p:ℝ))-1/((p:ℝ)*((p:ℝ)-1))≤ log (1-1/(p:ℝ)):=by
    intro p hp;have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have h1:=one_sub_inv_le_log_of_pos (ho p hp);have hid:1-(1-1/(p:ℝ))⁻¹ = -(1/(p:ℝ))-1/((p:ℝ)*((p:ℝ)-1)):=by
     have hp0:(p:ℝ)≠0:=by linarith
     have hp1:(p:ℝ)-1≠0:=by linarith
     field_simp[hp0,hp1];ring
    linarith
   have hZ:nL N⊆Icc 2 N:=fun p hp =>mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le,(Nat.mem_primesLE.mp hp).1⟩;have h00:∑ p∈nL N,(1:ℝ)/((p:ℝ)*((p:ℝ)-1))≤1:=by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hZ fun n hn _=>?_) (qR N);have hn2:(2:ℝ)≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
    apply div_nonneg (by norm_num) (by nlinarith)
   have hle:=sum_le_sum hW;rw[sum_sub_distrib,sum_neg_distrib] at hle;linarith
  have hO:log (exp (-33)/log (N:ℝ)) ≤ log (∏ p∈nL N,(1-1/(p:ℝ))):=(by rw[log_div (eP _).ne' hG.ne',log_exp,hK];linarith);exact (log_le_log_iff (by positivity) hH).mp hO
 ·
  have hY:∑ p∈nL N,log (1-1/(p:ℝ)) ≤ -(∑ p∈nL N,(1:ℝ)/(p:ℝ)):=by
   rw[← sum_neg_distrib];apply sum_le_sum;intro p hp;have h1:=log_le_sub_one_of_pos (ho p hp);linarith
  have hV:log (∏ p∈nL N,(1-1/(p:ℝ))) ≤ log (exp 32/log (N:ℝ)):=(by rw[log_div (eP _).ne' hG.ne',log_exp,hK];linarith);exact (log_le_log_iff hH (by positivity)).mp hV
lemma vz (N:ℕ) (hN:1≤ N) :
  ∑ k∈Icc 1 N,(1:ℝ)/(k:ℝ)≤ log (N:ℝ)+1:=by
 induction N,hN using Nat.le_induction with
 | base=>simp
 | succ m hm ihm =>
  have hs:Icc 1 (m+1)=insert (m+1) (Icc 1 m):=(by ext x;simp only[mem_Icc,mem_insert];omega);rw[hs,sum_insert (by simp)];have hG:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm
  have hH:(1:ℝ)/((m+1:ℕ):ℝ)≤ log ((m+1:ℕ):ℝ)-log (m:ℝ):=by
   have ho:(0:ℝ)<((m+1:ℕ):ℝ):=by positivity
   rw[← log_div ho.ne' hG.ne'];have h1:=one_sub_inv_le_log_of_pos (div_pos ho hG);have hid:1-(((m+1:ℕ):ℝ)/(m:ℝ))⁻¹ = 1/((m+1:ℕ):ℝ):=by push_cast;field_simp[hG.ne',ho.ne'];ring
   linarith
  linarith
end P1
section P2
open Complex Real MeasureTheory Filter Topology Set
open scoped FourierTransform
noncomputable def q4 (s:ℂ):ℂ:=
 - deriv riemannZeta₁ s/riemannZeta₁ s
lemma qz {s:ℂ} (hs1:s≠1) (hζ : riemannZeta₁ s≠0) :
  q4 s=- deriv riemannZeta s/riemannZeta s-(s-1)⁻¹:=by
 have ho:s-1≠0:=sub_ne_zero.mpr hs1;have hG:(s-1)⁻¹≠0:=inv_ne_zero ho;rw[q4,riemannZeta_eq_inv_sub_mul hs1,deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1];field_simp[hG,hζ];ring
lemma qb {s:ℂ} (hs:1< s.re) :
  q4 s =LSeries (fun n=>(vM n:ℂ)) s-(s-1)⁻¹:=by
 have hs1:s≠1:=(by intro h;rw[h,one_re] at hs;exact lt_irrefl 1 hs);have hζne:riemannZeta s≠0:=riemannZeta_ne_zero_of_one_le_re hs.le;have hζ1ne:riemannZeta₁ s≠0:=(by intro h;rw[riemannZeta_eq_inv_sub_mul hs1,h,mul_zero] at hζne;exact hζne rfl);rw[qz hs1 hζ1ne,ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
lemma qi {s:ℂ} (hζ : riemannZeta₁ s≠0) :
  DifferentiableAt ℂ q4 s:=by
 unfold q4;have hd1:Differentiable ℂ riemannZeta₁:=differentiable_riemannZeta₁;have hd2:Differentiable ℂ (deriv riemannZeta₁):=hd1.deriv;exact (hd2.differentiableAt.neg).div hd1.differentiableAt hζ
noncomputable def qh (n:ℕ) (s:ℂ):ℂ:=
 (s-1)⁻¹ * ((n:ℂ)^(1-s)-((n+1:ℕ):ℂ)^(1-s)) -
 (n:ℂ)/s*((n:ℂ)^(-s)-((n+1:ℕ):ℂ)^(-s))
lemma qo {x:ℝ} (hx:0< x) (c:ℂ) :
  HasDerivAt (fun t:ℝ=>(t:ℂ)^c) (c*(x:ℂ)^(c-1)) x:=by
 have ho:(x:ℂ)∈slitPlane:=Or.inl (by simp[hx]);have h1:HasDerivAt (fun z:ℂ=>z^c) (c*(x:ℂ)^(c-1)) (x:ℂ):=(by simpa using HasDerivAt.cpow_const (hasDerivAt_id (x:ℂ)) ho (c:=c));simpa using h1.comp_ofReal
lemma v6 (n:ℕ) (hn:1≤ n) (s:ℂ) (hs0:s≠0) (hs1:s≠1) :
  qh n s = ∫ x:ℝ in (n:ℝ)..((n+1:ℕ):ℝ),((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1)):=by
 have hH:1-s≠0:=sub_ne_zero.mpr hs1.symm;have hK : -s≠0:=neg_ne_zero.mpr hs0;let F:ℝ→ ℂ:=fun x =>(x:ℂ)^(1-s)/(1-s)-(n:ℂ)*((x:ℂ)^(-s)/(-s));have hG:∀ x∈Set.uIcc (n:ℝ) ((n+1:ℕ):ℝ),HasDerivAt F (((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))) x:=by
  intro x hx;have hle:(n:ℝ)≤((n+1:ℕ):ℝ):=by push_cast;linarith
  rw[Set.uIcc_of_le hle] at hx;have ho:0< x:=lt_of_lt_of_le (by positivity) hx.1;have hX:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ho.ne';have hA:HasDerivAt (fun t:ℝ=>(t:ℂ)^(1-s)/(1-s))
    (((1-s)*(x:ℂ)^((1-s)-1))/(1-s)) x:=
   (qo ho (1-s)).div_const (1-s)
  have hB:HasDerivAt (fun t:ℝ=>(n:ℂ)*((t:ℂ)^(-s)/(-s)))
    ((n:ℂ)*((-s*(x:ℂ)^(-s-1))/(-s))) x:=
   ((qo ho (-s)).div_const (-s)).const_mul (n:ℂ)
  have hAB:=hA.sub hB;have hY:((1-s)*(x:ℂ)^((1-s)-1))/(1-s) -
    (n:ℂ)*((-s*(x:ℂ)^(-s-1))/(-s)) =((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1)):=by
   rw[mul_div_cancel_left₀ _ hH,mul_div_cancel_left₀ _ hK];have hO:(1-s)-1=-s:=by ring
   have hV : -s-1=-(s+1):=by ring
   rw[hO,hV];have hW:(x:ℂ)*(x:ℂ)^(-(s+1))=(x:ℂ)^(-s):=by
    calc (x:ℂ)*(x:ℂ)^(-(s+1))
        = (x:ℂ)^(1:ℂ)*(x:ℂ)^(-(s+1)):=by rw[Complex.cpow_one]
      _=(x:ℂ)^((1:ℂ)+(-(s+1))):=(Complex.cpow_add _ _ hX).symm
      _=(x:ℂ)^(-s):=by congr 1;ring
   rw[sub_mul,hW]
  rwa[hY] at hAB
 have hZ:IntervalIntegrable
   (fun x:ℝ=>((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))) volume (n:ℝ) ((n+1:ℕ):ℝ):=by
  apply ContinuousOn.intervalIntegrable;have hle:(n:ℝ)≤((n+1:ℕ):ℝ):=by push_cast;linarith
  rw[Set.uIcc_of_le hle];intro x hx;have ho:0< x:=lt_of_lt_of_le (by positivity) hx.1;refine ((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).mul ?_).continuousWithinAt;exact (qo ho (-(s+1))).continuousAt
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hG hZ];simp only[F,qh];have hc1:(((n:ℝ):ℂ))=(n:ℂ):=by norm_cast
 have hc2:((((n+1:ℕ):ℝ):ℂ))=((n+1:ℕ):ℂ):=by norm_cast
 rw[hc1,hc2];have h1s:1-s=-(s-1):=by ring
 rw[h1s];field_simp[hs0,sub_ne_zero.mpr hs1];ring
lemma qL (n:ℕ) (hn:1≤ n) (s:ℂ) (hs:0< s.re) (hs1:s≠1) :
  ‖qh n s‖≤(n:ℝ)^(-s.re-1):=by
 have hs0:s≠0:=(by intro h;rw[h,zero_re] at hs;exact lt_irrefl 0 hs);rw[v6 n hn s hs0 hs1];have hle:(n:ℝ)≤((n+1:ℕ):ℝ):=by push_cast;linarith
 have hG:∀ x∈Set.uIoc (n:ℝ) ((n+1:ℕ):ℝ),‖((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))‖≤(n:ℝ)^(-s.re-1):=by
  intro x hx;rw[Set.uIoc_of_le hle] at hx;have ho:0< x:=lt_of_lt_of_le (by positivity) hx.1.le;rw[norm_mul,show (n:ℂ)=((n:ℝ):ℂ) by norm_cast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Complex.norm_cpow_eq_rpow_re_of_pos ho];have hO:|x-(n:ℝ)|≤1:=by
   rw[abs_of_nonneg (sub_nonneg.mpr hx.1.le)];have hx2:x≤(n:ℝ)+1:=by exact_mod_cast hx.2
   linarith
  have hre:(-(s+1)).re=-s.re-1:=by simp;ring
  rw[hre];have hH:x^(-s.re-1)≤(n:ℝ)^(-s.re-1):=by
   have hV : -s.re-1≤0:=by linarith
   exact Real.rpow_le_rpow_of_nonpos (by positivity) hx.1.le hV
  calc |x-(n:ℝ)| * x^(-s.re-1)
      ≤ 1*(n:ℝ)^(-s.re-1):=
        mul_le_mul hO hH (Real.rpow_nonneg ho.le _) zero_le_one
    _=(n:ℝ)^(-s.re-1):=one_mul _
 have hK:|((n+1:ℕ):ℝ)-(n:ℝ)| = 1:=(by push_cast;simp)
 calc ‖∫ x:ℝ in (n:ℝ)..((n+1:ℕ):ℝ),((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))‖
     ≤ (n:ℝ)^(-s.re-1)*|((n+1:ℕ):ℝ)-(n:ℝ)|:=
       intervalIntegral.norm_integral_le_of_norm_le_const hG
   _=(n:ℝ)^(-s.re-1):=by rw[hK,mul_one]
lemma jw (n:ℕ) (hn:1≤ n) :
  DifferentiableOn ℂ (qh n) {s:ℂ | 0< s.re∧s≠1}:=by
 intro s hs;have hs0:s≠0:=by intro h;have h1:=hs.1;rw[h,zero_re] at h1;exact lt_irrefl 0 h1
 have hH:s-1≠0:=sub_ne_zero.mpr hs.2;have hG:(n:ℂ)∈slitPlane:=Or.inl (by simp;positivity);have ho:((n+1:ℕ):ℂ)∈slitPlane:=Or.inl (by simp;positivity);have hd1:DifferentiableAt ℂ (fun z:ℂ=>(n:ℂ)^(1-z)) s:=
  (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) hG
 have hd2:DifferentiableAt ℂ (fun z:ℂ=>((n+1:ℕ):ℂ)^(1-z)) s:=
  (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) ho
 have hd3:DifferentiableAt ℂ (fun z:ℂ=>(n:ℂ)^(-z)) s:=
  (differentiableAt_const _).cpow differentiableAt_id.neg hG
 have hd4:DifferentiableAt ℂ (fun z:ℂ=>((n+1:ℕ):ℂ)^(-z)) s:=
  (differentiableAt_const _).cpow differentiableAt_id.neg ho
 have hK:DifferentiableAt ℂ (fun z:ℂ=>(z-1)⁻¹) s:=
  (differentiableAt_id.sub (differentiableAt_const (1:ℂ))).inv hH
 have hA:DifferentiableAt ℂ
   (fun z:ℂ=>(z-1)⁻¹ * ((n:ℂ)^(1-z)-((n+1:ℕ):ℂ)^(1-z))) s:=
  hK.mul (hd1.sub hd2)
 have hB:DifferentiableAt ℂ
   (fun z:ℂ=>(n:ℂ)/z*((n:ℂ)^(-z)-((n+1:ℕ):ℂ)^(-z))) s:=
  ((differentiableAt_const _).div differentiableAt_id hs0).mul (hd3.sub hd4)
 exact (hA.sub hB).differentiableWithinAt
lemma zV (N:ℕ) {α : ℝ} (hα : 1< α) :
  Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-α)):=by
 have h1:Summable (fun m:ℕ=>((m:ℝ) ^ α)⁻¹):=Real.summable_nat_rpow_inv.mpr hα;have h2:Summable (fun k:ℕ=>(((k+N:ℕ):ℝ) ^ α)⁻¹):=
  (summable_nat_add_iff N).mpr h1
 refine h2.congr fun k=>?_
 rw[Nat.add_comm k N,Real.rpow_neg (Nat.cast_nonneg _)]
lemma qw (N:ℕ) {σ : ℝ} (hσ : 0< σ) :
  Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-σ - 1)):=by
 refine (zV N (α:=σ + 1) (by linarith)).congr fun k=>?_
 congr 1;ring
lemma zL (N:ℕ) (hN:1≤ N) {σ₀:ℝ} (hσ₀:0< σ₀) :
  DifferentiableOn ℂ (fun s:ℂ=>∑' k:ℕ,qh (N+k) s)
   {s:ℂ | σ₀< s.re∧s≠1}:=by
 have ho:IsOpen {s:ℂ | σ₀< s.re∧s≠1}:=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
 have hu:Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-(σ₀+1))):=
  zV N (by linarith)
 refine differentiableOn_tsum_of_summable_norm hu (fun k=>?_) ho (fun k w hw=>?_)
 · exact (jw (N+k) (by omega)).mono (fun z hz=>⟨hσ₀.trans hz.1,hz.2⟩)
 ·
  calc ‖qh (N+k) w‖
      ≤ ((N+k:ℕ):ℝ)^(-w.re-1):=
        qL (N+k) (by omega) w (hσ₀.trans hw.1) hw.2
    _≤((N+k:ℕ):ℝ)^(-(σ₀+1)):=by
        apply Real.rpow_le_rpow_of_exponent_le
        · exact_mod_cast (by omega:1≤ N+k)
        · linarith[hw.1]
lemma vy (N M:ℕ) (s:ℂ) :
  ∑ k∈Finset.range M,qh (N+k) s =(s-1)⁻¹ * ((N:ℂ)^(1-s)-((N+M:ℕ):ℂ)^(1-s)) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑ k∈Finset.range M,((N+k:ℕ):ℂ)^(-s)) -
    (((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s)):=by
 induction M with
 | zero =>
  simp
 | succ M ih =>
  rw[Finset.sum_range_succ,ih,Finset.sum_range_succ];simp only[qh];have hG:N+(M+1)=N+M+1:=by omega
  rw[hG];have ho:(((N+M+1:ℕ):ℂ)-1)=((N+M:ℕ):ℂ):=by push_cast;ring
  rw[ho];ring
lemma zv {N:ℕ} {w:ℂ} (hw:w.re<0) :
  Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^w) atTop (𝓝 0):=by
 rw[tendsto_zero_iff_norm_tendsto_zero];have h1:Tendsto (fun M:ℕ=>((N+M:ℕ):ℝ)^w.re) atTop (𝓝 0):=by
  have ht:Tendsto (fun M:ℕ=>((N+M:ℕ):ℝ)) atTop atTop:=by
   have:(fun M:ℕ=>((N+M:ℕ):ℝ))=(fun M:ℕ=>(N:ℝ)+(M:ℝ)):=by ext M;push_cast;rfl
   rw[this];exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop (neg_pos.mpr hw)).comp ht |>.congr fun M=>by
   simp[neg_neg]
 refine h1.congr' ?_
 filter_upwards [Filter.eventually_ge_atTop 1] with M hM
 have ho:(0:ℝ)<((N+M:ℕ):ℝ):=by positivity
 rw[← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos ho]
lemma zj (N:ℕ) (hN:1≤ N) {s:ℂ} (hs:1< s.re) :
  riemannZeta s =(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)) +(N:ℂ)^(1-s)/(s-1) -
   s * ∑' k:ℕ,qh (N+k) s:=by
 have hs0:s≠0:=by intro h;rw[h,zero_re] at hs;linarith
 have hs1:s≠1:=by intro h;rw[h,one_re] at hs;linarith
 have h05:s-1≠0:=sub_ne_zero.mpr hs1;have h00:Summable (fun k:ℕ=>qh (N+k) s):=by
  refine Summable.of_norm_bounded (qw N (by linarith)) ?_
  intro k;exact qL (N+k) (by omega) s (by linarith) hs1
 have ho:Summable (fun n:ℕ=>(n:ℂ)^(-s)):=by
  have h1:Summable (fun n:ℕ=>1/(n:ℂ)^s):=
   (Complex.summable_one_div_nat_cpow).mpr hs
  refine h1.congr fun n=>?_
  rw[one_div,Complex.cpow_neg]
 have hW:Summable (fun k:ℕ=>((N+k:ℕ):ℂ)^(-s)):=by
  have:=(summable_nat_add_iff N).mpr ho
  refine this.congr fun k=>by rw[Nat.add_comm]
 have hG:Tendsto (fun M:ℕ=>∑ k∈Finset.range M,qh (N+k) s)
   atTop (𝓝 (∑' k:ℕ,qh (N+k) s)):=h00.hasSum.tendsto_sum_nat
 have hV:Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^(1-s)) atTop (𝓝 0):=
  zv (by simp;linarith)
 have h02:Tendsto (fun M:ℕ=>(((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s))
   atTop (𝓝 0):=by
  have hB:Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^(-s)) atTop (𝓝 0):=
   zv (by simp;linarith)
  have hY:Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^(1-s)-((N+M:ℕ):ℂ)^(-s))
    atTop (𝓝 (0-0)):=hV.sub hB
  rw[sub_zero] at hY;refine hY.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hne:((N+M:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega);rw[sub_mul,one_mul];congr 1
  calc ((N+M:ℕ):ℂ)^(1-s)
      = ((N+M:ℕ):ℂ)^((1:ℂ)+(-s)):=by rw[sub_eq_add_neg]
    _=((N+M:ℕ):ℂ)^(1:ℂ)*((N+M:ℕ):ℂ)^(-s):=Complex.cpow_add _ _ hne
    _=((N+M:ℕ):ℂ)*((N+M:ℕ):ℂ)^(-s):=by rw[Complex.cpow_one]
 have hX:Tendsto (fun M:ℕ =>(s-1)⁻¹ * ((N:ℂ)^(1-s)-((N+M:ℕ):ℂ)^(1-s)) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑ k∈Finset.range M,((N+k:ℕ):ℂ)^(-s)) -
    (((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s)))
   atTop (𝓝 ((s-1)⁻¹ * ((N:ℂ)^(1-s)-0) -
    s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑' k:ℕ,((N+k:ℕ):ℂ)^(-s))-0))):=by
  refine (tendsto_const_nhds.mul (tendsto_const_nhds.sub hV)).sub ?_
  exact tendsto_const_nhds.mul
   ((tendsto_const_nhds.add hW.hasSum.tendsto_sum_nat).sub h02)
 have hZ:∑' k:ℕ,qh (N+k) s =(s-1)⁻¹ * (N:ℂ)^(1-s) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) + ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s)):=by
  have h03:(fun M:ℕ=>∑ k∈Finset.range M,qh (N+k) s) =fun M:ℕ =>(s-1)⁻¹ * ((N:ℂ)^(1-s)-((N+M:ℕ):ℂ)^(1-s)) -
     s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑ k∈Finset.range M,((N+k:ℕ):ℂ)^(-s)) -
      (((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s)):=by
   ext M;exact vy N M s
  rw[h03] at hG;have h06:=tendsto_nhds_unique hG hX;simpa only [sub_zero] using h06
 have hH:riemannZeta s =(∑ n∈Finset.Icc 1 (N-1),(n:ℂ)^(-s)) + ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s):=by
  rw[zeta_eq_tsum_one_div_nat_cpow hs];have hEq:(∑' n:ℕ,1/(n:ℂ)^s) = ∑' n:ℕ,(n:ℂ)^(-s):=by congr 1;ext n;rw[one_div,Complex.cpow_neg]
  rw[hEq,← ho.sum_add_tsum_nat_add N];have h0:((0:ℕ):ℂ)^(-s)=0:=by rw[Nat.cast_zero,Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  have h04:∑ n∈Finset.range N,(n:ℂ)^(-s) =∑ n∈Finset.Icc 1 (N-1),(n:ℂ)^(-s):=by
   have hK:Finset.range N=insert 0 (Finset.Icc 1 (N-1)):=(by ext m;simp only[Finset.mem_range,Finset.mem_insert,Finset.mem_Icc];omega);rw[hK,Finset.sum_insert (by simp),h0,zero_add]
  rw[h04];congr 1;congr 1;ext k;rw[Nat.add_comm]
 have hO:∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s) =(∑ n∈Finset.Icc 1 (N-1),(n:ℂ)^(-s))+(N:ℂ)^(-s):=by
  have hK:Finset.Icc 1 N=insert N (Finset.Icc 1 (N-1)):=(by ext m;simp only[Finset.mem_Icc,Finset.mem_insert];omega);rw[hK,Finset.sum_insert (by simp;omega),add_comm]
 have h08:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega);have h07:(N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):=by
  calc (N:ℂ)*(N:ℂ)^(-s)
      = (N:ℂ)^(1:ℂ)*(N:ℂ)^(-s):=by rw[Complex.cpow_one]
    _=(N:ℂ)^((1:ℂ)+(-s)):=(Complex.cpow_add _ _ h08).symm
    _=(N:ℂ)^(1-s):=by rw[sub_eq_add_neg]
 rw[hH,hO,hZ];have h1:s*((s-1)⁻¹ * (N:ℂ)^(1-s) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) + ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s))) =s*(s-1)⁻¹ * (N:ℂ)^(1-s)-((N:ℂ)-1)*(N:ℂ)^(-s) -
    ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s):=by
  field_simp[hs0,h05];ring
 rw[h1];have h2:(N:ℂ)^(1-s)/(s-1)-s*(s-1)⁻¹ * (N:ℂ)^(1-s) =-(N:ℂ)^(1-s):=by field_simp[h05];ring
 have h3:((N:ℂ)-1)*(N:ℂ)^(-s)=(N:ℂ)^(1-s)-(N:ℂ)^(-s):=(by rw[sub_mul,one_mul,h07]);rw[h3]
 linear_combination -h2
lemma ze {σ₀:ℝ} (hσ₀ : σ₀<1) :
  IsPreconnected {s:ℂ | σ₀< s.re∧s≠1}:=by
 let U:Set ℂ:={s:ℂ | σ₀< s.re∧s≠1}
 have hpc:IsPathConnected U:=by
  refine ⟨(2:ℂ),⟨by simp;linarith,by norm_num⟩,?_⟩;intro z hz;have ho:∀ a b:ℂ,a∈U→ b∈U → (∀ t:ℝ,0≤ t→ t≤1→(1-t) • a+t • b∈U)→ JoinedIn U a b:=by intro a b ha hb hseg;refine ⟨⟨⟨fun t=>(1-(t:ℝ)) • a+(t:ℝ) • b,by fun_prop⟩,by simp,by simp⟩,fun t=>hseg t t.2.1 t.2.2⟩
  by_cases hzim:z.im=0
  ·
   let w:ℂ:=z+I
   have hw:w∈U:=⟨by simp[w,hz.1],by
    intro h;have:=congr_arg Complex.im h;simp[w,hzim] at this⟩
   have h1:JoinedIn U z w:=by
    refine ho z w hz hw fun t ht0 ht1=>?_
    refine ⟨?_,?_⟩
    ·
     have:((1-t) • z+t • w).re=z.re:=by simp[w];ring
     rw[this];exact hz.1
    ·
     intro h
     have hre:z.re=1:=by
      have:=congr_arg Complex.re h
      simp[w] at this;linarith
     have him:t=0:=by
      have:=congr_arg Complex.im h
      simp[w,hzim] at this;exact this
     exact hz.2 (Complex.ext hre hzim)
   have h2:JoinedIn U w (2:ℂ):=by
    refine ho w (2:ℂ) hw ⟨by simp;linarith,by norm_num⟩ fun t ht0 ht1=>?_
    refine ⟨?_,?_⟩
    ·
     have hre:((1-t) • w+t • (2:ℂ)).re=(1-t)*z.re+t*2:=by
      simp[w]
     rw[hre];have hz1 : σ₀< z.re:=hz.1;rcases eq_or_lt_of_le ht0 with rfl | htpos
     · linarith
     · nlinarith
    ·
     intro h
     have him:1-t=0:=by
      have:=congr_arg Complex.im h
      simp[w,hzim] at this;linarith
     have hG:t=1:=by linarith
     have hre:=congr_arg Complex.re h;simp[w,hG] at hre
   exact h2.symm.trans h1.symm
  ·
   refine ho (2:ℂ) z ⟨by simp;linarith,by norm_num⟩ hz fun t ht0 ht1=>?_
   refine ⟨?_,?_⟩
   ·
    have hre:((1-t) • (2:ℂ)+t • z).re=(1-t)*2+t*z.re:=by simp
    rw[hre];have hz1 : σ₀< z.re:=hz.1;rcases eq_or_lt_of_le ht1 with rfl | htlt
    · linarith
    · nlinarith
   ·
    intro h
    have him:=congr_arg Complex.im h;simp only[add_im,real_smul,mul_im,ofReal_re,ofReal_im,zero_mul,im_ofNat,mul_zero,add_zero,zero_add,one_im,mul_eq_zero] at him;have hH:t=0:=him.resolve_right hzim;have hre:=congr_arg Complex.re h;simp[hH] at hre
 exact hpc.isConnected.isPreconnected
lemma zG (N:ℕ) (hN:1≤ N) {s:ℂ} (hs:0< s.re) (hs1:s≠1) :
  riemannZeta s =(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)) +(N:ℂ)^(1-s)/(s-1) -
   s * ∑' k:ℕ,qh (N+k) s:=by
 let σ₀:ℝ:=min (s.re/2) (1/2);have hσ₀_pos:0< σ₀:=lt_min (half_pos hs) (by norm_num);have hσ₀_lt1 : σ₀<1:=lt_of_le_of_lt (min_le_right _ _) (by norm_num);have hK:s∈{z:ℂ | σ₀< z.re∧z≠1}:=
  ⟨lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs),hs1⟩
 let U:Set ℂ:={z:ℂ | σ₀< z.re∧z≠1}
 have ho:IsOpen U:=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
 let rhs:ℂ→ ℂ:=fun z =>(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-z)) +(N:ℂ)^(1-z)/(z-1) -
  z * ∑' k:ℕ,qh (N+k) z
 have hO:AnalyticOnNhd ℂ riemannZeta U:=
  (differentiableOn_riemannZeta.mono (fun z hz=>hz.2)).analyticOnNhd ho
 have hV:AnalyticOnNhd ℂ rhs U:=by
  refine DifferentiableOn.analyticOnNhd ?_ ho;have h1:DifferentiableOn ℂ (fun z:ℂ=>∑ n∈Finset.Icc 1 N,(n:ℂ)^(-z)) U:=by
   refine DifferentiableOn.fun_sum fun n hn=>?_
   intro z _;have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hG:(n:ℂ)∈slitPlane:=Or.inl (by simp;positivity);exact ((differentiableAt_const _).cpow differentiableAt_id.neg hG).differentiableWithinAt
  have h2:DifferentiableOn ℂ (fun z:ℂ=>(N:ℂ)^(1-z)/(z-1)) U:=by
   intro z hz;have hH:(N:ℂ)∈slitPlane:=Or.inl (by simp;positivity);have hdN:DifferentiableAt ℂ (fun w:ℂ=>(N:ℂ)^(1-w)) z:=
    (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) hH
   exact (hdN.div (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hz.2)).differentiableWithinAt
  have h3:DifferentiableOn ℂ (fun z:ℂ=>z * ∑' k:ℕ,qh (N+k) z) U:=
   differentiableOn_id.mul (zL N hN hσ₀_pos)
  exact (h1.add h2).sub h3
 have heq:EqOn riemannZeta rhs U:=by
  refine hO.eqOn_of_preconnected_of_eventuallyEq hV
   (ze hσ₀_lt1)
   (show (2:ℂ)∈U from ⟨by simp;linarith,by norm_num⟩) ?_
  refine eventuallyEq_of_mem
   ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp:(1:ℝ)<(2:ℂ).re))
   fun z hz=>zj N hN hz
 exact heq hK
lemma jg (N:ℕ) (hN:1≤ N) {σ : ℝ} (hσ : 0< σ) :
  ∑' k:ℕ,((N+k:ℕ):ℝ)^(-σ - 1)≤(1+1 / σ)*(N:ℝ)^(-σ):=by
 have hW:Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-σ - 1)):=
  qw N hσ
 have hO:∀ k:ℕ,((N+(k+1):ℕ):ℝ)^(-σ - 1) ≤ (1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)):=by
  intro k;have hG:(0:ℝ)<((N+k:ℕ):ℝ):=by positivity
  have hle:((N+k:ℕ):ℝ)≤((N+(k+1):ℕ):ℝ):=by push_cast;linarith
  have hX:∫ x:ℝ in ((N+k:ℕ):ℝ)..((N+(k+1):ℕ):ℝ),x^(-σ - 1) =(1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)):=by
   let F:ℝ→ ℝ:=fun x=>-(1 / σ)*x^(-σ);have hd:∀ x∈Set.uIcc ((N+k:ℕ):ℝ) ((N+(k+1):ℕ):ℝ),HasDerivAt F (x^(-σ - 1)) x:=by
    intro x hx;rw[Set.uIcc_of_le hle] at hx;have ho:0< x:=lt_of_lt_of_le hG hx.1;have h1:=(Real.hasDerivAt_rpow_const (Or.inl ho.ne') (p:=-σ)).const_mul (-(1 / σ));have hY : -(1 / σ)*(-σ * x^(-σ - 1))=x^(-σ - 1):=by field_simp[hσ.ne']
    rwa[hY] at h1
   have hi:IntervalIntegrable (fun x:ℝ=>x^(-σ - 1)) volume
     ((N+k:ℕ):ℝ) ((N+(k+1):ℕ):ℝ):=by
    apply ContinuousOn.intervalIntegrable;rw[Set.uIcc_of_le hle];intro x hx;have ho:0< x:=lt_of_lt_of_le hG hx.1;exact (Real.continuousAt_rpow_const _ _ (Or.inl ho.ne')).continuousWithinAt
   rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi];simp only[F];ring
  rw[← hX];have hH:((N+(k+1):ℕ):ℝ)^(-σ - 1) =∫ _:ℝ in ((N+k:ℕ):ℝ)..((N+(k+1):ℕ):ℝ),((N+(k+1):ℕ):ℝ)^(-σ - 1):=by
   rw[intervalIntegral.integral_const];have hZ:((N+(k+1):ℕ):ℝ)-((N+k:ℕ):ℝ)=1:=by push_cast;ring
   rw[hZ,one_smul]
  rw[hH];refine intervalIntegral.integral_mono_on hle intervalIntegrable_const ?_ ?_
  ·
   apply ContinuousOn.intervalIntegrable
   rw[Set.uIcc_of_le hle];intro x hx;have ho:0< x:=lt_of_lt_of_le hG hx.1;exact (Real.continuousAt_rpow_const _ _ (Or.inl ho.ne')).continuousWithinAt
  ·
   intro x hx
   have ho:0< x:=lt_of_lt_of_le hG hx.1;exact Real.rpow_le_rpow_of_nonpos ho hx.2 (by linarith)
 have hV:∀ M:ℕ,∑ k∈Finset.range (M+1),((N+k:ℕ):ℝ)^(-σ - 1) ≤ (1+1 / σ)*(N:ℝ)^(-σ):=by
  intro M;have h00:∑ k∈Finset.range M,(1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)) =(1 / σ)*((N:ℝ)^(-σ)-((N+M:ℕ):ℝ)^(-σ)):=by
   induction M with
   | zero=>simp
   | succ m ih =>
    rw[Finset.sum_range_succ,ih];ring
  have hK:∑ k∈Finset.range (M+1),((N+k:ℕ):ℝ)^(-σ - 1) =(N:ℝ)^(-σ - 1) + ∑ k∈Finset.range M,((N+(k+1):ℕ):ℝ)^(-σ - 1):=(by rw[Finset.sum_range_succ'];simp[add_comm]);rw[hK];have h2:∑ k∈Finset.range M,((N+(k+1):ℕ):ℝ)^(-σ - 1) ≤ (1 / σ)*(N:ℝ)^(-σ):=by
   calc ∑ k∈Finset.range M,((N+(k+1):ℕ):ℝ)^(-σ - 1)
       ≤ ∑ k∈Finset.range M,(1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)):=
         Finset.sum_le_sum fun k _=>hO k
     _=(1 / σ)*((N:ℝ)^(-σ)-((N+M:ℕ):ℝ)^(-σ)):=h00
     _≤(1 / σ)*(N:ℝ)^(-σ):=by
         have hnn:0≤((N+M:ℕ):ℝ)^(-σ):=Real.rpow_nonneg (Nat.cast_nonneg _) _;have h1σ : 0≤1 / σ:=by positivity
         nlinarith
  have h02:(N:ℝ)^(-σ - 1)≤(N:ℝ)^(-σ):=
   Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
  linarith
 exact le_of_tendsto (hW.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  (Eventually.of_forall hV)
lemma jR {x:ℝ} (hx0:0< x) (hx1:x≤1) :
  ‖riemannZeta (1+(x:ℂ))‖≤6/x:=by
 have hre:(1+(x:ℂ)).re=1+x:=by simp
 have hG:0<(1+(x:ℂ)).re:=by rw[hre];linarith
 have hs1:(1+(x:ℂ))≠1:=(by intro h;have:=congr_arg Complex.re h;simp at this;linarith);rw[zG 1 le_rfl hG hs1];have hW:Summable (fun k:ℕ=>((1+k:ℕ):ℝ)^(-(1+x)-1)):=
  qw 1 (by linarith)
 have hH : ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖ ≤ ∑' k:ℕ,((1+k:ℕ):ℝ)^(-(1+x)-1):=by
  have ho:Summable (fun k:ℕ=>‖qh (1+k) (1+(x:ℂ))‖):=by
   refine hW.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>?_)
   have:=qL (1+k) (by omega) (1+(x:ℂ)) hG hs1
   rwa[hre] at this
  calc ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖
      ≤ ∑' k:ℕ,‖qh (1+k) (1+(x:ℂ))‖:=norm_tsum_le_tsum_norm ho
    _≤∑' k:ℕ,((1+k:ℕ):ℝ)^(-(1+x)-1):=by
        refine Summable.tsum_le_tsum (fun k=>?_) ho hW
        have:=qL (1+k) (by omega) (1+(x:ℂ)) hG hs1
        rwa[hre] at this
 have hX:∑' k:ℕ,((1+k:ℕ):ℝ)^(-(1+x)-1)≤2:=by
  have h1:=jg 1 le_rfl (show 0<1+x by linarith);simp only[Nat.cast_one,Real.one_rpow,mul_one] at h1;have h2:1/(1+x)≤1:=(by rw[div_le_one (by linarith)];linarith);linarith
 have hK : ‖(1:ℂ)+(x:ℂ)‖≤2:=(by rw[← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)];linarith);have hO:(∑ n∈Finset.Icc (1:ℕ) 1,(n:ℂ)^(-(1+(x:ℂ))))=1:=by simp
 have hV : ‖((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖ = 1/x:=(by simp only[Nat.cast_one,Complex.one_cpow,add_sub_cancel_left,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]);rw[hO];have hY : ‖(1:ℂ)+((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1) -
   (1+(x:ℂ)) * ∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖ ≤ ‖(1:ℂ)‖ + ‖((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖ +‖1+(x:ℂ)‖ * ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖:=by
  calc _≤ ‖(1:ℂ)+((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖ +‖(1+(x:ℂ)) * ∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖:=norm_sub_le _ _
    _≤(‖(1:ℂ)‖ + ‖((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖) +‖1+(x:ℂ)‖ * ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖:=by gcongr;exact norm_add_le _ _;exact le_of_eq (norm_mul _ _)
 rw[norm_one,hV] at hY;have hZ : ‖(1:ℂ)+(x:ℂ)‖ * ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖≤4:=by
  calc _≤2*2:=mul_le_mul hK (hH.trans hX) (norm_nonneg _) (by norm_num)
    _=4:=by norm_num
 have h5:(5:ℝ)≤5/x:=(by rw[le_div_iff₀ hx0];linarith);linarith[show 1/x+5/x=6/x by ring]
lemma zZ (N:ℕ) (hN:1≤ N) :
  ∑ n∈Finset.Icc 1 N,(1:ℝ)/(n:ℝ)≤ Real.log (N:ℝ)+1:=by
 induction N with
 | zero=>omega
 | succ m ih =>
  cases m with
  | zero=>simp
  | succ k =>
   have hkm:1≤ k+1:=by omega
   have ho:Finset.Icc 1 (k+2)=insert (k+2) (Finset.Icc 1 (k+1)):=(by ext x;simp only[Finset.mem_Icc,Finset.mem_insert];omega);rw[ho,Finset.sum_insert (by simp)];have hG:(1:ℝ)/((k+2:ℕ):ℝ) ≤ Real.log ((k+2:ℕ):ℝ)-Real.log ((k+1:ℕ):ℝ):=by
    have hp1:(0:ℝ)<((k+1:ℕ):ℝ):=by positivity
    have hp2:(0:ℝ)<((k+2:ℕ):ℝ):=by positivity
    rw[← Real.log_div hp2.ne' hp1.ne'];have h1:1-(((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ)) ≤ Real.log (((k+2:ℕ):ℝ)/((k+1:ℕ):ℝ)):=by
     have:=Real.one_sub_inv_le_log_of_pos (div_pos hp2 hp1)
     rwa[inv_div] at this
    have h2:1-(((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ))=1/((k+2:ℕ):ℝ):=(by push_cast;field_simp;ring);linarith
   linarith[ih hkm]
lemma qK:(3:ℝ)/2≤ Real.log 6:=by
 rw[Real.le_log_iff_exp_le (by norm_num)];have he:Real.exp 1≤(272:ℝ)/100:=by linarith[Real.exp_one_lt_d9]
 have hsq:Real.exp ((3:ℝ)/2)^2=Real.exp 1^3:=(by rw[← Real.exp_nat_mul,← Real.exp_nat_mul];congr 1;norm_num);have hle:Real.exp ((3:ℝ)/2)^2≤6^2:=by
  rw[hsq];have he0:0≤ Real.exp 1:=(eP 1).le
  calc Real.exp 1^3≤((272:ℝ)/100)^3:=by gcongr
    _≤6^2:=by norm_num
 nlinarith[eP ((3:ℝ)/2)]
lemma zB:(2:ℝ)< Real.log 8:=by
 rw[Real.lt_log_iff_exp_lt (by norm_num)];have he:Real.exp 1<(272:ℝ)/100:=by linarith[Real.exp_one_lt_d9]
 have hsq:Real.exp (2:ℝ)=Real.exp 1*Real.exp 1:=(by rw[← Real.exp_add];congr 1;norm_num);rw[hsq];nlinarith[eP 1]
lemma jm {s:ℂ} (ht:3≤|s.im|)
  (hre_lo:1-1/Real.log (|s.im| + 3)≤ s.re) (hre_hi:s.re≤2) :
  ‖riemannZeta s‖≤60*Real.log (|s.im| + 3):=by
 have h08:(3:ℝ)/2≤ Real.log (|s.im| + 3):=
  qK.trans (lL (by norm_num) (by linarith))
 have hV:0< Real.log (|s.im| + 3):=by linarith
 have h09:(1:ℝ)/3≤ s.re:=by
  have:1/Real.log (|s.im| + 3)≤2/3:=by rw[div_le_div_iff₀ hV (by norm_num)];linarith
  linarith
 have hG:0< s.re:=by linarith
 have hs1:s≠1:=(by intro h;rw[h,one_im,abs_zero] at ht;linarith);let N:ℕ:=Nat.floor |s.im|;have h03:3≤ N:=Nat.le_floor (by exact_mod_cast ht);have hK:1≤ N:=by omega
 have h0c:(N:ℝ)≤|s.im|:=Nat.floor_le (abs_nonneg _);have h0d:|s.im| < (N:ℝ)+1:=Nat.lt_floor_add_one |s.im|
 have ho:(0:ℝ)<(N:ℝ):=by positivity
 have hW:∀ n:ℕ,1≤ n→ n≤ N→(n:ℝ)^(1-s.re)≤3:=by
  intro n hn1 hnN;have hH:(0:ℝ)<(n:ℝ):=by positivity
  rw[Real.rpow_def_of_pos hH];have h04:Real.log (n:ℝ)≤ Real.log (|s.im| + 3):=
   lL hH (by
    have:(n:ℝ)≤(N:ℝ):=by exact_mod_cast hnN
    linarith)
  have hY:0≤ Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hn1);have hZ:Real.log (n:ℝ)*(1-s.re)≤1:=by
   have h1:1-s.re≤1/Real.log (|s.im| + 3):=by linarith
   calc Real.log (n:ℝ)*(1-s.re)
       ≤ Real.log (n:ℝ)*(1/Real.log (|s.im| + 3)):=
         mL h1 hY
     _≤ Real.log (|s.im| + 3)*(1/Real.log (|s.im| + 3)):=
         mR h04 (by positivity)
     _=1:=mul_one_div_cancel hV.ne'
  calc Real.exp (Real.log (n:ℝ)*(1-s.re))
      ≤ Real.exp 1:=Real.exp_le_exp.mpr hZ
    _≤3:=by linarith[Real.exp_one_lt_d9]
 rw[zG N hK hG hs1];have h0e : ‖(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s))+(N:ℂ)^(1-s)/(s-1) -
   s * ∑' k:ℕ,qh (N+k) s‖ ≤ ‖∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖ +‖(N:ℂ)^(1-s)/(s-1)‖ +‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖:=by
  calc _≤ ‖(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s))+(N:ℂ)^(1-s)/(s-1)‖ +‖s * ∑' k:ℕ,qh (N+k) s‖:=norm_sub_le _ _
    _≤(‖∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖ + ‖(N:ℂ)^(1-s)/(s-1)‖) +‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖:=by gcongr;exact norm_add_le _ _;exact le_of_eq (norm_mul _ _)
 have hT1 : ‖∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖≤5*Real.log (|s.im| + 3):=by
  have h05:Real.log (N:ℝ)≤ Real.log (|s.im| + 3):=
   lL ho (by linarith)
  calc ‖∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖
      ≤ ∑ n∈Finset.Icc 1 N,‖(n:ℂ)^(-s)‖:=norm_sum_le _ _
    _≤∑ n∈Finset.Icc 1 N,3*((1:ℝ)/(n:ℝ)):=by
        refine Finset.sum_le_sum fun n hn=>?_
        have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hnN:n≤ N:=(Finset.mem_Icc.mp hn).2;have hH:(0:ℝ)<(n:ℝ):=by positivity
        rw[← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hH,neg_re];have heq:(n:ℝ)^(-s.re)=(n:ℝ)^(1-s.re)*((1:ℝ)/(n:ℝ)):=by rw[Real.rpow_sub hH,Real.rpow_one,Real.rpow_neg hH.le];field_simp[hH.ne']
        rw[heq];exact mR (hW n hn1 hnN) (by positivity)
    _=3 * ∑ n∈Finset.Icc 1 N,(1:ℝ)/(n:ℝ):=by rw[← Finset.mul_sum]
    _≤3*(Real.log (N:ℝ)+1):=by gcongr;exact zZ N hK
    _≤3*(Real.log (|s.im| + 3)+1):=by linarith
    _≤5*Real.log (|s.im| + 3):=by linarith
 have hT2 : ‖(N:ℂ)^(1-s)/(s-1)‖≤ Real.log (|s.im| + 3):=by
  rw[norm_div,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos ho];have h0a:(1-s).re=1-s.re:=by simp
  rw[h0a];have h0b:|s.im|≤ ‖s-1‖:=by
   have:=Complex.abs_im_le_norm (s-1)
   simpa using this
  calc (N:ℝ)^(1-s.re) / ‖s-1‖
      ≤ 3/|s.im|:=div_le_div₀ (by positivity) (hW N hK le_rfl) (by linarith) h0b
    _≤1:=by rw[div_le_one (by linarith)];linarith
    _≤ Real.log (|s.im| + 3):=by linarith
 have hT3 : ‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖≤24*Real.log (|s.im| + 3):=by
  have h06:Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-s.re-1)):=
   qw N hG
  have hO:Summable (fun k:ℕ=>‖qh (N+k) s‖):=
   h06.of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun k=>qL (N+k) (by omega) s hG hs1)
  have hX : ‖∑' k:ℕ,qh (N+k) s‖ ≤ ∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1):=by
   calc ‖∑' k:ℕ,qh (N+k) s‖
       ≤ ∑' k:ℕ,‖qh (N+k) s‖:=norm_tsum_le_tsum_norm hO
     _≤∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1):=
         Summable.tsum_le_tsum (fun k=>qL (N+k) (by omega) s hG hs1)
           hO h06
  have h07:∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1)≤12/(N:ℝ):=by
   have h1:=jg N hK hG;have h00:1+1/s.re≤4:=by
    have:1/s.re≤3:=by rw[div_le_iff₀ hG];linarith
    linarith
   have hNp:(N:ℝ)^(-s.re)≤3/(N:ℝ):=by
    have heq:(N:ℝ)^(-s.re)=(N:ℝ)^(1-s.re)/(N:ℝ):=(by rw[Real.rpow_sub ho,Real.rpow_one,Real.rpow_neg ho.le];field_simp[ho.ne']);rw[heq];exact dR (hW N hK le_rfl) ho.le
   calc ∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1)
       ≤ (1+1/s.re)*(N:ℝ)^(-s.re):=h1
     _≤4*(3/(N:ℝ)):=
         mul_le_mul h00 hNp (Real.rpow_nonneg ho.le _) (by norm_num)
     _=12/(N:ℝ):=by ring
  have h02 : ‖s‖≤3*(N:ℝ):=by
   have h1 : ‖s‖≤|s.re| + |s.im|:=Complex.norm_le_abs_re_add_abs_im s
   have h2:|s.re|≤2:=by rw[abs_of_pos hG];exact hre_hi
   have h3:(3:ℝ)≤(N:ℝ):=by exact_mod_cast h03
   linarith
  calc ‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖
      ≤ (3*(N:ℝ))*(12/(N:ℝ)):=
        mul_le_mul h02 (hX.trans h07) (norm_nonneg _) (by positivity)
    _=36:=by field_simp[ho.ne'];ring
    _≤24*Real.log (|s.im| + 3):=by linarith
 linarith
lemma z7 {s:ℂ} (ht:4≤|s.im|)
  (hre_lo:1-1/(2*Real.log (|s.im| + 4))≤ s.re) (hre_hi:s.re≤3/2) :
  ‖deriv riemannZeta s‖≤120*(Real.log (|s.im| + 4))^2:=by
 have h04:2< Real.log (|s.im| + 4):=
  zB.trans_le (lL (by norm_num) (by linarith))
 have hK:0< Real.log (|s.im| + 4):=by linarith
 let R:ℝ:=1/(2*Real.log (|s.im| + 4))
 have hO:0< R:=by positivity
 have h0a:R≤1/4:=(by rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith);have ho:∀ z∈Metric.closedBall s R,3≤|z.im|∧1-1/Real.log (|z.im| + 3)≤ z.re∧z.re≤2∧z≠1:=by
  intro z hz;rw[Metric.mem_closedBall,dist_eq_norm] at hz;have hG:|z.re-s.re|≤ R:=by
   have:=Complex.abs_re_le_norm (z-s)
   simpa using this.trans hz
  have h05:|z.im-s.im|≤ R:=by
   have:=Complex.abs_im_le_norm (z-s)
   simpa using this.trans hz
  have hZ:|s.im| - R≤|z.im|:=by
   have:=abs_sub_abs_le_abs_sub s.im z.im
   rw[abs_sub_comm] at this;linarith
  have h00:|z.im|≤|s.im| + R:=by
   have:=abs_sub_abs_le_abs_sub z.im s.im
   linarith
  have hV:3≤|z.im|:=by linarith
  have h02:Real.log (|z.im| + 3)≤ Real.log (|s.im| + 4):=
   lL (by linarith) (by linarith)
  have hH:0< Real.log (|z.im| + 3):=
   lt_of_lt_of_le (by norm_num:(0:ℝ)<3/2)
    (qK.trans (lL (by norm_num) (by linarith)))
  have hW:1-1/Real.log (|z.im| + 3)≤ z.re:=by
   have h1:s.re-R≤ z.re:=by linarith[(abs_le.mp hG).1]
   have h2:1/Real.log (|s.im| + 4)≤1/Real.log (|z.im| + 3):=
    one_div_le_one_div_of_le hH h02
   have h3:1/(2*Real.log (|s.im| + 4))+R=1/Real.log (|s.im| + 4):=(by simp only[R];ring)
   linarith
  have hX:z.re≤2:=by
   have h1:z.re≤ s.re+R:=by linarith[(abs_le.mp hG).2]
   linarith
  have h03:z≠1:=(by intro h;rw[h,one_im,abs_zero] at hV;linarith);exact ⟨hV,hW,hX,h03⟩
 have h06:DiffContOnCl ℂ riemannZeta (Metric.ball s R):=by
  have hcl:DifferentiableOn ℂ riemannZeta (Metric.closedBall s R):=(by intro z hz;exact (differentiableAt_riemannZeta (ho z hz).2.2.2).differentiableWithinAt);refine ⟨hcl.mono Metric.ball_subset_closedBall,?_⟩;rw[closure_ball s hO.ne'];exact hcl.continuousOn
 have hC:∀ z∈Metric.sphere s R,‖riemannZeta z‖≤60*Real.log (|s.im| + 4):=by
  intro z hz;have h08:z∈Metric.closedBall s R:=Metric.sphere_subset_closedBall hz;obtain ⟨him3,hre1,hre2,_⟩:=ho z h08;have h09:|z.im|≤|s.im| + R:=by rw[Metric.mem_sphere,dist_eq_norm] at hz;have h1:=(Complex.abs_im_le_norm (z-s)).trans hz.le;simp only[sub_im] at h1;linarith[abs_sub_abs_le_abs_sub z.im s.im]
  have h07:Real.log (|z.im| + 3)≤ Real.log (|s.im| + 4):=
   lL (by linarith) (by linarith)
  calc ‖riemannZeta z‖
      ≤ 60*Real.log (|z.im| + 3):=jm him3 hre1 hre2
    _≤60*Real.log (|s.im| + 4):=by linarith
 have hY:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hO h06 hC
 calc ‖deriv riemannZeta s‖
     ≤ 60*Real.log (|s.im| + 4)/R:=hY
   _=120*(Real.log (|s.im| + 4))^2:=by simp only[R];field_simp[hK.ne'];ring
lemma jh {x:ℝ} (hx:0< x) (t:ℝ) :
  1≤ ‖riemannZeta (1+(x:ℂ))‖ ^ 3 *‖riemannZeta (1+(x:ℂ)+I*(t:ℂ))‖ ^ 4 *‖riemannZeta (1+(x:ℂ)+2*I*(t:ℂ))‖:=by
 have h:=DirichletCharacter.norm_LFunction_product_ge_one (N:=1)
  (χ:=(1:DirichletCharacter ℂ 1)) hx t
 have ho:∀ w:ℂ,DirichletCharacter.LFunction (1:DirichletCharacter ℂ 1) w=riemannZeta w:=
  fun w=>congr_fun (DirichletCharacter.LFunction_modOne_eq (χ:=1)) w
 have hG:∀ w:ℂ,DirichletCharacter.LFunctionTrivChar 1 w=riemannZeta w:=(by intro w;rw[DirichletCharacter.LFunctionTrivChar,ho]);have hH:((1:DirichletCharacter ℂ 1)^2)=1:=one_pow 2;rw[hG,ho,hH,ho] at h;simpa only [norm_mul,norm_pow,ge_iff_le] using h
lemma jd {s:ℂ} (ht:4≤|s.im|)
  (hre_lo:1-1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9)≤ s.re)
  (hre_hi:s.re≤1+1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9)) :
  riemannZeta s≠0 ∧‖- deriv riemannZeta s/riemannZeta s‖ ≤ 4*(10:ℝ)^18*(Real.log (|s.im| + 4))^9:=by
 let L:ℝ:=Real.log (|s.im| + 4)
 have h0i:2< L:=
  zB.trans_le (lL (by norm_num) (by linarith))
 have hH:0< L:=by linarith
 let K:ℝ:=(10:ℝ)^5;have h02:K^4=(10:ℝ)^20:=by simp only[K];norm_num
 let x:ℝ:=1/(K^4*L^9);have hV:0< x:=by positivity
 have h06:x≤1:=by
  rw[div_le_one (by positivity)];have hL9:(1:ℝ)≤ L^9:=one_le_pow₀ (by linarith);have hK4:(1:ℝ)≤ K^4:=by simp only[K];norm_num
  nlinarith
 have ho:x≤1/(2*L):=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)];have hL8:(1:ℝ)≤ L^8:=one_le_pow₀ (by linarith);have hK4:(2:ℝ)≤ K^4:=by simp only[K];norm_num
  have h1:2*L≤ K^4*L*L^8:=by nlinarith
  linarith[show K^4*L*L^8=K^4*L^9 by ring]
 have hO:x=1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9):=(by simp only[x,L,h02])
 let s1:ℂ:=1+(x:ℂ)+I*(s.im:ℂ);let s2:ℂ:=1+(x:ℂ)+2*I*(s.im:ℂ);have h0a:=jh hV s.im;have hζ0 : ‖riemannZeta (1+(x:ℂ))‖≤6/x:=jR hV h06;have hζ2 : ‖riemannZeta s2‖≤120*L:=by
  have hK:|s2.im| = 2*|s.im|:=by simp[s2,abs_mul]
  have hW:s2.re=1+x:=by simp[s2]
  have h0m:Real.log (2*|s.im| + 3)≤2*L:=by
   have hsq:2*|s.im| + 3≤(|s.im| + 4)^2:=by nlinarith
   calc Real.log (2*|s.im| + 3)
       ≤ Real.log ((|s.im| + 4)^2):=lL (by linarith) hsq
     _=2*Real.log (|s.im| + 4):=by rw[Real.log_pow];ring
  have hb:=jm (s:=s2)
   (by rw[hK];linarith)
   (by
    rw[hW];have h0o:0< Real.log (|s2.im| + 3):=by
     rw[hK];exact lt_of_lt_of_le (by norm_num:(0:ℝ)<3/2)
      (qK.trans (lL (by norm_num) (by linarith)))
    have:0≤1/Real.log (|s2.im| + 3):=by positivity
    linarith)
   (by rw[hW];linarith)
  rw[hK] at hb;linarith
 let m:ℝ:=1/(30*K^3*L^7);have h07:0< m:=by positivity
 have hζ1_ge:2*m≤ ‖riemannZeta s1‖:=by
  have h0b:(2*m)^4≤ ‖riemannZeta s1‖ ^ 4:=by
   have hX : ‖riemannZeta (1+(x:ℂ))‖ ^ 3 * ‖riemannZeta s2‖ ≤ (6/x)^3*(120*L):=by gcongr
   have h09:0<(6/x)^3*(120*L):=by positivity
   have h0j:1≤(6/x)^3*(120*L) * ‖riemannZeta s1‖ ^ 4:=by
    have h1 : ‖riemannZeta (1+(x:ℂ))‖ ^ 3 * ‖riemannZeta s1‖ ^ 4 * ‖riemannZeta s2‖ =(‖riemannZeta (1+(x:ℂ))‖ ^ 3 * ‖riemannZeta s2‖) * ‖riemannZeta s1‖ ^ 4:=by ring
    rw[h1] at h0a;exact h0a.trans (mR hX (by positivity))
   have h0c:(2*m)^4*((6/x)^3*(120*L))≤1:=by
    simp only[m,x];have hK0:K≠0:=by simp only[K];norm_num
    field_simp[hK0,hH.ne'];norm_num
   have h2:(2*m)^4*((6/x)^3*(120*L)) ≤ ((6/x)^3*(120*L)) * ‖riemannZeta s1‖ ^ 4:=h0c.trans h0j;nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num:4≠0) (norm_nonneg _) h0b
 have h0p : ‖riemannZeta s1-riemannZeta s‖≤ m:=by
  let g:ℝ→ ℂ:=fun u=>riemannZeta ((u:ℂ)+I*(s.im:ℂ));have h0d:s=(s.re:ℂ)+I*(s.im:ℂ):=(by apply Complex.ext <;> simp);have h08:s1=((1+x:ℝ):ℂ)+I*(s.im:ℂ):=(by simp[s1]);have hG:s.re≤1+x:=by rw[hO];exact hre_hi
  have h03:1-x≤ s.re:=by rw[hO];exact hre_lo
  have h04:∀ u∈Set.Icc s.re (1+x),HasDerivAt g (deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ))) u:=by
   intro u _;have h0k:(u:ℂ)+I*(s.im:ℂ)≠1:=by
    intro h;have h0l:s.im=0:=by have:=congr_arg Complex.im h;simpa using this
    rw[h0l,abs_zero] at ht;linarith
   have h1:HasDerivAt riemannZeta (deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ)))
     ((u:ℂ)+I*(s.im:ℂ)):=
    (differentiableAt_riemannZeta h0k).hasDerivAt
   have h0e:HasDerivAt (fun w:ℂ=>riemannZeta (w+I*(s.im:ℂ)))
     (deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ))) (u:ℂ):=
    h1.comp_add_const (u:ℂ) (I*(s.im:ℂ))
   exact h0e.comp_ofReal
  have hY:∀ u∈Set.Icc s.re (1+x),‖deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ))‖≤120*L^2:=by
   intro u hu;have hZ:((u:ℂ)+I*(s.im:ℂ)).im=s.im:=by simp
   have h05:((u:ℂ)+I*(s.im:ℂ)).re=u:=by simp
   have hb:=z7 (s:=(u:ℂ)+I*(s.im:ℂ))
    (by rw[hZ];exact ht)
    (by rw[hZ,h05];linarith[hu.1,ho])
    (by
     rw[h05]
     have:x≤1/2:=ho.trans (by
      rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith)
     linarith[hu.2])
   rwa[hZ] at hb
  have h0f : ‖g (1+x)-g s.re‖≤(120*L^2) * ‖(1+x)-s.re‖:=by
   refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu=>(h04 u hu).hasDerivWithinAt)
    hY (convex_Icc s.re (1+x))
    ⟨le_rfl,hG⟩ ⟨hG,le_rfl⟩
  have h0g:g (1+x)-g s.re=riemannZeta s1-riemannZeta s:=(by simp only[g,← h08,← h0d]);rw[h0g] at h0f;have h0n : ‖(1+x)-s.re‖≤2*x:=by rw[Real.norm_eq_abs,abs_of_nonneg (by linarith)];linarith
  have h0h:(120*L^2)*(2*x)≤ m:=(by simp only[x,m,K];field_simp[hH.ne'];norm_num)
  calc ‖riemannZeta s1-riemannZeta s‖
      ≤ (120*L^2) * ‖(1+x)-s.re‖:=h0f
    _≤(120*L^2)*(2*x):=by gcongr
    _≤ m:=h0h
 have hζs_ge:m≤ ‖riemannZeta s‖:=(by have h1:=norm_sub_norm_le (riemannZeta s1) (riemannZeta s);linarith);have hζs_ne:riemannZeta s≠0:=(by intro h;rw[h,norm_zero] at hζs_ge;linarith);refine ⟨hζs_ne,?_⟩;have h00 : ‖deriv riemannZeta s‖≤120*L^2:=by
  have h03:1-x≤ s.re:=by rw[hO];exact hre_lo
  have hG:s.re≤1+x:=by rw[hO];exact hre_hi
  refine z7 ht ?_ ?_
  · change 1-1/(2*L)≤ s.re;linarith
  ·
   have:x≤1/2:=ho.trans (by
    rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith)
   linarith
 rw[norm_div,norm_neg]
 calc ‖deriv riemannZeta s‖ / ‖riemannZeta s‖
     ≤ (120*L^2)/m:=div_le_div₀ (by positivity) h00 h07 hζs_ge
   _=3600*K^3*L^9:=by simp only[m];field_simp[hH.ne'];ring
   _≤4*(10:ℝ)^18*L^9:=by
       simp only[K];have hL9:0≤ L^9:=by positivity
       nlinarith
lemma qA {s:ℂ} (hs:1≤ s.re):riemannZeta₁ s≠0:=by
 by_cases hs1:s=1
 · rw[hs1,riemannZeta₁_one];exact one_ne_zero
 ·
  have hne:riemannZeta s≠0:=riemannZeta_ne_zero_of_one_le_re hs
  intro h;rw[riemannZeta_eq_inv_sub_mul hs1,h,mul_zero] at hne;exact hne rfl
lemma zn :
  ∃ (δ₀ C_loc:ℝ),0< δ₀∧δ₀≤1/2∧0< C_loc ∧∀ s:ℂ,1 - δ₀≤ s.re→ s.re≤2→|s.im|≤4 → riemannZeta₁ s≠0∧‖q4 s‖≤ C_loc:=by
 let K:Set ℂ:=Set.Icc (1:ℝ) 2 ×ℂ Set.Icc (-4:ℝ) 4;have ho:IsCompact K:=isCompact_Icc.reProdIm isCompact_Icc;let U:Set ℂ:={s:ℂ | riemannZeta₁ s≠0}
 have hH:IsOpen U:=
  isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const
 have hKU:K⊆U:=fun s hs=>qA hs.1.1;obtain ⟨r,hr_pos,hr_sub⟩:=ho.exists_thickening_subset_open hH hKU;let δ₀:ℝ:=min (r/2) (1/2);have hδ₀_pos:0< δ₀:=lt_min (half_pos hr_pos) (by norm_num);have hδ₀_le : δ₀≤1/2:=min_le_right _ _;let R:Set ℂ:=Set.Icc (1 - δ₀) 2 ×ℂ Set.Icc (-4:ℝ) 4;have hG:IsCompact R:=isCompact_Icc.reProdIm isCompact_Icc;have hRU:R⊆U:=by
  intro s hs;apply hr_sub;rw[Metric.mem_thickening_iff];let w:ℂ:=((max 1 s.re:ℝ):ℂ)+I*(s.im:ℂ);have hK:w.re=max 1 s.re:=by simp[w]
  have hO:w.im=s.im:=by simp[w]
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · change w.re∈Set.Icc 1 2;rw[hK];exact ⟨le_max_left _ _,max_le (by norm_num) hs.1.2⟩
  · change w.im∈Set.Icc (-4) 4;rw[hO];exact hs.2
  ·
   rw[dist_eq_norm]
   have hsw:s-w=((s.re-max 1 s.re:ℝ):ℂ):=(by apply Complex.ext <;> simp[w]);rw[hsw,Complex.norm_real,Real.norm_eq_abs];have h1:|s.re-max 1 s.re|≤ δ₀:=by
    rcases le_total 1 s.re with h | h
    · rw[max_eq_right h,sub_self,abs_zero];exact hδ₀_pos.le
    · rw[max_eq_left h,abs_of_nonpos (by linarith)];linarith[hs.1.1]
   exact lt_of_le_of_lt h1 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
 have hV:ContinuousOn (fun s:ℂ=>‖q4 s‖) R:=by
  refine ContinuousOn.norm ?_
  intro s hs;exact (qi (hRU hs)).continuousAt.continuousWithinAt
 have hW:BddAbove ((fun s:ℂ=>‖q4 s‖) '' R):=
  (hG.image_of_continuousOn hV).bddAbove
 obtain ⟨M,hM⟩:=hW;refine ⟨δ₀,max M 1,hδ₀_pos,hδ₀_le,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩;intro s hre1 hre2 him;have hsR:s∈R:=⟨⟨hre1,hre2⟩,abs_le.mp him⟩;refine ⟨hRU hsR,?_⟩;exact (hM ⟨s,hsR,rfl⟩).trans (le_max_left _ _)
lemma qp {s:ℂ} (hs:1< s.re) :
  ‖LSeries (fun n=>(vM n:ℂ)) s‖ ≤ ‖LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)‖:=by
 have ho:∀ n:ℕ,‖LSeries.term (fun k=>(vM k:ℂ)) s n‖ =(LSeries.term (fun k=>(vM k:ℂ)) (s.re:ℂ) n).re:=by
  intro n
  by_cases hn:n=0
  · simp[LSeries.term,hn]
  ·
   simp only[LSeries.term,hn,↓reduceIte,norm_div,Complex.norm_real,Real.norm_eq_abs]
   have hK:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr (nP hn);have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;rw[abs_of_nonneg hΛ,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hK];rw[← Complex.ofReal_cpow hK.le,← Complex.ofReal_div,Complex.ofReal_re]
 have hH:Summable (fun n:ℕ =>‖LSeries.term (fun k=>(vM k:ℂ)) s n‖):=
  (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
 have hG:Summable (fun n:ℕ =>LSeries.term (fun k=>(vM k:ℂ)) (s.re:ℂ) n):=
  ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hs)
 calc ‖LSeries (fun n=>(vM n:ℂ)) s‖
     ≤ ∑' n:ℕ,‖LSeries.term (fun k=>(vM k:ℂ)) s n‖:=
       norm_tsum_le_tsum_norm hH
   _ = ∑' n:ℕ,(LSeries.term (fun k=>(vM k:ℂ)) (s.re:ℂ) n).re:=by congr 1;ext n;exact ho n
   _=(LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)).re:=by rw[LSeries,Complex.re_tsum hG]
   _≤ ‖LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)‖:=
       Complex.re_le_norm _
theorem zm :
  ∃ (c_zf C_ld:ℝ),0< c_zf∧c_zf≤1/4∧0< C_ld ∧∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(Real.log T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0 ∧‖q4 s‖≤ C_ld*(Real.log T)^9:=by
 obtain ⟨δ₀,C_loc,hδ₀_pos,hδ₀_le,hCloc_pos,hloc⟩:=zn;have hH:0< Real.log 4:=Real.log_pos (by norm_num);have hK:1≤ Real.log 4:=by rw[Real.le_log_iff_exp_le (by norm_num)];linarith[Real.exp_one_lt_d9]
 let c_zf:ℝ:=min (1/(512*(10:ℝ)^20)) (min (1/4) (δ₀*(Real.log 4)^9));have hZ:0< c_zf:=lt_min (by positivity) (lt_min (by norm_num) (by positivity));have h06:c_zf≤1/4:=(min_le_right _ _).trans (min_le_left _ _);let C_ld:ℝ:=max C_loc (512*(4*(10:ℝ)^18+(10:ℝ)^20)+C_loc+2);have hV:0< C_ld:=lt_of_lt_of_le hCloc_pos (le_max_left _ _);refine ⟨c_zf,C_ld,hZ,h06,hV,?_⟩;intro T hT s hre_lo hre_hi him_le;have hO:1≤ Real.log T:=hK.trans (lL (by norm_num) hT);have h04:0< Real.log T:=by linarith
 have ho:1≤(Real.log T)^9:=one_le_pow₀ hO
 by_cases him4:|s.im|≤4
 ·
  have hW:1 - δ₀≤ s.re:=by
   have h1:c_zf/(Real.log T)^9≤ δ₀:=by
    have hcz:c_zf≤ δ₀*(Real.log 4)^9:=(min_le_right _ _).trans (min_le_right _ _);have h07:(Real.log 4)^9≤(Real.log T)^9:=
     pL hH.le (lL (by norm_num) hT) 9
    rw[div_le_iff₀ (by positivity)]
    calc c_zf≤ δ₀*(Real.log 4)^9:=hcz
      _≤ δ₀*(Real.log T)^9:=by gcongr
   linarith
  obtain ⟨hne,hb⟩:=hloc s hW hre_hi him4;refine ⟨hne,?_⟩
  calc ‖q4 s‖
      ≤ C_loc:=hb
    _≤ C_ld:=le_max_left _ _
    _≤ C_ld*(Real.log T)^9:=le_mul_of_one_le_right hV.le ho
 ·
  push Not at him4
  have h08:Real.log (|s.im| + 4)≤2*Real.log T:=by
   have hsq:|s.im| + 4≤ T^2:=by nlinarith
   calc Real.log (|s.im| + 4)
       ≤ Real.log (T^2):=lL (by linarith) hsq
     _=2*Real.log T:=by rw[Real.log_pow];ring
  have h00:0< Real.log (|s.im| + 4):=by
   exact lt_of_lt_of_le (by norm_num:(0:ℝ)<2)
    (zB.le.trans (lL (by norm_num) (by linarith)))
  have h02:(Real.log (|s.im| + 4))^9≤512*(Real.log T)^9:=by
   calc (Real.log (|s.im| + 4))^9
       ≤ (2*Real.log T)^9:=pL h00.le h08 9
     _=512*(Real.log T)^9:=by ring
  let x:ℝ:=1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9)
  have h03:0< x:=by positivity
  have hG:s≠1:=(by intro h;rw[h,one_im,abs_zero] at him4;linarith);have h05 : ‖(s-1)⁻¹‖≤1:=by
   rw[norm_inv];have h1:4≤ ‖s-1‖:=by
    have:=Complex.abs_im_le_norm (s-1)
    simp only[sub_im,one_im,sub_zero] at this;linarith
   exact inv_le_one_of_one_le₀ (by linarith)
  by_cases hsre_le:s.re≤1+x
  ·
   have hX:1-x≤ s.re:=by
    have h1:c_zf/(Real.log T)^9≤ x:=by
     have hcz:c_zf≤1/(512*(10:ℝ)^20):=min_le_left _ _
     calc c_zf/(Real.log T)^9
         ≤ (1/(512*(10:ℝ)^20))/(Real.log T)^9:=by gcongr
       _=1/((10:ℝ)^20*(512*(Real.log T)^9)):=by ring
       _≤1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9):=by gcongr
    linarith
   obtain ⟨hζne,hld⟩:=jd him4.le hX hsre_le;have hζ1ne:riemannZeta₁ s≠0:=by intro h;rw[riemannZeta_eq_inv_sub_mul hG,h,mul_zero] at hζne;exact hζne rfl
   refine ⟨hζ1ne,?_⟩;rw[qz hG hζ1ne]
   calc ‖-deriv riemannZeta s/riemannZeta s-(s-1)⁻¹‖
       ≤ ‖-deriv riemannZeta s/riemannZeta s‖ + ‖(s-1)⁻¹‖:=norm_sub_le _ _
     _≤4*(10:ℝ)^18*(Real.log (|s.im| + 4))^9+1:=by gcongr
     _≤4*(10:ℝ)^18*(512*(Real.log T)^9)+1:=by gcongr
     _≤(512*(4*(10:ℝ)^18+(10:ℝ)^20)+C_loc+2)*(Real.log T)^9:=by nlinarith[hCloc_pos,ho]
     _≤ C_ld*(Real.log T)^9:=by gcongr;exact le_max_right _ _
  ·
   push Not at hsre_le
   have hY:1< s.re:=by linarith
   have hζ1ne:riemannZeta₁ s≠0:=qA hY.le;refine ⟨hζ1ne,?_⟩;rw[qb hY];have h0c:=qp hY;have h09:LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ) =q4 (s.re:ℂ)+((s.re:ℂ)-1)⁻¹:=by
    have h:=qb (s:=(s.re:ℂ)) (by simpa using hY)
    linear_combination -h
   have h0a : ‖q4 (s.re:ℂ)‖≤ C_loc:=
    (hloc (s.re:ℂ) (by simp;linarith) (by simp[hre_hi]) (by simp)).2
   have h0b : ‖((s.re:ℂ)-1)⁻¹‖≤1/x:=(by rw[← Complex.ofReal_one,← Complex.ofReal_sub,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),one_div];exact inv_anti₀ h03 (by linarith));have h0d:1/x≤512*(10:ℝ)^20*(Real.log T)^9:=(by simp only[x,one_div,inv_inv];nlinarith[h02])
   calc ‖LSeries (fun n=>(vM n:ℂ)) s-(s-1)⁻¹‖
       ≤ ‖LSeries (fun n=>(vM n:ℂ)) s‖ + ‖(s-1)⁻¹‖:=
         norm_sub_le _ _
     _≤ ‖LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)‖ + 1:=by gcongr
     _ = ‖q4 (s.re:ℂ)+((s.re:ℂ)-1)⁻¹‖ + 1:=by rw[h09]
     _≤(‖q4 (s.re:ℂ)‖ + ‖((s.re:ℂ)-1)⁻¹‖)+1:=by gcongr;exact norm_add_le _ _
     _≤ C_loc+512*(10:ℝ)^20*(Real.log T)^9+1:=by linarith
     _≤(512*(4*(10:ℝ)^18+(10:ℝ)^20)+C_loc+2)*(Real.log T)^9:=by nlinarith[hCloc_pos,ho]
     _≤ C_ld*(Real.log T)^9:=by gcongr;exact le_max_right _ _
lemma qc {a:ℝ} (ha:0< a) (w:ℝ) :
  ∫ u:ℝ in Set.Ioi (0:ℝ),Complex.exp ((↑(-2 * π*u*w))*I)*(Real.exp (-a*u):ℂ) =((a:ℂ)+(2 * π*w:ℝ)*I)⁻¹:=by
 let z:ℂ:=-((a:ℂ)+(2 * π*w:ℝ)*I);have ho:z.re<0:=by simp[z,ha]
 have heq:∀ u:ℝ,Complex.exp ((↑(-2 * π*u*w))*I)*(Real.exp (-a*u):ℂ) =Complex.exp (z*(u:ℂ)):=(by intro u;rw[Complex.ofReal_exp,← Complex.exp_add];congr 1;simp only[z];push_cast;ring);simp_rw[heq];rw[integral_exp_mul_complex_Ioi ho 0];simp only[Complex.ofReal_zero,mul_zero,Complex.exp_zero,z,neg_div_neg_eq,one_div]
lemma qC {c:ℝ} (hc:0< c) :
  Integrable (fun t:ℝ =>(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
 have ho:∀ t:ℝ,‖(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹‖ ≤ (c*(c^2+t^2))⁻¹:=by
  intro t;rw[norm_inv,norm_mul,norm_mul];have h0:c≤ ‖(c:ℂ)+(t:ℂ)*I‖:=by
   have:=Complex.abs_re_le_norm ((c:ℂ)+(t:ℂ)*I)
   simpa[abs_of_pos hc] using this
  have h1:Real.sqrt (c^2+t^2)≤ ‖(c:ℂ)+1+(t:ℂ)*I‖:=(by rw[Complex.norm_def,Complex.normSq_apply];apply Real.sqrt_le_sqrt;simp only[add_re,ofReal_re,one_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,add_im,one_im,mul_im,mul_one,zero_add];nlinarith);have h2:Real.sqrt (c^2+t^2)≤ ‖(c:ℂ)+2+(t:ℂ)*I‖:=(by rw[Complex.norm_def,Complex.normSq_apply];apply Real.sqrt_le_sqrt;simp only[add_re,ofReal_re,re_ofNat,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,add_im,im_ofNat,mul_im,mul_one,zero_add];nlinarith);have hsq:c*(c^2+t^2) ≤ ‖(c:ℂ)+(t:ℂ)*I‖ * ‖(c:ℂ)+1+(t:ℂ)*I‖ *‖(c:ℂ)+2+(t:ℂ)*I‖:=by
   have hH:c^2+t^2 ≤ ‖(c:ℂ)+1+(t:ℂ)*I‖ * ‖(c:ℂ)+2+(t:ℂ)*I‖:=by
    calc c^2+t^2
        = Real.sqrt (c^2+t^2)*Real.sqrt (c^2+t^2):=
          (Real.mul_self_sqrt (by positivity)).symm
      _≤ ‖(c:ℂ)+1+(t:ℂ)*I‖ * ‖(c:ℂ)+2+(t:ℂ)*I‖:=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
   calc c*(c^2+t^2)
       ≤ ‖(c:ℂ)+(t:ℂ)*I‖ *(‖(c:ℂ)+1+(t:ℂ)*I‖ * ‖(c:ℂ)+2+(t:ℂ)*I‖):=
         mul_le_mul h0 hH (by positivity) (norm_nonneg _)
     _=_:=by ring
  exact inv_anti₀ (by positivity) hsq
 have hK:Integrable (fun t:ℝ=>(c*(c^2+t^2))⁻¹):=by
  have h1:Integrable (fun t:ℝ=>(1+(t/c)^2)⁻¹):=by
   simpa[div_eq_mul_inv,mul_comm] using
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')
  have h2:Integrable (fun t:ℝ=>(c^3)⁻¹ * (1+(t/c)^2)⁻¹):=h1.const_mul _;refine h2.congr (Eventually.of_forall fun t=>?_);field_simp[hc.ne']
 refine hK.mono' ?_ (Eventually.of_forall ho);have hG:Continuous (fun t:ℝ =>(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
  refine Continuous.inv₀ (by fun_prop) fun t=>?_
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
  · intro h;have:=congr_arg Complex.re h;simp at this;linarith
 exact hG.aestronglyMeasurable
lemma jO {c:ℝ} (hc:1< c) :
  Integrable (fun t:ℝ =>(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
 have hc0:0< c:=by linarith
 have h3:=(qC hc0).norm.const_mul (c-1)⁻¹;refine h3.mono' ?_ (Eventually.of_forall fun t=>?_)
 ·
  have ho:Continuous (fun t:ℝ =>(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
   refine Continuous.inv₀ (by fun_prop) fun t=>?_
   refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
   · intro h;have:=congr_arg Complex.re h;simp at this;linarith
  exact ho.aestronglyMeasurable
 ·
  have hG:((c:ℂ)-1+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I)*((c:ℂ)+2+(t:ℂ)*I) =((c:ℂ)-1+(t:ℂ)*I) *(((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by ring
  rw[hG,mul_inv,norm_mul,norm_inv];have hH:c-1≤ ‖(c:ℂ)-1+(t:ℂ)*I‖:=by
   have:=Complex.abs_re_le_norm ((c:ℂ)-1+(t:ℂ)*I)
   simpa[abs_of_pos (show 0< c-1 by linarith)] using this
  gcongr
noncomputable def qk (c u:ℝ):ℂ:=
 if 0≤ u then (((1/2:ℝ)*Real.exp (-c*u)*(1-Real.exp (-u))^2:ℝ):ℂ) else 0
lemma zU (c:ℝ):Continuous (qk c):=by
 unfold qk;refine continuous_if_le continuous_const continuous_id
  (by fun_prop:Continuous fun u:ℝ =>(((1/2:ℝ)*Real.exp (-c*u)*(1-Real.exp (-u))^2:ℝ):ℂ)).continuousOn
  continuousOn_const ?_
 intro u hu;rw[← hu];simp
lemma zY {c:ℝ} (hc:0< c):Integrable (qk c):=by
 have hG:IntegrableOn (qk c) (Set.Ioi 0):=by
  have h1:IntegrableOn (fun u:ℝ=>(Real.exp (-c*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-c) (by linarith) 0)
  have h2:IntegrableOn (fun u:ℝ=>(Real.exp (-(c+1)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+1)) (by linarith) 0)
  have h3:IntegrableOn (fun u:ℝ=>(Real.exp (-(c+2)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+2)) (by linarith) 0)
  have hH:IntegrableOn
    (fun u:ℝ=>((1/2:ℝ):ℂ)*((Real.exp (-c*u):ℂ) -
     2*(Real.exp (-(c+1)*u):ℂ)+(Real.exp (-(c+2)*u):ℂ)))
    (Set.Ioi 0):=((h1.sub (h2.const_mul (2:ℂ))).add h3).const_mul ((1/2:ℝ):ℂ)
  refine hH.congr_fun (fun u hu=>?_) measurableSet_Ioi;have hu0:0≤ u:=le_of_lt (Set.mem_Ioi.mp hu);simp only[qk,hu0,↓reduceIte];have he1:Real.exp (-c*u)*Real.exp (-u)=Real.exp (-(c+1)*u):=by rw[← Real.exp_add];congr 1;ring
  have he2:Real.exp (-c*u)*Real.exp (-u)^2=Real.exp (-(c+2)*u):=(by rw[sq,← Real.exp_add,← Real.exp_add];congr 1;ring);have hK:(1/2:ℝ)*Real.exp (-c*u)*(1-Real.exp (-u))^2 =(1/2:ℝ)*(Real.exp (-c*u)-2*Real.exp (-(c+1)*u)+Real.exp (-(c+2)*u)):=(by rw[← he1,← he2];ring);exact_mod_cast hK.symm
 have hO:IntegrableOn (qk c) (Set.Ioi 0)ᶜ:=by
  have h0:IntegrableOn (fun _:ℝ=>(0:ℂ)) (Set.Ioi 0)ᶜ:=integrableOn_zero;refine h0.congr_fun (fun u hu=>?_) measurableSet_Ioi.compl;have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
  · simp[qk]
  · simp[qk,not_le.mpr hlt]
 have ho:IntegrableOn (qk c) (Set.Ioi 0∪(Set.Ioi 0)ᶜ):=
  integrableOn_union.mpr ⟨hG,hO⟩
 rwa[Set.union_compl_self,integrableOn_univ] at ho
lemma ju {c:ℝ} (hc:0< c) (w:ℝ) :
  𝓕 (qk c) w =(((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹:=by
 rw[Real.fourier_real_eq_integral_exp_smul];have ho:∫ u:ℝ,Complex.exp (↑(-2 * π*u*w)*I) • qk c u =∫ u:ℝ in Set.Ioi (0:ℝ),Complex.exp (↑(-2 * π*u*w)*I)*qk c u:=by
  have hG:Integrable (fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)*qk c u):=by
   refine (zY hc).norm.mono' ?_ (Eventually.of_forall fun u=>?_)
   · exact ((by fun_prop:Continuous fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)).mul (zU c)).aestronglyMeasurable
   · rw[norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  simp_rw[smul_eq_mul]
  conv_lhs =>
   rw[← Measure.restrict_univ (μ:=volume),← Set.union_compl_self (Set.Ioi (0:ℝ))]
  rw[setIntegral_union disjoint_compl_right measurableSet_Ioi.compl
    hG.integrableOn hG.integrableOn]
  have h0:∫ u:ℝ in (Set.Ioi (0:ℝ))ᶜ,Complex.exp (↑(-2 * π*u*w)*I)*qk c u=0:=by
   refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=>?_
   have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
   · simp[qk]
   · simp[qk,not_le.mpr hlt]
  rw[h0,add_zero]
 rw[ho];have hO:Set.EqOn
   (fun u:ℝ=>Complex.exp (↑(-2 * π*u*w)*I)*qk c u)
   (fun u:ℝ=>((1/2:ℝ):ℂ)*((Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ) -
     2*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+1)*u):ℂ))) +Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+2)*u):ℂ)))
   (Set.Ioi 0):=by
  intro u hu;have hu0:0≤ u:=le_of_lt (Set.mem_Ioi.mp hu);simp only[qk,hu0,↓reduceIte];have hH:(1/2:ℝ)*Real.exp (-c*u)*(1-Real.exp (-u))^2 =(1/2:ℝ)*(Real.exp (-c*u)-2*Real.exp (-(c+1)*u)+Real.exp (-(c+2)*u)):=by
   have he1:Real.exp (-c*u)*Real.exp (-u)=Real.exp (-(c+1)*u):=(by rw[← Real.exp_add];congr 1;ring);have he2:Real.exp (-c*u)*Real.exp (-u)^2=Real.exp (-(c+2)*u):=(by rw[sq,← Real.exp_add,← Real.exp_add];congr 1;ring);rw[← he1,← he2];ring
  rw[hH];push_cast;ring
 rw[setIntegral_congr_fun measurableSet_Ioi hO,integral_const_mul];have hi:∀ a:ℝ,0< a → IntegrableOn (fun u:ℝ=>Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-a*u):ℂ)) (Set.Ioi 0):=by
  intro a ha;have h1:=integrableOn_exp_mul_complex_Ioi
   (a:=-((a:ℂ)+(2 * π*w:ℝ)*I)) (by simp[ha]) 0
  refine h1.congr_fun (fun u _=>?_) measurableSet_Ioi;dsimp only;rw[Complex.ofReal_exp,← Complex.exp_add];congr 1;push_cast;ring
 have hi1:=hi c hc;have hi2:=hi (c+1) (by linarith);have hi3:=hi (c+2) (by linarith);have hK:IntegrableOn (fun u:ℝ=>2*(Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-(c+1)*u):ℂ))) (Set.Ioi 0):=hi2.const_mul 2;have hV:IntegrableOn (fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ) -
   2*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+1)*u):ℂ)))
   (Set.Ioi 0):=hi1.sub hK
 rw[integral_add hV hi3,integral_sub hi1 hK,integral_const_mul,qc hc w,qc (by linarith:0< c+1) w,qc (by linarith:0< c+2) w];set s:ℂ:=(c:ℂ)+(2 * π*w:ℝ)*I;have hs0:s≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs1:s+1≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs2:s+2≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have h1:((c+1:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+1:=(by simp only[s];push_cast;ring);have h2:((c+2:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+2:=(by simp only[s];push_cast;ring);have h3:(c:ℂ)+1+(2 * π*w:ℝ)*I=s+1:=by simp only[s];ring
 have h4:(c:ℂ)+2+(2 * π*w:ℝ)*I=s+2:=by simp only[s];ring
 rw[h1,h2,h3,h4];push_cast;field_simp[hs0,hs1,hs2];ring
lemma jU {c:ℝ} (hc:0< c) {x:ℝ} (hx:0< x) {n:ℕ} (hn:1≤ n) :
  (2 * π : ℂ)⁻¹ * ∫ t:ℝ,(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I)*(n:ℂ)^(-((c:ℂ)+(t:ℂ)*I)) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)) =if (n:ℝ)≤ x then (((1/2:ℝ)*(x-(n:ℝ))^2:ℝ):ℂ) else 0:=by
 have hG:Integrable (𝓕 (qk c)):=by
  have h05 : 𝓕 (qk c)=fun w:ℝ =>(((c:ℂ)+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+1+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+2+((2 * π*w:ℝ):ℂ)*I))⁻¹:=(by ext w;exact ju hc w);rw[h05];exact (qC hc).comp_mul_left' (by positivity:(2 * π : ℝ)≠0)
 have h06:=(zU c).fourierInv_fourier_eq (zY hc) hG;have ho:(0:ℝ)<(n:ℝ):=by positivity
 let u:ℝ:=Real.log (x/(n:ℝ));have hK:=congr_fun h06 u;rw[Real.fourierInv_eq'] at hK;simp only[RCLike.inner_apply,conj_trivial,smul_eq_mul] at hK;simp_rw[ju hc] at hK;have h07:∫ w:ℝ,Complex.exp (↑(2 * π*(u*w))*I) *(((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹ =(2 * π : ℝ)⁻¹ • ∫ t:ℝ,Complex.exp (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹:=by
  have hV:=Measure.integral_comp_mul_left
   (fun t:ℝ=>Complex.exp (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹)
   (2 * π)
  rw[abs_of_pos (by positivity:(0:ℝ)<(2 * π)⁻¹)] at hV
  convert hV using 1
  congr 1;ext w;congr 1;congr 1;push_cast;ring
 have hX:(2 * π : ℂ)⁻¹ * ∫ t:ℝ,Complex.exp (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹ = qk c u:=(by rw[← hK,h07,Complex.real_smul];push_cast;rfl);let A:ℂ:=((x:ℝ)^(c+2)*(n:ℝ)^(-c):ℝ);have hH:=congr_arg (fun z:ℂ=>A*z) hX;rw[← mul_assoc,mul_comm A _,mul_assoc,← integral_const_mul] at hH;have hO:∀ t:ℝ,A*(Complex.exp (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹) =(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I)*(n:ℂ)^(-((c:ℂ)+(t:ℂ)*I)) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by
  intro t;rw[div_eq_mul_inv,← mul_assoc];congr 1;have hY:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hx.ne';have hZ:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega);rw[Complex.cpow_def_of_ne_zero hY,Complex.cpow_def_of_ne_zero hZ,← Complex.exp_add];have h00:Complex.log (x:ℂ)=(Real.log x:ℂ):=(Complex.ofReal_log hx.le).symm;have h02:Complex.log (n:ℂ)=(Real.log (n:ℝ):ℂ):=by rw[← Complex.ofReal_natCast,Complex.ofReal_log ho.le]
  rw[h00,h02];have hA:A=Complex.exp ((Real.log x:ℂ)*((c:ℂ)+2)+(Real.log (n:ℝ):ℂ)*(-(c:ℂ))):=by simp only[A,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos ho,← Real.exp_add];rw[Complex.ofReal_exp];congr 1;push_cast;ring
  rw[hA,← Complex.exp_add];congr 1;have h03:u=Real.log x-Real.log (n:ℝ):=Real.log_div hx.ne' ho.ne';rw[h03];push_cast;ring
 simp_rw[hO] at hH;rw[hH]
 by_cases hnx:(n:ℝ)≤ x
 ·
  have h04:0≤ u:=Real.log_nonneg ((one_le_div ho).mpr hnx)
  simp only[qk,h04,hnx,↓reduceIte,A];rw[← Complex.ofReal_mul];congr 1;have h1:Real.exp (-c*u)=x^(-c)*(n:ℝ)^c:=by rw[show u=Real.log x-Real.log (n:ℝ) from Real.log_div hx.ne' ho.ne',Real.rpow_def_of_pos hx,Real.rpow_def_of_pos ho,← Real.exp_add];congr 1;ring
  have h2:Real.exp (-u)=(n:ℝ)/x:=(by rw[show u=Real.log (x/(n:ℝ)) from rfl,Real.exp_neg,Real.exp_log (div_pos hx ho),inv_div]);rw[h1,h2];have h3:x^(c+2)*(n:ℝ)^(-c)*(x^(-c)*(n:ℝ)^c)=x^2:=by
   have hx1:x^(c+2)*x^(-c)=x^(2:ℝ):=(by rw[← Real.rpow_add hx];congr 1;ring);have hn1:(n:ℝ)^(-c)*(n:ℝ)^c=1:=(by rw[← Real.rpow_add ho,neg_add_cancel,Real.rpow_zero])
   calc x^(c+2)*(n:ℝ)^(-c)*(x^(-c)*(n:ℝ)^c)
       = (x^(c+2)*x^(-c))*((n:ℝ)^(-c)*(n:ℝ)^c):=by ring
     _=x^(2:ℝ)*1:=by rw[hx1,hn1]
     _=x^2:=by rw[mul_one,Real.rpow_two]
  have h4:x^2*(1-(n:ℝ)/x)^2=(x-(n:ℝ))^2:=(by field_simp[hx.ne'])
  calc x^(c+2)*(n:ℝ)^(-c)*((1/2:ℝ)*(x^(-c)*(n:ℝ)^c)*(1-(n:ℝ)/x)^2)
      = (1/2:ℝ)*(x^(c+2)*(n:ℝ)^(-c)*(x^(-c)*(n:ℝ)^c))*(1-(n:ℝ)/x)^2:=by ring
    _=(1/2:ℝ)*(x^2*(1-(n:ℝ)/x)^2):=by rw[h3];ring
    _=(1/2:ℝ)*(x-(n:ℝ))^2:=by rw[h4]
 ·
  have hW : ¬ 0≤ u:=by
   push Not at hnx ⊢;exact Real.log_neg (div_pos hx ho) ((div_lt_one ho).mpr hnx)
  simp[qk,hW,hnx]
noncomputable def ql (c u:ℝ):ℂ:=
 if 0≤ u then (((1/6:ℝ)*Real.exp (-(c-1)*u)*(1-Real.exp (-u))^3:ℝ):ℂ) else 0
lemma zT (c:ℝ):Continuous (ql c):=by
 unfold ql;refine continuous_if_le continuous_const continuous_id
  (by fun_prop:Continuous fun u:ℝ =>(((1/6:ℝ)*Real.exp (-(c-1)*u)*(1-Real.exp (-u))^3:ℝ):ℂ)).continuousOn
  continuousOn_const ?_
 intro u hu;rw[← hu];simp
lemma zW {c:ℝ} (hc:1< c):Integrable (ql c):=by
 have hG:IntegrableOn (ql c) (Set.Ioi 0):=by
  have h0:IntegrableOn (fun u:ℝ=>(Real.exp (-(c-1)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c-1)) (by linarith) 0)
  have h1:IntegrableOn (fun u:ℝ=>(Real.exp (-c*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-c) (by linarith) 0)
  have h2:IntegrableOn (fun u:ℝ=>(Real.exp (-(c+1)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+1)) (by linarith) 0)
  have h3:IntegrableOn (fun u:ℝ=>(Real.exp (-(c+2)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+2)) (by linarith) 0)
  have hH:IntegrableOn
    (fun u:ℝ=>((1/6:ℝ):ℂ)*(((Real.exp (-(c-1)*u):ℂ) -
     3*(Real.exp (-c*u):ℂ)+3*(Real.exp (-(c+1)*u):ℂ)) -
     (Real.exp (-(c+2)*u):ℂ)))
    (Set.Ioi 0):=
   (((h0.sub (h1.const_mul (3:ℂ))).add (h2.const_mul (3:ℂ))).sub h3).const_mul ((1/6:ℝ):ℂ)
  refine hH.congr_fun (fun u hu=>?_) measurableSet_Ioi;have hu0:0≤ u:=le_of_lt (Set.mem_Ioi.mp hu);simp only[ql,hu0,↓reduceIte];have hK:(1/6:ℝ)*Real.exp (-(c-1)*u)*(1-Real.exp (-u))^3 =(1/6:ℝ)*(Real.exp (-(c-1)*u)-3*Real.exp (-c*u) +3*Real.exp (-(c+1)*u)-Real.exp (-(c+2)*u)):=by
   have e1:Real.exp (-(c-1)*u)*Real.exp (-u)=Real.exp (-c*u):=(by rw[← Real.exp_add];congr 1;ring);have e2:Real.exp (-(c-1)*u)*Real.exp (-u)^2=Real.exp (-(c+1)*u):=(by rw[sq,← Real.exp_add,← Real.exp_add];congr 1;ring);have e3:Real.exp (-(c-1)*u)*Real.exp (-u)^3=Real.exp (-(c+2)*u):=(by rw[pow_three,← Real.exp_add,← Real.exp_add,← Real.exp_add];congr 1;ring);rw[← e1,← e2,← e3];ring
  exact_mod_cast hK.symm
 have hO:IntegrableOn (ql c) (Set.Ioi 0)ᶜ:=by
  have h0:IntegrableOn (fun _:ℝ=>(0:ℂ)) (Set.Ioi 0)ᶜ:=integrableOn_zero;refine h0.congr_fun (fun u hu=>?_) measurableSet_Ioi.compl;have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
  · simp[ql]
  · simp[ql,not_le.mpr hlt]
 have ho:IntegrableOn (ql c) (Set.Ioi 0∪(Set.Ioi 0)ᶜ):=
  integrableOn_union.mpr ⟨hG,hO⟩
 rwa[Set.union_compl_self,integrableOn_univ] at ho
lemma jt {c:ℝ} (hc:1< c) (w:ℝ) :
  𝓕 (ql c) w =(((c:ℂ)-1+(2 * π*w:ℝ)*I) *((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹:=by
 rw[Real.fourier_real_eq_integral_exp_smul];have ho:∫ u:ℝ,Complex.exp (↑(-2 * π*u*w)*I) • ql c u =∫ u:ℝ in Set.Ioi (0:ℝ),Complex.exp (↑(-2 * π*u*w)*I)*ql c u:=by
  have hG:Integrable (fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)*ql c u):=by
   refine (zW hc).norm.mono' ?_ (Eventually.of_forall fun u=>?_)
   · exact ((by fun_prop:Continuous fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)).mul (zT c)).aestronglyMeasurable
   · rw[norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  simp_rw[smul_eq_mul]
  conv_lhs =>
   rw[← Measure.restrict_univ (μ:=volume),← Set.union_compl_self (Set.Ioi (0:ℝ))]
  rw[setIntegral_union disjoint_compl_right measurableSet_Ioi.compl
    hG.integrableOn hG.integrableOn]
  have h0:∫ u:ℝ in (Set.Ioi (0:ℝ))ᶜ,Complex.exp (↑(-2 * π*u*w)*I)*ql c u=0:=by
   refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=>?_
   have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
   · simp[ql]
   · simp[ql,not_le.mpr hlt]
  rw[h0,add_zero]
 rw[ho];have hX:Set.EqOn
   (fun u:ℝ=>Complex.exp (↑(-2 * π*u*w)*I)*ql c u)
   (fun u:ℝ=>((1/6:ℝ):ℂ)*(((Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c-1)*u):ℂ) -
     3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ))) +3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+1)*u):ℂ))) -
    Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+2)*u):ℂ)))
   (Set.Ioi 0):=by
  intro u hu;have hu0:0≤ u:=le_of_lt (Set.mem_Ioi.mp hu);simp only[ql,hu0,↓reduceIte];have hH:(1/6:ℝ)*Real.exp (-(c-1)*u)*(1-Real.exp (-u))^3 =(1/6:ℝ)*(Real.exp (-(c-1)*u)-3*Real.exp (-c*u) +3*Real.exp (-(c+1)*u)-Real.exp (-(c+2)*u)):=by
   have e1:Real.exp (-(c-1)*u)*Real.exp (-u)=Real.exp (-c*u):=(by rw[← Real.exp_add];congr 1;ring);have e2:Real.exp (-(c-1)*u)*Real.exp (-u)^2=Real.exp (-(c+1)*u):=(by rw[sq,← Real.exp_add,← Real.exp_add];congr 1;ring);have e3:Real.exp (-(c-1)*u)*Real.exp (-u)^3=Real.exp (-(c+2)*u):=(by rw[pow_three,← Real.exp_add,← Real.exp_add,← Real.exp_add];congr 1;ring);rw[← e1,← e2,← e3];ring
  rw[hH];push_cast;ring
 rw[setIntegral_congr_fun measurableSet_Ioi hX,integral_const_mul];have hi:∀ a:ℝ,0< a → IntegrableOn (fun u:ℝ=>Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-a*u):ℂ)) (Set.Ioi 0):=by
  intro a ha;have h1:=integrableOn_exp_mul_complex_Ioi
   (a:=-((a:ℂ)+(2 * π*w:ℝ)*I)) (by simp[ha]) 0
  refine h1.congr_fun (fun u _=>?_) measurableSet_Ioi;dsimp only;rw[Complex.ofReal_exp,← Complex.exp_add];congr 1;push_cast;ring
 have hi0:=hi (c-1) (by linarith);have hi1:=hi c (by linarith);have hi2:=hi (c+1) (by linarith);have hi3:=hi (c+2) (by linarith);have hK:IntegrableOn (fun u:ℝ=>3*(Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-c*u):ℂ))) (Set.Ioi 0):=hi1.const_mul 3;have hO:IntegrableOn (fun u:ℝ=>3*(Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-(c+1)*u):ℂ))) (Set.Ioi 0):=hi2.const_mul 3;have hV:IntegrableOn (fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c-1)*u):ℂ) -
   3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ)))
   (Set.Ioi 0):=hi0.sub hK
 have hW:IntegrableOn (fun u:ℝ =>(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c-1)*u):ℂ) -
    3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ))) +3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+1)*u):ℂ)))
   (Set.Ioi 0):=hV.add hO
 rw[integral_sub hW hi3,integral_add hV hO,integral_sub hi0 hK,integral_const_mul,integral_const_mul,qc (by linarith:0< c-1) w,qc (by linarith:0< c) w,qc (by linarith:0< c+1) w,qc (by linarith:0< c+2) w];set s:ℂ:=(c:ℂ)+(2 * π*w:ℝ)*I;have hY:s-1≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs0:s≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs1:s+1≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs2:s+2≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have e0:((c-1:ℝ):ℂ)+(2 * π*w:ℝ)*I=s-1:=(by simp only[s];push_cast;ring);have e1:((c+1:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+1:=(by simp only[s];push_cast;ring);have e2:((c+2:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+2:=(by simp only[s];push_cast;ring);have f0:(c:ℂ)-1+(2 * π*w:ℝ)*I=s-1:=by simp only[s];ring
 have f1:(c:ℂ)+1+(2 * π*w:ℝ)*I=s+1:=by simp only[s];ring
 have f2:(c:ℂ)+2+(2 * π*w:ℝ)*I=s+2:=by simp only[s];ring
 rw[e0,e1,e2,f0,f1,f2];push_cast;field_simp[hY,hs0,hs1,hs2];ring
lemma jX {c:ℝ} (hc:1< c) {x:ℝ} (hx:1≤ x) :
  (2 * π : ℂ)⁻¹ * ∫ t:ℝ,((c:ℂ)+(t:ℂ)*I-1)⁻¹ *(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)) =(((1/6:ℝ)*(x-1)^3:ℝ):ℂ):=by
 have hG:Integrable (𝓕 (ql c)):=by
  have hZ : 𝓕 (ql c)=fun w:ℝ =>(((c:ℂ)-1+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+1+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+2+((2 * π*w:ℝ):ℂ)*I))⁻¹:=(by ext w;exact jt hc w);rw[hZ];exact (jO hc).comp_mul_left' (by positivity:(2 * π : ℝ)≠0)
 have h00:=(zT c).fourierInv_fourier_eq (zW hc) hG;have ho:0< x:=by linarith
 let u:ℝ:=Real.log x;have hW:0≤ u:=Real.log_nonneg hx;have hK:=congr_fun h00 u;rw[Real.fourierInv_eq'] at hK;simp only[RCLike.inner_apply,conj_trivial,smul_eq_mul] at hK;simp_rw[jt hc] at hK;have h02:∫ w:ℝ,Complex.exp (↑(2 * π*(u*w))*I) *(((c:ℂ)-1+(2 * π*w:ℝ)*I) *((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹ =(2 * π : ℝ)⁻¹ • ∫ t:ℝ,Complex.exp (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹:=by
  have hV:=Measure.integral_comp_mul_left
   (fun t:ℝ=>Complex.exp (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹)
   (2 * π)
  rw[abs_of_pos (by positivity:(0:ℝ)<(2 * π)⁻¹)] at hV
  convert hV using 1
  congr 1;ext w;congr 1;congr 1;push_cast;ring
 have hX:(2 * π : ℂ)⁻¹ * ∫ t:ℝ,Complex.exp (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹ = ql c u:=(by rw[← hK,h02,Complex.real_smul];push_cast;rfl);let A:ℂ:=((x:ℝ)^(c+2):ℝ);have hH:=congr_arg (fun z:ℂ=>A*z) hX;rw[← mul_assoc,mul_comm A _,mul_assoc,← integral_const_mul] at hH;have hO:∀ t:ℝ,A*(Complex.exp (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹) =((c:ℂ)+(t:ℂ)*I-1)⁻¹ *(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by
  intro t;have hY:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ho.ne';have h03:A*Complex.exp (↑(u*t)*I) =(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I):=by rw[Complex.cpow_def_of_ne_zero hY,← Complex.ofReal_log ho.le];simp only[A,Real.rpow_def_of_pos ho,Complex.ofReal_exp,← Complex.exp_add];congr 1;simp only[u];push_cast;ring
  have h04:((c:ℂ)-1+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I)*((c:ℂ)+2+(t:ℂ)*I) =((c:ℂ)+(t:ℂ)*I-1) *(((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by ring
  rw[h04,mul_inv,← mul_assoc,h03,div_eq_mul_inv];ring
 simp_rw[hO] at hH;rw[hH];simp only[ql,hW,↓reduceIte,A];rw[← Complex.ofReal_mul];congr 1;have h1:Real.exp (-(c-1)*u)=x^(1-c):=by rw[Real.rpow_def_of_pos ho];congr 1;simp only[u];ring
 have h2:Real.exp (-u)=x⁻¹:=(by rw[Real.exp_neg,Real.exp_log ho]);rw[h1,h2];have h3:x^(c+2)*x^(1-c)=x^3:=by
  rw[← Real.rpow_add ho,show (c+2)+(1-c)=(3:ℝ) by ring]
  norm_cast
 have h4:x^3*(1-x⁻¹)^3=(x-1)^3:=(by field_simp[ho.ne'])
 calc x^(c+2)*((1/6:ℝ)*x^(1-c)*(1-x⁻¹)^3)
     = (1/6:ℝ)*(x^(c+2)*x^(1-c))*(1-x⁻¹)^3:=by ring
   _=(1/6:ℝ)*(x^3*(1-x⁻¹)^3):=by rw[h3];ring
   _=(1/6:ℝ)*(x-1)^3:=by rw[h4]
noncomputable def z2 (x:ℝ):ℝ:=
 ∑ n∈Finset.Icc 1 (Nat.floor x),(1/2:ℝ)*vM n*(x-(n:ℝ))^2
noncomputable def q6 (x:ℝ) (s:ℂ):ℂ:=
 q4 s*(x:ℂ)^(s+2)/(s*(s+1)*(s+2))
lemma j5 {c x:ℝ} (hc:1< c) (hx:1≤ x) :
  (((z2 x-(1/6:ℝ)*(x-1)^3:ℝ):ℂ)) =(2 * π : ℂ)⁻¹ * ∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I):=by
 have hG:0< x:=by linarith
 have hc0:0< c:=by linarith
 let K:ℂ→ ℂ:=fun s=>(x:ℂ)^(s+2)/(s*(s+1)*(s+2));let F:ℕ→ ℝ→ ℂ:=fun n t =>LSeries.term (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) n *K ((c:ℂ)+(t:ℂ)*I);have hX:∀ n:ℕ,AEStronglyMeasurable (F n) volume:=by
  intro n
  by_cases hn:n=0
  ·
   have h0:F n=fun _=>0:=by ext t;simp[F,LSeries.term,hn]
   rw[h0];exact aestronglyMeasurable_const
  ·
   have h00:Continuous (F n):=by
    simp only[F,LSeries.term,hn,↓reduceIte,K];have h1:Continuous (fun t:ℝ=>(n:ℂ)^((c:ℂ)+(t:ℂ)*I)):=by have h04:(n:ℂ)∈slitPlane:=Or.inl (by simp;exact nP hn);refine Continuous.cpow continuous_const (by fun_prop) (fun _=>h04)
    have h2:Continuous (fun t:ℝ=>(x:ℂ)^((c:ℂ)+(t:ℂ)*I+2)):=(by have hH:(x:ℂ)∈slitPlane:=Or.inl (by simp[hG]);refine Continuous.cpow continuous_const (by fun_prop) (fun _=>hH));have h0d:∀ t:ℝ,(n:ℂ)^((c:ℂ)+(t:ℂ)*I)≠0:=(by intro t;rw[Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)];exact Complex.exp_ne_zero _);have h0e:∀ t:ℝ,((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I+1)*((c:ℂ)+(t:ℂ)*I+2)≠0:=by
     intro t;refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
     · intro h;have:=congr_arg Complex.re h;simp at this;linarith
    exact (continuous_const.div h1 h0d).mul (h2.div (by fun_prop) h0e)
   exact h00.aestronglyMeasurable
 have hO:Integrable (fun t:ℝ=>‖K ((c:ℂ)+(t:ℂ)*I)‖):=by
  have h06:∀ t:ℝ,‖K ((c:ℂ)+(t:ℂ)*I)‖ =x^(c+2) * ‖(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹‖:=by
   intro t;simp only[K,norm_div,norm_inv];rw[Complex.norm_cpow_eq_rpow_re_of_pos hG,div_eq_mul_inv];have hre:((c:ℂ)+(t:ℂ)*I+2).re=c+2:=by simp
   have h0f:((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I+1) *((c:ℂ)+(t:ℂ)*I+2) =((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I):=by ring
   rw[hre,h0f]
  simp_rw[h06];exact (qC hc0).norm.const_mul _
 have ho:(∑' n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ)≠⊤:=by
  let M:ℝ:=∫ t:ℝ,‖K ((c:ℂ)+(t:ℂ)*I)‖;have h0a:0≤ M:=integral_nonneg fun _=>norm_nonneg _;have h02:∀ n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ =ENNReal.ofReal (‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ * M):=by
   intro n;have h07:∀ t:ℝ,‖F n t‖ =‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ *‖K ((c:ℂ)+(t:ℂ)*I)‖:=by
    intro t;simp only[F,norm_mul];congr 1
    by_cases hn:n=0
    · simp[LSeries.term,hn]
    ·
     simp only[LSeries.term,hn,↓reduceIte,norm_div]
     have h05:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr (nP hn);rw[← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos h05,Complex.norm_cpow_eq_rpow_re_of_pos h05];simp
   simp_rw[← ofReal_norm,h07];rw[ENNReal.ofReal_mul (norm_nonneg _)];have h1:∀ t:ℝ,ENNReal.ofReal
     (‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ *‖K ((c:ℂ)+(t:ℂ)*I)‖) =ENNReal.ofReal ‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ *ENNReal.ofReal ‖K ((c:ℂ)+(t:ℂ)*I)‖:=fun t =>ENNReal.ofReal_mul (norm_nonneg _)
   simp_rw[h1,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top];congr 1;rw[← ofReal_integral_eq_lintegral_ofReal hO (Eventually.of_forall fun _=>norm_nonneg _)]
  simp_rw[h02];have h0b:Summable (fun n:ℕ =>‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ * M):=
   (ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=(c:ℂ)) (by simpa using hc)).norm.mul_right M
  rw[← ENNReal.ofReal_tsum_of_nonneg (fun n=>mul_nonneg (norm_nonneg _) h0a) h0b];exact ENNReal.ofReal_ne_top
 have hY:=integral_tsum hX ho;have hV:∀ n:ℕ,(2 * π : ℂ)⁻¹ * ∫ t:ℝ,F n t =if 1≤ n∧(n:ℝ)≤ x then
    (((1/2:ℝ)*vM n*(x-(n:ℝ))^2:ℝ):ℂ)
   else 0:=by
  intro n
  by_cases hn:n=0
  · simp[F,LSeries.term,hn]
  ·
   have hn1:1≤ n:=nP hn
   have h08:∀ t:ℝ,F n t =(vM n:ℂ) *((x:ℂ)^((c:ℂ)+2+(t:ℂ)*I) *(n:ℂ)^(-((c:ℂ)+(t:ℂ)*I)) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))):=by
    intro t;simp only[F,LSeries.term,hn,↓reduceIte,K,Complex.cpow_neg];have h1:(c:ℂ)+(t:ℂ)*I+2=(c:ℂ)+2+(t:ℂ)*I:=by ring
    have h2:(c:ℂ)+(t:ℂ)*I+1=(c:ℂ)+1+(t:ℂ)*I:=by ring
    rw[h1,h2];ring
   simp_rw[h08];rw[integral_const_mul,← mul_assoc,mul_comm (2 * π : ℂ)⁻¹ _,mul_assoc,jU hc0 hG hn1]
   by_cases hnx:(n:ℝ)≤ x
   ·
    simp only[hn1,hnx,and_self,↓reduceIte]
    push_cast;ring
   · simp[hnx]
 have h03:((z2 x:ℝ):ℂ) =(2 * π : ℂ)⁻¹ * ∫ t:ℝ,LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I):=by
  have hK:(fun t:ℝ=>∑' n:ℕ,F n t) =fun t:ℝ =>LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I):=(by ext t;simp only[F,LSeries,tsum_mul_right]);rw[← hK,hY,← tsum_mul_left];simp_rw[hV];rw[tsum_eq_sum (s:=Finset.Icc 1 (Nat.floor x))]
  ·
   simp only[z2,Complex.ofReal_sum]
   refine Finset.sum_congr rfl fun n hn=>?_
   have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hnx:(n:ℝ)≤ x:=(Nat.le_floor_iff hG.le).mp (Finset.mem_Icc.mp hn).2;simp[hn1,hnx]
  ·
   intro n hn
   simp only[Finset.mem_Icc,not_and_or,not_le] at hn
   by_cases hn1:1≤ n
   ·
    have hgt:Nat.floor x< n:=hn.resolve_left (not_lt.mpr hn1)
    have h0c:x<(n:ℝ):=(Nat.floor_lt hG.le).mp hgt;simp[not_le.mpr h0c]
   · simp[hn1]
 have h4:=jX hc hx;have h09:Integrable (fun t:ℝ =>LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I)):=by
  have hW:∀ t:ℝ,‖LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I)‖ ≤ ‖LSeries (fun k=>(vM k:ℂ)) (c:ℂ)‖ *‖K ((c:ℂ)+(t:ℂ)*I)‖:=by
   intro t;rw[norm_mul];have hre:((c:ℂ)+(t:ℂ)*I).re=c:=by simp
   have hle:=qp (s:=(c:ℂ)+(t:ℂ)*I) (by rw[hre];exact hc);rw[hre] at hle;gcongr
  refine (hO.const_mul _).mono' ?_ (Eventually.of_forall hW);have hK:(fun t:ℝ=>∑' n:ℕ,F n t) =fun t:ℝ =>LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I):=by ext t;simp only[F,LSeries,tsum_mul_right]
  rw[← hK];exact AEStronglyMeasurable.tsum hX
 have hZ:Integrable (fun t:ℝ =>((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I)):=by
  have hW:∀ t:ℝ,‖((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I)‖ ≤ (c-1)⁻¹ * ‖K ((c:ℂ)+(t:ℂ)*I)‖:=by
   intro t;rw[norm_mul,norm_inv];have h1:c-1≤ ‖(c:ℂ)+(t:ℂ)*I-1‖:=by
    have:=Complex.abs_re_le_norm ((c:ℂ)+(t:ℂ)*I-1)
    simpa[abs_of_pos (show 0< c-1 by linarith)] using this
   gcongr
  refine (hO.const_mul _).mono' ?_ (Eventually.of_forall hW);have h00:Continuous (fun t:ℝ =>((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I)):=by
   have h1:Continuous (fun t:ℝ=>((c:ℂ)+(t:ℂ)*I-1)⁻¹):=by
    refine Continuous.inv₀ (by fun_prop) fun t=>?_
    intro h;have:=congr_arg Complex.re h;simp at this;linarith
   have h2:Continuous (fun t:ℝ=>K ((c:ℂ)+(t:ℂ)*I)):=by
    simp only[K];have hH:(x:ℂ)∈slitPlane:=Or.inl (by simp[hG]);refine (Continuous.cpow continuous_const (by fun_prop) (fun _=>hH)).div (by fun_prop) fun t=>?_
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
    · intro h;have:=congr_arg Complex.re h;simp at this;linarith
   exact h1.mul h2
  exact h00.aestronglyMeasurable
 have h4':(((1/6:ℝ)*(x-1)^3:ℝ):ℂ) =(2 * π : ℂ)⁻¹ * ∫ t:ℝ,((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I):=by
  rw[← h4];congr 1;congr 1;ext t;simp only[K];have h1:(c:ℂ)+(t:ℂ)*I+2=(c:ℂ)+2+(t:ℂ)*I:=by ring
  have h2:(c:ℂ)+(t:ℂ)*I+1=(c:ℂ)+1+(t:ℂ)*I:=by ring
  rw[h1,h2];ring
 rw[Complex.ofReal_sub,h03,h4',← mul_sub,← integral_sub h09 hZ];congr 1;congr 1;ext t;have hre:1<((c:ℂ)+(t:ℂ)*I).re:=by simp[hc]
 rw[q6,qb hre];simp only[K];ring
lemma qU {u:ℝ} (hu:0< u) (m:ℕ) :
  Real.exp (-u)≤(m.factorial:ℝ)/u^m:=by
 have h1:u^m/(m.factorial:ℝ)≤ Real.exp u:=
  Real.pow_div_factorial_le_exp u hu.le m
 rw[Real.exp_neg,le_div_iff₀ (pow_pos hu m)];have h2:u^m≤(m.factorial:ℝ)*Real.exp u:=by
  have hf:(0:ℝ)<(m.factorial:ℝ):=by positivity
  rwa[div_le_iff₀ hf,mul_comm] at h1
 have h3:=mL h2 (inv_nonneg.mpr (eP u).le);rw[mul_left_comm,inv_mul_cancel₀ (eP u).ne',mul_one] at h3;simpa[mul_comm] using h3
private lemma qq (m:ℕ) :
  ∃ K:ℝ,0< K∧∀ {u:ℝ},0< u→ Real.exp (-u)≤ K/u^m:=
 ⟨(m.factorial:ℝ),Nat.cast_pos.mpr (Nat.factorial_pos m),fun hu=>qU hu m⟩
private lemma j1
  {c_zf C_ld:ℝ} (hc_pos:0< c_zf) (hc_le:c_zf≤1/4) (hC_pos:0< C_ld)
  (hzf:∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(Real.log T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0∧‖q4 s‖≤ C_ld*(Real.log T)^9)
  {x:ℝ} (hxX0:Real.exp ((2:ℝ)^11)≤ x) :
  let u:ℝ:=(Real.log x)^((1:ℝ)/11)
  let T:ℝ:=Real.exp u
  let c:ℝ:=1+1/Real.log x
  ‖∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I)‖ ≤ (C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/T^2 +2*(C_ld*u^9*Real.exp 1*x^3/T^3) +C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3):=by
  let X0:ℝ:=Real.exp ((2:ℝ)^11);have h0i:2≤ X0:=by
   have h1:(2:ℝ)≤(2:ℝ)^11:=by norm_num
   have h2:(2:ℝ)≤ Real.exp (2:ℝ):=by linarith[aE (2:ℝ)]
   exact h2.trans (Real.exp_le_exp.mpr h1)
  have hx2:2≤ x:=h0i.trans hxX0;have hx1:1≤ x:=by linarith
  have hK:0< x:=by linarith
  have h09:(2:ℝ)^11≤ Real.log x:=by
   have:=lL (eP _) hxX0
   simpa[X0] using this
  have hH:0< Real.log x:=by linarith
  intro u T c;have h0j:2≤ u:=by
   have h1:(2:ℝ)=((2:ℝ)^11)^((1:ℝ)/11):=(by rw[← Real.rpow_natCast,← Real.rpow_mul (by norm_num)];norm_num);rw[h1];exact Real.rpow_le_rpow (by positivity) h09 (by positivity)
  have h0k:0< u:=by linarith
  have h0x:u^(11:ℕ)=Real.log x:=(by rw[← Real.rpow_natCast,← Real.rpow_mul hH.le];norm_num);have h0l:4≤ T:=by
   have h2:(4:ℝ)≤ Real.exp 2:=by
    have h1:(2:ℝ)≤ Real.exp 1:=by linarith[aE (1:ℝ)]
    have hsq:Real.exp (2:ℝ)=Real.exp 1*Real.exp 1:=by rw[← Real.exp_add];congr 1;norm_num
    rw[hsq];nlinarith
   exact h2.trans (Real.exp_le_exp.mpr h0j)
  have ho:0< T:=by linarith
  have h0h:Real.log T=u:=Real.log_exp u;have h0a:1< c:=by simp only[c];linarith[div_pos one_pos hH]
  have h0b:c≤2:=by
   simp only[c]
   have:1/Real.log x≤1:=by rw[div_le_one hH];linarith
   linarith
  let σ₁:ℝ:=1-c_zf/u^9;have hσ1_ge:3/4≤ σ₁:=by
   simp only[σ₁];have hu9:1≤ u^9:=one_le_pow₀ (by linarith);have h1g:c_zf/u^9≤1/4:=by
    calc c_zf/u^9≤ c_zf/1:=dL hc_pos.le one_pos hu9
      _=c_zf:=div_one _
      _≤1/4:=hc_le
   linarith
  have hσ1_lt_c : σ₁< c:=by
   have:0< c_zf/u^9:=by positivity
   linarith
  have hW:∀ s∈Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T,riemannZeta₁ s≠0∧‖q4 s‖≤ C_ld*u^9:=(by intro s hs;rw[Set.uIcc_of_le hσ1_lt_c.le,Set.uIcc_of_le (by linarith : -T≤ T)] at hs;have h:=hzf T h0l s (by rw[h0h];exact hs.1.1) (hs.1.2.trans h0b) (abs_le.mpr hs.2);rwa[h0h] at h);have hX:DifferentiableOn ℂ (q6 x) (Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T):=by
   intro s hs;have h0e:0< s.re:=by rw[Set.uIcc_of_le hσ1_lt_c.le] at hs;linarith[hs.1.1]
   have h0y:s≠0:=by intro h;rw[h,zero_re] at h0e;linarith
   have h0z:s+1≠0:=by intro h;have:=congr_arg Complex.re h;simp at this;linarith
   have h14:s+2≠0:=by intro h;have:=congr_arg Complex.re h;simp at this;linarith
   have hd1:DifferentiableAt ℂ q4 s:=
    qi (hW s hs).1
   have hd2:DifferentiableAt ℂ (fun z:ℂ=>(x:ℂ)^(z+2)) s:=
    (differentiableAt_const _).cpow (differentiableAt_id.add (differentiableAt_const _))
     (Or.inl (by simp[hK]))
   have hd3:DifferentiableAt ℂ (fun z:ℂ=>z*(z+1)*(z+2)) s:=by fun_prop
   exact ((hd1.mul hd2).div hd3 (mul_ne_zero (mul_ne_zero h0y h0z) h14)).differentiableWithinAt
  let z0:ℂ:=(σ₁:ℂ)+(-T:ℝ)*I;let w0:ℂ:=(c:ℂ)+(T:ℝ)*I;have h03:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn (q6 x) z0 w0
   (by simpa[z0,w0] using hX)
  simp only[z0,w0,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,add_im,mul_im,mul_one,zero_add,smul_eq_mul] at h03;have h0s:∫ y:ℝ in (-T)..T,q6 x ((c:ℂ)+(y:ℂ)*I) =(∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I)) +I*((∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+((-T:ℝ):ℂ)*I)) -
     (∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(T:ℂ)*I))):=by
   have h1:=congr_arg (fun a:ℂ=>-I*a) h03;simp only[mul_zero,mul_sub,mul_add,neg_mul,← mul_assoc,Complex.I_mul_I] at h1
   linear_combination h1
  have h17 : ‖q4 (c:ℂ)‖≤ C_ld*(Real.log 4)^9:=by
   have h4:=hzf 4 le_rfl (c:ℂ) (by
    simp only[ofReal_re]
    have:0≤ c_zf/(Real.log 4)^9:=by positivity
    linarith) (by simpa using h0b) (by simp)
   exact h4.2
  have h0m : ‖LSeries (fun n=>(vM n:ℂ)) (c:ℂ)‖ ≤ C_ld*(Real.log 4)^9+Real.log x:=by
   have h18:LSeries (fun n=>(vM n:ℂ)) (c:ℂ) =q4 (c:ℂ)+((c:ℂ)-1)⁻¹:=by
    have h:=qb (s:=(c:ℂ)) (by simpa using h0a)
    linear_combination -h
   have h1a : ‖((c:ℂ)-1)⁻¹‖ = Real.log x:=(by rw[← Complex.ofReal_one,← Complex.ofReal_sub,norm_inv,Complex.norm_real,Real.norm_eq_abs,show c-1=1/Real.log x by simp only[c];ring,abs_of_pos (by positivity),one_div,inv_inv]);rw[h18]
   calc ‖q4 (c:ℂ)+((c:ℂ)-1)⁻¹‖
       ≤ ‖q4 (c:ℂ)‖ + ‖((c:ℂ)-1)⁻¹‖:=norm_add_le _ _
     _≤ C_ld*(Real.log 4)^9+Real.log x:=by linarith
  have hO:∀ t:ℝ,‖q4 ((c:ℂ)+(t:ℂ)*I)‖ ≤ C_ld*(Real.log 4)^9+2*Real.log x:=by
   intro t;have hre:1<((c:ℂ)+(t:ℂ)*I).re:=by simp[h0a]
   rw[qb hre];have hL:=qp hre;have h0n:((c:ℂ)+(t:ℂ)*I).re=c:=by simp
   rw[h0n] at hL;have h1b : ‖((c:ℂ)+(t:ℂ)*I-1)⁻¹‖≤ Real.log x:=by
    rw[norm_inv];have h1:c-1≤ ‖(c:ℂ)+(t:ℂ)*I-1‖:=by
     have:=Complex.abs_re_le_norm ((c:ℂ)+(t:ℂ)*I-1)
     simpa[abs_of_pos (show 0< c-1 by linarith)] using this
    have h2:(‖(c:ℂ)+(t:ℂ)*I-1‖)⁻¹≤(c-1)⁻¹:=
     inv_anti₀ (by linarith) h1
    rwa[show c-1=1/Real.log x by simp only[c];ring,one_div,inv_inv] at h2
   calc ‖LSeries (fun n=>(vM n:ℂ)) ((c:ℂ)+(t:ℂ)*I) -
         ((c:ℂ)+(t:ℂ)*I-1)⁻¹‖
       ≤ ‖LSeries (fun n=>(vM n:ℂ)) ((c:ℂ)+(t:ℂ)*I)‖ +‖((c:ℂ)+(t:ℂ)*I-1)⁻¹‖:=norm_sub_le _ _
     _≤ ‖LSeries (fun n=>(vM n:ℂ)) (c:ℂ)‖ + Real.log x:=by gcongr
     _≤ C_ld*(Real.log 4)^9+2*Real.log x:=by linarith
  have hG:Integrable (fun t:ℝ=>q6 x ((c:ℂ)+(t:ℂ)*I)):=by
   let Mline:ℝ:=(C_ld*(Real.log 4)^9+2*Real.log x)*x^(c+2);refine ((qC (by linarith:0< c)).norm.const_mul Mline).mono' ?_
    (Eventually.of_forall fun t=>?_)
   ·
    have h0t:Continuous (fun t:ℝ=>q6 x ((c:ℂ)+(t:ℂ)*I)):=by
     unfold q6;have h1:Continuous (fun t:ℝ=>q4 ((c:ℂ)+(t:ℂ)*I)):=by
      rw[continuous_iff_continuousAt];intro t;have h1c:1≤((c:ℂ)+(t:ℂ)*I).re:=by simp;linarith
      have hne:riemannZeta₁ ((c:ℂ)+(t:ℂ)*I)≠0:=by
       have hs1:(c:ℂ)+(t:ℂ)*I≠1:=(by intro h;have:=congr_arg Complex.re h;simp at this;linarith);have hζ:=riemannZeta_ne_zero_of_one_le_re h1c;intro h0;rw[riemannZeta_eq_inv_sub_mul hs1,h0,mul_zero] at hζ;exact hζ rfl
      have h0o:Continuous (fun t:ℝ=>(c:ℂ)+(t:ℂ)*I):=by fun_prop
      exact (qi hne).continuousAt.comp
       (f:=fun t:ℝ=>(c:ℂ)+(t:ℂ)*I) h0o.continuousAt
     have h2:Continuous (fun t:ℝ=>(x:ℂ)^((c:ℂ)+(t:ℂ)*I+2)):=
      Continuous.cpow continuous_const (by fun_prop) (fun _=>Or.inl (by simp[hK]))
     refine (h1.mul h2).div (by fun_prop) fun t=>?_
     refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
     · intro h;have:=congr_arg Complex.re h;simp at this;linarith
    exact h0t.aestronglyMeasurable
   ·
    simp only[q6,norm_div,norm_inv]
    rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hK,div_eq_mul_inv];have h1d:((c:ℂ)+(t:ℂ)*I+2).re=c+2:=by simp
    have h02:((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I+1) *((c:ℂ)+(t:ℂ)*I+2) =((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I):=by ring
    rw[h1d,h02];have hbn:=hO t;have hxp:0≤ x^(c+2):=Real.rpow_nonneg hK.le _;have h0f:0≤ ‖((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I)*((c:ℂ)+2+(t:ℂ)*I)‖⁻¹:=
     inv_nonneg.mpr (norm_nonneg _)
    exact mR (mR hbn hxp) h0f
  have h00:∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I) =(∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I)) +(∫ t:ℝ in (-T)..T,q6 x ((c:ℂ)+(t:ℂ)*I)) +(∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I)):=by
   have hu1:Set.Iic (-T)∪Set.Ioc (-T) T=Set.Iic T:=Set.Iic_union_Ioc_eq_Iic (by linarith);have hu2:Set.Iic T∪Set.Ioi T=Set.univ:=Set.Iic_union_Ioi;have hd1:Disjoint (Set.Iic (-T)) (Set.Ioc (-T) T):=
    Set.disjoint_left.mpr fun t ht1 ht2=>not_lt_of_ge ht1 ht2.1
   have hd2:Disjoint (Set.Iic T) (Set.Ioi T):=
    Set.disjoint_left.mpr fun t ht1 ht2=>not_lt_of_ge (Set.mem_Iic.mp ht1) (Set.mem_Ioi.mp ht2)
   conv_lhs=>rw[← Measure.restrict_univ (μ:=volume),← hu2]
   rw[setIntegral_union hd2 measurableSet_Ioi hG.integrableOn hG.integrableOn,← hu1,setIntegral_union hd1 measurableSet_Ioc hG.integrableOn hG.integrableOn,intervalIntegral.integral_of_le (by linarith)]
  have h0p:x^(c+2)=Real.exp 1*x^3:=by
   have h1:x^(c+2)=x^(1/Real.log x)*x^(3:ℝ):=(by rw[← Real.rpow_add hK];congr 1;simp only[c];ring);have h2:x^(1/Real.log x)=Real.exp 1:=(by rw[Real.rpow_def_of_pos hK,mul_one_div_cancel hH.ne']);rw[h1,h2]
   norm_cast
  have h0g:∀ s:ℂ,T≤|s.im|→ T^3≤ ‖s*(s+1)*(s+2)‖:=by
   intro s hs;have h1:T≤ ‖s‖:=hs.trans (Complex.abs_im_le_norm s);have h2:T≤ ‖s+1‖:=by
    have:=Complex.abs_im_le_norm (s+1);simp only[add_im,one_im,add_zero] at this
    exact hs.trans this
   have h3:T≤ ‖s+2‖:=by
    have:=Complex.abs_im_le_norm (s+2);simp only[add_im,im_ofNat,add_zero] at this
    exact hs.trans this
   rw[norm_mul,norm_mul]
   calc T^3=T*T*T:=by ring
     _≤ ‖s‖ * ‖s+1‖ * ‖s+2‖:=by gcongr
  have h04 : ‖∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I)‖ ≤ (C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2):=by
   have hZ:IntegrableOn (fun t:ℝ=>t^(-3:ℝ)) (Set.Ioi T):=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ho
   have hY:∫ t:ℝ in Set.Ioi T,t^(-3:ℝ)=1/(2*T^2):=by
    rw[integral_Ioi_rpow_of_lt (by norm_num) ho];have h1:T^((-3:ℝ)+1)=(T^2)⁻¹:=by rw[show (-3:ℝ)+1=-(2:ℝ) by norm_num,Real.rpow_neg ho.le,Real.rpow_two]
    rw[h1];field_simp[ho.ne'];ring
   let Mtail:ℝ:=(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3
   calc ‖∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I)‖
       ≤ ∫ t:ℝ in Set.Ioi T,‖q6 x ((c:ℂ)+(t:ℂ)*I)‖:=
         norm_integral_le_integral_norm _
     _≤∫ t:ℝ in Set.Ioi T,Mtail*t^(-3:ℝ):=by
         refine setIntegral_mono_on hG.norm.integrableOn (hZ.const_mul Mtail)
           measurableSet_Ioi fun t ht=>?_
         have hV:0< t:=ho.trans ht;simp only[q6,norm_div];rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hK,
           show ((c:ℂ)+(t:ℂ)*I+2).re=c+2 by simp,h0p]
         have h02:t^3≤ ‖((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I+1)*((c:ℂ)+(t:ℂ)*I+2)‖:=by
           have h1:t≤ ‖(c:ℂ)+(t:ℂ)*I‖:=by
             have:=Complex.abs_im_le_norm ((c:ℂ)+(t:ℂ)*I)
             simpa[abs_of_pos hV] using this
           have h2:t≤ ‖(c:ℂ)+(t:ℂ)*I+1‖:=by
             have:=Complex.abs_im_le_norm ((c:ℂ)+(t:ℂ)*I+1)
             simpa[abs_of_pos hV] using this
           have h3:t≤ ‖(c:ℂ)+(t:ℂ)*I+2‖:=by
             have:=Complex.abs_im_le_norm ((c:ℂ)+(t:ℂ)*I+2)
             simpa[abs_of_pos hV] using this
           rw[norm_mul,norm_mul]
           calc t^3=t*t*t:=by ring
             _≤ _:=by gcongr
         have h0c:(t^3)⁻¹ = t^(-3:ℝ):=(by rw[Real.rpow_neg hV.le];norm_cast)
         calc ‖q4 ((c:ℂ)+(t:ℂ)*I)‖ * (Real.exp 1*x^3) /‖((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I+1) *((c:ℂ)+(t:ℂ)*I+2)‖
             ≤ Mtail/t^3:=by
               refine div_le_div₀ (by positivity) ?_ (by positivity) h02;have hb:=hO t;simp only[Mtail];have hnn:0≤ Real.exp 1*x^3:=by positivity
               nlinarith
           _=Mtail*t^(-3:ℝ):=by rw[div_eq_mul_inv,h0c]
     _=Mtail*(1/(2*T^2)):=by rw[integral_const_mul,hY]
     _=(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2):=by simp only[Mtail];ring
  have h05 : ‖∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I)‖ ≤ (C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2):=by
   have h1e:∫ t:ℝ in Set.Iic (-T),‖q6 x ((c:ℂ)+(t:ℂ)*I)‖ =∫ t:ℝ in Set.Ioi T,‖q6 x ((c:ℂ)+((-t:ℝ):ℂ)*I)‖:=(by rw[← integral_comp_neg_Ioi]);have hZ:IntegrableOn (fun t:ℝ=>t^(-3:ℝ)) (Set.Ioi T):=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ho
   have hY:∫ t:ℝ in Set.Ioi T,t^(-3:ℝ)=1/(2*T^2):=by
    rw[integral_Ioi_rpow_of_lt (by norm_num) ho];have h1:T^((-3:ℝ)+1)=(T^2)⁻¹:=by rw[show (-3:ℝ)+1=-(2:ℝ) by norm_num,Real.rpow_neg ho.le,Real.rpow_two]
    rw[h1];field_simp[ho.ne'];ring
   let Mtail:ℝ:=(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3
   calc ‖∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I)‖
       ≤ ∫ t:ℝ in Set.Iic (-T),‖q6 x ((c:ℂ)+(t:ℂ)*I)‖:=
         norm_integral_le_integral_norm _
     _ = ∫ t:ℝ in Set.Ioi T,‖q6 x ((c:ℂ)+((-t:ℝ):ℂ)*I)‖:=h1e
     _≤∫ t:ℝ in Set.Ioi T,Mtail*t^(-3:ℝ):=by
         refine setIntegral_mono_on ?_ (hZ.const_mul Mtail) measurableSet_Ioi fun t ht=>?_
         ·
           have h1:Integrable (fun t:ℝ =>‖q6 x ((c:ℂ)+((-t:ℝ):ℂ)*I)‖):=by
             simpa using hG.norm.comp_neg
           exact h1.integrableOn
         ·
           have hV:0< t:=ho.trans ht
           simp only[q6,norm_div];rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hK,
             show ((c:ℂ)+((-t:ℝ):ℂ)*I+2).re=c+2 by simp,h0p]
           have h02:t^3≤ ‖((c:ℂ)+((-t:ℝ):ℂ)*I) *((c:ℂ)+((-t:ℝ):ℂ)*I+1) *((c:ℂ)+((-t:ℝ):ℂ)*I+2)‖:=by
             have h1:t≤ ‖(c:ℂ)+((-t:ℝ):ℂ)*I‖:=by
               have:=Complex.abs_im_le_norm ((c:ℂ)+((-t:ℝ):ℂ)*I)
               simpa[abs_neg,abs_of_pos hV] using this
             have h2:t≤ ‖(c:ℂ)+((-t:ℝ):ℂ)*I+1‖:=by
               have:=Complex.abs_im_le_norm ((c:ℂ)+((-t:ℝ):ℂ)*I+1)
               simpa[abs_neg,abs_of_pos hV] using this
             have h3:t≤ ‖(c:ℂ)+((-t:ℝ):ℂ)*I+2‖:=by
               have:=Complex.abs_im_le_norm ((c:ℂ)+((-t:ℝ):ℂ)*I+2)
               simpa[abs_neg,abs_of_pos hV] using this
             rw[norm_mul,norm_mul]
             calc t^3=t*t*t:=by ring
               _≤ _:=by gcongr
           have h0c:(t^3)⁻¹ = t^(-3:ℝ):=(by rw[Real.rpow_neg hV.le];norm_cast)
           calc ‖q4 ((c:ℂ)+((-t:ℝ):ℂ)*I)‖ * (Real.exp 1*x^3) /‖((c:ℂ)+((-t:ℝ):ℂ)*I)*((c:ℂ)+((-t:ℝ):ℂ)*I+1) *((c:ℂ)+((-t:ℝ):ℂ)*I+2)‖
               ≤ Mtail/t^3:=by
                 refine div_le_div₀ (by positivity) ?_ (by positivity) h02;have hb:=hO (-t);simp only[Mtail];have hnn:0≤ Real.exp 1*x^3:=by positivity
                 nlinarith
             _=Mtail*t^(-3:ℝ):=by rw[div_eq_mul_inv,h0c]
     _=Mtail*(1/(2*T^2)):=by rw[integral_const_mul,hY]
     _=(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2):=by simp only[Mtail];ring
  have h0d:∀ ε : ℝ,|ε| = T → ‖∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(ε : ℂ)*I)‖ ≤ C_ld*u^9*Real.exp 1*x^3/T^3:=by
   intro ε hε;have h1h:|c - σ₁|≤1:=by
    rw[abs_of_pos (by linarith)]
    have:1/Real.log x≤1/4:=by rw[div_le_div_iff₀ hH (by norm_num)];linarith
    linarith
   have h0q:∀ σ∈Set.uIoc σ₁ c,‖q6 x ((σ : ℂ)+(ε : ℂ)*I)‖ ≤ C_ld*u^9*Real.exp 1*x^3/T^3:=by
    intro σ hσ;rw[Set.uIoc_of_le hσ1_lt_c.le] at hσ;have h0r:(σ : ℂ)+(ε : ℂ)*I∈Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T:=by rw[Set.uIcc_of_le hσ1_lt_c.le,Set.uIcc_of_le (by linarith : -T≤ T)];exact ⟨by simp;exact ⟨hσ.1.le,hσ.2⟩,by simp;exact abs_le.mp hε.le⟩
    have hld:=(hW _ h0r).2;have h02:=h0g ((σ : ℂ)+(ε : ℂ)*I) (by simp[hε]);have h1f : ‖(x:ℂ)^((σ : ℂ)+(ε : ℂ)*I+2)‖≤ Real.exp 1*x^3:=by
     rw[Complex.norm_cpow_eq_rpow_re_of_pos hK,
      show ((σ : ℂ)+(ε : ℂ)*I+2).re = σ + 2 by simp,← h0p]
     exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith[hσ.2])
    simp only[q6,norm_div];rw[norm_mul,show C_ld*u^9*Real.exp 1*x^3 =(C_ld*u^9)*(Real.exp 1*x^3) by ring];exact div_le_div₀ (by positivity)
     (mul_le_mul hld h1f (norm_nonneg _) (by positivity))
     (by positivity) h02
   calc ‖∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(ε : ℂ)*I)‖
       ≤ (C_ld*u^9*Real.exp 1*x^3/T^3)*|c - σ₁|:=
         intervalIntegral.norm_integral_le_of_norm_le_const h0q
     _≤(C_ld*u^9*Real.exp 1*x^3/T^3)*1:=by gcongr
     _=C_ld*u^9*Real.exp 1*x^3/T^3:=mul_one _
  have h0u : ‖∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖ ≤ C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3):=by
   have hxσ1:x^(σ₁+2)=x^3*Real.exp (-c_zf*u^2):=by
    have h1:x^(σ₁+2)=x^(3:ℝ)*x^(-c_zf/u^9):=(by rw[← Real.rpow_add hK];congr 1;simp only[σ₁];ring);have h2:x^(-c_zf/u^9)=Real.exp (-c_zf*u^2):=(by rw[Real.rpow_def_of_pos hK];congr 1;rw[← h0x];field_simp[h0k.ne']);rw[h1,h2];norm_cast
   have h06:∀ y:ℝ,(3/4:ℝ)*(1+y^2) ≤ ‖((σ₁:ℂ)+(y:ℂ)*I)*((σ₁:ℂ)+(y:ℂ)*I+1) *((σ₁:ℂ)+(y:ℂ)*I+2)‖:=by
    intro y;have h0:3/4≤ ‖(σ₁:ℂ)+(y:ℂ)*I‖:=by
     have:=Complex.abs_re_le_norm ((σ₁:ℂ)+(y:ℂ)*I)
     exact hσ1_ge.trans (by simpa[abs_of_pos (show 0< σ₁ by linarith)] using this)
    have h1:Real.sqrt (1+y^2)≤ ‖(σ₁:ℂ)+(y:ℂ)*I+1‖:=(by rw[Complex.norm_def,Complex.normSq_apply];apply Real.sqrt_le_sqrt;simp only[add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,one_re,add_im,mul_im,mul_one,zero_add,one_im];nlinarith only [hσ1_ge]);have h2:Real.sqrt (1+y^2)≤ ‖(σ₁:ℂ)+(y:ℂ)*I+2‖:=(by rw[Complex.norm_def,Complex.normSq_apply];apply Real.sqrt_le_sqrt;simp only[add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,re_ofNat,add_im,mul_im,mul_one,zero_add,im_ofNat];nlinarith only [hσ1_ge]);rw[norm_mul,norm_mul];have hsq:1+y^2≤ ‖(σ₁:ℂ)+(y:ℂ)*I+1‖ *‖(σ₁:ℂ)+(y:ℂ)*I+2‖:=by
     calc 1+y^2=Real.sqrt (1+y^2)*Real.sqrt (1+y^2):=
           (Real.mul_self_sqrt (by positivity)).symm
       _≤ _:=mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
    calc (3/4:ℝ)*(1+y^2)
        ≤ ‖(σ₁:ℂ)+(y:ℂ)*I‖ *(‖(σ₁:ℂ)+(y:ℂ)*I+1‖ * ‖(σ₁:ℂ)+(y:ℂ)*I+2‖):=
          mul_le_mul h0 hsq (by positivity) (norm_nonneg _)
      _=_:=by ring
   let Mleft:ℝ:=C_ld*u^9*(x^3*Real.exp (-c_zf*u^2));have h07:IntervalIntegrable
     (fun y:ℝ=>‖q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖) volume (-T) T:=by
    apply ContinuousOn.intervalIntegrable;refine ContinuousOn.norm ?_
    have h0v:ContinuousOn (fun y:ℝ=>(σ₁:ℂ)+(y:ℂ)*I) (Set.uIcc (-T) T):=(by fun_prop);refine hX.continuousOn.comp h0v fun y hy=>?_
    rw[Set.uIcc_of_le hσ1_lt_c.le];exact ⟨by simp[hσ1_lt_c.le],by simpa using hy⟩
   have h08:IntervalIntegrable (fun y:ℝ=>Mleft*((4/3:ℝ)*(1+y^2)⁻¹)) volume (-T) T:=
    ((integrable_inv_one_add_sq.const_mul (4/3:ℝ)).const_mul Mleft).intervalIntegrable
   have h0w:∫ y:ℝ in (-T)..T,(1+y^2)⁻¹≤π:=by
    rw[intervalIntegral.integral_of_le (by linarith)]
    calc ∫ y:ℝ in Set.Ioc (-T) T,(1+y^2)⁻¹
        ≤ ∫ y:ℝ,(1+y^2)⁻¹:=
          setIntegral_le_integral integrable_inv_one_add_sq (Eventually.of_forall fun _=>by positivity)
      _ = π:=integral_univ_inv_one_add_sq
   calc ‖∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖
       ≤ ∫ y:ℝ in (-T)..T,‖q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖:=
         intervalIntegral.norm_integral_le_integral_norm (by linarith)
     _≤∫ y:ℝ in (-T)..T,Mleft*((4/3:ℝ)*(1+y^2)⁻¹):=by
         refine intervalIntegral.integral_mono_on (by linarith) h07 h08 fun y hy=>?_
         have h0r:(σ₁:ℂ)+(y:ℂ)*I∈Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T:=(by rw[Set.uIcc_of_le hσ1_lt_c.le,Set.uIcc_of_le (by linarith : -T≤ T)];exact ⟨by simp[hσ1_lt_c.le],by simp;exact hy⟩);have hld:=(hW _ h0r).2;simp only[q6,norm_div];rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hK,
           show ((σ₁:ℂ)+(y:ℂ)*I+2).re = σ₁+2 by simp,hxσ1]
         calc ‖q4 ((σ₁:ℂ)+(y:ℂ)*I)‖ *(x^3*Real.exp (-c_zf*u^2)) /‖((σ₁:ℂ)+(y:ℂ)*I)*((σ₁:ℂ)+(y:ℂ)*I+1) *((σ₁:ℂ)+(y:ℂ)*I+2)‖
             ≤ Mleft/((3/4:ℝ)*(1+y^2)):=
               div_le_div₀ (by positivity)
                 (mR hld (by positivity))
                 (by positivity) (h06 y)
           _=Mleft*((4/3:ℝ)*(1+y^2)⁻¹):=by
               have h1y:1+y^2≠0:=by positivity
               field_simp[h1y]
     _=Mleft*(4/3:ℝ) * ∫ y:ℝ in (-T)..T,(1+y^2)⁻¹:=by rw[intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul];ring
     _≤ Mleft*(4/3:ℝ) * π:=by gcongr
     _=C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3):=by simp only[Mleft];ring
  rw[h00,h0s];have hA:=h0d (-T) (by simp[abs_of_pos ho]);have hB:=h0d T (by simp[abs_of_pos ho]);let v1:=∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I);let v2:=∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I);let v3:=∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+((-T:ℝ):ℂ)*I);let v4:=∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(T:ℂ)*I);let v5:=∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I);have h1 : ‖v1+(v2+I*(v3-v4))+v5‖≤ ‖v1‖ + ‖v5‖ + ‖v2‖ + ‖v3‖ + ‖v4‖:=by
   have hI : ‖I*(v3-v4)‖≤ ‖v3‖ + ‖v4‖:=(by rw[norm_mul,Complex.norm_I,one_mul];exact norm_sub_le _ _);have ha : ‖v1+(v2+I*(v3-v4))+v5‖ ≤ ‖v1+(v2+I*(v3-v4))‖ + ‖v5‖:=norm_add_le _ _;have hb : ‖v1+(v2+I*(v3-v4))‖≤ ‖v1‖ + ‖v2+I*(v3-v4)‖:=
    norm_add_le _ _
   have hc : ‖v2+I*(v3-v4)‖≤ ‖v2‖ + ‖I*(v3-v4)‖:=norm_add_le _ _;linarith only [hI,ha,hb,hc]
  have h2t:(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2) +(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2) =(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/T^2:=by ring
  change ‖v1+(v2+I*(v3-v4))+v5‖≤ _;linarith only [h1,h04,h05,hA,hB,h0u,h2t]
lemma zK
  (hZF:∃ (c_zf C_ld:ℝ),0< c_zf∧c_zf≤1/4∧0< C_ld ∧∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(Real.log T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0 ∧‖q4 s‖≤ C_ld*(Real.log T)^9) :
  ∃ B:ℝ,0< B∧∀ x:ℝ,2≤ x →
   |z2 x-(1/6:ℝ)*x^3|≤ B*x^3/(Real.log x)^33:=by
 obtain ⟨c_zf,C_ld,hc_pos,hc_le,hC_pos,hzf⟩:=hZF;obtain ⟨K363,hK363_pos,hK363⟩:=qq 363;obtain ⟨K186,hK186_pos,hK186⟩:=qq 186;obtain ⟨K33,hK33_pos,hK33⟩:=qq 33;obtain ⟨K11,hK11_pos,hK11⟩:=qq 11;obtain ⟨K9,hK9_pos,hK9⟩:=qq 9;let X0:ℝ:=Real.exp ((2:ℝ)^11);have h0a:2≤ X0:=by
  have h1:(2:ℝ)≤(2:ℝ)^11:=by norm_num
  have h2:(2:ℝ)≤ Real.exp (2:ℝ):=by linarith[aE (2:ℝ)]
  exact h2.trans (Real.exp_le_exp.mpr h1)
 have hV:∃ B_big:ℝ,0< B_big∧∀ x:ℝ,X0≤ x →
   |z2 x-(1/6:ℝ)*x^3|≤ B_big*x^3/(Real.log x)^33:=by
  let B1:ℝ:=(C_ld*(Real.log 4)^9+2*K11)*Real.exp 1*K363;let B2:ℝ:=2*C_ld*K9*Real.exp 1*K363;let B3:ℝ:=C_ld*(4 * π/3)*(K186/c_zf^186);let B4:ℝ:=K33;let B_big:ℝ:=B1+B2+B3+B4;refine ⟨B_big,by positivity,?_⟩;intro x hxX0;have hx2:2≤ x:=h0a.trans hxX0;have hx1:1≤ x:=by linarith
  have hG:0< x:=by linarith
  have hW:(2:ℝ)^11≤ Real.log x:=by
   have:=lL (eP _) hxX0
   simpa[X0] using this
  have ho:0< Real.log x:=by linarith
  let u:ℝ:=(Real.log x)^((1:ℝ)/11);have h0b:2≤ u:=by
   have h1:(2:ℝ)=((2:ℝ)^11)^((1:ℝ)/11):=(by rw[← Real.rpow_natCast,← Real.rpow_mul (by norm_num)];norm_num);rw[h1];exact Real.rpow_le_rpow (by positivity) hW (by positivity)
  have hH:0< u:=by linarith
  have h0k:u^(11:ℕ)=Real.log x:=(by rw[← Real.rpow_natCast,← Real.rpow_mul ho.le];norm_num);have h0l:u^(363:ℕ)=(Real.log x)^33:=by
   have h1:(363:ℕ)=11*33:=by norm_num
   rw[h1,pow_mul,h0k]
  let T:ℝ:=Real.exp u;have h0s:4≤ T:=by
   have h2:(4:ℝ)≤ Real.exp 2:=by
    have h1:(2:ℝ)≤ Real.exp 1:=by linarith[aE (1:ℝ)]
    have hsq:Real.exp (2:ℝ)=Real.exp 1*Real.exp 1:=by rw[← Real.exp_add];congr 1;norm_num
    rw[hsq];nlinarith
   exact h2.trans (Real.exp_le_exp.mpr h0b)
  have h0c:0< T:=by linarith
  let c:ℝ:=1+1/Real.log x;have h0d:1< c:=by simp only[c];linarith[div_pos one_pos ho]
  have hK:=j1 hc_pos hc_le hC_pos hzf hxX0;dsimp only at hK;have hX:Real.exp (-u)≤ K363/(Real.log x)^33:=(by rw[← h0l];exact hK363 hH);have h0e:Real.log x/T≤ K11:=by
   rw[div_eq_mul_inv,show T⁻¹ = Real.exp (-u) by simp only[T,Real.exp_neg]];have h11:=hK11 hH;rw[h0k] at h11
   calc Real.log x*Real.exp (-u)≤ Real.log x*(K11/Real.log x):=by gcongr
     _=K11:=mul_div_cancel₀ _ ho.ne'
  have h0j:u^9/T≤ K9:=by
   rw[div_eq_mul_inv,show T⁻¹ = Real.exp (-u) by simp only[T,Real.exp_neg]];have h9:=hK9 hH
   calc u^9*Real.exp (-u)≤ u^9*(K9/u^9):=by gcongr
     _=K9:=mul_div_cancel₀ _ (pow_pos hH 9).ne'
  have hO:|z2 x-(1/6:ℝ)*(x-1)^3| =‖(2 * π : ℂ)⁻¹ * ∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I)‖:=(by rw[← j5 h0d hx1,Complex.norm_real,Real.norm_eq_abs])
  have hY : ‖(2 * π : ℂ)⁻¹‖≤1:=(by rw[norm_inv,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos];exact inv_le_one_of_one_le₀ (by linarith[Real.two_le_pi]));have h06:(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/T^2 ≤ (C_ld*(Real.log 4)^9+2*K11)*Real.exp 1*K363 *x^3/(Real.log x)^33:=by
   have hZ:1/T≤ K363/(Real.log x)^33:=(by simpa[T,Real.exp_neg,one_div] using hX);have h1:(C_ld*(Real.log 4)^9+2*Real.log x)/T ≤ C_ld*(Real.log 4)^9+2*K11:=by
    rw[add_div];have ha:C_ld*(Real.log 4)^9/T≤ C_ld*(Real.log 4)^9:=
     div_le_self (by positivity) (by linarith)
    have hb:2*Real.log x/T≤2*K11:=(by rw[mul_div_assoc];linarith);linarith
   calc (C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/T^2
       = ((C_ld*(Real.log 4)^9+2*Real.log x)/T)*(1/T)*(Real.exp 1*x^3):=by ring
     _≤(C_ld*(Real.log 4)^9+2*K11)*(K363/(Real.log x)^33) *(Real.exp 1*x^3):=by gcongr
     _=_:=by ring
  have h07:2*(C_ld*u^9*Real.exp 1*x^3/T^3) ≤ 2*C_ld*K9*Real.exp 1*K363*x^3/(Real.log x)^33:=by
   have hZ:1/T≤ K363/(Real.log x)^33:=(by simpa[T,Real.exp_neg,one_div] using hX);have h0o:1/T^2≤ K363/(Real.log x)^33:=by
    calc 1/T^2=(1/T)*(1/T):=by ring
      _≤(1/T)*1:=by gcongr;rw[div_le_one h0c];linarith
      _=1/T:=mul_one _
      _≤ K363/(Real.log x)^33:=hZ
   calc 2*(C_ld*u^9*Real.exp 1*x^3/T^3)
       = 2*C_ld*(u^9/T)*(1/T^2)*(Real.exp 1*x^3):=by ring
     _≤2*C_ld*K9*(K363/(Real.log x)^33) *(Real.exp 1*x^3):=by gcongr
     _=_:=by ring
  have h08:C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3) ≤ C_ld*(4 * π/3)*(K186/c_zf^186) *x^3/(Real.log x)^33:=by
   have h0t:=hK186 (show 0< c_zf*u^2 by positivity);rw[show -(c_zf*u^2)=-c_zf*u^2 by ring] at h0t;have h0f:u^9*(K186/(c_zf*u^2)^186) =(K186/c_zf^186)/(Real.log x)^33:=by
    rw[← h0l,mul_pow,← pow_mul];have h0u:2*186=363+9:=by norm_num
    rw[h0u,pow_add];have h0g:u^9≠0:=(pow_pos hH 9).ne';have h00:u^363≠0:=(pow_pos hH 363).ne';have h02:c_zf^186≠0:=(pow_pos hc_pos 186).ne';field_simp[h0g,h00,h02]
   calc C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3)
       ≤ C_ld*u^9*(x^3*(K186/(c_zf*u^2)^186)) *(4 * π/3):=by gcongr
     _=C_ld*(4 * π/3)*(u^9*(K186/(c_zf*u^2)^186)) *x^3:=by ring
     _=C_ld*(4 * π/3)*((K186/c_zf^186)/(Real.log x)^33) *x^3:=by rw[h0f]
     _=_:=by ring
  have h0h:|(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3| ≤ K33*x^3/(Real.log x)^33:=by
   have h1:|(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3|≤ x^2:=(by rw[abs_le];constructor <;> nlinarith only [hx2]);have h2:1/x≤ K33/(Real.log x)^33:=(by have h33:=hK33 ho;rwa[Real.exp_neg,Real.exp_log hG,← one_div] at h33)
   calc |(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3|
       ≤ x^2:=h1
     _=x^3*(1/x):=by field_simp[hG.ne']
     _≤ x^3*(K33/(Real.log x)^33):=by gcongr
     _=K33*x^3/(Real.log x)^33:=by ring
  have h0v:|z2 x-(1/6:ℝ)*x^3| ≤
    |z2 x-(1/6:ℝ)*(x-1)^3| + |(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3|:=by
   have:=abs_add_le (z2 x-(1/6:ℝ)*(x-1)^3) ((1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3)
   simpa using this
  have h0i:|z2 x-(1/6:ℝ)*(x-1)^3| ≤ ‖∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I)‖:=(by rw[hO,norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) hY)
  have h03:(B1*x^3/(Real.log x)^33)+(B2*x^3/(Real.log x)^33) +(B3*x^3/(Real.log x)^33)+(B4*x^3/(Real.log x)^33) =B_big*x^3/(Real.log x)^33:=(by simp only[B_big];ring);have h1:B1*x^3/(Real.log x)^33 =(C_ld*(Real.log 4)^9+2*K11)*Real.exp 1*K363 *x^3/(Real.log x)^33:=rfl;have h2:B2*x^3/(Real.log x)^33 =2*C_ld*K9*Real.exp 1*K363*x^3/(Real.log x)^33:=rfl;have h3:B3*x^3/(Real.log x)^33 =C_ld*(4 * π/3)*(K186/c_zf^186) *x^3/(Real.log x)^33:=rfl;have h4:B4*x^3/(Real.log x)^33 =K33*x^3/(Real.log x)^33:=rfl;linarith only [h0v,h0i,hK,h06,h07,h08,h0h,h03,h1,h2,h3,h4]
 obtain ⟨B_big,hB_big_pos,hbig⟩:=hV;let B_small:ℝ:=(3*(Real.log 4)+1)*((2:ℝ)^11)^33;refine ⟨max B_big B_small,lt_of_lt_of_le hB_big_pos (le_max_left _ _),?_⟩;intro x hx2;have hG:0< x:=by linarith
 have ho:0< Real.log x:=Real.log_pos (by linarith)
 by_cases hxX0:X0≤ x
 ·
  calc |z2 x-(1/6:ℝ)*x^3|
      ≤ B_big*x^3/(Real.log x)^33:=hbig x hxX0
    _≤ max B_big B_small*x^3/(Real.log x)^33:=
        dR
          (mR (le_max_left B_big B_small) (by positivity))
          (by positivity)
 ·
  push Not at hxX0
  have h04:Real.log x≤(2:ℝ)^11:=by
   have:=lL hG hxX0.le
   simpa[X0] using this
  have h05:0≤ z2 x:=by
   refine Finset.sum_nonneg fun n _=>?_
   have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;positivity
  have h0m:z2 x≤(1/2:ℝ)*x^2*Chebyshev.psi x:=by
   calc z2 x
       ≤ ∑ n∈Finset.Icc 1 (Nat.floor x),(1/2:ℝ)*vM n*x^2:=by
         refine Finset.sum_le_sum fun n hn=>?_
         have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;have hnx:(n:ℝ)≤ x:=(Nat.le_floor_iff hG.le).mp (Finset.mem_Icc.mp hn).2;have hsq:(x-(n:ℝ))^2≤ x^2:=by nlinarith
         have h0:0≤(1/2:ℝ)*vM n:=by positivity
         exact mL hsq h0
     _=(1/2:ℝ)*x^2 * ∑ n∈Finset.Icc 1 (Nat.floor x),vM n:=by
         rw[Finset.mul_sum];refine Finset.sum_congr rfl fun n _=>by ring
     _=(1/2:ℝ)*x^2*Chebyshev.psi x:=by congr 1
  have h0p:Chebyshev.psi x≤6*Real.log 4*x:=by
   have h1:=Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith:1≤ x);have h2:=Chebyshev.theta_le_log4_mul_x hG.le;have h3:Chebyshev.psi x≤ Chebyshev.theta x+2*Real.sqrt x*Real.log x:=(by linarith[(abs_le.mp h1).2]);have hsq:Real.sqrt x*Real.log x≤2*x:=by
    have hl:Real.log x≤2*Real.sqrt x:=by
     have h:=Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hG);have h0q:Real.log x=2*Real.log (Real.sqrt x):=(by rw[Real.log_sqrt hG.le];ring);linarith
    nlinarith[Real.mul_self_sqrt hG.le,Real.sqrt_nonneg x]
   have h0n:1≤ Real.log 4:=(by rw[Real.le_log_iff_exp_le (by norm_num)];linarith[Real.exp_one_lt_d9]);nlinarith
  have h09:|z2 x-(1/6:ℝ)*x^3|≤(3*Real.log 4+1)*x^3:=by
   rw[abs_le];constructor
   · nlinarith[h05,Real.log_pos (by norm_num:(1:ℝ)<4)]
   · nlinarith
  have h0r:(Real.log x)^33≤((2:ℝ)^11)^33:=
   pL ho.le h04 33
  calc |z2 x-(1/6:ℝ)*x^3|
      ≤ (3*Real.log 4+1)*x^3:=h09
    _=(3*Real.log 4+1)*(Real.log x)^33*x^3/(Real.log x)^33:=by field_simp[ho.ne']
    _≤ B_small*x^3/(Real.log x)^33:=by simp only[B_small];gcongr
    _≤ max B_big B_small*x^3/(Real.log x)^33:=
        dR
          (mR (le_max_right B_big B_small) (by positivity))
          (by positivity)
lemma zg {x h:ℝ} (hx:0≤ x) (hh:0< h) :
  h^2*Chebyshev.psi x≤ z2 (x+2*h)-2*z2 (x+h)+z2 x ∧z2 (x+2*h)-2*z2 (x+h)+z2 x≤ h^2*Chebyshev.psi (x+2*h):=by
 let N:ℕ:=Nat.floor (x+2*h);have hV:Nat.floor x≤ N:=Nat.floor_mono (by linarith);have hW:Nat.floor (x+h)≤ N:=Nat.floor_mono (by linarith);have ho:∀ y:ℝ,0≤ y→ Nat.floor y≤ N → z2 y = ∑ n∈Finset.Icc 1 N,vM n *(if (n:ℝ)≤ y then (1/2:ℝ)*(y-(n:ℝ))^2 else 0):=by
  intro y hy hfl;unfold z2;have hO:Finset.Icc 1 (Nat.floor y)⊆Finset.Icc 1 N:=Finset.Icc_subset_Icc_right hfl;rw[← Finset.sum_subset hO]
  ·
   refine Finset.sum_congr rfl fun n hn=>?_
   have hny:(n:ℝ)≤ y:=(Nat.le_floor_iff hy).mp (Finset.mem_Icc.mp hn).2;simp only[hny,↓reduceIte];ring
  ·
   intro n hn hnot
   have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hgt:Nat.floor y< n:=(by simp only[Finset.mem_Icc,not_and_or,not_le] at hnot;exact hnot.resolve_left (not_lt.mpr hn1));have hH:y<(n:ℝ):=(Nat.floor_lt hy).mp hgt;simp[not_le.mpr hH]
 rw[ho (x+2*h) (by linarith) le_rfl,ho (x+h) (by linarith) hW,ho x hx hV,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib];have hG:∀ y:ℝ,0≤ y→ Nat.floor y≤ N → h^2*Chebyshev.psi y = ∑ n∈Finset.Icc 1 N,vM n*(if (n:ℝ)≤ y then h^2 else 0):=by
  intro y hy hfl;unfold Chebyshev.psi;have hX:Finset.Ioc 0 (Nat.floor y)=Finset.Icc 1 (Nat.floor y):=by ext n;simp only[Finset.mem_Ioc,Finset.mem_Icc];omega
  rw[hX,Finset.mul_sum];have hO:Finset.Icc 1 (Nat.floor y)⊆Finset.Icc 1 N:=Finset.Icc_subset_Icc_right hfl;rw[← Finset.sum_subset hO]
  ·
   refine Finset.sum_congr rfl fun n hn=>?_
   have hny:(n:ℝ)≤ y:=(Nat.le_floor_iff hy).mp (Finset.mem_Icc.mp hn).2;simp only[hny,↓reduceIte];ring
  ·
   intro n hn hnot
   have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hgt:Nat.floor y< n:=(by simp only[Finset.mem_Icc,not_and_or,not_le] at hnot;exact hnot.resolve_left (not_lt.mpr hn1));have hH:y<(n:ℝ):=(Nat.floor_lt hy).mp hgt;simp[not_le.mpr hH]
 rw[hG x hx hV,hG (x+2*h) (by linarith) le_rfl];constructor
 ·
  refine Finset.sum_le_sum fun n _=>?_
  have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;have hK:vM n *(if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
   2*(vM n *(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0)) +vM n *(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0) =vM n *((if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
     2*(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0) +(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0)):=by ring
  rw[hK];refine mL ?_ hΛ
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> nlinarith
 ·
  refine Finset.sum_le_sum fun n _=>?_
  have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;have hK:vM n *(if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
   2*(vM n *(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0)) +vM n *(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0) =vM n *((if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
     2*(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0) +(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0)):=by ring
  rw[hK];refine mL ?_ hΛ
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> nlinarith
lemma zR
  (hZF:∃ (c_zf C_ld:ℝ),0< c_zf∧c_zf≤1/4∧0< C_ld ∧∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(Real.log T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0 ∧‖q4 s‖≤ C_ld*(Real.log T)^9) :
  ∃ C_pnt:ℝ,0< C_pnt∧∀ x:ℝ,2≤ x →
   |Chebyshev.theta x-x|≤ C_pnt*x/(Real.log x)^10:=by
 obtain ⟨B,hB_pos,hpsi2⟩:=zK hZF;have hV:∃ C_psi:ℝ,0< C_psi∧∀ x:ℝ,Real.exp 2≤ x →
   |Chebyshev.psi x-x|≤ C_psi*x/(Real.log x)^11:=by
  let C_psi:ℝ:=1+1000*B;refine ⟨C_psi,by positivity,?_⟩;intro x hx;have hG:0< x:=lt_of_lt_of_le (eP 2) hx;have hO:2≤ Real.log x:=(by have:=lL (eP 2) hx;simpa using this);have ho:0< Real.log x:=by linarith
  have hx2:2≤ x:=by
   have h1:(2:ℝ)≤ Real.exp 2:=by linarith[aE (2:ℝ)]
   exact h1.trans hx
  let h:ℝ:=x/(Real.log x)^11;have h03:0< h:=by positivity
  have h0h:(2:ℝ)^11≤(Real.log x)^11:=
   pL (by norm_num) hO 11
  have h0y:h≤ x/2048:=(by simp only[h];exact dL hG.le (by norm_num) (by linarith[show (2:ℝ)^11=2048 by norm_num]));have hH:∀ a b:ℝ,(1/6:ℝ)*(a+2*b)^3-2*((1/6:ℝ)*(a+b)^3)+(1/6:ℝ)*a^3 =b^2*(a+b):=(by intro a b;ring);have hup:Chebyshev.psi x≤ x+C_psi*x/(Real.log x)^11:=by
   have hd:=(zg hG.le h03).1;have he0:=hpsi2 x hx2;have he1:=hpsi2 (x+h) (by linarith);have he2:=hpsi2 (x+2*h) (by linarith);have h0c:(Real.log x)^33≤(Real.log (x+h))^33:=
    pL ho.le (lL hG (by linarith)) 33
   have h0d:(Real.log x)^33≤(Real.log (x+2*h))^33:=
    pL ho.le (lL hG (by linarith)) 33
   have h0s:x+h≤2*x:=by linarith
   have h0p:x+2*h≤2*x:=by linarith
   have hb0:z2 x-(1/6:ℝ)*x^3≤ B*(2*x)^3/(Real.log x)^33:=by
    calc z2 x-(1/6:ℝ)*x^3≤|z2 x-(1/6:ℝ)*x^3|:=le_abs_self _
      _≤ B*x^3/(Real.log x)^33:=he0
      _≤ B*(2*x)^3/(Real.log x)^33:=by gcongr;linarith
   have hb1 : -((z2 (x+h)-(1/6:ℝ)*(x+h)^3))≤ B*(2*x)^3/(Real.log x)^33:=by
    calc -(z2 (x+h)-(1/6:ℝ)*(x+h)^3)
        ≤ |z2 (x+h)-(1/6:ℝ)*(x+h)^3|:=neg_le_abs _
      _≤ B*(x+h)^3/(Real.log (x+h))^33:=he1
      _≤ B*(2*x)^3/(Real.log x)^33:=by gcongr
   have hb2:z2 (x+2*h)-(1/6:ℝ)*(x+2*h)^3≤ B*(2*x)^3/(Real.log x)^33:=by
    calc z2 (x+2*h)-(1/6:ℝ)*(x+2*h)^3
        ≤ |z2 (x+2*h)-(1/6:ℝ)*(x+2*h)^3|:=le_abs_self _
      _≤ B*(x+2*h)^3/(Real.log (x+2*h))^33:=he2
      _≤ B*(2*x)^3/(Real.log x)^33:=by gcongr
   have h04:h^2*Chebyshev.psi x≤ h^2*(x+h)+4*(B*(2*x)^3/(Real.log x)^33):=(by have hcd:=hH x h;linarith);have h0e:4*(B*(2*x)^3/(Real.log x)^33)=h^2*(32*B*x/(Real.log x)^11):=(by simp only[h];field_simp[hG.ne',ho.ne'];ring);rw[h0e] at h04;have hK:Chebyshev.psi x≤(x+h)+32*B*x/(Real.log x)^11:=by
    have hhh:0< h^2:=by positivity
    nlinarith
   simp only[h,C_psi] at hK ⊢;have hnn:0≤ B*x/(Real.log x)^11:=by positivity
   linarith[show (1+1000*B)*x/(Real.log x)^11 =x/(Real.log x)^11+1000*(B*x/(Real.log x)^11) by ring,
    show 32*B*x/(Real.log x)^11=32*(B*x/(Real.log x)^11) by ring]
  have hlo:x-C_psi*x/(Real.log x)^11≤ Chebyshev.psi x:=by
   let y:ℝ:=x-2*h;have hW:x/2≤ y:=by simp only[y];linarith
   have h0f:2≤ y:=by
    have h4:(4:ℝ)≤ Real.exp 2:=by
     have h1:(2:ℝ)≤ Real.exp 1:=by linarith[aE (1:ℝ)]
     have hsq:Real.exp (2:ℝ)=Real.exp 1*Real.exp 1:=by rw[← Real.exp_add];congr 1;norm_num
     rw[hsq];nlinarith
    linarith
   have hX:0< y:=by linarith
   have h0k:(1/2:ℝ)*Real.log x≤ Real.log y:=by
    have h0z:Real.log 2≤(1/2:ℝ)*Real.log x:=by
     have h1a:Real.log 2≤1:=(by rw[Real.log_le_iff_le_exp (by norm_num)];linarith[aE (1:ℝ)]);linarith
    calc (1/2:ℝ)*Real.log x≤ Real.log x-Real.log 2:=by linarith
      _=Real.log (x/2):=(Real.log_div hG.ne' (by norm_num)).symm
      _≤ Real.log y:=lL (by positivity) hW
   have hZ:0< Real.log y:=by linarith
   have h08:x/Real.exp (1/5)≤ y:=by
    have h05:(1:ℝ)/Real.exp (1/5)≤1-1/100:=by
     rw[div_le_iff₀ (eP _)];have h1:(1:ℝ)+1/5≤ Real.exp (1/5):=by linarith[aE ((1:ℝ)/5)]
     linarith
    have h14:x/Real.exp (1/5)≤(1-1/100)*x:=(by rw[div_eq_mul_inv,mul_comm];exact mR (by simpa[one_div] using h05) hG.le);simp only[y];linarith
   have h00:(9/10:ℝ)*Real.log x≤ Real.log y:=by
    have h1:Real.log (x/Real.exp (1/5))=Real.log x-1/5:=(by rw[Real.log_div hG.ne' (eP _).ne',Real.log_exp])
    calc (9/10:ℝ)*Real.log x≤ Real.log x-1/5:=by linarith
      _=Real.log (x/Real.exp (1/5)):=h1.symm
      _≤ Real.log y:=lL (by positivity) h08
   have h0t:((9/10:ℝ)^33)*(Real.log x)^33≤(Real.log y)^33:=(by rw[← mul_pow];exact pL (by positivity) h00 33);have h0q:(1/40:ℝ)≤(9/10:ℝ)^33:=by norm_num
   have hY:∀ z:ℝ,y≤ z→ z≤ x → B*z^3/(Real.log z)^33≤40*B*x^3/(Real.log x)^33:=by
    intro z hzy hzx;have h17:(Real.log y)^33≤(Real.log z)^33:=
     pL hZ.le (lL hX hzy) 33
    have h0u:(1/40:ℝ)*(Real.log x)^33≤(Real.log z)^33:=by
     have:(1/40:ℝ)*(Real.log x)^33≤((9/10:ℝ)^33)*(Real.log x)^33:=by gcongr
     linarith
    have hz0:0≤ z:=hX.le.trans hzy
    calc B*z^3/(Real.log z)^33
        ≤ B*x^3/((1/40:ℝ)*(Real.log x)^33):=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) h0u
      _=40*B*x^3/(Real.log x)^33:=by ring
   have hd:=(zg hX.le h03).2;have h0l:y+2*h=x:=by simp only[y];ring
   rw[h0l] at hd;have he0:=(hpsi2 y h0f).trans (hY y le_rfl (by simp only[y];linarith));have he1:=(hpsi2 (y+h) (by linarith)).trans (hY (y+h) (by linarith) (by simp only[y];linarith));have he2:=(hpsi2 x hx2).trans (hY x (by simp only[y];linarith) le_rfl);have hb0 : -(z2 y-(1/6:ℝ)*y^3)≤40*B*x^3/(Real.log x)^33:=
    (neg_le_abs _).trans he0
   have hb1:z2 (y+h)-(1/6:ℝ)*(y+h)^3≤40*B*x^3/(Real.log x)^33:=
    (le_abs_self _).trans he1
   have hb2 : -(z2 x-(1/6:ℝ)*x^3)≤40*B*x^3/(Real.log x)^33:=
    (neg_le_abs _).trans he2
   have hcd:=hH y h;rw[h0l] at hcd;have h06:h^2*(y+h)-4*(40*B*x^3/(Real.log x)^33) ≤ h^2*Chebyshev.psi x:=by linarith
   have h0e:4*(40*B*x^3/(Real.log x)^33)=h^2*(160*B*x/(Real.log x)^11):=(by simp only[h];field_simp[hG.ne',ho.ne'];ring);rw[h0e] at h06;have hK:(y+h)-160*B*x/(Real.log x)^11≤ Chebyshev.psi x:=by
    have hhh:0< h^2:=by positivity
    nlinarith
   have hyh:y+h=x-h:=by simp only[y];ring
   rw[hyh] at hK;simp only[h,C_psi] at hK ⊢;have hnn:0≤ B*x/(Real.log x)^11:=by positivity
   linarith[show (1+1000*B)*x/(Real.log x)^11 =x/(Real.log x)^11+1000*(B*x/(Real.log x)^11) by ring,
    show 160*B*x/(Real.log x)^11=160*(B*x/(Real.log x)^11) by ring]
  rw[abs_le];exact ⟨by linarith,by linarith⟩
 obtain ⟨C_psi,hC_psi_pos,hpsi_big⟩:=hV;let K22:ℝ:=((22:ℕ).factorial:ℝ);let C_theta_big:ℝ:=C_psi+2*(2^22*K22);let C_theta_small:ℝ:=(Real.log 4+1)*2^10;refine ⟨max C_theta_big C_theta_small,lt_of_lt_of_le (by positivity:0< C_theta_big) (le_max_left _ _),?_⟩;intro x hx2;have hG:0< x:=by linarith
 have ho:0< Real.log x:=Real.log_pos (by linarith)
 by_cases hxe2:Real.exp 2≤ x
 ·
  have hO:2≤ Real.log x:=by
   have:=lL (eP 2) hxe2;simpa using this
  have hp:=hpsi_big x hxe2;have h18:=Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith:1≤ x);have h0b:2*Real.sqrt x*Real.log x ≤ 2*(2^22*K22)*x/(Real.log x)^10:=by
   have h22:=qU (show 0<(1/2:ℝ)*Real.log x by positivity) 22;have h09:Real.exp (-((1/2:ℝ)*Real.log x))=Real.sqrt x/x:=by
    have h0m:(0:ℝ)< x^((1/2:ℝ)):=Real.rpow_pos_of_pos hG _;have h07:x^((1/2:ℝ))*x^((1/2:ℝ))=x:=(by rw[← Real.rpow_add hG];norm_num);have h0a:x^((1/2:ℝ))/x=(x^((1/2:ℝ)))⁻¹:=(by field_simp[hG.ne',h0m.ne'];rw[sq];exact h07);rw[Real.sqrt_eq_rpow,show -((1/2:ℝ)*Real.log x)=Real.log x*(-(1/2:ℝ)) by ring,← Real.rpow_def_of_pos hG,Real.rpow_neg hG.le,h0a]
   rw[h09] at h22;have h0g:((1/2:ℝ)*Real.log x)^22=(Real.log x)^22/2^22:=by ring
   rw[h0g] at h22;have h0v:Real.sqrt x/x≤2^22*K22/(Real.log x)^22:=by
    calc Real.sqrt x/x≤ K22/((Real.log x)^22/2^22):=h22
      _=2^22*K22/(Real.log x)^22:=by ring
   have h1b:=mR h0v (show 0≤2*x*Real.log x by positivity);have h1c:Real.sqrt x/x*(2*x*Real.log x)=2*Real.sqrt x*Real.log x:=(by field_simp[hG.ne']);have h1d:2^22*K22/(Real.log x)^22*(2*x*Real.log x) ≤ 2*(2^22*K22)*x/(Real.log x)^10:=by
    have h1:2^22*K22/(Real.log x)^22*(2*x*Real.log x) =2*(2^22*K22)*x/(Real.log x)^21:=by
     have h0w:(Real.log x)^22=(Real.log x)^21*Real.log x:=by ring
     rw[h0w];field_simp[ho.ne']
    rw[h1];have h0n:(Real.log x)^10≤(Real.log x)^21:=pow_le_pow_right₀ (by linarith) (by norm_num);exact dL (by positivity) (by positivity) h0n
   linarith
  have h0r:C_psi*x/(Real.log x)^11≤ C_psi*x/(Real.log x)^10:=(by have h0o:(Real.log x)^10≤(Real.log x)^11:=pow_le_pow_right₀ (by linarith) (by norm_num);exact dL (by positivity) (by positivity) h0o);have h1e:|Chebyshev.theta x-x|≤|Chebyshev.psi x-x| + |Chebyshev.psi x-Chebyshev.theta x|:=by
   have h1:Chebyshev.theta x-x=(Chebyshev.psi x-x)-(Chebyshev.psi x-Chebyshev.theta x):=by ring
   rw[h1];exact abs_sub _ _
  calc |Chebyshev.theta x-x|
      ≤ C_psi*x/(Real.log x)^10+2*(2^22*K22)*x/(Real.log x)^10:=by linarith
    _=C_theta_big*x/(Real.log x)^10:=by simp only[C_theta_big];ring
    _≤ max C_theta_big C_theta_small*x/(Real.log x)^10:=by gcongr;exact le_max_left _ _
 ·
  push Not at hxe2
  have h02:Real.log x≤2:=(by have:=lL hG hxe2.le;simpa using this);have h0i:0≤ Chebyshev.theta x:=Chebyshev.theta_nonneg x;have h0j:Chebyshev.theta x≤ Real.log 4*x:=Chebyshev.theta_le_log4_mul_x hG.le;have h0x:|Chebyshev.theta x-x|≤(Real.log 4+1)*x:=by
   rw[abs_le];constructor
   · nlinarith[Real.log_pos (by norm_num:(1:ℝ)<4)]
   · linarith
  have h1f:(Real.log x)^10≤2^10:=pL ho.le h02 10
  calc |Chebyshev.theta x-x|
      ≤ (Real.log 4+1)*x:=h0x
    _=(Real.log 4+1)*(Real.log x)^10*x/(Real.log x)^10:=by field_simp[ho.ne']
    _≤ C_theta_small*x/(Real.log x)^10:=by simp only[C_theta_small];gcongr
    _≤ max C_theta_big C_theta_small*x/(Real.log x)^10:=by gcongr;exact le_max_right _ _
end P2
end Erdos1100H1Proof
end Erdos1100QuantPNT

section BVDirichletPerron
/- Adapted and modified from Whidden (7a1748306e026825ed6a5555516cc2f28989b2ac), PrimeNumberTheoremAnd, Robin1984 and openai/math (3344da59991ed94f9ba711217b29c1d760badfa6, BombieriVinogradov character blocks). Modified for the frozen H1 checker. Sources: kimihiro64/bombieri-vinogradov, kimihiro64/PrimeNumberTheoremAnd@0f15a38c619298b5cd786d39a84dd4bb8997324c, kimihiro64/Robin1984@bfa72aec0c25c8ee29cefe4449d778ff30412bee; openai/math. All four distribute the following Apache-2.0 license.
Authors: James Sundstrom
Authors: Matteo Cipollina
Authors: Michael Stoll
Authors: Robby Sneiderman
Authors: Stefan Kebekus, Matteo Cipollina
Copyright (c) 2024 James Sundstrom. All rights reserved.
Copyright (c) 2024 Michael Stoll. All rights reserved.
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Copyright (c) 2026. All rights reserved.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
 -/

section

section

open Complex Set Topology

open scoped Interval

variable {z w : ℂ} {c : ℝ}

namespace Rectangle

lemma symm : Rectangle z w = Rectangle w z := by
  simp [Rectangle, uIcc_comm]

end Rectangle

def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]

@[simp]
theorem preimage_equivRealProdCLM_reProdIm (s t : Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t :=
  rfl

@[simp]
theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R : Type*} {S : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M : Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e : M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  rfl

lemma mem_Rect {z w : ℂ} (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im) (p : ℂ) :
    p ∈ Rectangle z w ↔
      z.re ≤ p.re ∧ p.re ≤ w.re ∧ z.im ≤ p.im ∧ p.im ≤ w.im := by
  rw [Rectangle, uIcc_of_le zRe_lt_wRe, uIcc_of_le zIm_lt_wIm]
  exact and_assoc

theorem Set.left_not_mem_uIoo {a b : ℝ} : a ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))

theorem Set.right_not_mem_uIoo {a b : ℝ} : b ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))

theorem Set.ne_left_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)

theorem Set.ne_right_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)

lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩

lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩

lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]

lemma mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩

end

section

open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def HIntegral' (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    (1 / (2 * π * I)) • HIntegral f x₁ x₂ y

noncomputable def VIntegral' (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    (1 / (2 * π * I)) • VIntegral f x y₁ y₂

noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w

abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s

theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)

theorem RectangleIntegral_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa, by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa, by simp⟩
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp, by simpa⟩

theorem RectangleIntegral'_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleIntegral_congr h]

def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im

theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module

theorem ContinuousOn.rectangleBorder_integrable {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} (hf : ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩

theorem ContinuousOn.rectangleBorderIntegrable {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} (hf : ContinuousOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w :=
  ContinuousOn.rectangleBorder_integrable (hf.mono (rectangleBorder_subset_rectangle z w))

theorem ContinuousOn.rectangleBorderNoPIntegrable {F : Type*} [NormedAddCommGroup F] {f : ℂ → F}
    (hf : ContinuousOn f (Rectangle z w \ {p})) (pNotOnBorder : p ∉ RectangleBorder z w) :
    RectangleBorderIntegrable f z w := by
  refine ContinuousOn.rectangleBorder_integrable (hf.mono (Set.subset_sdiff.mpr ?_))
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

theorem HolomorphicOn.rectangleBorderIntegrable'
    (hf : HolomorphicOn f (Rectangle z w \ {p})) (hp : Rectangle z w ∈ nhds p) :
    RectangleBorderIntegrable f z w :=
  hf.continuousOn.rectangleBorderNoPIntegrable (not_mem_rectangleBorder_of_rectangle_mem_nhds hp)

theorem HolomorphicOn.rectangleBorderIntegrable (hf : HolomorphicOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w := hf.continuousOn.rectangleBorderIntegrable

theorem RectangleIntegral.const_smul (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral (fun s => c • f s) z w = c • RectangleIntegral f z w := by
  simp [RectangleIntegral, HIntegral, VIntegral, smul_add, smul_sub, smul_smul, mul_comm]

theorem RectangleIntegral.translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]

theorem RectangleIntegral.translate' (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', RectangleIntegral.translate]

lemma Complex.inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring

lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]

lemma continuous_self_div_sq_add_sq (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)

lemma integral_self_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)

lemma integral_const_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring

lemma integral_const_div_self_add_im (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]

lemma integral_const_div_re_add_self (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]

lemma ResidueTheoremAtOrigin' {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * π * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf

theorem ResidueTheoremInRectangle
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate', RectangleIntegral']
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]

lemma ResidueTheoremOnRectangleWithSimplePole {f g : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (gHolo : HolomorphicOn g (Rectangle z w))
    (principalPart : Set.EqOn (f - fun s ↦ A / (s - p)) g (Rectangle z w \ {p})) :
    RectangleIntegral' f z w = A := by
  have principalPart' : Set.EqOn f (g + (fun s ↦ A / (s - p))) (Rectangle z w \ {p}) :=
    fun s hs => by rw [Pi.add_apply, ← principalPart hs, Pi.sub_apply, sub_add_cancel]
  have : Set.EqOn f (g + (fun s ↦ A / (s - p))) (RectangleBorder z w) :=
    principalPart'.mono <| Set.subset_sdiff.mpr
      ⟨rectangleBorder_subset_rectangle z w,
        disjoint_singleton_right.mpr
          (not_mem_rectangleBorder_of_rectangle_mem_nhds pInRectInterior)⟩
  rw [RectangleIntegral'_congr this]
  have t1 : RectangleBorderIntegrable g z w :=
    gHolo.rectangleBorderIntegrable
  have t2 : HolomorphicOn (fun s ↦ A / (s - p)) (Rectangle z w \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by
          rw [sub_ne_zero]
          exact hx
    · rintro s ⟨_, hs⟩
      exact hs
  have t3 : RectangleBorderIntegrable (fun s ↦ A / (s - p)) z w :=
    HolomorphicOn.rectangleBorderIntegrable' t2 pInRectInterior
  rw [RectangleIntegral', RectangleBorderIntegrable.add t1 t3, smul_add]
  rw [gHolo.vanishesOnRectangle (by rfl), smul_zero, zero_add]
  exact ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm pInRectInterior

def HasSimplePolesOn (f : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∀ z ∈ s, (-1 : ℤ) ≤ meromorphicOrderAt f z

lemma HasSimplePolesOn.mono {f : ℂ → ℂ} {s t : Set ℂ}
    (h : HasSimplePolesOn f t) (hst : s ⊆ t) : HasSimplePolesOn f s := by
  intro z hz
  exact h z (hst hz)

noncomputable def residue (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  Filter.limUnder (nhdsWithin z₀ {z₀}ᶜ) (fun z ↦ (z - z₀) * f z)

end

section

open Filter Set Complex Real

open scoped Topology in
private theorem riemannZetaLogDerivResidueBigO :
    (-(deriv riemannZeta) / riemannZeta - fun z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
  have H := log_deriv_riemannZeta_add_inv_sub_bounded.neg_left
  apply H.congr_left
  intro z
  change -(deriv riemannZeta z / riemannZeta z + (z-1)⁻¹) = -deriv riemannZeta z / riemannZeta z - (z-1)⁻¹
  ring

lemma ShiftZeroBound :
    ∃ (C : ℝ), C ≥ 1 ∧
      ∀ (δ : ℝ), δ ∈ Ioo 0 1 →
        -((deriv riemannZeta) (1 + δ) / riemannZeta (1 + δ)).re ≤ 1 / δ + C := by
  have zetaAnalyticOnNhd : AnalyticOnNhd ℂ riemannZeta {(1 : ℂ)}ᶜ := DifferentiableOn.analyticOnNhd
    (fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt) isOpen_compl_singleton
  have oneAddContinuous : Continuous (fun x : ℝ => (1 + (x : ℂ))) :=
    Continuous.add continuous_const continuous_ofReal
  have ShiftZeroBoundNear :
      ∃ (C r : ℝ), r ∈ Ioo 0 1 ∧
        ∀ (δ : ℝ), δ ∈ Ioo 0 r →
          -((deriv riemannZeta) (1 + δ) / riemannZeta (1 + δ)).re ≤ 1 / δ + C := by
    obtain ⟨C, hC⟩ := riemannZetaLogDerivResidueBigO.bound
    rcases Metric.mem_nhdsWithin_iff.mp hC with ⟨ε, εpos, hε⟩
    refine ⟨C, min ε (1 / 2), ⟨?_, fun δ δrange => ?_⟩⟩
    · constructor
      · positivity
      · exact lt_of_le_of_lt (min_le_right ε (1 / 2)) (by norm_num)
    · have δin : ((1 : ℂ) + δ) ∈ Metric.ball 1 ε ∩ {1}ᶜ := by
        simp only [mem_inter_iff, Metric.mem_ball, dist_self_add_left, norm_real, norm_eq_abs,
          mem_compl_iff, mem_singleton_iff, add_eq_left, ofReal_eq_zero, abs_lt]
        exact ⟨⟨by linarith [δrange.1], by linarith [δrange.2, min_le_left ε (1 / 2)]⟩,
          by linarith [δrange.1]⟩
      have reBound := (Complex.re_le_norm _).trans (hε δin)
      simp only [Pi.sub_apply, Pi.div_apply, Pi.neg_apply, add_sub_cancel_left, sub_re, inv_re,
        ofReal_re, normSq_ofReal, div_self_mul_self', Pi.one_apply, norm_one, mul_one,
        tsub_le_iff_right] at reBound
      simp only [one_div, ← Complex.neg_re, ← neg_div, add_comm _ C, reBound]
  obtain ⟨C₀, r, rIn, boundNear⟩ := ShiftZeroBoundNear
  have ShiftZeroBoundCompact :
      ∃ (C : ℝ), ∀ (δ : ℝ), δ ∈ Icc r 1 →
        -((deriv riemannZeta) (1 + δ) / riemannZeta (1 + δ)).re ≤ 1 / δ + C := by
    simp only [← sub_le_iff_le_add', ← Complex.neg_re]
    refine ⟨_, fun δ hδ => le_csSup (IsCompact.bddAbove (isCompact_Icc.image_of_continuousOn ?_))
      (Set.mem_image_of_mem _ hδ)⟩
    refine ContinuousOn.add (Complex.continuous_re.comp_continuousOn
      (ContinuousOn.neg (ContinuousOn.div (ContinuousOn.comp zetaAnalyticOnNhd.deriv.continuousOn
        (by apply fun x hx => oneAddContinuous.continuousOn) ?_)
      (ContinuousOn.comp zetaAnalyticOnNhd.continuousOn
        (by apply fun x hx => oneAddContinuous.continuousOn) ?_)
      (fun x hx => riemannZeta_ne_zero_of_one_lt_re ?_)))) (ContinuousOn.neg
        (ContinuousOn.div continuousOn_const continuousOn_id ?_))
    · simp only [MapsTo, mem_Icc, mem_compl_iff, mem_singleton_iff, add_eq_left,
        ofReal_eq_zero, and_imp]
      exact fun x hx _ => by linarith [rIn.1, hx]
    · simp only [MapsTo, mem_Icc, mem_compl_iff, mem_singleton_iff, add_eq_left,
        ofReal_eq_zero, and_imp]
      exact fun x hx _ => by linarith [rIn.1, hx]
    · simp only [add_re, one_re, ofReal_re, lt_add_iff_pos_right]
      linarith [rIn.1, hx.1]
    · simp only [ne_eq]
      exact fun x hx => by linarith [rIn.1, hx.1]
  obtain ⟨C₁, boundCompact⟩ := ShiftZeroBoundCompact
  refine ⟨1 + max |C₀| |C₁|, ?_, fun δ δrange => ?_⟩
  · simp only [ge_iff_le, le_add_iff_nonneg_right, le_sup_iff, abs_nonneg, or_self]
  · by_cases δ_lt_r : δ < r
    · have δIn : δ ∈ Ioo 0 r := by simp only [mem_Ioo, δrange.1, δ_lt_r, and_self]
      apply le_trans (boundNear δ δIn)
      simp only [one_div, add_le_add_iff_left]
      linarith [le_abs_self C₀, le_max_left |C₀| |C₁|]
    · have δIn : δ ∈ Icc r 1 := by
        simp only [mem_Icc, δrange.2.le, ← not_lt, δ_lt_r, not_false_eq_true, and_self]
      apply le_trans (boundCompact δ δIn)
      simp only [one_div, add_le_add_iff_left]
      linarith [le_abs_self C₁, le_max_right |C₀| |C₁|]

end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def explicitFormulaIntegrand {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (x : Nat) (s : Complex) : Complex :=
  logDeriv chi.LFunction s * (-((x : Complex) ^ s / s))

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def perronStepWeight (y : Real) : Real :=
  if y < 1 then 0 else if y = 1 then 1 / 2 else 1

def perronKernelIntegrand (y : Real) (s : Complex) : Complex :=
  (y : Complex) ^ s / s

def truncatedPerronKernel (y c T : Real) : Complex :=
  VIntegral' (perronKernelIntegrand y) c (-T) T

@[simp] theorem perronStepWeight_one : perronStepWeight 1 = 1 / 2 := by
  simp [perronStepWeight]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem perronKernelIntegrand_eq_exp {y : Real} (hy : 0 < y) (s : Complex) :
    perronKernelIntegrand y s =
      Complex.exp ((Real.log y : Complex) * s) / s := by
  rw [perronKernelIntegrand,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')]
  rw [Complex.ofReal_log hy.le]

theorem holomorphicOn_perronKernelIntegrand {y : Real} (hy : 0 < y) :
    HolomorphicOn (perronKernelIntegrand y) {s : Complex | 0 < s.re} := by
  intro s hs
  have hsne : Ne s 0 := by
    intro hzero
    subst s
    simp at hs
  have hEq :
      perronKernelIntegrand y =
        fun z : Complex => Complex.exp ((Real.log y : Complex) * z) / z := by
    funext z
    exact perronKernelIntegrand_eq_exp hy z
  rw [hEq]
  fun_prop

theorem norm_perronKernelIntegrand {y : Real} (hy : 0 < y) (s : Complex) :
    norm (perronKernelIntegrand y s) = y ^ s.re / norm s := by
  rw [perronKernelIntegrand, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def twistedMangoldtSequence {N : Nat}
    (chi : DirichletCharacter Complex N) (n : Nat) : Complex :=
  chi n * (ArithmeticFunction.vonMangoldt n : Complex)

def explicitFormulaDirichletTerm {N : Nat}
    (chi : DirichletCharacter Complex N) (x n : Nat) (s : Complex) : Complex :=
  LSeries.term (twistedMangoldtSequence chi) s n *
    ((x : Complex) ^ s / s)

def explicitFormulaVerticalIntegral {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (x : Nat) (c T : Real) : Complex :=
  VIntegral' (explicitFormulaIntegrand chi x) c (-T) T

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def scalarPerronSeriesTerm {N : Nat}
    (chi : DirichletCharacter Complex N) (x : Nat) (c T : Real) (n : Nat) : Complex :=
  if n = 0 then 0 else
    twistedMangoldtSequence chi n *
      truncatedPerronKernel ((x : Real) / (n : Real)) c T

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem explicitFormulaDirichletTerm_eq_coeff_mul_perronKernel
    {N : Nat} (chi : DirichletCharacter Complex N) (x n : Nat)
    (s : Complex) (hn : Ne n 0) :
    explicitFormulaDirichletTerm chi x n s =
      twistedMangoldtSequence chi n *
        perronKernelIntegrand ((x : Real) / (n : Real)) s := by
  rw [explicitFormulaDirichletTerm, LSeries.term_def, if_neg hn,
    perronKernelIntegrand]
  rw [Complex.ofReal_div]
  rw [Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg x)
    (Nat.cast_nonneg n)]
  simp only [Complex.ofReal_natCast]
  ring

theorem VIntegral_explicitFormulaDirichletTerm_eq_scalarPerronSeriesTerm
    {N : Nat} (chi : DirichletCharacter Complex N) (x n : Nat)
    (c T : Real) :
    VIntegral' (explicitFormulaDirichletTerm chi x n) c (-T) T =
      scalarPerronSeriesTerm chi x c T n := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [scalarPerronSeriesTerm, explicitFormulaDirichletTerm,
      LSeries.term_def, VIntegral', VIntegral]
  case neg =>
    have hFunctions : (fun t : Real =>
        explicitFormulaDirichletTerm chi x n (c + t * Complex.I)) =
        fun t : Real => twistedMangoldtSequence chi n *
          perronKernelIntegrand ((x : Real) / (n : Real))
            (c + t * Complex.I) := by
      funext t
      exact explicitFormulaDirichletTerm_eq_coeff_mul_perronKernel chi x n
        (c + t * Complex.I) hn
    rw [scalarPerronSeriesTerm, if_neg hn]
    simp only [VIntegral', VIntegral, truncatedPerronKernel]
    rw [hFunctions, intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul]
    ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem neg_logDeriv_LFunction_eq_LSeries
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N) {s : Complex}
    (hs : 1 < s.re) :
    -logDeriv chi.LFunction s = LSeries (twistedMangoldtSequence chi) s := by
  have hSeries := DirichletCharacter.LSeries_twist_vonMangoldt_eq chi hs
  rw [logDeriv_apply,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries chi hs,
    DirichletCharacter.LFunction_eq_LSeries chi hs]
  have hSequence : twistedMangoldtSequence chi =
      (fun n : Nat => chi n) *
        (fun n : Nat => (ArithmeticFunction.vonMangoldt n : Complex)) := by
    funext n
    rfl
  rw [hSequence, <- neg_div]
  exact hSeries.symm

theorem explicitFormulaIntegrand_eq_tsum
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (s : Complex) (hs : 1 < s.re) :
    explicitFormulaIntegrand chi x s =
      tsum (fun n : Nat => explicitFormulaDirichletTerm chi x n s) := by
  rw [explicitFormulaIntegrand]
  rw [show logDeriv chi.LFunction s * (-((x : Complex) ^ s / s)) =
      (-logDeriv chi.LFunction s) * ((x : Complex) ^ s / s) by ring]
  rw [neg_logDeriv_LFunction_eq_LSeries chi hs]
  rw [LSeries]
  simp only [explicitFormulaDirichletTerm]
  rw [<- tsum_mul_right]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def perronSeriesFunction {N : Nat}
    (chi : DirichletCharacter Complex N) (x n : Nat) (c : Real) (t : Real) : Complex :=
  explicitFormulaDirichletTerm chi x n (c + t * Complex.I)

theorem perronSeriesFunction_continuous
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    (n : Nat) {c : Real} (hc : 1 < c) :
    Continuous (perronSeriesFunction chi x n c) := by
  by_cases hn : n = 0
  case pos =>
    subst n
    change Continuous (fun t : Real =>
      explicitFormulaDirichletTerm chi x 0 (c + t * Complex.I))
    simpa [explicitFormulaDirichletTerm, LSeries.term_def] using
      (continuous_const : Continuous (fun _ : Real => (0 : Complex)))
  case neg =>
    have hnC : Ne (n : Complex) 0 := by exact_mod_cast hn
    have hxC : Ne (x : Complex) 0 := by exact_mod_cast (Nat.ne_of_gt hx)
    have hsNe : forall t : Real, Ne ((c : Complex) + t * Complex.I) 0 := by
      intro t h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
        mul_one, sub_self, add_zero, Complex.zero_re] at hre
      linarith
    have hpath : Continuous (fun t : Real =>
        (c : Complex) + t * Complex.I) := by
      fun_prop
    have hnPow : Continuous (fun t : Real =>
        (n : Complex) ^ ((c : Complex) + t * Complex.I)) :=
      hpath.const_cpow (Or.inl hnC)
    have hxPow : Continuous (fun t : Real =>
        (x : Complex) ^ ((c : Complex) + t * Complex.I)) :=
      hpath.const_cpow (Or.inl hxC)
    change Continuous (fun t : Real =>
      explicitFormulaDirichletTerm chi x n (c + t * Complex.I))
    simp only [explicitFormulaDirichletTerm, LSeries.term_def, hn, if_false]
    exact (continuous_const.div hnPow (fun _ =>
        Complex.cpow_ne_zero_iff.mpr (Or.inl hnC))).mul
      (hxPow.div hpath hsNe)

def perronSeriesContinuousMap
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    (n : Nat) {c : Real} (hc : 1 < c) : C(Real, Complex) :=
  ContinuousMap.mk (perronSeriesFunction chi x n c)
    (perronSeriesFunction_continuous chi hx n hc)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Set

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_perronSeriesFunction_le
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    (n : Nat) {c : Real} (hc : 1 < c) (t : Real) :
    norm (perronSeriesFunction chi x n c t) <=
      ((x : Real) ^ c / c) *
        norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n) := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [perronSeriesFunction, explicitFormulaDirichletTerm,
      LSeries.term_def]
  case neg =>
    have hcPos : 0 < c := lt_trans zero_lt_one hc
    have hcNe : Ne c 0 := ne_of_gt hcPos
    have hReNe : Ne (((c : Complex) + t * Complex.I).re) 0 := by
      simpa using hcNe
    have hNormLower : c <= norm ((c : Complex) + t * Complex.I) := by
      calc
        c = abs (((c : Complex) + t * Complex.I).re) := by
          simp [abs_of_pos hcPos]
        _ <= norm ((c : Complex) + t * Complex.I) :=
          Complex.abs_re_le_norm _
    simp only [perronSeriesFunction, explicitFormulaDirichletTerm,
      LSeries.term_def, hn, if_false, norm_mul, norm_div]
    rw [Complex.norm_natCast_cpow_of_re_ne_zero n hReNe,
      Complex.norm_natCast_cpow_of_re_ne_zero x hReNe,
      Complex.norm_natCast_cpow_of_re_ne_zero n (by simpa using hcNe)]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero]
    have hNormPos : 0 < norm ((c : Complex) + t * Complex.I) :=
      lt_of_lt_of_le hcPos hNormLower
    have hxPowNonneg : 0 <= (x : Real) ^ c :=
      Real.rpow_nonneg (Nat.cast_nonneg x) c
    have hCoeffNonneg :
        0 <= norm (twistedMangoldtSequence chi n) / (n : Real) ^ c :=
      div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) c)
    calc
      norm (twistedMangoldtSequence chi n) / (n : Real) ^ c *
          ((x : Real) ^ c / norm ((c : Complex) + t * Complex.I)) <=
          norm (twistedMangoldtSequence chi n) / (n : Real) ^ c *
            ((x : Real) ^ c / c) := by
        gcongr
      _ = (x : Real) ^ c / c *
          (norm (twistedMangoldtSequence chi n) / (n : Real) ^ c) := by
        ring

theorem norm_restrict_perronSeriesContinuousMap_le
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    (n : Nat) {c T : Real} (hc : 1 < c) :
    norm ((perronSeriesContinuousMap chi hx n hc).restrict
      (TopologicalSpace.Compacts.mk (uIcc (-T) T) isCompact_uIcc)) <=
      ((x : Real) ^ c / c) *
        norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n) := by
  have hcPos : 0 < c := lt_trans zero_lt_one hc
  have hMajorantNonneg : 0 <=
      ((x : Real) ^ c / c) *
        norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n) :=
    mul_nonneg
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) c) (le_of_lt hcPos))
      (norm_nonneg _)
  apply (ContinuousMap.norm_le _ hMajorantNonneg).mpr
  intro t
  simpa [perronSeriesContinuousMap] using
    norm_perronSeriesFunction_le chi hx n hc t.1

theorem summable_norm_restrict_perronSeriesContinuousMap
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) :
    Summable (fun n : Nat =>
      norm ((perronSeriesContinuousMap chi hx n hc).restrict
        (TopologicalSpace.Compacts.mk (uIcc (-T) T) isCompact_uIcc))) := by
  have hSequence : twistedMangoldtSequence chi =
      (fun n : Nat => chi n) *
        (fun n : Nat => (ArithmeticFunction.vonMangoldt n : Complex)) := by
    funext n
    rfl
  have hLSeries : LSeriesSummable (twistedMangoldtSequence chi) (c : Complex) := by
    rw [hSequence]
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi (by simpa using hc)
  have hMajorant : Summable (fun n : Nat =>
      ((x : Real) ^ c / c) *
        norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n)) :=
    hLSeries.norm.mul_left ((x : Real) ^ c / c)
  apply Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _)
    (fun n => norm_restrict_perronSeriesContinuousMap_le chi hx n hc)
    hMajorant

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem tsum_intervalIntegral_perronSeriesFunction
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) :
    tsum (fun n : Nat => intervalIntegral
      (perronSeriesFunction chi x n c) (-T) T MeasureTheory.volume) =
      intervalIntegral (fun t : Real =>
        tsum (fun n : Nat => perronSeriesFunction chi x n c t))
        (-T) T MeasureTheory.volume := by
  exact intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
    (summable_norm_restrict_perronSeriesContinuousMap chi hx hc)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem explicitFormulaVerticalIntegral_eq_tsum_VIntegral
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) :
    explicitFormulaVerticalIntegral chi x c T =
      tsum (fun n : Nat =>
        VIntegral' (explicitFormulaDirichletTerm chi x n) c (-T) T) := by
  have hFunctions : (fun t : Real =>
      explicitFormulaIntegrand chi x (c + t * Complex.I)) =
      fun t : Real => tsum (fun n : Nat =>
        perronSeriesFunction chi x n c t) := by
    funext t
    apply explicitFormulaIntegrand_eq_tsum
    simpa using hc
  have hInterchange := tsum_intervalIntegral_perronSeriesFunction
    (T := T) chi hx hc
  simp only [explicitFormulaVerticalIntegral, VIntegral', VIntegral]
  rw [hFunctions]
  rw [<- hInterchange]
  rw [<- tsum_const_smul'' Complex.I]
  rw [<- tsum_const_smul'' (1 / (2 * Real.pi * Complex.I))]
  rfl

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem explicitFormulaVerticalIntegral_eq_tsum_scalarPerronSeriesTerm
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) :
    explicitFormulaVerticalIntegral chi x c T =
      tsum (scalarPerronSeriesTerm chi x c T) := by
  calc
    explicitFormulaVerticalIntegral chi x c T =
        tsum (fun n : Nat =>
          VIntegral' (explicitFormulaDirichletTerm chi x n) c (-T) T) :=
      explicitFormulaVerticalIntegral_eq_tsum_VIntegral chi hx hc
    _ = tsum (scalarPerronSeriesTerm chi x c T) := by
      apply tsum_congr
      intro n
      exact VIntegral_explicitFormulaDirichletTerm_eq_scalarPerronSeriesTerm
        chi x n c T

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.SiegelWalfisz

def scalarPerronStepTerm {N : Nat}
    (chi : DirichletCharacter Complex N) (x n : Nat) : Complex :=
  if n = 0 then 0 else
    twistedMangoldtSequence chi n *
      (perronStepWeight ((x : Real) / (n : Real)) : Complex)

def characterChebyshevHalfSum {N : Nat}
    (x : Nat) (chi : DirichletCharacter Complex N) : Complex :=
  (Finset.sum (Finset.Ico 1 x) (twistedMangoldtSequence chi)) +
    (1 / 2 : Complex) * twistedMangoldtSequence chi x

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def scalarPerronErrorTerm {N : Nat}
    (chi : DirichletCharacter Complex N) (x : Nat) (c T : Real) (n : Nat) : Complex :=
  scalarPerronSeriesTerm chi x c T n - scalarPerronStepTerm chi x n

def scalarPerronErrorMajorantTerm {N : Nat}
    (chi : DirichletCharacter Complex N) (x : Nat) (c T : Real) (n : Nat) : Real :=
  if n = 0 then 0 else
    norm (twistedMangoldtSequence chi n) *
      if (x : Real) / (n : Real) = 1 then c / (Real.pi * T)
      else ((x : Real) / (n : Real)) ^ c *
        min 1 (1 / (Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real)))))

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def sourcePerronErrorMajorantTerm (x : Nat) (c T : Real) (n : Nat) : Real :=
  if n = 0 then 0 else
    ArithmeticFunction.vonMangoldt n *
      if (x : Real) / (n : Real) = 1 then c / (Real.pi * T)
      else ((x : Real) / (n : Real)) ^ c *
        min 1 (1 / (Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real)))))

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_twistedMangoldtSequence_le_vonMangoldt
    {N : Nat} (chi : DirichletCharacter Complex N) (n : Nat) :
    norm (twistedMangoldtSequence chi n) <= ArithmeticFunction.vonMangoldt n := by
  unfold twistedMangoldtSequence
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
    (chi.norm_le_one n)

theorem scalarPerronErrorMajorantTerm_le_source
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 0 < c) (hT : 0 < T) (n : Nat) :
    scalarPerronErrorMajorantTerm chi x c T n <=
      sourcePerronErrorMajorantTerm x c T n := by
  by_cases hn : n = 0
  case pos =>
    simp [scalarPerronErrorMajorantTerm, sourcePerronErrorMajorantTerm, hn]
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hRatioPos : 0 < (x : Real) / (n : Real) :=
      div_pos (by exact_mod_cast hx) (by exact_mod_cast hnPos)
    by_cases hRatio : (x : Real) / (n : Real) = 1
    case pos =>
      simp only [scalarPerronErrorMajorantTerm,
        sourcePerronErrorMajorantTerm, hn, hRatio, if_false, if_true]
      apply mul_le_mul_of_nonneg_right
        (norm_twistedMangoldtSequence_le_vonMangoldt chi n)
      positivity
    case neg =>
      simp only [scalarPerronErrorMajorantTerm,
        sourcePerronErrorMajorantTerm, hn, hRatio, if_false]
      apply mul_le_mul_of_nonneg_right
        (norm_twistedMangoldtSequence_le_vonMangoldt chi n)
      have hReciprocal : 0 <= 1 / (Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real)))) := by
        positivity
      exact mul_nonneg (Real.rpow_nonneg hRatioPos.le c)
        (le_min zero_le_one hReciprocal)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def optimizedPerronLine (x : Nat) : Real :=
  1 + 1 / Real.log (x : Real)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem one_le_log_natCast {x : Nat} (hx : 2 < x) :
    (1 : Real) <= Real.log (x : Real) := by
  have hLogThree := Real.le_log_one_add_of_nonneg
    (x := (2 : Real)) (by norm_num)
  norm_num at hLogThree
  have hxThree : (3 : Real) <= (x : Real) := by exact_mod_cast hx
  exact hLogThree.trans (Real.log_le_log (by norm_num) hxThree)

theorem optimizedPerronLine_gt_one {x : Nat} (hx : 2 < x) :
    1 < optimizedPerronLine x := by
  have hLogPos : 0 < Real.log (x : Real) :=
    lt_of_lt_of_le zero_lt_one (one_le_log_natCast hx)
  have hInvPos : 0 < 1 / Real.log (x : Real) := by positivity
  unfold optimizedPerronLine
  linarith

theorem optimizedPerronLine_le_two {x : Nat} (hx : 2 < x) :
    optimizedPerronLine x <= 2 := by
  have hLog := one_le_log_natCast hx
  have hInv : 1 / Real.log (x : Real) <= 1 := by
    have h := one_div_le_one_div_of_le zero_lt_one hLog
    norm_num at h
    simpa only [one_div] using h
  unfold optimizedPerronLine
  linarith

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem rpow_optimizedPerronLine_eq {x : Nat} (hx : 2 < x) :
    (x : Real) ^ optimizedPerronLine x =
      (x : Real) * Real.exp 1 := by
  have hxPos : 0 < x := lt_trans zero_lt_two hx
  have hxReal : 0 < (x : Real) := by exact_mod_cast hxPos
  have hxNeOne : Ne (x : Real) 1 := by
    have hxThree : (3 : Real) <= (x : Real) := by exact_mod_cast hx
    linarith
  unfold optimizedPerronLine
  rw [Real.rpow_add hxReal, Real.rpow_one, one_div]
  rw [Real.rpow_inv_log hxReal hxNeOne]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def vonMangoldtLSeriesNormSum (c : Real) : Real :=
  tsum (fun n : Nat =>
    norm (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (c : Complex) n))

theorem LSeriesTerm_vonMangoldt_eq_ofReal
    {c : Real} (n : Nat) :
    LSeries.term
        (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
        (c : Complex) n =
      ((ArithmeticFunction.vonMangoldt n / (n : Real) ^ c : Real) : Complex) := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [LSeries.term_def]
  case neg =>
    rw [LSeries.term_def, if_neg hn]
    rw [Complex.ofReal_div]
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n) c]
    norm_cast

theorem re_LSeriesTerm_vonMangoldt_eq_norm
    {c : Real} (n : Nat) :
    (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (c : Complex) n).re =
    norm (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (c : Complex) n) := by
  rw [LSeriesTerm_vonMangoldt_eq_ofReal]
  rw [Complex.ofReal_re, Complex.norm_real]
  apply Eq.symm
  rw [Real.norm_of_nonneg]
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) c)

theorem norm_LSeriesTerm_vonMangoldt_eq
    {c : Real} (n : Nat) :
    norm (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (c : Complex) n) =
      ArithmeticFunction.vonMangoldt n / (n : Real) ^ c := by
  rw [LSeriesTerm_vonMangoldt_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg]
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) c)

theorem vonMangoldtLSeriesNormSum_eq_neg_logDeriv_re
    {c : Real} (hc : 1 < c) :
    vonMangoldtLSeriesNormSum c =
      (-deriv riemannZeta (c : Complex) / riemannZeta (c : Complex)).re := by
  have hSummable := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (c : Complex)) (by simpa using hc)
  have hSeries := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (s := (c : Complex)) (by simpa using hc)
  rw [LSeries] at hSeries
  have hReal := congrArg Complex.re hSeries
  rw [Complex.re_tsum hSummable] at hReal
  have hTerms : (fun n : Nat =>
      (LSeries.term
        (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
        (c : Complex) n).re) = fun n : Nat =>
      norm (LSeries.term
        (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
        (c : Complex) n) := by
    funext n
    exact re_LSeriesTerm_vonMangoldt_eq_norm n
  rw [hTerms] at hReal
  exact hReal

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem scalarPerronErrorMajorantTerm_le_summable
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 0 < c) (n : Nat) :
    scalarPerronErrorMajorantTerm chi x c T n <=
      (x : Real) ^ c *
          norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n) +
        if n = x then
          norm (twistedMangoldtSequence chi n) * (c / (Real.pi * T))
        else 0 := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [scalarPerronErrorMajorantTerm, LSeries.term_def,
      (Nat.ne_of_gt hx).symm]
  case neg =>
    have hnRealNe : Ne (n : Real) 0 := by exact_mod_cast hn
    by_cases hRatio : (x : Real) / (n : Real) = 1
    case pos =>
      have hxnReal : (x : Real) = (n : Real) :=
        (div_eq_one_iff_eq hnRealNe).mp hRatio
      have hxn : x = n := by exact_mod_cast hxnReal
      rw [scalarPerronErrorMajorantTerm, if_neg hn, if_pos hRatio,
        if_pos hxn.symm]
      exact le_add_of_nonneg_left (mul_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg x) c) (norm_nonneg _))
    case neg =>
      have hnx : Ne n x := by
        intro h
        subst n
        apply hRatio
        exact div_self (by exact_mod_cast (Nat.ne_of_gt hx))
      rw [scalarPerronErrorMajorantTerm, if_neg hn, if_neg hRatio,
        if_neg hnx]
      calc
        norm (twistedMangoldtSequence chi n) *
            (((x : Real) / (n : Real)) ^ c *
              min 1 (1 / (Real.pi * T *
                abs (Real.log ((x : Real) / (n : Real)))))) <=
            norm (twistedMangoldtSequence chi n) *
              (((x : Real) / (n : Real)) ^ c * 1) := by
          gcongr
          exact min_le_left _ _
        _ = (x : Real) ^ c *
            norm (LSeries.term (twistedMangoldtSequence chi)
              (c : Complex) n) := by
          rw [LSeries.term_def, if_neg hn, norm_div,
            Complex.norm_natCast_cpow_of_re_ne_zero n (by simpa using ne_of_gt hc),
            Real.div_rpow (Nat.cast_nonneg x) (Nat.cast_nonneg n) c]
          simp only [Complex.ofReal_re, mul_one]
          ring
        _ = (x : Real) ^ c *
              norm (LSeries.term (twistedMangoldtSequence chi)
                (c : Complex) n) + 0 := by
          ring

theorem scalarPerronErrorMajorantTerm_nonneg
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 0 < c) (hT : 0 < T) (n : Nat) :
    0 <= scalarPerronErrorMajorantTerm chi x c T n := by
  by_cases hn : n = 0
  case pos =>
    simp [scalarPerronErrorMajorantTerm, hn]
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hRatioPos : 0 < (x : Real) / (n : Real) :=
      div_pos (by exact_mod_cast hx) (by exact_mod_cast hnPos)
    by_cases hRatio : (x : Real) / (n : Real) = 1
    case pos =>
      rw [scalarPerronErrorMajorantTerm, if_neg hn, if_pos hRatio]
      positivity
    case neg =>
      rw [scalarPerronErrorMajorantTerm, if_neg hn, if_neg hRatio]
      have hReciprocal : 0 <= 1 / (Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real)))) := by
        positivity
      exact mul_nonneg (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hRatioPos.le c)
          (le_min zero_le_one hReciprocal))

theorem summable_scalarPerronErrorMajorantTerm
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (scalarPerronErrorMajorantTerm chi x c T) := by
  have hSequence : twistedMangoldtSequence chi =
      (fun n : Nat => chi n) *
        (fun n : Nat => (ArithmeticFunction.vonMangoldt n : Complex)) := by
    funext n
    rfl
  have hLSeries : LSeriesSummable (twistedMangoldtSequence chi) (c : Complex) := by
    rw [hSequence]
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi (by simpa using hc)
  have hBase : Summable (fun n : Nat =>
      (x : Real) ^ c *
        norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n)) :=
    hLSeries.norm.mul_left ((x : Real) ^ c)
  have hEndpoint : Summable (fun n : Nat =>
      if n = x then
        norm (twistedMangoldtSequence chi n) * (c / (Real.pi * T))
      else 0) := by
    have hFunction : (fun n : Nat =>
        if n = x then
          norm (twistedMangoldtSequence chi n) * (c / (Real.pi * T))
        else 0) = fun n : Nat =>
          if n = x then
            norm (twistedMangoldtSequence chi x) * (c / (Real.pi * T))
          else 0 := by
      funext n
      by_cases hnx : n = x
      case pos =>
        subst n
        rfl
      case neg =>
        simp [hnx]
    rw [hFunction]
    exact (hasSum_ite_eq x
      (norm (twistedMangoldtSequence chi x) * (c / (Real.pi * T)))).summable
  apply Summable.of_nonneg_of_le
    (fun n => scalarPerronErrorMajorantTerm_nonneg chi hx
      (lt_trans zero_lt_one hc) hT n)
    (fun n => scalarPerronErrorMajorantTerm_le_summable chi hx
      (lt_trans zero_lt_one hc) n)
    (hBase.add hEndpoint)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_twistedMangoldtSequence_one_eq (n : Nat) :
    norm (twistedMangoldtSequence (1 : DirichletCharacter Complex 1) n) =
      ArithmeticFunction.vonMangoldt n := by
  unfold twistedMangoldtSequence
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hOneFunction :
      ((fun m : Nat => (1 : DirichletCharacter Complex 1) m) : Nat -> Complex) = 1 :=
    DirichletCharacter.modOne_eq_one
  have hOneValue : (1 : DirichletCharacter Complex 1) n = 1 := by
    simpa using congrFun hOneFunction n
  rw [hOneValue, norm_one, one_mul]

theorem summable_sourcePerronErrorMajorantTerm
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (sourcePerronErrorMajorantTerm x c T) := by
  have hFunction : sourcePerronErrorMajorantTerm x c T =
      scalarPerronErrorMajorantTerm
        (1 : DirichletCharacter Complex 1) x c T := by
    funext n
    unfold sourcePerronErrorMajorantTerm
    unfold scalarPerronErrorMajorantTerm
    rw [norm_twistedMangoldtSequence_one_eq]
  rw [hFunction]
  exact summable_scalarPerronErrorMajorantTerm
    (1 : DirichletCharacter Complex 1) hx hc hT

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem perronStepWeight_natRatio_eq_one_of_lt
    {x n : Nat} (hn : 0 < n) (hnx : n < x) :
    perronStepWeight ((x : Real) / (n : Real)) = 1 := by
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hnxReal : (n : Real) < (x : Real) := by exact_mod_cast hnx
  have hRatio : 1 < (x : Real) / (n : Real) := by
    rw [one_lt_div hnReal]
    exact hnxReal
  simp [perronStepWeight, not_lt_of_ge hRatio.le, ne_of_gt hRatio]

theorem perronStepWeight_natRatio_eq_half
    {x : Nat} (hx : 0 < x) :
    perronStepWeight ((x : Real) / (x : Real)) = 1 / 2 := by
  have hxNe : Ne (x : Real) 0 := by exact_mod_cast (Nat.ne_of_gt hx)
  simp [hxNe, perronStepWeight]

theorem perronStepWeight_natRatio_eq_zero_of_lt
    {x n : Nat} (hn : 0 < n) (hxn : x < n) :
    perronStepWeight ((x : Real) / (n : Real)) = 0 := by
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hxnReal : (x : Real) < (n : Real) := by exact_mod_cast hxn
  have hRatio : (x : Real) / (n : Real) < 1 := by
    rw [div_lt_one hnReal]
    exact hxnReal
  simp [perronStepWeight, hRatio]

theorem scalarPerronStepTerm_eq_coeff_of_lt
    {N x n : Nat} (chi : DirichletCharacter Complex N)
    (hn : 0 < n) (hnx : n < x) :
    scalarPerronStepTerm chi x n = twistedMangoldtSequence chi n := by
  simp [scalarPerronStepTerm, Nat.ne_of_gt hn,
    perronStepWeight_natRatio_eq_one_of_lt hn hnx]

theorem scalarPerronStepTerm_eq_half
    {N x : Nat} (chi : DirichletCharacter Complex N) (hx : 0 < x) :
    scalarPerronStepTerm chi x x =
      (1 / 2 : Complex) * twistedMangoldtSequence chi x := by
  rw [scalarPerronStepTerm, if_neg (Nat.ne_of_gt hx),
    perronStepWeight_natRatio_eq_half hx]
  simpa using mul_comm (twistedMangoldtSequence chi x) (1 / 2 : Complex)

theorem scalarPerronStepTerm_eq_zero_of_lt
    {N x n : Nat} (chi : DirichletCharacter Complex N)
    (hn : 0 < n) (hxn : x < n) :
    scalarPerronStepTerm chi x n = 0 := by
  simp [scalarPerronStepTerm, Nat.ne_of_gt hn,
    perronStepWeight_natRatio_eq_zero_of_lt hn hxn]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.SiegelWalfisz

theorem summable_scalarPerronStepTerm
    {N x : Nat} (chi : DirichletCharacter Complex N) :
    Summable (scalarPerronStepTerm chi x) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc 1 x)
  intro n hnMem
  by_cases hnZero : n = 0
  case pos =>
    simp [scalarPerronStepTerm, hnZero]
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hnZero
    have hOne : 1 <= n := hnPos
    have hNotLe : Not (n <= x) := by
      intro hnx
      exact hnMem (by simp [hOne, hnx])
    exact scalarPerronStepTerm_eq_zero_of_lt chi hnPos
      (Nat.lt_of_not_ge hNotLe)

theorem tsum_scalarPerronStepTerm_eq_characterChebyshevHalfSum
    {N x : Nat} (chi : DirichletCharacter Complex N) (hx : 0 < x) :
    tsum (scalarPerronStepTerm chi x) = characterChebyshevHalfSum x chi := by
  have hTail : forall n : Nat, Not (Membership.mem (Finset.Icc 1 x) n) ->
      scalarPerronStepTerm chi x n = 0 := by
    intro n hnMem
    by_cases hnZero : n = 0
    case pos =>
      simp [scalarPerronStepTerm, hnZero]
    case neg =>
      have hnPos : 0 < n := Nat.pos_of_ne_zero hnZero
      have hOne : 1 <= n := hnPos
      have hNotLe : Not (n <= x) := by
        intro hnx
        exact hnMem (by simp [hOne, hnx])
      exact scalarPerronStepTerm_eq_zero_of_lt chi hnPos
        (Nat.lt_of_not_ge hNotLe)
  rw [tsum_eq_sum hTail]
  have hInterior :
      Finset.sum (Finset.Ico 1 x) (scalarPerronStepTerm chi x) =
        Finset.sum (Finset.Ico 1 x) (twistedMangoldtSequence chi) := by
    apply Finset.sum_congr rfl
    intro n hnMem
    have hnBounds := Finset.mem_Ico.mp hnMem
    exact scalarPerronStepTerm_eq_coeff_of_lt chi
      (lt_of_lt_of_le zero_lt_one hnBounds.1) hnBounds.2
  have hxMem : Membership.mem (Finset.Icc 1 x) x :=
    Finset.mem_Icc.mpr (And.intro hx (le_refl x))
  have hDecomp := Finset.sum_erase_add (Finset.Icc 1 x)
    (scalarPerronStepTerm chi x) hxMem
  rw [Finset.Icc_erase_right] at hDecomp
  rw [<- hDecomp]
  rw [scalarPerronStepTerm_eq_half chi hx]
  unfold characterChebyshevHalfSum
  rw [hInterior]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open MeasureTheory Set

namespace BombieriVinogradov.SiegelWalfisz

theorem integrableOn_rpow_Iic
    {y : Real} (hy1 : 1 < y) (c : Real) :
    IntegrableOn (fun x : Real => y ^ x) (Iic c) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  simpa [Real.rpow_def_of_pos hy] using
    integrableOn_exp_mul_Iic (Real.log_pos hy1) c

theorem integral_rpow_Iic
    {y : Real} (hy1 : 1 < y) (c : Real) :
    integral (volume.restrict (Iic c)) (fun x : Real => y ^ x) =
      y ^ c / abs (Real.log y) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  rw [show (fun x : Real => y ^ x) =
      fun x : Real => Real.exp (Real.log y * x) by
    funext x
    exact Real.rpow_def_of_pos hy x]
  rw [integral_exp_mul_Iic (Real.log_pos hy1)]
  rw [(Real.rpow_def_of_pos hy c).symm]
  rw [abs_of_pos (Real.log_pos hy1)]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter MeasureTheory Set Topology

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_perron_left_horizontal_le
    {y t x : Real} (hy : 0 < y) (ht : 0 < abs t) :
    norm (perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I)) <= y ^ x / abs t := by
  rw [norm_perronKernelIntegrand hy]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hLower : abs t <=
      norm ((x : Complex) + (t : Complex) * Complex.I) := by
    simpa using Complex.abs_im_le_norm
      ((x : Complex) + (t : Complex) * Complex.I)
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le x) ht hLower

theorem integrableOn_perron_horizontal_Iic
    {y c t : Real} (hy1 : 1 < y) (ht : 0 < abs t) :
    IntegrableOn
      (fun x : Real => perronKernelIntegrand y
        ((x : Complex) + (t : Complex) * Complex.I))
      (Iic c) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  have hDom : IntegrableOn (fun x : Real => y ^ x / abs t) (Iic c) :=
    (integrableOn_rpow_Iic hy1 c).div_const (abs t)
  apply hDom.mono'
  next =>
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Iic
    intro x _
    have hEq :
        (fun u : Real => perronKernelIntegrand y
          ((u : Complex) + (t : Complex) * Complex.I)) =
          fun u : Real =>
            Complex.exp
                ((Real.log y : Complex) *
                  ((u : Complex) + (t : Complex) * Complex.I)) /
              ((u : Complex) + (t : Complex) * Complex.I) := by
      funext u
      exact perronKernelIntegrand_eq_exp hy _
    rw [hEq]
    fun_prop (disch :=
      intro hzero
      have hImag := congrArg Complex.im hzero
      simp at hImag
      exact (ne_of_gt ht) (abs_eq_zero.mpr hImag))
  next =>
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
    exact norm_perron_left_horizontal_le hy ht

def leftHorizontalIntegral (y c t : Real) : Complex :=
  integral (volume.restrict (Iic c))
    (fun x : Real => perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I))

theorem tendsto_hIntegral'_left_atTop
    {y c t : Real} (hy1 : 1 < y) (ht : 0 < abs t) :
    Tendsto
      (fun R : Real => HIntegral' (perronKernelIntegrand y) (-R) c t)
      atTop
      (nhds
        ((1 / (2 * Real.pi * Complex.I) : Complex) *
          leftHorizontalIntegral y c t)) := by
  have hLimit := intervalIntegral_tendsto_integral_Iic
    (f := fun x : Real => perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I)) c
    (integrableOn_perron_horizontal_Iic hy1 ht)
    tendsto_neg_atTop_atBot
  simpa [HIntegral', HIntegral, leftHorizontalIntegral, smul_eq_mul] using
    hLimit.const_smul (1 / (2 * Real.pi * Complex.I) : Complex)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter MeasureTheory Set

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_integral_perron_horizontal_Iic_lt
    {y c t : Real} (hy1 : 1 < y) (hc : 0 < c) (ht : 0 < abs t) :
    norm
        (integral (volume.restrict (Iic c))
          (fun x : Real => perronKernelIntegrand y
            ((x : Complex) + (t : Complex) * Complex.I))) <
      y ^ c / (abs t * abs (Real.log y)) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  let mu := volume.restrict (Iic c)
  let f : Real -> Real := fun x =>
    norm (perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I))
  let g : Real -> Real := fun x => y ^ x / abs t
  have hf : Integrable f mu := by
    dsimp [f, mu]
    exact (integrableOn_perron_horizontal_Iic hy1 ht).norm
  have hg : Integrable g mu := by
    dsimp [g, mu]
    exact (integrableOn_rpow_Iic hy1 c).div_const (abs t)
  have hfg : Filter.Eventually (fun x => f x <= g x) (ae mu) :=
    Eventually.of_forall fun x => by
      exact norm_perron_left_horizontal_le hy ht
  have hdInt : Integrable (g - f) mu := hg.sub hf
  have hdNonneg : Filter.Eventually (fun x => 0 <= (g - f) x) (ae mu) :=
    hfg.mono fun x hx => by
      simpa only [Pi.sub_apply, sub_nonneg] using hx
  have hSmallSubset : Set.Ioc (-2 : Real) (-1) <= Set.Iic c := by
    intro x hx
    change x <= c
    linarith [hx.2]
  have hSmallSupport :
      Set.Ioc (-2 : Real) (-1) <= Function.support (g - f) := by
    intro x hx
    change Ne ((g - f) x) 0
    apply ne_of_gt
    rw [Pi.sub_apply, sub_pos]
    dsimp [f, g]
    rw [norm_perronKernelIntegrand hy]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero]
    have hx0 : Ne x 0 := by linarith [hx.2]
    have hDenom : abs t <
        norm ((x : Complex) + (t : Complex) * Complex.I) := by
      have hStrict := (Complex.abs_im_lt_norm).2 (by
        simpa using hx0 :
          Ne (((x : Complex) + (t : Complex) * Complex.I).re) 0)
      simpa using hStrict
    exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos hy x) ht hDenom
  have hSmallMeasure : 0 < mu (Set.Ioc (-2 : Real) (-1)) := by
    dsimp [mu]
    rw [Measure.restrict_apply measurableSet_Ioc]
    rw [Set.inter_eq_left.mpr hSmallSubset]
    norm_num [Real.volume_Ioc]
  have hSupportMeasure : 0 < mu (Function.support (g - f)) :=
    hSmallMeasure.trans_le (measure_mono hSmallSupport)
  have hdPos : 0 < integral mu (g - f) :=
    (integral_pos_iff_support_of_nonneg_ae hdNonneg hdInt).2 hSupportMeasure
  change 0 < integral mu (fun x => g x - f x) at hdPos
  rw [integral_sub hg hf] at hdPos
  have hStrictIntegral : integral mu f < integral mu g := by linarith
  calc
    norm
        (integral (volume.restrict (Iic c))
          (fun x : Real => perronKernelIntegrand y
            ((x : Complex) + (t : Complex) * Complex.I))) <=
        integral mu f := by
      dsimp [mu, f]
      exact norm_integral_le_integral_norm _
    _ < integral mu g := hStrictIntegral
    _ = (1 / abs t) *
        integral (volume.restrict (Iic c)) (fun x : Real => y ^ x) := by
      dsimp [mu, g]
      rw [show (fun x : Real => y ^ x / abs t) =
          fun x : Real => (1 / abs t) * y ^ x by
        funext x
        ring]
      rw [integral_const_mul]
    _ = y ^ c / (abs t * abs (Real.log y)) := by
      rw [integral_rpow_Iic hy1]
      ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def perronKernelRemainder (y : Real) (s : Complex) : Complex :=
  dslope (fun z : Complex =>
    Complex.exp ((Real.log y : Complex) * z)) 0 s

theorem differentiableAt_perronKernelRemainder
    (y : Real) (s : Complex) :
    DifferentiableAt Complex (perronKernelRemainder y) s := by
  let h : Complex -> Complex := fun z =>
    Complex.exp ((Real.log y : Complex) * z)
  by_cases hs : s = 0
  next =>
    subst s
    have hh : AnalyticAt Complex h 0 := by
      dsimp [h]
      fun_prop
    choose p hp using hh
    exact hp.has_fpower_series_dslope_fslope.differentiableAt
  next =>
    change DifferentiableAt Complex (dslope h 0) s
    exact (differentiableAt_dslope_of_ne hs).2 (by
      dsimp [h]
      fun_prop)

theorem perronKernelIntegrand_sub_pole_eq_remainder
    {y : Real} (hy : 0 < y) :
    Set.EqOn
      (perronKernelIntegrand y - fun s : Complex => 1 / (s - 0))
      (perronKernelRemainder y) (Set.compl ({0} : Set Complex)) := by
  intro s hs
  have hs0 : Ne s 0 := by
    intro h
    apply hs
    simp [h]
  rw [Pi.sub_apply, perronKernelIntegrand_eq_exp hy]
  rw [perronKernelRemainder, dslope_of_ne _ hs0]
  simp only [slope, sub_zero, Complex.exp_zero, mul_zero, one_div]
  simp only [vsub_eq_sub, smul_eq_mul]
  ring

theorem rectangleIntegral'_perron_eq_one
    {y : Real} (hy : 0 < y) {z w : Complex}
    (hRe : z.re <= w.re) (hIm : z.im <= w.im)
    (hZero : Membership.mem (nhds (0 : Complex)) (Complex.Rectangle z w)) :
    RectangleIntegral' (perronKernelIntegrand y) z w = 1 := by
  apply ResidueTheoremOnRectangleWithSimplePole hRe hIm hZero
    (g := perronKernelRemainder y)
  next =>
    intro s _
    exact (differentiableAt_perronKernelRemainder y s).differentiableWithinAt
  next =>
    exact (perronKernelIntegrand_sub_pole_eq_remainder hy).mono
      (Set.sdiff_subset_compl _ _)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem truncatedPerronKernel_sub_one_eq_left_rectangle_terms
    {y c T R : Real} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T)
    (hR : 0 < R) :
    truncatedPerronKernel y c T - 1 =
      -HIntegral' (perronKernelIntegrand y) (-R) c (-T) +
        HIntegral' (perronKernelIntegrand y) (-R) c T +
          VIntegral' (perronKernelIntegrand y) (-R) (-T) T := by
  let z : Complex := ((-R : Real) : Complex) -
    Complex.I * (T : Complex)
  let w : Complex := (c : Complex) + Complex.I * (T : Complex)
  have hIm : z.im <= w.im := by
    dsimp [z, w]
    simp
    linarith
  have hRe : z.re <= w.re := by
    dsimp [z, w]
    simp
    linarith
  have hZero : Membership.mem (nhds (0 : Complex)) (Complex.Rectangle z w) := by
    rw [rectangle_mem_nhds_iff]
    simp only [Complex.mem_reProdIm, z, w, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.add_re,
      add_zero, Complex.sub_im, Complex.mul_im, one_mul, zero_add,
      zero_sub, Complex.add_im, Complex.zero_re, Complex.zero_im]
    rw [Set.uIoo_of_lt (by linarith), Set.uIoo_of_lt (by linarith)]
    exact And.intro (And.intro (by linarith) hc)
      (And.intro (by linarith) hT)
  have hResidue := rectangleIntegral'_perron_eq_one hy hRe hIm hZero
  simp only [z, w, RectangleIntegral', RectangleIntegral, smul_eq_mul,
    Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self,
    sub_zero, Complex.add_re, add_zero, Complex.sub_im, Complex.mul_im,
    one_mul, zero_add, zero_sub, Complex.add_im] at hResidue
  simp only [truncatedPerronKernel, HIntegral', VIntegral', smul_eq_mul]
  linear_combination hResidue

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter Topology

namespace BombieriVinogradov.SiegelWalfisz

private lemma norm_perron_left_vertical_integrand_le_bv420
    {y R t : Real} (hy : 0 < y) (hR : 0 < R) :
    norm (perronKernelIntegrand y
      (((-R : Real) : Complex) + (t : Complex) * Complex.I)) <=
      y ^ (-R) / R := by
  rw [norm_perronKernelIntegrand hy]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hLower : R <=
      norm (((-R : Real) : Complex) + (t : Complex) * Complex.I) := by
    have hAbs := Complex.abs_re_le_norm
      (((-R : Real) : Complex) + (t : Complex) * Complex.I)
    simpa [abs_of_pos hR] using hAbs
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le (-R)) hR hLower

theorem norm_vIntegral'_perron_left_le
    {y R T : Real} (hy : 0 < y) (hR : 0 < R) (hT : 0 <= T) :
    norm (VIntegral' (perronKernelIntegrand y) (-R) (-T) T) <=
      (T / Real.pi) * (y ^ (-R) / R) := by
  rw [VIntegral', norm_smul]
  have hRaw :
      norm (VIntegral (perronKernelIntegrand y) (-R) (-T) T) <=
        2 * T * (y ^ (-R) / R) := by
    rw [VIntegral, norm_smul]
    simp only [Complex.norm_I, one_mul]
    have hIntegral := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -T) (b := T)
      (f := fun t : Real => perronKernelIntegrand y
        (((-R : Real) : Complex) + (t : Complex) * Complex.I))
      (C := y ^ (-R) / R)
      (fun t _ => norm_perron_left_vertical_integrand_le_bv420 hy hR)
    calc
      norm
          (intervalIntegral
            (fun t : Real => perronKernelIntegrand y
              (((-R : Real) : Complex) + (t : Complex) * Complex.I))
            (-T) T MeasureTheory.volume) <=
          (y ^ (-R) / R) * abs (T - -T) := hIntegral
      _ = 2 * T * (y ^ (-R) / R) := by
        rw [abs_of_nonneg (by linarith)]
        ring
  calc
    norm (1 / (2 * (Real.pi : Complex) * Complex.I)) *
        norm (VIntegral (perronKernelIntegrand y) (-R) (-T) T) <=
        norm (1 / (2 * (Real.pi : Complex) * Complex.I)) *
          (2 * T * (y ^ (-R) / R)) := by
      gcongr
    _ = (T / Real.pi) * (y ^ (-R) / R) := by
      rw [norm_div, norm_one, norm_mul, norm_mul]
      simp [Complex.norm_I, abs_of_pos Real.pi_pos]
      field_simp [ne_of_gt Real.pi_pos]

theorem tendsto_vIntegral'_perron_left_atTop
    {y T : Real} (hy1 : 1 < y) (hT : 0 <= T) :
    Tendsto (fun R : Real =>
      VIntegral' (perronKernelIntegrand y) (-R) (-T) T) atTop (nhds 0) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hY : Tendsto (fun R : Real => y ^ (-R)) atTop (nhds 0) :=
    (tendsto_rpow_atBot_of_base_gt_one y hy1).comp tendsto_neg_atTop_atBot
  have hInv : Tendsto (fun R : Real => Inv.inv R) atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hMajorant :
      Tendsto (fun R : Real => (T / Real.pi) * (y ^ (-R) / R))
        atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (hY.mul hInv).const_mul (T / Real.pi)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hMajorant
  filter_upwards [eventually_gt_atTop (0 : Real)] with R hR
  exact norm_vIntegral'_perron_left_le hy hR hT

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter Topology

namespace BombieriVinogradov.SiegelWalfisz

theorem truncatedPerronKernel_sub_one_eq_leftHorizontalIntegrals
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    truncatedPerronKernel y c T - 1 =
      -(1 / (2 * Real.pi * Complex.I) : Complex) *
          leftHorizontalIntegral y c (-T) +
        (1 / (2 * Real.pi * Complex.I) : Complex) *
          leftHorizontalIntegral y c T := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  have hMinusAbs : 0 < abs (-T) :=
    abs_pos.mpr (neg_ne_zero.mpr hT.ne')
  have hPlusAbs : 0 < abs T := abs_pos.mpr hT.ne'
  have hBottom := tendsto_hIntegral'_left_atTop
    (c := c) hy1 hMinusAbs
  have hTop := tendsto_hIntegral'_left_atTop
    (c := c) hy1 hPlusAbs
  have hLeft := tendsto_vIntegral'_perron_left_atTop hy1 hT.le
  have hCombined := (hBottom.neg.add hTop).add hLeft
  have hFinite : Filter.Eventually
      (fun R : Real => truncatedPerronKernel y c T - 1 =
        -HIntegral' (perronKernelIntegrand y) (-R) c (-T) +
          HIntegral' (perronKernelIntegrand y) (-R) c T +
            VIntegral' (perronKernelIntegrand y) (-R) (-T) T) atTop := by
    filter_upwards [eventually_gt_atTop (0 : Real)] with R hR
    exact truncatedPerronKernel_sub_one_eq_left_rectangle_terms hy hc hT hR
  have hConst : Tendsto
      (fun _ : Real => truncatedPerronKernel y c T - 1) atTop
      (nhds
        (-(1 / (2 * Real.pi * Complex.I) : Complex) *
            leftHorizontalIntegral y c (-T) +
          (1 / (2 * Real.pi * Complex.I) : Complex) *
            leftHorizontalIntegral y c T)) := by
    have hCombined' : Tendsto
        (fun R : Real =>
          -HIntegral' (perronKernelIntegrand y) (-R) c (-T) +
            HIntegral' (perronKernelIntegrand y) (-R) c T +
              VIntegral' (perronKernelIntegrand y) (-R) (-T) T)
        atTop
        (nhds
          (-(1 / (2 * Real.pi * Complex.I) : Complex) *
              leftHorizontalIntegral y c (-T) +
            (1 / (2 * Real.pi * Complex.I) : Complex) *
              leftHorizontalIntegral y c T)) := by
      simpa using hCombined
    apply hCombined'.congr'
    filter_upwards [hFinite] with R hR
    exact hR.symm
  exact tendsto_nhds_unique tendsto_const_nhds hConst

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedPerronKernel_sub_one_lt_log_bound
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T - 1) <
      y ^ c / (Real.pi * T * abs (Real.log y)) := by
  let a : Complex := 1 / (2 * Real.pi * Complex.I)
  let B : Real := y ^ c / (T * abs (Real.log y))
  have hMinusAbs : 0 < abs (-T) :=
    abs_pos.mpr (neg_ne_zero.mpr hT.ne')
  have hPlusAbs : 0 < abs T := abs_pos.mpr hT.ne'
  have hMinus : norm (leftHorizontalIntegral y c (-T)) < B := by
    simpa [B, leftHorizontalIntegral, abs_of_pos hT] using
      (norm_integral_perron_horizontal_Iic_lt hy1 hc hMinusAbs)
  have hPlus : norm (leftHorizontalIntegral y c T) < B := by
    simpa [B, leftHorizontalIntegral, abs_of_pos hT] using
      (norm_integral_perron_horizontal_Iic_lt hy1 hc hPlusAbs)
  have hCoeff : norm a = 1 / (2 * Real.pi) := by
    dsimp [a]
    rw [norm_div, norm_one, norm_mul, norm_mul]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  have hCoeffPos : 0 < norm a := by
    rw [hCoeff]
    positivity
  rw [truncatedPerronKernel_sub_one_eq_leftHorizontalIntegrals hy1 hc hT]
  change norm
      (-a * leftHorizontalIntegral y c (-T) +
        a * leftHorizontalIntegral y c T) < _
  calc
    norm
        (-a * leftHorizontalIntegral y c (-T) +
          a * leftHorizontalIntegral y c T) <=
        norm (-a * leftHorizontalIntegral y c (-T)) +
          norm (a * leftHorizontalIntegral y c T) := norm_add_le _ _
    _ = norm a * norm (leftHorizontalIntegral y c (-T)) +
          norm a * norm (leftHorizontalIntegral y c T) := by
      rw [norm_mul, norm_mul, norm_neg]
    _ < norm a * B + norm a * B := by
      exact add_lt_add (mul_lt_mul_of_pos_left hMinus hCoeffPos)
        (mul_lt_mul_of_pos_left hPlus hCoeffPos)
    _ = y ^ c / (Real.pi * T * abs (Real.log y)) := by
      rw [hCoeff]
      dsimp [B]
      field_simp [ne_of_gt Real.pi_pos]
      ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem circleIntegral_perronKernelIntegrand_eq
    {y R : Real} (hy : 0 < y) (hR : 0 < R) :
    circleIntegral (perronKernelIntegrand y) 0 R =
      2 * Real.pi * Complex.I := by
  let h : Complex -> Complex := fun z =>
    Complex.exp ((Real.log y : Complex) * z)
  have hd : DifferentiableOn Complex h (Metric.closedBall 0 R) := by
    intro z _
    dsimp [h]
    fun_prop
  have hw : Metric.ball (0 : Complex) R 0 := Metric.mem_ball_self hR
  have hC := hd.circleIntegral_sub_inv_smul hw
  have hEq : perronKernelIntegrand y =
      fun z : Complex => Inv.inv (z - 0) * h z := by
    funext z
    rw [perronKernelIntegrand_eq_exp hy]
    dsimp [h]
    simp [div_eq_mul_inv, mul_comm]
  rw [hEq]
  simpa [smul_eq_mul, h] using hC

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def perronRightArcRadius (c T : Real) : Real := Real.sqrt (c ^ 2 + T ^ 2)

def perronRightArcAngle (c T : Real) : Real := Real.arctan (T / c)

def perronRightArc (c T theta : Real) : Complex :=
  circleMap 0 (perronRightArcRadius c T) theta

private lemma sqrt_one_add_div_sq_bv424
    {c T : Real} (hc : 0 < c) :
    Real.sqrt (1 + (T / c) ^ 2) = perronRightArcRadius c T / c := by
  rw [show 1 + (T / c) ^ 2 = (c ^ 2 + T ^ 2) / c ^ 2 by
    field_simp]
  rw [Real.sqrt_div (by positivity)]
  rw [Real.sqrt_sq_eq_abs, abs_of_pos hc]
  rfl

theorem perronRightArc_angle
    {c T : Real} (hc : 0 < c) :
    perronRightArc c T (perronRightArcAngle c T) =
      (c : Complex) + (T : Complex) * Complex.I := by
  have hRoot := sqrt_one_add_div_sq_bv424 (T := T) hc
  apply Complex.ext
  next =>
    simp only [perronRightArc, circleMap_zero_re, perronRightArcAngle,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [Real.cos_arctan, hRoot]
    field_simp [ne_of_gt (show 0 < perronRightArcRadius c T by
      dsimp [perronRightArcRadius]
      positivity)]
  next =>
    simp only [perronRightArc, circleMap_zero_im, perronRightArcAngle,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero]
    rw [Real.sin_arctan, hRoot]
    field_simp [ne_of_gt (show 0 < perronRightArcRadius c T by
      dsimp [perronRightArcRadius]
      positivity)]
    ring

theorem perronRightArc_neg_angle
    {c T : Real} (hc : 0 < c) :
    perronRightArc c T (-perronRightArcAngle c T) =
      (c : Complex) - (T : Complex) * Complex.I := by
  have hPlus := perronRightArc_angle (T := T) hc
  apply Complex.ext
  next =>
    simp only [perronRightArc, circleMap_zero_re, Complex.sub_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self]
    rw [Real.cos_neg]
    simpa [perronRightArc, circleMap_zero_re] using congrArg Complex.re hPlus
  next =>
    simp only [perronRightArc, circleMap_zero_im, Complex.sub_im,
      Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.ofReal_re, Complex.I_re, mul_zero, zero_sub]
    rw [Real.sin_neg]
    have hIm : perronRightArcRadius c T *
        Real.sin (perronRightArcAngle c T) = T := by
      simpa [perronRightArc, circleMap_zero_im] using congrArg Complex.im hPlus
    nlinarith

theorem perronRightArc_re_ge
    {c T theta : Real} (hc : 0 < c) (hT : 0 < T)
    (htheta : Set.uIcc (-perronRightArcAngle c T)
      (perronRightArcAngle c T) theta) :
    c <= (perronRightArc c T theta).re := by
  have hAnglePos : 0 < perronRightArcAngle c T := by
    rw [perronRightArcAngle]
    exact Real.arctan_pos.mpr (div_pos hT hc)
  have hThetaBounds :
      And (-perronRightArcAngle c T <= theta)
        (theta <= perronRightArcAngle c T) := by
    rw [Set.uIcc_of_le (by linarith :
      -perronRightArcAngle c T <= perronRightArcAngle c T)] at htheta
    change And (-perronRightArcAngle c T <= theta)
      (theta <= perronRightArcAngle c T) at htheta
    exact htheta
  have hAbs : abs theta <= perronRightArcAngle c T :=
    abs_le.mpr hThetaBounds
  have hAnglePi : perronRightArcAngle c T <= Real.pi :=
    (Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])
  have hCos :
      Real.cos (perronRightArcAngle c T) <= Real.cos theta := by
    have hCosAbs := Real.cos_le_cos_of_nonneg_of_le_pi
      (abs_nonneg theta) hAnglePi hAbs
    simpa using hCosAbs
  have hRadius : 0 <= perronRightArcRadius c T := by
    dsimp [perronRightArcRadius]
    positivity
  have hEndpointRe :
      perronRightArcRadius c T * Real.cos (perronRightArcAngle c T) = c := by
    simpa [perronRightArc, circleMap_zero_re] using
      congrArg Complex.re (perronRightArc_angle (T := T) hc)
  have hMul := mul_le_mul_of_nonneg_left hCos hRadius
  simpa [perronRightArc, circleMap_zero_re, hEndpointRe] using hMul

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def perronLeftArc (c T theta : Real) : Complex :=
  circleMap 0 (perronRightArcRadius c T) theta

theorem perronLeftArc_re_le
    {c T theta : Real} (hc : 0 < c) (hT : 0 < T)
    (htheta : Set.uIcc (perronRightArcAngle c T)
      (2 * Real.pi - perronRightArcAngle c T) theta) :
    (perronLeftArc c T theta).re <= c := by
  have hAnglePos : 0 < perronRightArcAngle c T := by
    rw [perronRightArcAngle]
    exact Real.arctan_pos.mpr (div_pos hT hc)
  have hAngleLt : perronRightArcAngle c T < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hOrdered : perronRightArcAngle c T <=
      2 * Real.pi - perronRightArcAngle c T := by
    linarith [Real.pi_pos]
  have hBounds :
      And (perronRightArcAngle c T <= theta)
        (theta <= 2 * Real.pi - perronRightArcAngle c T) := by
    rw [Set.uIcc_of_le hOrdered] at htheta
    exact htheta
  have hCos : Real.cos theta <= Real.cos (perronRightArcAngle c T) := by
    rcases le_total theta Real.pi with hThetaPi | hPiTheta
    next =>
      exact Real.cos_le_cos_of_nonneg_of_le_pi hAnglePos.le hThetaPi hBounds.1
    next =>
      have hPhiNonneg : 0 <= 2 * Real.pi - theta := by
        linarith [hBounds.2, hAnglePos]
      have hPhiPi : 2 * Real.pi - theta <= Real.pi := by linarith
      have hAnglePhi : perronRightArcAngle c T <=
          2 * Real.pi - theta := by linarith
      have hCosPhi := Real.cos_le_cos_of_nonneg_of_le_pi
        hAnglePos.le hPhiPi hAnglePhi
      simpa [Real.cos_two_pi_sub] using hCosPhi
  have hRadius : 0 <= perronRightArcRadius c T := by
    dsimp [perronRightArcRadius]
    positivity
  have hEndpointRe :
      perronRightArcRadius c T * Real.cos (perronRightArcAngle c T) = c := by
    simpa [perronRightArc, circleMap_zero_re] using
      congrArg Complex.re (perronRightArc_angle (T := T) hc)
  have hMul := mul_le_mul_of_nonneg_left hCos hRadius
  simpa [perronLeftArc, circleMap_zero_re, hEndpointRe] using hMul

theorem perronLeftArc_length_lt_two_pi
    {c T : Real} (hc : 0 < c) (hT : 0 < T) :
    (2 * Real.pi - perronRightArcAngle c T) -
        perronRightArcAngle c T < 2 * Real.pi := by
  have hAnglePos : 0 < perronRightArcAngle c T := by
    rw [perronRightArcAngle]
    exact Real.arctan_pos.mpr (div_pos hT hc)
  linarith

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def perronRightArcIntegral (y c T : Real) : Complex :=
  intervalIntegral
    (fun theta : Real =>
      (perronRightArc c T theta * Complex.I) *
        perronKernelIntegrand y (perronRightArc c T theta))
    (-perronRightArcAngle c T) (perronRightArcAngle c T)
    MeasureTheory.volume

private lemma continuous_perron_vertical_derivative_bv426
    {y c : Real} (hy : 0 < y) (hc : 0 < c) :
    Continuous
      (fun t : Real =>
        Complex.I * perronKernelIntegrand y
          ((c : Complex) + (t : Complex) * Complex.I)) := by
  have hEq :
      (fun t : Real =>
        Complex.I * perronKernelIntegrand y
          ((c : Complex) + (t : Complex) * Complex.I)) =
        fun t : Real => Complex.I *
          (Complex.exp
              ((Real.log y : Complex) *
                ((c : Complex) + (t : Complex) * Complex.I)) /
            ((c : Complex) + (t : Complex) * Complex.I)) := by
    funext t
    rw [perronKernelIntegrand_eq_exp hy]
  rw [hEq]
  fun_prop (disch :=
    intro t hzero
    have hReal := congrArg Complex.re hzero
    simp at hReal
    exact hc.ne' hReal)

private lemma continuous_perron_arc_derivative_bv426
    {y c T : Real} (hy : 0 < y) (hc : 0 < c) :
    Continuous
      (fun theta : Real =>
        (perronRightArc c T theta * Complex.I) *
          perronKernelIntegrand y (perronRightArc c T theta)) := by
  have hRadius : Ne (perronRightArcRadius c T) 0 := by
    apply ne_of_gt
    dsimp [perronRightArcRadius]
    positivity
  have hEq :
      (fun theta : Real =>
        (perronRightArc c T theta * Complex.I) *
          perronKernelIntegrand y (perronRightArc c T theta)) =
        fun theta : Real =>
          (perronRightArc c T theta * Complex.I) *
            (Complex.exp
                ((Real.log y : Complex) * perronRightArc c T theta) /
              perronRightArc c T theta) := by
    funext theta
    rw [perronKernelIntegrand_eq_exp hy]
  rw [hEq]
  simp only [perronRightArc]
  fun_prop (disch :=
    intro theta hzero
    have hCircleNe : Ne (circleMap 0 (perronRightArcRadius c T) theta) 0 :=
      circleMap_ne_center hRadius
    exact hCircleNe (by simpa [perronRightArc] using hzero))

theorem vIntegral_eq_perronRightArcIntegral
    {y c T : Real} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    VIntegral (perronKernelIntegrand y) c (-T) T =
      perronRightArcIntegral y c T := by
  let S : Set Complex := {z : Complex | 0 < z.re}
  have hConvex : Convex Real S := by
    simpa [S] using convex_halfSpace_re_gt (0 : Real)
  have hOpen : IsOpen S := by
    dsimp [S]
    exact isOpen_lt continuous_const Complex.continuous_re
  choose F hF using hConvex.exists_forall_hasDerivWithinAt
    (holomorphicOn_perronKernelIntegrand hy)
  let vertical : Real -> Complex :=
    fun t => (c : Complex) + (t : Complex) * Complex.I
  have hVerticalMem (t : Real) : S (vertical t) := by
    change 0 < (vertical t).re
    simp [vertical, hc]
  have hVerticalDeriv (t : Real) :
      HasDerivAt (Function.comp F vertical)
        (Complex.I * perronKernelIntegrand y (vertical t)) t := by
    have hFAt := (hF (vertical t) (hVerticalMem t)).hasDerivAt
      (hOpen.mem_nhds (hVerticalMem t))
    have hPath : HasDerivAt vertical Complex.I t := by
      simpa [vertical] using
        (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add
          (c : Complex))
    simpa [smul_eq_mul, mul_comm] using hFAt.scomp t hPath
  have hVerticalFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -T) (b := T)
    (f := Function.comp F vertical)
    (f' := fun t : Real =>
      Complex.I * perronKernelIntegrand y (vertical t))
    (fun t _ => hVerticalDeriv t)
    (by
      simpa [vertical] using
        (continuous_perron_vertical_derivative_bv426 hy hc).intervalIntegrable (-T) T)
  have hArcMem (theta : Real)
      (htheta : Set.uIcc (-perronRightArcAngle c T)
        (perronRightArcAngle c T) theta) :
      S (perronRightArc c T theta) := by
    change 0 < (perronRightArc c T theta).re
    exact hc.trans_le (perronRightArc_re_ge hc hT htheta)
  have hArcDeriv (theta : Real)
      (htheta : Set.uIcc (-perronRightArcAngle c T)
        (perronRightArcAngle c T) theta) :
      HasDerivAt (Function.comp F (perronRightArc c T))
        ((perronRightArc c T theta * Complex.I) *
          perronKernelIntegrand y (perronRightArc c T theta)) theta := by
    have hFAt := (hF (perronRightArc c T theta) (hArcMem theta htheta)).hasDerivAt
      (hOpen.mem_nhds (hArcMem theta htheta))
    have hPath : HasDerivAt (perronRightArc c T)
        (perronRightArc c T theta * Complex.I) theta := by
      change HasDerivAt (circleMap 0 (perronRightArcRadius c T))
        (circleMap 0 (perronRightArcRadius c T) theta * Complex.I) theta
      exact hasDerivAt_circleMap 0 (perronRightArcRadius c T) theta
    simpa [smul_eq_mul] using hFAt.scomp theta hPath
  have hArcFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -perronRightArcAngle c T) (b := perronRightArcAngle c T)
    (f := Function.comp F (perronRightArc c T))
    (f' := fun theta : Real =>
      (perronRightArc c T theta * Complex.I) *
        perronKernelIntegrand y (perronRightArc c T theta))
    hArcDeriv
    (by
      exact (continuous_perron_arc_derivative_bv426 (T := T) hy hc).intervalIntegrable
        (-perronRightArcAngle c T) (perronRightArcAngle c T))
  rw [VIntegral, smul_eq_mul]
  have hVerticalValue :
      Complex.I * intervalIntegral
        (fun t : Real => perronKernelIntegrand y
          ((c : Complex) + (t : Complex) * Complex.I))
        (-T) T MeasureTheory.volume =
        Function.comp F vertical T - Function.comp F vertical (-T) := by
    rw [<- intervalIntegral.integral_const_mul]
    simpa [vertical] using hVerticalFTC
  rw [hVerticalValue]
  rw [perronRightArcIntegral, hArcFTC]
  simp only [Function.comp_apply, vertical]
  rw [perronRightArc_angle hc, perronRightArc_neg_angle hc]
  have hLower :
      (c : Complex) + ((-T : Real) : Complex) * Complex.I =
        (c : Complex) - (T : Complex) * Complex.I := by
    push_cast
    ring
  rw [hLower]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def perronLeftArcIntegral (y c T : Real) : Complex :=
  intervalIntegral
    (fun theta : Real =>
      (perronLeftArc c T theta * Complex.I) *
        perronKernelIntegrand y (perronLeftArc c T theta))
    (perronRightArcAngle c T)
    (2 * Real.pi - perronRightArcAngle c T)
    MeasureTheory.volume

private lemma continuous_perron_circle_integrand_bv427
    {y c T : Real} (hy : 0 < y) (hc : 0 < c) :
    Continuous
      (fun theta : Real =>
        (perronLeftArc c T theta * Complex.I) *
          perronKernelIntegrand y (perronLeftArc c T theta)) := by
  have hRadius : Ne (perronRightArcRadius c T) 0 := by
    apply ne_of_gt
    dsimp [perronRightArcRadius]
    positivity
  have hEq :
      (fun theta : Real =>
        (perronLeftArc c T theta * Complex.I) *
          perronKernelIntegrand y (perronLeftArc c T theta)) =
        fun theta : Real =>
          (perronLeftArc c T theta * Complex.I) *
            (Complex.exp
                ((Real.log y : Complex) * perronLeftArc c T theta) /
              perronLeftArc c T theta) := by
    funext theta
    rw [perronKernelIntegrand_eq_exp hy]
  rw [hEq]
  simp only [perronLeftArc]
  fun_prop (disch :=
    intro theta hzero
    have hCircleNe : Ne (circleMap 0 (perronRightArcRadius c T) theta) 0 :=
      circleMap_ne_center hRadius
    exact hCircleNe hzero)

theorem perronArcIntegrals_add_eq_circleIntegral
    {y c T : Real} (hy : 0 < y) (hc : 0 < c) :
    perronRightArcIntegral y c T + perronLeftArcIntegral y c T =
      circleIntegral (perronKernelIntegrand y) 0 (perronRightArcRadius c T) := by
  let a := perronRightArcAngle c T
  let b := 2 * Real.pi - a
  let q : Real -> Complex := fun theta =>
    (perronLeftArc c T theta * Complex.I) *
      perronKernelIntegrand y (perronLeftArc c T theta)
  have hCont : Continuous q := by
    simpa [q] using continuous_perron_circle_integrand_bv427 (T := T) hy hc
  have hPeriodic : Function.Periodic q (2 * Real.pi) := by
    intro theta
    dsimp [q, perronLeftArc]
    have hCircle := periodic_circleMap 0 (perronRightArcRadius c T) theta
    rw [hCircle]
  have hShiftBase := intervalIntegral.integral_comp_add_right
    (f := q) (a := -a) (b := 0) (2 * Real.pi)
  have hShift :
      intervalIntegral q (-a) 0 MeasureTheory.volume =
        intervalIntegral q b (2 * Real.pi) MeasureTheory.volume := by
    calc
      intervalIntegral q (-a) 0 MeasureTheory.volume =
          intervalIntegral (fun theta => q (theta + 2 * Real.pi))
            (-a) 0 MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro theta _
        exact (hPeriodic theta).symm
      _ = intervalIntegral q (-a + 2 * Real.pi)
          (0 + 2 * Real.pi) MeasureTheory.volume := hShiftBase
      _ = intervalIntegral q b (2 * Real.pi) MeasureTheory.volume := by
        dsimp [b]
        congr 1 <;> ring
  have hIntNegZero : IntervalIntegrable q MeasureTheory.volume (-a) 0 :=
    hCont.intervalIntegrable (-a) 0
  have hIntZeroA : IntervalIntegrable q MeasureTheory.volume 0 a :=
    hCont.intervalIntegrable 0 a
  have hIntAB : IntervalIntegrable q MeasureTheory.volume a b :=
    hCont.intervalIntegrable a b
  have hIntZeroB : IntervalIntegrable q MeasureTheory.volume 0 b :=
    hCont.intervalIntegrable 0 b
  have hIntBFull : IntervalIntegrable q MeasureTheory.volume b (2 * Real.pi) :=
    hCont.intervalIntegrable b (2 * Real.pi)
  have hRightSplit := intervalIntegral.integral_add_adjacent_intervals
    hIntNegZero hIntZeroA
  have hMiddleSplit := intervalIntegral.integral_add_adjacent_intervals
    hIntZeroA hIntAB
  have hFullSplit := intervalIntegral.integral_add_adjacent_intervals
    hIntZeroB hIntBFull
  rw [perronRightArcIntegral, perronLeftArcIntegral, circleIntegral]
  simp only [deriv_circleMap, smul_eq_mul, perronRightArc, perronLeftArc]
  change intervalIntegral q (-a) a MeasureTheory.volume +
      intervalIntegral q a b MeasureTheory.volume =
    intervalIntegral q 0 (2 * Real.pi) MeasureTheory.volume
  calc
    intervalIntegral q (-a) a MeasureTheory.volume +
        intervalIntegral q a b MeasureTheory.volume =
        (intervalIntegral q (-a) 0 MeasureTheory.volume +
          intervalIntegral q 0 a MeasureTheory.volume) +
            intervalIntegral q a b MeasureTheory.volume := by
      rw [hRightSplit]
    _ = (intervalIntegral q b (2 * Real.pi) MeasureTheory.volume +
          intervalIntegral q 0 a MeasureTheory.volume) +
            intervalIntegral q a b MeasureTheory.volume := by
      rw [hShift]
    _ = (intervalIntegral q 0 a MeasureTheory.volume +
          intervalIntegral q a b MeasureTheory.volume) +
            intervalIntegral q b (2 * Real.pi) MeasureTheory.volume := by
      abel
    _ = intervalIntegral q 0 b MeasureTheory.volume +
          intervalIntegral q b (2 * Real.pi) MeasureTheory.volume := by
      rw [hMiddleSplit]
    _ = intervalIntegral q 0 (2 * Real.pi) MeasureTheory.volume := hFullSplit

theorem truncatedPerronKernel_sub_one_eq_neg_leftArc
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    truncatedPerronKernel y c T - 1 =
      -(1 / (2 * Real.pi * Complex.I) : Complex) *
        perronLeftArcIntegral y c T := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  have hRadius : 0 < perronRightArcRadius c T := by
    dsimp [perronRightArcRadius]
    positivity
  have hRaw :
      VIntegral (perronKernelIntegrand y) c (-T) T +
          perronLeftArcIntegral y c T =
        2 * Real.pi * Complex.I := by
    calc
      VIntegral (perronKernelIntegrand y) c (-T) T +
          perronLeftArcIntegral y c T =
          perronRightArcIntegral y c T +
            perronLeftArcIntegral y c T := by
        rw [vIntegral_eq_perronRightArcIntegral hy hc hT]
      _ = circleIntegral (perronKernelIntegrand y) 0
          (perronRightArcRadius c T) :=
        perronArcIntegrals_add_eq_circleIntegral hy hc
      _ = 2 * Real.pi * Complex.I :=
        circleIntegral_perronKernelIntegrand_eq hy hRadius
  let a : Complex := 1 / (2 * Real.pi * Complex.I)
  have hNormalize : a * (2 * Real.pi * Complex.I) = 1 := by
    dsimp [a]
    field_simp [ne_of_gt Real.pi_pos, Complex.I_ne_zero]
  rw [truncatedPerronKernel, VIntegral', smul_eq_mul]
  change a * VIntegral (perronKernelIntegrand y) c (-T) T - 1 =
    -a * perronLeftArcIntegral y c T
  rw [<- hNormalize]
  linear_combination a * hRaw

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_perronRightArc_integrand
    {y c T theta : Real} (hy : 0 < y) (hc : 0 < c) :
    norm ((perronRightArc c T theta * Complex.I) *
      perronKernelIntegrand y (perronRightArc c T theta)) =
      y ^ (perronRightArc c T theta).re := by
  have hRadius : 0 < perronRightArcRadius c T := by
    dsimp [perronRightArcRadius]
    positivity
  have hNorm : norm (perronRightArc c T theta) = perronRightArcRadius c T := by
    rw [perronRightArc, norm_circleMap_zero, abs_of_pos hRadius]
  rw [norm_mul, norm_mul, Complex.norm_I,
    norm_perronKernelIntegrand hy, hNorm]
  field_simp

theorem norm_perronRightArc_integrand_le
    {y c T theta : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T)
    (htheta : Set.uIcc (-perronRightArcAngle c T)
      (perronRightArcAngle c T) theta) :
    norm ((perronRightArc c T theta * Complex.I) *
      perronKernelIntegrand y (perronRightArc c T theta)) <= y ^ c := by
  rw [norm_perronRightArc_integrand hy hc]
  exact Real.rpow_le_rpow_of_exponent_ge hy hy1.le
    (perronRightArc_re_ge hc hT htheta)

theorem norm_perronRightArcIntegral_le
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    norm (perronRightArcIntegral y c T) <=
      y ^ c * abs (perronRightArcAngle c T -
        (-perronRightArcAngle c T)) := by
  rw [perronRightArcIntegral]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun theta htheta =>
      norm_perronRightArc_integrand_le hy hy1 hc hT
        (Set.uIoc_subset_uIcc htheta))

theorem norm_perronRightArcIntegral_lt_pi_mul
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    norm (perronRightArcIntegral y c T) < Real.pi * y ^ c := by
  have hAnglePos : 0 < perronRightArcAngle c T := by
    rw [perronRightArcAngle]
    exact Real.arctan_pos.mpr (div_pos hT hc)
  have hAngleLt : perronRightArcAngle c T < Real.pi / 2 := by
    exact Real.arctan_lt_pi_div_two (T / c)
  have hLength :
      abs (perronRightArcAngle c T -
        (-perronRightArcAngle c T)) < Real.pi := by
    rw [abs_of_pos (by linarith)]
    linarith
  calc
    norm (perronRightArcIntegral y c T) <=
        y ^ c * abs (perronRightArcAngle c T -
          (-perronRightArcAngle c T)) :=
      norm_perronRightArcIntegral_le hy hy1 hc hT
    _ < y ^ c * Real.pi :=
      mul_lt_mul_of_pos_left hLength (Real.rpow_pos_of_pos hy c)
    _ = Real.pi * y ^ c := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_perronLeftArc_integrand_le
    {y c T theta : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T)
    (htheta : Set.uIcc (perronRightArcAngle c T)
      (2 * Real.pi - perronRightArcAngle c T) theta) :
    norm ((perronLeftArc c T theta * Complex.I) *
      perronKernelIntegrand y (perronLeftArc c T theta)) <= y ^ c := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  rw [show norm ((perronLeftArc c T theta * Complex.I) *
      perronKernelIntegrand y (perronLeftArc c T theta)) =
      y ^ (perronLeftArc c T theta).re by
    simpa [perronLeftArc, perronRightArc] using
      (norm_perronRightArc_integrand (T := T) (theta := theta) hy hc)]
  exact Real.rpow_le_rpow_of_exponent_le hy1.le
    (perronLeftArc_re_le hc hT htheta)

theorem norm_perronLeftArcIntegral_le
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (perronLeftArcIntegral y c T) <=
      y ^ c * abs ((2 * Real.pi - perronRightArcAngle c T) -
        perronRightArcAngle c T) := by
  rw [perronLeftArcIntegral]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun theta htheta =>
      norm_perronLeftArc_integrand_le hy1 hc hT
        (Set.uIoc_subset_uIcc htheta))

theorem norm_perronLeftArcIntegral_lt_two_pi_mul
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (perronLeftArcIntegral y c T) < 2 * Real.pi * y ^ c := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  have hAnglePos : 0 < perronRightArcAngle c T := by
    rw [perronRightArcAngle]
    exact Real.arctan_pos.mpr (div_pos hT hc)
  have hAngleLt : perronRightArcAngle c T < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hLengthPos : 0 <
      (2 * Real.pi - perronRightArcAngle c T) -
        perronRightArcAngle c T := by
    linarith [Real.pi_pos]
  have hLength := perronLeftArc_length_lt_two_pi hc hT
  calc
    norm (perronLeftArcIntegral y c T) <=
        y ^ c * abs ((2 * Real.pi - perronRightArcAngle c T) -
          perronRightArcAngle c T) :=
      norm_perronLeftArcIntegral_le hy1 hc hT
    _ = y ^ c * ((2 * Real.pi - perronRightArcAngle c T) -
          perronRightArcAngle c T) := by
      rw [abs_of_pos hLengthPos]
    _ < y ^ c * (2 * Real.pi) :=
      mul_lt_mul_of_pos_left hLength (Real.rpow_pos_of_pos hy c)
    _ = 2 * Real.pi * y ^ c := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedPerronKernel_sub_one_lt_unit_bound
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T - 1) < y ^ c := by
  let a : Complex := 1 / (2 * Real.pi * Complex.I)
  have hCoeff : norm a = 1 / (2 * Real.pi) := by
    dsimp [a]
    rw [norm_div, norm_one, norm_mul, norm_mul]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  have hCoeffPos : 0 < norm a := by
    rw [hCoeff]
    positivity
  rw [truncatedPerronKernel_sub_one_eq_neg_leftArc hy1 hc hT]
  change norm (-a * perronLeftArcIntegral y c T) < _
  rw [norm_mul, norm_neg]
  calc
    norm a * norm (perronLeftArcIntegral y c T) <
        norm a * (2 * Real.pi * y ^ c) :=
      mul_lt_mul_of_pos_left
        (norm_perronLeftArcIntegral_lt_two_pi_mul hy1 hc hT) hCoeffPos
    _ = y ^ c := by
      rw [hCoeff]
      field_simp [ne_of_gt Real.pi_pos]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedPerronKernel_sub_one_lt_min_bound
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T - 1) <
      y ^ c * min 1 (1 / (Real.pi * T * abs (Real.log y))) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  have hPowerNonneg : 0 <= y ^ c := (Real.rpow_pos_of_pos hy c).le
  rw [mul_min_of_nonneg 1 (1 / (Real.pi * T * abs (Real.log y)))
    hPowerNonneg]
  apply lt_min
  next =>
    simpa using norm_truncatedPerronKernel_sub_one_lt_unit_bound hy1 hc hT
  next =>
    simpa [div_eq_mul_inv] using
      norm_truncatedPerronKernel_sub_one_lt_log_bound hy1 hc hT

theorem norm_truncatedPerronKernel_sub_stepWeight_lt_of_one_lt
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T -
      (perronStepWeight y : Complex)) <
      y ^ c * min 1 (1 / (Real.pi * T * abs (Real.log y))) := by
  have hWeight : perronStepWeight y = 1 := by
    simp [perronStepWeight, not_lt_of_ge hy1.le, ne_of_gt hy1]
  rw [hWeight, Complex.ofReal_one]
  exact norm_truncatedPerronKernel_sub_one_lt_min_bound hy1 hc hT

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open MeasureTheory Set

namespace BombieriVinogradov.SiegelWalfisz

theorem integrableOn_rpow_Ioi
    {y : Real} (hy : 0 < y) (hy1 : y < 1) (c : Real) :
    IntegrableOn (fun x : Real => y ^ x) (Ioi c) := by
  simpa [Real.rpow_def_of_pos hy] using
    integrableOn_exp_mul_Ioi (Real.log_neg hy hy1) c

theorem integral_rpow_Ioi
    {y : Real} (hy : 0 < y) (hy1 : y < 1) (c : Real) :
    integral (volume.restrict (Ioi c)) (fun x : Real => y ^ x) =
      y ^ c / abs (Real.log y) := by
  rw [show (fun x : Real => y ^ x) =
      fun x : Real => Real.exp (Real.log y * x) by
    funext x
    exact Real.rpow_def_of_pos hy x]
  rw [integral_exp_mul_Ioi (Real.log_neg hy hy1)]
  rw [(Real.rpow_def_of_pos hy c).symm]
  rw [abs_of_neg (Real.log_neg hy hy1)]
  ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter MeasureTheory Set Topology

namespace BombieriVinogradov.SiegelWalfisz

private lemma sqrt_sq_add_sq_le_norm_add_mul_I_bv433
    {c t x : Real} (hc : 0 < c) (hcx : c <= x) :
    Real.sqrt (c ^ 2 + t ^ 2) <=
      norm ((x : Complex) + (t : Complex) * Complex.I) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  apply Real.sqrt_le_sqrt
  nlinarith

theorem norm_perron_horizontal_le
    {y c t x : Real} (hy : 0 < y) (hc : 0 < c) (hcx : c <= x) :
    norm (perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I)) <=
      y ^ x / Real.sqrt (c ^ 2 + t ^ 2) := by
  rw [norm_perronKernelIntegrand hy]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hLower : Real.sqrt (c ^ 2 + t ^ 2) <=
      norm ((x : Complex) + (t : Complex) * Complex.I) :=
    sqrt_sq_add_sq_le_norm_add_mul_I_bv433 hc hcx
  have hD : 0 < Real.sqrt (c ^ 2 + t ^ 2) := by positivity
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le x) hD hLower

theorem integrableOn_perron_horizontal_Ioi
    {y c t : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c) :
    IntegrableOn
      (fun x : Real => perronKernelIntegrand y
        ((x : Complex) + (t : Complex) * Complex.I))
      (Ioi c) := by
  let D : Real := Real.sqrt (c ^ 2 + t ^ 2)
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hDom : IntegrableOn (fun x : Real => y ^ x / D) (Ioi c) :=
    (integrableOn_rpow_Ioi hy hy1 c).div_const D
  apply hDom.mono'
  next =>
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro x hx
    have hEq :
        (fun u : Real => perronKernelIntegrand y
          ((u : Complex) + (t : Complex) * Complex.I)) =
          fun u : Real =>
            Complex.exp
                ((Real.log y : Complex) *
                  ((u : Complex) + (t : Complex) * Complex.I)) /
              ((u : Complex) + (t : Complex) * Complex.I) := by
      funext u
      exact perronKernelIntegrand_eq_exp hy _
    rw [hEq]
    have hNumerator :
        ContinuousAt
          (fun u : Real =>
            Complex.exp
              ((Real.log y : Complex) *
                ((u : Complex) + (t : Complex) * Complex.I))) x := by
      fun_prop
    have hDenominator :
        ContinuousAt
          (fun u : Real => (u : Complex) + (t : Complex) * Complex.I) x := by
      fun_prop
    have hNe : Ne ((x : Complex) + (t : Complex) * Complex.I) 0 := by
      intro hzero
      have hReal := congrArg Complex.re hzero
      simp at hReal
      change c < x at hx
      linarith
    exact (hNumerator.div hDenominator hNe).continuousWithinAt
  next =>
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_perron_horizontal_le hy hc hx.le

theorem norm_integral_perron_horizontal_Ioi_le
    {y c t : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c) :
    norm
        (integral (volume.restrict (Ioi c))
          (fun x : Real => perronKernelIntegrand y
            ((x : Complex) + (t : Complex) * Complex.I))) <=
      y ^ c /
        (Real.sqrt (c ^ 2 + t ^ 2) * abs (Real.log y)) := by
  let D : Real := Real.sqrt (c ^ 2 + t ^ 2)
  have hDom : IntegrableOn (fun x : Real => y ^ x / D) (Ioi c) :=
    (integrableOn_rpow_Ioi hy hy1 c).div_const D
  have hNorm :
      norm
          (integral (volume.restrict (Ioi c))
            (fun x : Real => perronKernelIntegrand y
              ((x : Complex) + (t : Complex) * Complex.I))) <=
        integral (volume.restrict (Ioi c)) (fun x : Real => y ^ x / D) := by
    apply MeasureTheory.norm_integral_le_of_norm_le hDom
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_perron_horizontal_le hy hc hx.le
  calc
    norm
        (integral (volume.restrict (Ioi c))
          (fun x : Real => perronKernelIntegrand y
            ((x : Complex) + (t : Complex) * Complex.I))) <=
        integral (volume.restrict (Ioi c)) (fun x : Real => y ^ x / D) := hNorm
    _ = (1 / D) * integral (volume.restrict (Ioi c)) (fun x : Real => y ^ x) := by
      rw [show (fun x : Real => y ^ x / D) = fun x : Real => (1 / D) * y ^ x by
        funext x
        ring]
      rw [integral_const_mul]
    _ = y ^ c / (Real.sqrt (c ^ 2 + t ^ 2) * abs (Real.log y)) := by
      rw [integral_rpow_Ioi hy hy1]
      dsimp [D]
      ring

def rightHorizontalIntegral (y c t : Real) : Complex :=
  integral (volume.restrict (Ioi c))
    (fun x : Real => perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I))

theorem tendsto_hIntegral'_right_atTop
    {y c t : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c) :
    Tendsto
      (fun R : Real => HIntegral' (perronKernelIntegrand y) c R t)
      atTop
      (nhds
        ((1 / (2 * Real.pi * Complex.I) : Complex) *
          rightHorizontalIntegral y c t)) := by
  have hLimit := intervalIntegral_tendsto_integral_Ioi
    (f := fun x : Real => perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I)) c
    (integrableOn_perron_horizontal_Ioi (t := t) hy hy1 hc) tendsto_id
  simpa [HIntegral', HIntegral, rightHorizontalIntegral, smul_eq_mul] using
    hLimit.const_smul (1 / (2 * Real.pi * Complex.I) : Complex)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem vIntegral_eq_right_rectangle_terms
    {y c T R : Real} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T)
    (hcR : c <= R) :
    VIntegral (perronKernelIntegrand y) c (-T) T =
      HIntegral (perronKernelIntegrand y) c R (-T) -
        HIntegral (perronKernelIntegrand y) c R T +
          VIntegral (perronKernelIntegrand y) R (-T) T := by
  let z : Complex := (c : Complex) - Complex.I * (T : Complex)
  let w : Complex := (R : Complex) + Complex.I * (T : Complex)
  have hIm : z.im <= w.im := by
    dsimp [z, w]
    simp
    linarith
  have hRe : z.re <= w.re := by
    simpa [z, w] using hcR
  have hSubset : Complex.Rectangle z w <= {s : Complex | 0 < s.re} := by
    intro s hs
    have hCoords := (mem_Rect hRe hIm s).mp hs
    have hLower : c <= s.re := by
      simpa [z, w] using hCoords.1
    exact hc.trans_le hLower
  have hZero : RectangleIntegral (perronKernelIntegrand y) z w = 0 :=
    (holomorphicOn_perronKernelIntegrand hy).vanishesOnRectangle hSubset
  have hExpanded :
      HIntegral (perronKernelIntegrand y) c R (-T) -
          HIntegral (perronKernelIntegrand y) c R T +
          VIntegral (perronKernelIntegrand y) R (-T) T -
          VIntegral (perronKernelIntegrand y) c (-T) T = 0 := by
    simpa [z, w, RectangleIntegral] using hZero
  linear_combination -hExpanded

theorem truncatedPerronKernel_eq_right_rectangle_terms
    {y c T R : Real} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T)
    (hcR : c <= R) :
    truncatedPerronKernel y c T =
      HIntegral' (perronKernelIntegrand y) c R (-T) -
        HIntegral' (perronKernelIntegrand y) c R T +
          VIntegral' (perronKernelIntegrand y) R (-T) T := by
  simp only [truncatedPerronKernel, HIntegral', VIntegral']
  rw [vIntegral_eq_right_rectangle_terms hy hc hT hcR]
  module

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter Topology

namespace BombieriVinogradov.SiegelWalfisz

private lemma norm_perron_vertical_integrand_le_bv435
    {y R t : Real} (hy : 0 < y) (hR : 0 < R) :
    norm (perronKernelIntegrand y
      ((R : Complex) + (t : Complex) * Complex.I)) <= y ^ R / R := by
  rw [norm_perronKernelIntegrand hy]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hLower : R <= norm ((R : Complex) + (t : Complex) * Complex.I) := by
    simpa using Complex.re_le_norm ((R : Complex) + (t : Complex) * Complex.I)
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le R) hR hLower

theorem norm_vIntegral_perron_right_le
    {y R T : Real} (hy : 0 < y) (hR : 0 < R) (hT : 0 <= T) :
    norm (VIntegral (perronKernelIntegrand y) R (-T) T) <=
      2 * T * (y ^ R / R) := by
  rw [VIntegral, norm_smul]
  simp only [Complex.norm_I, one_mul]
  have hIntegral := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -T) (b := T)
    (f := fun t : Real => perronKernelIntegrand y
      ((R : Complex) + (t : Complex) * Complex.I))
    (C := y ^ R / R)
    (fun t _ => norm_perron_vertical_integrand_le_bv435 hy hR)
  calc
    norm
        (intervalIntegral
          (fun t : Real => perronKernelIntegrand y
            ((R : Complex) + (t : Complex) * Complex.I))
          (-T) T MeasureTheory.volume) <=
        (y ^ R / R) * abs (T - -T) := hIntegral
    _ = 2 * T * (y ^ R / R) := by
      rw [abs_of_nonneg (by linarith)]
      ring

theorem norm_vIntegral'_perron_right_le
    {y R T : Real} (hy : 0 < y) (hR : 0 < R) (hT : 0 <= T) :
    norm (VIntegral' (perronKernelIntegrand y) R (-T) T) <=
      (T / Real.pi) * (y ^ R / R) := by
  rw [VIntegral', norm_smul]
  calc
    norm (1 / (2 * (Real.pi : Complex) * Complex.I)) *
        norm (VIntegral (perronKernelIntegrand y) R (-T) T) <=
        norm (1 / (2 * (Real.pi : Complex) * Complex.I)) *
          (2 * T * (y ^ R / R)) := by
      gcongr
      exact norm_vIntegral_perron_right_le hy hR hT
    _ = (T / Real.pi) * (y ^ R / R) := by
      rw [norm_div, norm_one, norm_mul, norm_mul]
      simp [Complex.norm_I, abs_of_pos Real.pi_pos]
      field_simp [ne_of_gt Real.pi_pos]

theorem tendsto_vIntegral'_perron_right_atTop
    {y T : Real} (hy : 0 < y) (hy1 : y < 1) (hT : 0 <= T) :
    Tendsto (fun R : Real =>
      VIntegral' (perronKernelIntegrand y) R (-T) T) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hY : Tendsto (fun R : Real => y ^ R) atTop (nhds 0) :=
    tendsto_rpow_atTop_of_base_lt_one y (by linarith) hy1
  have hInv : Tendsto (fun R : Real => Inv.inv R) atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hMajorant :
      Tendsto (fun R : Real => (T / Real.pi) * (y ^ R / R)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (hY.mul hInv).const_mul (T / Real.pi)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hMajorant
  filter_upwards [eventually_gt_atTop (0 : Real)] with R hR
  exact norm_vIntegral'_perron_right_le hy hR hT

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Filter Topology

namespace BombieriVinogradov.SiegelWalfisz

theorem truncatedPerronKernel_eq_rightHorizontalIntegrals
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c)
    (hT : 0 < T) :
    truncatedPerronKernel y c T =
      (1 / (2 * Real.pi * Complex.I) : Complex) *
          rightHorizontalIntegral y c (-T) -
        (1 / (2 * Real.pi * Complex.I) : Complex) *
          rightHorizontalIntegral y c T := by
  have hBottom := tendsto_hIntegral'_right_atTop
    (t := -T) hy hy1 hc
  have hTop := tendsto_hIntegral'_right_atTop
    (t := T) hy hy1 hc
  have hRight := tendsto_vIntegral'_perron_right_atTop hy hy1 hT.le
  have hCombined := (hBottom.sub hTop).add hRight
  have hFinite : Filter.Eventually
      (fun R : Real => truncatedPerronKernel y c T =
        HIntegral' (perronKernelIntegrand y) c R (-T) -
          HIntegral' (perronKernelIntegrand y) c R T +
            VIntegral' (perronKernelIntegrand y) R (-T) T) atTop := by
    filter_upwards [eventually_ge_atTop c] with R hR
    exact truncatedPerronKernel_eq_right_rectangle_terms hy hc hT hR
  have hConst : Tendsto (fun _ : Real => truncatedPerronKernel y c T) atTop
      (nhds
        ((1 / (2 * Real.pi * Complex.I) : Complex) *
            rightHorizontalIntegral y c (-T) -
          (1 / (2 * Real.pi * Complex.I) : Complex) *
            rightHorizontalIntegral y c T)) := by
    have hCombined' : Tendsto
        (fun R : Real =>
          HIntegral' (perronKernelIntegrand y) c R (-T) -
            HIntegral' (perronKernelIntegrand y) c R T +
              VIntegral' (perronKernelIntegrand y) R (-T) T)
        atTop
        (nhds
          ((1 / (2 * Real.pi * Complex.I) : Complex) *
              rightHorizontalIntegral y c (-T) -
            (1 / (2 * Real.pi * Complex.I) : Complex) *
              rightHorizontalIntegral y c T)) := by
      simpa using hCombined
    apply hCombined'.congr'
    filter_upwards [hFinite] with R hR
    exact hR.symm
  exact tendsto_nhds_unique tendsto_const_nhds hConst

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedPerronKernel_le_sqrt_log_bound
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c)
    (hT : 0 < T) :
    norm (truncatedPerronKernel y c T) <=
      y ^ c /
        (Real.pi * Real.sqrt (c ^ 2 + T ^ 2) * abs (Real.log y)) := by
  let a : Complex := 1 / (2 * Real.pi * Complex.I)
  let B : Real :=
    y ^ c / (Real.sqrt (c ^ 2 + T ^ 2) * abs (Real.log y))
  have hMinus : norm (rightHorizontalIntegral y c (-T)) <= B := by
    simpa [B, rightHorizontalIntegral] using
      (norm_integral_perron_horizontal_Ioi_le
        (t := -T) hy hy1 hc)
  have hPlus : norm (rightHorizontalIntegral y c T) <= B := by
    simpa [B, rightHorizontalIntegral] using
      (norm_integral_perron_horizontal_Ioi_le
        (t := T) hy hy1 hc)
  have hCoeff : norm a = 1 / (2 * Real.pi) := by
    dsimp [a]
    rw [norm_div, norm_one, norm_mul, norm_mul]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  rw [truncatedPerronKernel_eq_rightHorizontalIntegrals hy hy1 hc hT]
  change norm
      (a * rightHorizontalIntegral y c (-T) -
        a * rightHorizontalIntegral y c T) <= _
  calc
    norm
        (a * rightHorizontalIntegral y c (-T) -
          a * rightHorizontalIntegral y c T) <=
        norm (a * rightHorizontalIntegral y c (-T)) +
          norm (a * rightHorizontalIntegral y c T) := norm_sub_le _ _
    _ = norm a * norm (rightHorizontalIntegral y c (-T)) +
          norm a * norm (rightHorizontalIntegral y c T) := by
      rw [norm_mul, norm_mul]
    _ <= norm a * B + norm a * B := by
      gcongr
    _ = y ^ c /
          (Real.pi * Real.sqrt (c ^ 2 + T ^ 2) * abs (Real.log y)) := by
      rw [hCoeff]
      dsimp [B]
      field_simp [ne_of_gt Real.pi_pos]
      ring

theorem norm_truncatedPerronKernel_lt_log_bound
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c)
    (hT : 0 < T) :
    norm (truncatedPerronKernel y c T) <
      y ^ c / (Real.pi * T * abs (Real.log y)) := by
  have hD : T < Real.sqrt (c ^ 2 + T ^ 2) := by
    have hSq : 0 <= c ^ 2 + T ^ 2 := by positivity
    have hSqrtSq := Real.sq_sqrt hSq
    have hSqrtNonneg := Real.sqrt_nonneg (c ^ 2 + T ^ 2)
    nlinarith [sq_pos_of_pos hc]
  have hLogAbs : 0 < abs (Real.log y) :=
    abs_pos.mpr (ne_of_lt (Real.log_neg hy hy1))
  have hNumerator : 0 < y ^ c := Real.rpow_pos_of_pos hy c
  have hSmallDenom : 0 < Real.pi * T * abs (Real.log y) := by positivity
  have hDenomLt :
      Real.pi * T * abs (Real.log y) <
        Real.pi * Real.sqrt (c ^ 2 + T ^ 2) * abs (Real.log y) := by
    nlinarith [Real.pi_pos]
  exact (norm_truncatedPerronKernel_le_sqrt_log_bound hy hy1 hc hT).trans_lt
    (div_lt_div_of_pos_left hNumerator hSmallDenom hDenomLt)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedPerronKernel_lt_unit_bound
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T) < y ^ c := by
  let a : Complex := 1 / (2 * Real.pi * Complex.I)
  have hCoeff : norm a = 1 / (2 * Real.pi) := by
    dsimp [a]
    rw [norm_div, norm_one, norm_mul, norm_mul]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  have hCoeffPos : 0 < norm a := by
    rw [hCoeff]
    positivity
  have hPowerPos : 0 < y ^ c := Real.rpow_pos_of_pos hy c
  rw [truncatedPerronKernel, VIntegral']
  change norm (a * VIntegral (perronKernelIntegrand y) c (-T) T) < _
  rw [vIntegral_eq_perronRightArcIntegral hy hc hT, norm_mul]
  calc
    norm a * norm (perronRightArcIntegral y c T) <
        norm a * (Real.pi * y ^ c) :=
      mul_lt_mul_of_pos_left
        (norm_perronRightArcIntegral_lt_pi_mul hy hy1 hc hT) hCoeffPos
    _ = y ^ c / 2 := by
      rw [hCoeff]
      field_simp [ne_of_gt Real.pi_pos]
    _ < y ^ c := by linarith

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedPerronKernel_lt_min_bound
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T) <
      y ^ c * min 1 (1 / (Real.pi * T * abs (Real.log y))) := by
  have hPowerNonneg : 0 <= y ^ c := (Real.rpow_pos_of_pos hy c).le
  rw [mul_min_of_nonneg 1 (1 / (Real.pi * T * abs (Real.log y)))
    hPowerNonneg]
  apply lt_min
  next =>
    simpa using norm_truncatedPerronKernel_lt_unit_bound hy hy1 hc hT
  next =>
    simpa [div_eq_mul_inv] using
      norm_truncatedPerronKernel_lt_log_bound hy hy1 hc hT

theorem norm_truncatedPerronKernel_sub_stepWeight_lt_of_lt_one
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T -
      (perronStepWeight y : Complex)) <
      y ^ c * min 1 (1 / (Real.pi * T * abs (Real.log y))) := by
  have hWeight : perronStepWeight y = 0 := by
    simp [perronStepWeight, hy1]
  rw [hWeight, Complex.ofReal_zero, sub_zero]
  exact norm_truncatedPerronKernel_lt_min_bound hy hy1 hc hT

end BombieriVinogradov.SiegelWalfisz

end
end

section

namespace Real

theorem arctan_lt_self_of_pos {x : Real} (hx : 0 < x) : arctan x < x := by
  have hArctanPos : 0 < arctan x := arctan_pos.mpr hx
  have hTangent := lt_tan hArctanPos (arctan_lt_pi_div_two x)
  simpa using hTangent

end Real

end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

private lemma inv_ofReal_add_ofReal_mul_I_bv441 (c t : Real) :
    Inv.inv ((c : Complex) + (t : Complex) * Complex.I) =
      ((c / (c ^ 2 + t ^ 2) : Real) : Complex) -
        ((t / (c ^ 2 + t ^ 2) : Real) : Complex) * Complex.I := by
  rw [Complex.inv_def]
  simp [Complex.normSq_apply, div_eq_mul_inv]
  ring

private lemma odd_fraction_integral_eq_zero_bv441 (c T : Real) :
    intervalIntegral (fun t : Real => t / (c ^ 2 + t ^ 2)) (-T) T
        MeasureTheory.volume = 0 := by
  let f : Real -> Real := fun t => t / (c ^ 2 + t ^ 2)
  have hOdd (t : Real) : f (-t) = -f t := by
    dsimp [f]
    ring
  have hComp := intervalIntegral.integral_comp_neg (f := f) (a := -T) (b := T)
  have hSame :
      intervalIntegral (fun t : Real => f (-t)) (-T) T MeasureTheory.volume =
        intervalIntegral f (-T) T MeasureTheory.volume := by
    simpa only [neg_neg] using hComp
  have hNeg :
      intervalIntegral (fun t : Real => f (-t)) (-T) T MeasureTheory.volume =
        -intervalIntegral f (-T) T MeasureTheory.volume := by
    calc
      intervalIntegral (fun t : Real => f (-t)) (-T) T MeasureTheory.volume =
          intervalIntegral (fun t : Real => -f t) (-T) T MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro t _
        exact hOdd t
      _ = -intervalIntegral f (-T) T MeasureTheory.volume :=
        intervalIntegral.integral_neg
  have hZero : intervalIntegral f (-T) T MeasureTheory.volume = 0 := by
    linarith
  simpa [f] using hZero

private lemma reciprocal_vertical_integral_eq_arctan_bv441
    {c T : Real} (hc : 0 < c) :
    intervalIntegral
        (fun t : Real => Inv.inv ((c : Complex) + (t : Complex) * Complex.I))
        (-T) T MeasureTheory.volume =
      ((2 * Real.arctan (T / c) : Real) : Complex) := by
  have hden (t : Real) : Ne (c ^ 2 + t ^ 2) 0 := by
    nlinarith [sq_nonneg t]
  have hRealContinuous : Continuous (fun t : Real => c / (c ^ 2 + t ^ 2)) := by
    fun_prop (disch := exact hden _)
  have hImagContinuous : Continuous (fun t : Real => t / (c ^ 2 + t ^ 2)) := by
    fun_prop (disch := exact hden _)
  have hRealComplexContinuous :
      Continuous (fun t : Real => ((c / (c ^ 2 + t ^ 2) : Real) : Complex)) := by
    fun_prop
  have hImagComplexContinuous :
      Continuous
        (fun t : Real =>
          ((t / (c ^ 2 + t ^ 2) : Real) : Complex) * Complex.I) := by
    fun_prop
  have hRealIntegral :
      intervalIntegral (fun t : Real => c / (c ^ 2 + t ^ 2)) (-T) T
          MeasureTheory.volume =
        2 * Real.arctan (T / c) := by
    calc
      intervalIntegral (fun t : Real => c / (c ^ 2 + t ^ 2)) (-T) T
          MeasureTheory.volume =
          Real.arctan (T / c) - Real.arctan (-T / c) := integral_div_sq_add_sq
      _ = 2 * Real.arctan (T / c) := by
        rw [neg_div, Real.arctan_neg]
        ring
  calc
    intervalIntegral
        (fun t : Real => Inv.inv ((c : Complex) + (t : Complex) * Complex.I))
        (-T) T MeasureTheory.volume =
        intervalIntegral
          (fun t : Real =>
            ((c / (c ^ 2 + t ^ 2) : Real) : Complex) -
              ((t / (c ^ 2 + t ^ 2) : Real) : Complex) * Complex.I)
          (-T) T MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro t _
      exact inv_ofReal_add_ofReal_mul_I_bv441 c t
    _ = intervalIntegral
          (fun t : Real => ((c / (c ^ 2 + t ^ 2) : Real) : Complex))
          (-T) T MeasureTheory.volume -
        intervalIntegral
          (fun t : Real =>
            ((t / (c ^ 2 + t ^ 2) : Real) : Complex) * Complex.I)
          (-T) T MeasureTheory.volume := by
      exact intervalIntegral.integral_sub
        (hRealComplexContinuous.intervalIntegrable _ _)
        (hImagComplexContinuous.intervalIntegrable _ _)
    _ = ((2 * Real.arctan (T / c) : Real) : Complex) := by
      rw [intervalIntegral.integral_mul_const]
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
      rw [hRealIntegral, odd_fraction_integral_eq_zero_bv441]
      simp

theorem truncatedPerronKernel_one_eq_arctan
    {c T : Real} (hc : 0 < c) :
    truncatedPerronKernel 1 c T =
      (Real.arctan (T / c) / Real.pi : Complex) := by
  rw [truncatedPerronKernel]
  simp [perronKernelIntegrand, VIntegral', VIntegral]
  rw [reciprocal_vertical_integral_eq_arctan_bv441 hc]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedPerronKernel_one_sub_perronStepWeight_lt
    {c T : Real} (hc : 0 < c) (hT : 0 < T) :
    norm
        (truncatedPerronKernel 1 c T -
          (perronStepWeight 1 : Complex)) <
      c / (Real.pi * T) := by
  have hRatio : 0 < T / c := div_pos hT hc
  have hInverse : Inv.inv (T / c) = c / T := by
    field_simp
  have hComplement :
      Real.pi / 2 - Real.arctan (T / c) = Real.arctan (c / T) := by
    rw [hInverse.symm]
    exact (Real.arctan_inv_of_pos hRatio).symm
  have hArctanUpper : Real.arctan (T / c) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hSmall : Real.arctan (c / T) < c / T :=
    Real.arctan_lt_self_of_pos (div_pos hc hT)
  have hDifferenceNeg :
      Real.arctan (T / c) / Real.pi - 1 / 2 < 0 := by
    have hScaledUpper :
        Real.arctan (T / c) / Real.pi < (Real.pi / 2) / Real.pi :=
      div_lt_div_of_pos_right hArctanUpper Real.pi_pos
    have hHalf : (Real.pi / 2) / Real.pi = 1 / 2 := by
      field_simp [ne_of_gt Real.pi_pos]
    rw [hHalf] at hScaledUpper
    exact sub_neg.mpr hScaledUpper
  rw [truncatedPerronKernel_one_eq_arctan hc, perronStepWeight_one]
  rw [(Complex.ofReal_div _ _).symm, (Complex.ofReal_sub _ _).symm,
    Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_neg hDifferenceNeg]
  rw [show
      Real.arctan (T / c) / Real.pi - 1 / 2 =
        -(Real.arctan (c / T) / Real.pi) by
      rw [hComplement.symm]
      field_simp [ne_of_gt Real.pi_pos]
      ring]
  rw [neg_neg]
  have hPi : 0 < Real.pi := Real.pi_pos
  have hScaled : Real.arctan (c / T) / Real.pi < (c / T) / Real.pi :=
    div_lt_div_of_pos_right hSmall hPi
  calc
    Real.arctan (c / T) / Real.pi < (c / T) / Real.pi := hScaled
    _ = c / (Real.pi * T) := by field_simp

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_truncatedPerronKernel_sub_stepWeight_lt
    {y c T : Real} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T -
      (perronStepWeight y : Complex)) <
      if y = 1 then c / (Real.pi * T)
      else y ^ c * min 1 (1 / (Real.pi * T * abs (Real.log y))) := by
  rcases lt_trichotomy y 1 with hy1 | hyeq | hy1
  next =>
    rw [if_neg (ne_of_lt hy1)]
    exact norm_truncatedPerronKernel_sub_stepWeight_lt_of_lt_one
      hy hy1 hc hT
  next =>
    subst y
    rw [if_pos rfl]
    exact norm_truncatedPerronKernel_one_sub_perronStepWeight_lt hc hT
  next =>
    rw [if_neg (ne_of_gt hy1)]
    exact norm_truncatedPerronKernel_sub_stepWeight_lt_of_one_lt hy1 hc hT

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_scalarPerronErrorTerm_le_majorant
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 0 < c) (hT : 0 < T) (n : Nat) :
    norm (scalarPerronErrorTerm chi x c T n) <=
      scalarPerronErrorMajorantTerm chi x c T n := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [scalarPerronErrorTerm, scalarPerronErrorMajorantTerm,
      scalarPerronSeriesTerm, scalarPerronStepTerm]
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hRatioPos : 0 < (x : Real) / (n : Real) :=
      div_pos (by exact_mod_cast hx) (by exact_mod_cast hnPos)
    have hPerron := norm_truncatedPerronKernel_sub_stepWeight_lt
      hRatioPos hc hT
    rw [scalarPerronErrorTerm, scalarPerronSeriesTerm,
      scalarPerronStepTerm, if_neg hn, if_neg hn,
      scalarPerronErrorMajorantTerm, if_neg hn]
    have hFactor :
        twistedMangoldtSequence chi n *
            truncatedPerronKernel ((x : Real) / (n : Real)) c T -
          twistedMangoldtSequence chi n *
            (perronStepWeight ((x : Real) / (n : Real)) : Complex) =
        twistedMangoldtSequence chi n *
          (truncatedPerronKernel ((x : Real) / (n : Real)) c T -
            (perronStepWeight ((x : Real) / (n : Real)) : Complex)) := by
      ring
    rw [hFactor, norm_mul]
    exact mul_le_mul_of_nonneg_left hPerron.le (norm_nonneg _)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem summable_norm_scalarPerronErrorTerm
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (fun n : Nat => norm (scalarPerronErrorTerm chi x c T n)) := by
  apply Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _)
    (fun n => norm_scalarPerronErrorTerm_le_majorant chi hx
      (lt_trans zero_lt_one hc) hT n)
    (summable_scalarPerronErrorMajorantTerm chi hx hc hT)

theorem summable_scalarPerronErrorTerm
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (scalarPerronErrorTerm chi x c T) :=
  summable_norm_iff.mp (summable_norm_scalarPerronErrorTerm chi hx hc hT)

theorem summable_scalarPerronSeriesTerm
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (scalarPerronSeriesTerm chi x c T) := by
  have hFunction : scalarPerronSeriesTerm chi x c T = fun n : Nat =>
      scalarPerronErrorTerm chi x c T n + scalarPerronStepTerm chi x n := by
    funext n
    unfold scalarPerronErrorTerm
    ring
  rw [hFunction]
  exact (summable_scalarPerronErrorTerm chi hx hc hT).add
    (summable_scalarPerronStepTerm chi)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_explicitFormulaVerticalIntegral_sub_halfSum_le
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    norm (explicitFormulaVerticalIntegral chi x c T -
      characterChebyshevHalfSum x chi) <=
      tsum (scalarPerronErrorMajorantTerm chi x c T) := by
  have hErrorNorm := summable_norm_scalarPerronErrorTerm chi hx hc hT
  have hMajorant := summable_scalarPerronErrorMajorantTerm chi hx hc hT
  have hSeries := summable_scalarPerronSeriesTerm chi hx hc hT
  have hStep := summable_scalarPerronStepTerm (x := x) chi
  rw [explicitFormulaVerticalIntegral_eq_tsum_scalarPerronSeriesTerm chi hx hc]
  rw [<- tsum_scalarPerronStepTerm_eq_characterChebyshevHalfSum chi hx]
  rw [<- hSeries.tsum_sub hStep]
  change norm (tsum (scalarPerronErrorTerm chi x c T)) <= _
  exact (norm_tsum_le_tsum_norm hErrorNorm).trans
    (hErrorNorm.tsum_le_tsum
      (fun n => norm_scalarPerronErrorTerm_le_majorant chi hx
        (lt_trans zero_lt_one hc) hT n)
      hMajorant)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_explicitFormulaVerticalIntegral_sub_halfSum_le_source
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    norm (explicitFormulaVerticalIntegral chi x c T -
      characterChebyshevHalfSum x chi) <=
      tsum (sourcePerronErrorMajorantTerm x c T) := by
  exact (norm_explicitFormulaVerticalIntegral_sub_halfSum_le chi hx hc hT).trans
    ((summable_scalarPerronErrorMajorantTerm chi hx hc hT).tsum_le_tsum
      (fun n => scalarPerronErrorMajorantTerm_le_source chi hx
        (lt_trans zero_lt_one hc) hT n)
      (summable_sourcePerronErrorMajorantTerm hx hc hT))

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Set

namespace BombieriVinogradov.SiegelWalfisz

theorem exists_vonMangoldtLSeriesNormSum_le_div :
    Exists fun C : Real => And (0 < C) (forall c : Real,
      1 < c -> c < 2 ->
        vonMangoldtLSeriesNormSum c <= C / (c - 1)) := by
  have hExist := ShiftZeroBound
  let C0 : Real := hExist.choose
  have hSpec := hExist.choose_spec
  have hC0 : 1 <= C0 := hSpec.1
  have hBound : forall delta : Real, Membership.mem (Ioo 0 1) delta ->
      -(deriv riemannZeta (1 + (delta : Complex)) /
        riemannZeta (1 + (delta : Complex))).re <= 1 / delta + C0 :=
    hSpec.2
  refine Exists.intro (1 + C0) (And.intro (by linarith) ?_)
  intro c hcLower hcUpper
  have hDelta : Membership.mem (Ioo 0 1) (c - 1) := by
    exact And.intro (sub_pos.mpr hcLower) (by linarith)
  have hRaw := hBound (c - 1) hDelta
  have hPoint : (1 : Complex) + ((c - 1 : Real) : Complex) = (c : Complex) := by
    push_cast
    ring
  have hSeriesBound : vonMangoldtLSeriesNormSum c <=
      1 / (c - 1) + C0 := by
    rw [vonMangoldtLSeriesNormSum_eq_neg_logDeriv_re hcLower]
    rw [hPoint] at hRaw
    rw [neg_div, Complex.neg_re]
    exact hRaw
  have hC0Nonneg : 0 <= C0 := le_trans zero_le_one hC0
  have hDenom : Ne (c - 1) 0 := ne_of_gt hDelta.1
  have hMulDiv : C0 / (c - 1) * (c - 1) = C0 := by
    field_simp [hDenom]
  have hC0Div : C0 <= C0 / (c - 1) := by
    nlinarith [hDelta.1, hDelta.2, hC0Nonneg, hMulDiv]
  calc
    vonMangoldtLSeriesNormSum c <= 1 / (c - 1) + C0 := hSeriesBound
    _ <= 1 / (c - 1) + C0 / (c - 1) := add_le_add_right hC0Div _
    _ = (1 + C0) / (c - 1) := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem norm_LSeriesTerm_vonMangoldt_antitone
    {c d : Real} (hcd : c <= d) (n : Nat) :
    norm (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (d : Complex) n) <=
    norm (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (c : Complex) n) := by
  rw [norm_LSeriesTerm_vonMangoldt_eq,
    norm_LSeriesTerm_vonMangoldt_eq]
  by_cases hn : n = 0
  case pos =>
    subst n
    simp
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hnRealPos : 0 < (n : Real) := by exact_mod_cast hnPos
    have hnOne : (1 : Real) <= (n : Real) := by exact_mod_cast hnPos
    have hPow := Real.rpow_le_rpow_of_exponent_le hnOne hcd
    have hReciprocal : 1 / (n : Real) ^ d <= 1 / (n : Real) ^ c :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos hnRealPos c) hPow
    calc
      ArithmeticFunction.vonMangoldt n / (n : Real) ^ d =
          ArithmeticFunction.vonMangoldt n * (1 / (n : Real) ^ d) := by ring
      _ <= ArithmeticFunction.vonMangoldt n * (1 / (n : Real) ^ c) :=
        mul_le_mul_of_nonneg_left hReciprocal
          ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt n / (n : Real) ^ c := by ring

theorem vonMangoldtLSeriesNormSum_antitone
    {c d : Real} (hc : 1 < c) (hcd : c <= d) :
    vonMangoldtLSeriesNormSum d <= vonMangoldtLSeriesNormSum c := by
  have hd : 1 < d := lt_of_lt_of_le hc hcd
  have hSummableD := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (d : Complex)) (by simpa using hd)
  have hSummableC := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (c : Complex)) (by simpa using hc)
  unfold vonMangoldtLSeriesNormSum
  exact hSummableD.norm.tsum_le_tsum
    (norm_LSeriesTerm_vonMangoldt_antitone hcd) hSummableC.norm

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem exists_vonMangoldtLSeriesNormSum_le_div_le_three :
    Exists fun C : Real => And (0 < C) (forall c : Real,
      1 < c -> c <= 3 ->
        vonMangoldtLSeriesNormSum c <= C / (c - 1)) := by
  have hExist := exists_vonMangoldtLSeriesNormSum_le_div
  let C0 : Real := hExist.choose
  have hSpec := hExist.choose_spec
  have hC0 : 0 < C0 := hSpec.1
  have hNarrow := hSpec.2
  refine Exists.intro (4 * C0) (And.intro (by positivity) ?_)
  intro c hc1 hc3
  have hDenomPos : 0 < c - 1 := sub_pos.mpr hc1
  by_cases hc2 : c < 2
  case pos =>
    have hRaw := hNarrow c hc1 hc2
    calc
      vonMangoldtLSeriesNormSum c <= C0 / (c - 1) := hRaw
      _ <= (4 * C0) / (c - 1) := by
        have hUnitNonneg : 0 <= 1 / (c - 1) := by positivity
        calc
          C0 / (c - 1) = C0 * (1 / (c - 1)) := by ring
          _ <= (4 * C0) * (1 / (c - 1)) :=
            mul_le_mul_of_nonneg_right (by nlinarith [hC0]) hUnitNonneg
          _ = (4 * C0) / (c - 1) := by ring
  case neg =>
    have hcTwo : (2 : Real) <= c := le_of_not_gt hc2
    have hMono := vonMangoldtLSeriesNormSum_antitone
      (c := (3 / 2 : Real)) (d := c) (by norm_num) (by linarith)
    have hAt := hNarrow (3 / 2 : Real) (by norm_num) (by norm_num)
    have hFixed : vonMangoldtLSeriesNormSum c <= 2 * C0 := by
      calc
        vonMangoldtLSeriesNormSum c <=
            vonMangoldtLSeriesNormSum (3 / 2 : Real) := hMono
        _ <= C0 / ((3 / 2 : Real) - 1) := hAt
        _ = 2 * C0 := by ring
    have hDenomUpper : c - 1 <= 2 := by linarith
    have hReciprocal : (1 / 2 : Real) <= 1 / (c - 1) :=
      one_div_le_one_div_of_le hDenomPos hDenomUpper
    calc
      vonMangoldtLSeriesNormSum c <= 2 * C0 := hFixed
      _ = (4 * C0) * (1 / 2 : Real) := by ring
      _ <= (4 * C0) * (1 / (c - 1)) :=
        mul_le_mul_of_nonneg_left hReciprocal (by positivity)
      _ = (4 * C0) / (c - 1) := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def endpointPerronBound (x : Nat) (c T : Real) (n : Nat) : Real :=
  if n = x then
    ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T))
  else 0

theorem sourcePerronErrorMajorantTerm_self
    {x : Nat} (hx : 0 < x) (c T : Real) :
    sourcePerronErrorMajorantTerm x c T x =
      ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) := by
  have hxNe : Ne (x : Real) 0 := by exact_mod_cast Nat.ne_of_gt hx
  rw [sourcePerronErrorMajorantTerm, if_neg (Nat.ne_of_gt hx),
    if_pos (div_self hxNe)]

theorem endpointPerronBound_nonneg
    (x : Nat) {c T : Real} (hc : 0 <= c) (hT : 0 < T) (n : Nat) :
    0 <= endpointPerronBound x c T n := by
  unfold endpointPerronBound
  split
  case isTrue =>
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (div_nonneg hc (mul_nonneg Real.pi_pos.le hT.le))
  case isFalse =>
    exact le_refl 0

theorem summable_endpointPerronBound (x : Nat) (c T : Real) :
    Summable (endpointPerronBound x c T) := by
  exact (hasSum_ite_eq x
    (ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)))).summable

theorem tsum_endpointPerronBound_eq (x : Nat) (c T : Real) :
    tsum (endpointPerronBound x c T) =
      ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) := by
  exact (hasSum_ite_eq x
    (ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)))).tsum_eq

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem half_le_log_two : (1 / 2 : Real) <= Real.log 2 := by
  have h := Real.le_log_one_add_of_nonneg (x := (1 : Real)) (by norm_num)
  norm_num at h
  exact le_trans (by norm_num : (1 / 2 : Real) <= 2 / 3) h

theorem half_le_abs_log_ratio_of_far
    {x n : Nat} (hx : 0 < x) (hn : 0 < n)
    (hfar : n <= x / 2 \/ 2 * x <= n) :
    (1 / 2 : Real) <= abs (Real.log ((x : Real) / (n : Real))) := by
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hRatioPos : 0 < (x : Real) / (n : Real) := div_pos hxReal hnReal
  have hDivMul : ((x : Real) / (n : Real)) * (n : Real) = (x : Real) := by
    field_simp [ne_of_gt hnReal]
  rcases hfar with hLower | hUpper
  case inl =>
    have hTwice : 2 * n <= x := by omega
    have hTwiceReal : (2 : Real) * (n : Real) <= (x : Real) := by
      exact_mod_cast hTwice
    have hRatio : (2 : Real) <= (x : Real) / (n : Real) := by
      nlinarith [hnReal, hDivMul, hTwiceReal]
    have hLog := Real.log_le_log (by norm_num : (0 : Real) < 2) hRatio
    have hLogNonneg : 0 <= Real.log ((x : Real) / (n : Real)) :=
      (Real.log_nonneg (by norm_num : (1 : Real) <= 2)).trans hLog
    rw [abs_of_nonneg hLogNonneg]
    exact half_le_log_two.trans hLog
  case inr =>
    have hTwiceReal : (2 : Real) * (x : Real) <= (n : Real) := by
      exact_mod_cast hUpper
    have hRatio : (x : Real) / (n : Real) <= (1 / 2 : Real) := by
      nlinarith [hnReal, hRatioPos, hDivMul, hTwiceReal]
    have hLog := Real.log_le_log hRatioPos hRatio
    have hHalfLog : Real.log (1 / 2 : Real) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hLogNonpos : Real.log ((x : Real) / (n : Real)) <= 0 := by
      rw [hHalfLog] at hLog
      nlinarith [half_le_log_two]
    rw [abs_of_nonpos hLogNonpos]
    rw [hHalfLog] at hLog
    nlinarith [half_le_log_two]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.SiegelWalfisz

theorem lower_distance_sum_eq_harmonic (x : Nat) :
    (Finset.sum (range x) (fun n : Nat =>
      1 / (((x - n : Nat) : Real)))) = (harmonic x : Real) := by
  calc
    Finset.sum (range x) (fun n : Nat =>
        1 / (((x - n : Nat) : Real))) =
      Finset.sum (range x) (fun n : Nat =>
        1 / ((((x - 1 - n) + 1 : Nat) : Real))) := by
      apply sum_congr rfl
      intro n hn
      have hnx : n < x := mem_range.mp hn
      congr 3
      omega
    _ = Finset.sum (range x) (fun k : Nat =>
        1 / (((k + 1 : Nat) : Real))) :=
      sum_range_reflect (fun k : Nat => 1 / (((k + 1 : Nat) : Real))) x
    _ = (harmonic x : Real) := by
      rw [harmonic, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]

theorem upper_distance_sum_eq_harmonic (x : Nat) :
    (Finset.sum (Ico (x + 1) (2 * x + 1)) (fun n : Nat =>
      1 / (((n - x : Nat) : Real)))) = (harmonic x : Real) := by
  rw [sum_Ico_eq_sum_range]
  have hLength : 2 * x + 1 - (x + 1) = x := by omega
  rw [hLength]
  calc
    Finset.sum (range x) (fun k : Nat =>
        1 / (((x + 1 + k - x : Nat) : Real))) =
      Finset.sum (range x) (fun k : Nat =>
        1 / (((k + 1 : Nat) : Real))) := by
      apply sum_congr rfl
      intro k hk
      congr 3
      omega
    _ = (harmonic x : Real) := by
      rw [harmonic, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem one_le_log_two_mul {x : Nat} (hx : 2 < x) :
    (1 : Real) <= Real.log (2 * (x : Real)) := by
  have hLogThree := Real.le_log_one_add_of_nonneg
    (x := (2 : Real)) (by norm_num)
  norm_num at hLogThree
  have hThree : (3 : Real) <= 2 * (x : Real) := by
    have hxThree : 3 <= x := hx
    exact_mod_cast (show 3 <= 2 * x by omega)
  exact hLogThree.trans (Real.log_le_log (by norm_num) hThree)

theorem harmonic_le_three_log_two_mul
    {x : Nat} (hx : 0 < x) :
    (harmonic x : Real) <= 3 * Real.log (2 * (x : Real)) := by
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hLogMono : Real.log (x : Real) <= Real.log (2 * (x : Real)) := by
    apply Real.log_le_log hxReal
    nlinarith [hxReal]
  have hTwoLe : (2 : Real) <= 2 * (x : Real) := by exact_mod_cast
    (show 2 <= 2 * x by omega)
  have hHalf : (1 / 2 : Real) <= Real.log (2 * (x : Real)) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hTwoLe)
  have hHarmonic : (harmonic x : Real) <= 1 + Real.log (x : Real) :=
    harmonic_le_one_add_log x
  linarith

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem endpointPerronBoundValue_le_logSquared
    {x : Nat} (hx : 2 < x) {c T : Real}
    (hc0 : 0 <= c) (hc3 : c <= 3) (hT : 0 < T) :
    ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) <=
      3 * (x : Real) * Real.log (2 * (x : Real)) ^ 2 / T := by
  have hxPos : 0 < x := lt_trans zero_lt_two hx
  have hxReal : 0 < (x : Real) := by exact_mod_cast hxPos
  have hxOne : (1 : Real) <= (x : Real) := by exact_mod_cast hxPos
  have hLogOne := one_le_log_two_mul hx
  have hLogNonneg : 0 <= Real.log (2 * (x : Real)) := le_trans zero_le_one hLogOne
  have hLambdaLog : ArithmeticFunction.vonMangoldt x <=
      Real.log (2 * (x : Real)) := by
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hxReal (by nlinarith [hxReal]))
  have hPiOne : (1 : Real) <= Real.pi := by
    linarith [Real.pi_gt_three]
  have hDenom : T <= Real.pi * T := by
    nlinarith [hT, hPiOne]
  have hReciprocal : 1 / (Real.pi * T) <= 1 / T :=
    one_div_le_one_div_of_le hT hDenom
  have hFactor : c / (Real.pi * T) <= 3 / T := by
    calc
      c / (Real.pi * T) = c * (1 / (Real.pi * T)) := by ring
      _ <= c * (1 / T) := mul_le_mul_of_nonneg_left hReciprocal hc0
      _ <= 3 * (1 / T) := by
        exact mul_le_mul_of_nonneg_right hc3 (by positivity)
      _ = 3 / T := by ring
  have hFirst : ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) <=
      Real.log (2 * (x : Real)) * (3 / T) := by
    exact mul_le_mul hLambdaLog hFactor (by positivity) hLogNonneg
  have hXL : (1 : Real) <= (x : Real) * Real.log (2 * (x : Real)) := by
    calc
      (1 : Real) = 1 * 1 := by ring
      _ <= (x : Real) * Real.log (2 * (x : Real)) :=
        mul_le_mul hxOne hLogOne zero_le_one hxReal.le
  calc
    ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) <=
        Real.log (2 * (x : Real)) * (3 / T) := hFirst
    _ = (Real.log (2 * (x : Real)) * (3 / T)) * 1 := by ring
    _ <= (Real.log (2 * (x : Real)) * (3 / T)) *
        ((x : Real) * Real.log (2 * (x : Real))) :=
      mul_le_mul_of_nonneg_left hXL (mul_nonneg hLogNonneg (by positivity))
    _ = 3 * (x : Real) * Real.log (2 * (x : Real)) ^ 2 / T := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset

namespace BombieriVinogradov.SiegelWalfisz

def lowerNearPerronBound (x : Nat) (T : Real) (n : Nat) : Real :=
  if n < x then
    8 * (x : Real) * Real.log (2 * (x : Real)) /
      (T * ((x - n : Nat) : Real))
  else 0

def upperNearPerronBound (x : Nat) (T : Real) (n : Nat) : Real :=
  if And (x < n) (n <= 2 * x) then
    8 * (x : Real) * Real.log (2 * (x : Real)) /
      (T * ((n - x : Nat) : Real))
  else 0

theorem lowerNearPerronBound_nonneg
    {x : Nat} (hx : 0 < x) {T : Real} (hT : 0 < T) (n : Nat) :
    0 <= lowerNearPerronBound x T n := by
  unfold lowerNearPerronBound
  split
  case isTrue hnx =>
    have hDist : 0 < ((x - n : Nat) : Real) := by
      exact_mod_cast Nat.sub_pos_of_lt hnx
    have hxOne : (1 : Real) <= (x : Real) := by exact_mod_cast hx
    have hLog : 0 <= Real.log (2 * (x : Real)) := by
      apply Real.log_nonneg
      nlinarith [hxOne]
    positivity
  case isFalse =>
    exact le_refl 0

theorem upperNearPerronBound_nonneg
    {x : Nat} (hx : 0 < x) {T : Real} (hT : 0 < T) (n : Nat) :
    0 <= upperNearPerronBound x T n := by
  unfold upperNearPerronBound
  split
  case isTrue hnear =>
    have hDist : 0 < ((n - x : Nat) : Real) := by
      exact_mod_cast Nat.sub_pos_of_lt hnear.1
    have hxOne : (1 : Real) <= (x : Real) := by exact_mod_cast hx
    have hLog : 0 <= Real.log (2 * (x : Real)) := by
      apply Real.log_nonneg
      nlinarith [hxOne]
    positivity
  case isFalse =>
    exact le_refl 0

theorem summable_lowerNearPerronBound (x : Nat) (T : Real) :
    Summable (lowerNearPerronBound x T) := by
  apply summable_of_ne_finset_zero (s := range x)
  intro n hnMem
  have hnx : Not (n < x) := by
    simpa only [mem_range] using hnMem
  simp [lowerNearPerronBound, hnx]

theorem summable_upperNearPerronBound (x : Nat) (T : Real) :
    Summable (upperNearPerronBound x T) := by
  apply summable_of_ne_finset_zero (s := Ico (x + 1) (2 * x + 1))
  intro n hnMem
  by_cases hnear : And (x < n) (n <= 2 * x)
  case pos =>
    exfalso
    apply hnMem
    exact mem_Ico.mpr (And.intro
      (Nat.add_one_le_iff.mpr hnear.1) (Nat.lt_succ_iff.mpr hnear.2))
  case neg =>
    simp [upperNearPerronBound, hnear]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.SiegelWalfisz

theorem tsum_lowerNearPerronBound_eq (x : Nat) (T : Real) :
    tsum (lowerNearPerronBound x T) =
      (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        (harmonic x : Real) := by
  have hTail : forall n : Nat, Not (Membership.mem (range x) n) ->
      lowerNearPerronBound x T n = 0 := by
    intro n hnMem
    have hnx : Not (n < x) := by
      simpa only [mem_range] using hnMem
    simp [lowerNearPerronBound, hnx]
  rw [tsum_eq_sum hTail]
  calc
    Finset.sum (range x) (lowerNearPerronBound x T) =
        Finset.sum (range x) (fun n : Nat =>
          (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
            (1 / (((x - n : Nat) : Real)))) := by
      apply sum_congr rfl
      intro n hnMem
      have hnx : n < x := mem_range.mp hnMem
      rw [lowerNearPerronBound, if_pos hnx]
      ring
    _ = (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        Finset.sum (range x) (fun n : Nat =>
          1 / (((x - n : Nat) : Real))) := by
      rw [Finset.mul_sum]
    _ = (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        (harmonic x : Real) := by
      rw [lower_distance_sum_eq_harmonic]

theorem tsum_upperNearPerronBound_eq (x : Nat) (T : Real) :
    tsum (upperNearPerronBound x T) =
      (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        (harmonic x : Real) := by
  have hTail : forall n : Nat,
      Not (Membership.mem (Ico (x + 1) (2 * x + 1)) n) ->
        upperNearPerronBound x T n = 0 := by
    intro n hnMem
    by_cases hnear : And (x < n) (n <= 2 * x)
    case pos =>
      exfalso
      apply hnMem
      exact mem_Ico.mpr (And.intro
        (Nat.add_one_le_iff.mpr hnear.1) (Nat.lt_succ_iff.mpr hnear.2))
    case neg =>
      simp [upperNearPerronBound, hnear]
  rw [tsum_eq_sum hTail]
  calc
    Finset.sum (Ico (x + 1) (2 * x + 1))
        (upperNearPerronBound x T) =
      Finset.sum (Ico (x + 1) (2 * x + 1)) (fun n : Nat =>
        (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
          (1 / (((n - x : Nat) : Real)))) := by
      apply sum_congr rfl
      intro n hnMem
      have hBounds := mem_Ico.mp hnMem
      have hnear : And (x < n) (n <= 2 * x) := by omega
      rw [upperNearPerronBound, if_pos hnear]
      ring
    _ = (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        Finset.sum (Ico (x + 1) (2 * x + 1)) (fun n : Nat =>
          1 / (((n - x : Nat) : Real))) := by
      rw [Finset.mul_sum]
    _ = (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        (harmonic x : Real) := by
      rw [upper_distance_sum_eq_harmonic]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem sourcePerronErrorMajorantTerm_le_farBase
    {x n : Nat} (hx : 0 < x) (hn : 0 < n)
    {c T : Real} (hT : 0 < T)
    (hfar : n <= x / 2 \/ 2 * x <= n) :
    sourcePerronErrorMajorantTerm x c T n <=
      ((x : Real) ^ c / T) *
        norm (LSeries.term
          (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
          (c : Complex) n) := by
  have hLog := half_le_abs_log_ratio_of_far hx hn hfar
  have hLogNonneg : 0 <= abs (Real.log ((x : Real) / (n : Real))) := abs_nonneg _
  have hPiTwo : (2 : Real) <= Real.pi := by
    linarith [Real.pi_gt_three]
  have hPiLog : 1 <= Real.pi *
      abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      (1 : Real) = 2 * (1 / 2) := by norm_num
      _ <= Real.pi * abs (Real.log ((x : Real) / (n : Real))) := by
        exact mul_le_mul hPiTwo hLog (by norm_num) Real.pi_pos.le
  have hDenom : T <= Real.pi * T *
      abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      T = T * 1 := by ring
      _ <= T * (Real.pi *
          abs (Real.log ((x : Real) / (n : Real)))) :=
        mul_le_mul_of_nonneg_left hPiLog hT.le
      _ = Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real))) := by ring
  have hReciprocal :
      1 / (Real.pi * T * abs (Real.log ((x : Real) / (n : Real)))) <=
        1 / T :=
    one_div_le_one_div_of_le hT hDenom
  have hRatioNe : Ne ((x : Real) / (n : Real)) 1 := by
    intro hRatio
    rw [hRatio, Real.log_one, abs_zero] at hLog
    norm_num at hLog
  rw [sourcePerronErrorMajorantTerm, if_neg (Nat.ne_of_gt hn), if_neg hRatioNe]
  calc
    ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          min 1 (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) <=
      ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) := by
      gcongr
      exact min_le_right _ _
    _ <= ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c * (1 / T)) := by
      gcongr
    _ = ((x : Real) ^ c / T) *
        norm (LSeries.term
          (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
          (c : Complex) n) := by
      rw [norm_LSeriesTerm_vonMangoldt_eq,
        Real.div_rpow (Nat.cast_nonneg x) (Nat.cast_nonneg n) c]
      ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem sourcePerronErrorMajorantTerm_nonneg
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 0 <= c) (hT : 0 < T)
    (n : Nat) :
    0 <= sourcePerronErrorMajorantTerm x c T n := by
  by_cases hn : n = 0
  case pos =>
    simp [sourcePerronErrorMajorantTerm, hn]
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hRatioPos : 0 < (x : Real) / (n : Real) :=
      div_pos (by exact_mod_cast hx) (by exact_mod_cast hnPos)
    by_cases hRatio : (x : Real) / (n : Real) = 1
    case pos =>
      rw [sourcePerronErrorMajorantTerm, if_neg hn, if_pos hRatio]
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (div_nonneg hc (mul_nonneg Real.pi_pos.le hT.le))
    case neg =>
      rw [sourcePerronErrorMajorantTerm, if_neg hn, if_neg hRatio]
      have hReciprocal : 0 <= 1 / (Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real)))) := by
        positivity
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (Real.rpow_nonneg hRatioPos.le c)
          (le_min zero_le_one hReciprocal))

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

def farSourcePerronErrorTerm
    (x : Nat) (c T : Real) (n : Nat) : Real :=
  if n <= x / 2 \/ 2 * x <= n then
    sourcePerronErrorMajorantTerm x c T n
  else 0

theorem farSourcePerronErrorTerm_nonneg
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 0 <= c) (hT : 0 < T)
    (n : Nat) :
    0 <= farSourcePerronErrorTerm x c T n := by
  unfold farSourcePerronErrorTerm
  split
  case isTrue =>
    exact sourcePerronErrorMajorantTerm_nonneg hx hc hT n
  case isFalse =>
    exact le_refl 0

theorem farSourcePerronErrorTerm_le_base
    {x : Nat} (hx : 0 < x) {c T : Real} (hT : 0 < T) (n : Nat) :
    farSourcePerronErrorTerm x c T n <=
      ((x : Real) ^ c / T) *
        norm (LSeries.term
          (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
          (c : Complex) n) := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [farSourcePerronErrorTerm, sourcePerronErrorMajorantTerm,
      LSeries.term_def]
  case neg =>
    by_cases hfar : n <= x / 2 \/ 2 * x <= n
    case pos =>
      rw [farSourcePerronErrorTerm, if_pos hfar]
      exact sourcePerronErrorMajorantTerm_le_farBase hx
        (Nat.pos_of_ne_zero hn) hT hfar
    case neg =>
      rw [farSourcePerronErrorTerm, if_neg hfar]
      positivity

theorem summable_farSourcePerronErrorTerm
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (farSourcePerronErrorTerm x c T) := by
  have hLSeries := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (c : Complex)) (by simpa using hc)
  have hBase : Summable (fun n : Nat =>
      ((x : Real) ^ c / T) *
        norm (LSeries.term
          (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
          (c : Complex) n)) :=
    hLSeries.norm.mul_left ((x : Real) ^ c / T)
  exact Summable.of_nonneg_of_le
    (fun n => farSourcePerronErrorTerm_nonneg hx
      (le_trans zero_lt_one.le hc.le) hT n)
    (farSourcePerronErrorTerm_le_base hx hT)
    hBase

theorem tsum_farSourcePerronErrorTerm_le
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    tsum (farSourcePerronErrorTerm x c T) <=
      ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c := by
  have hLSeries := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (c : Complex)) (by simpa using hc)
  have hBase : Summable (fun n : Nat =>
      ((x : Real) ^ c / T) *
        norm (LSeries.term
          (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
          (c : Complex) n)) :=
    hLSeries.norm.mul_left ((x : Real) ^ c / T)
  calc
    tsum (farSourcePerronErrorTerm x c T) <=
        tsum (fun n : Nat =>
          ((x : Real) ^ c / T) *
            norm (LSeries.term
              (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
              (c : Complex) n)) :=
      (summable_farSourcePerronErrorTerm hx hc hT).tsum_le_tsum
        (farSourcePerronErrorTerm_le_base hx hT) hBase
    _ = ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c := by
      rw [tsum_mul_left]
      rfl

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem cast_sub_div_le_abs_log_ratio_of_lt
    {x n : Nat} (hn : 0 < n) (hnx : n < x) :
    ((x - n : Nat) : Real) / (x : Real) <=
      abs (Real.log ((x : Real) / (n : Real))) := by
  have hx : 0 < x := lt_trans hn hnx
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hnxReal : (n : Real) < (x : Real) := by exact_mod_cast hnx
  have hRatioPos : 0 < (x : Real) / (n : Real) := div_pos hxReal hnReal
  have hDivMul : ((x : Real) / (n : Real)) * (n : Real) = (x : Real) := by
    field_simp [ne_of_gt hnReal]
  have hRatioOne : (1 : Real) <= (x : Real) / (n : Real) := by
    nlinarith [hnReal, hDivMul, hnxReal]
  have hLogNonneg : 0 <= Real.log ((x : Real) / (n : Real)) :=
    Real.log_nonneg hRatioOne
  have hInverse : (x : Real) / (n : Real) =
      ((n : Real) / (x : Real)) ^ (-1 : Int) := by
    rw [zpow_neg_one]
    field_simp [ne_of_gt hxReal, ne_of_gt hnReal]
  have hLogInverse : Real.log ((x : Real) / (n : Real)) =
      -Real.log ((n : Real) / (x : Real)) := by
    rw [hInverse, zpow_neg_one, Real.log_inv]
  have hBasic := Real.log_le_sub_one_of_pos (div_pos hnReal hxReal)
  have hCastSub : ((x - n : Nat) : Real) = (x : Real) - (n : Real) := by
    rw [Nat.cast_sub hnx.le]
  have hFraction : ((x : Real) - (n : Real)) / (x : Real) =
      1 - (n : Real) / (x : Real) := by
    field_simp [ne_of_gt hxReal]
  rw [abs_of_nonneg hLogNonneg, hLogInverse, hCastSub, hFraction]
  linarith

theorem cast_sub_div_le_abs_log_ratio_of_gt
    {x n : Nat} (hx : 0 < x) (hxn : x < n) :
    ((n - x : Nat) : Real) / (n : Real) <=
      abs (Real.log ((x : Real) / (n : Real))) := by
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hn : 0 < n := lt_trans hx hxn
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hxnReal : (x : Real) < (n : Real) := by exact_mod_cast hxn
  have hRatioPos : 0 < (x : Real) / (n : Real) := div_pos hxReal hnReal
  have hDivMul : ((x : Real) / (n : Real)) * (n : Real) = (x : Real) := by
    field_simp [ne_of_gt hnReal]
  have hRatioOne : (x : Real) / (n : Real) <= 1 := by
    nlinarith [hnReal, hDivMul, hxnReal]
  have hLogNonpos : Real.log ((x : Real) / (n : Real)) <= 0 :=
    Real.log_nonpos hRatioPos.le hRatioOne
  have hBasic := Real.log_le_sub_one_of_pos hRatioPos
  have hCastSub : ((n - x : Nat) : Real) = (n : Real) - (x : Real) := by
    rw [Nat.cast_sub hxn.le]
  have hFraction : ((n : Real) - (x : Real)) / (n : Real) =
      1 - (x : Real) / (n : Real) := by
    field_simp [ne_of_gt hnReal]
  rw [abs_of_nonpos hLogNonpos, hCastSub, hFraction]
  linarith

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem sourcePerronErrorMajorantTerm_le_lowerNear
    {x n : Nat} (hn : 0 < n) (hnHalf : x / 2 < n) (hnx : n < x)
    {c T : Real} (hc0 : 0 <= c) (hc3 : c <= 3) (hT : 0 < T) :
    sourcePerronErrorMajorantTerm x c T n <=
      8 * (x : Real) * Real.log (2 * (x : Real)) /
        (T * ((x - n : Nat) : Real)) := by
  have hx : 0 < x := lt_trans hn hnx
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hnxReal : (n : Real) < (x : Real) := by exact_mod_cast hnx
  have hRatioPos : 0 < (x : Real) / (n : Real) := div_pos hxReal hnReal
  have hDivMul : ((x : Real) / (n : Real)) * (n : Real) = (x : Real) := by
    field_simp [ne_of_gt hnReal]
  have hTwice : x <= 2 * n := by omega
  have hTwiceReal : (x : Real) <= 2 * (n : Real) := by exact_mod_cast hTwice
  have hRatioTwo : (x : Real) / (n : Real) <= 2 := by
    nlinarith [hnReal, hDivMul, hTwiceReal]
  have hPow : ((x : Real) / (n : Real)) ^ c <= 8 := by
    calc
      ((x : Real) / (n : Real)) ^ c <= (2 : Real) ^ c :=
        Real.rpow_le_rpow hRatioPos.le hRatioTwo hc0
      _ <= (2 : Real) ^ (3 : Real) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hc3
      _ = 8 := by norm_num
  have hnTwoX : n <= 2 * x := by omega
  have hnTwoXReal : (n : Real) <= 2 * (x : Real) := by exact_mod_cast hnTwoX
  have hLambdaLog : ArithmeticFunction.vonMangoldt n <=
      Real.log (2 * (x : Real)) := by
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hnReal hnTwoXReal)
  have hLogTwoXNonneg : 0 <= Real.log (2 * (x : Real)) := by
    apply Real.log_nonneg
    have hxOne : (1 : Real) <= (x : Real) := by exact_mod_cast hx
    nlinarith [hxOne]
  have hDistance := cast_sub_div_le_abs_log_ratio_of_lt hn hnx
  have hAbsNonneg : 0 <= abs (Real.log ((x : Real) / (n : Real))) := abs_nonneg _
  have hPiOne : (1 : Real) <= Real.pi := by
    linarith [Real.pi_gt_three]
  have hPiLog : ((x - n : Nat) : Real) / (x : Real) <=
      Real.pi * abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      ((x - n : Nat) : Real) / (x : Real) <=
          abs (Real.log ((x : Real) / (n : Real))) := hDistance
      _ = 1 * abs (Real.log ((x : Real) / (n : Real))) := by ring
      _ <= Real.pi * abs (Real.log ((x : Real) / (n : Real))) :=
        mul_le_mul_of_nonneg_right hPiOne hAbsNonneg
  have hDenom : T * (((x - n : Nat) : Real) / (x : Real)) <=
      Real.pi * T * abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      T * (((x - n : Nat) : Real) / (x : Real)) <=
          T * (Real.pi * abs (Real.log ((x : Real) / (n : Real)))) :=
        mul_le_mul_of_nonneg_left hPiLog hT.le
      _ = Real.pi * T * abs (Real.log ((x : Real) / (n : Real))) := by ring
  have hDistPos : 0 < ((x - n : Nat) : Real) := by
    exact_mod_cast Nat.sub_pos_of_lt hnx
  have hBaseDenomPos : 0 <
      T * (((x - n : Nat) : Real) / (x : Real)) := by
    positivity
  have hReciprocal :
      1 / (Real.pi * T * abs (Real.log ((x : Real) / (n : Real)))) <=
        (x : Real) / (T * ((x - n : Nat) : Real)) := by
    calc
      1 / (Real.pi * T * abs (Real.log ((x : Real) / (n : Real)))) <=
          1 / (T * (((x - n : Nat) : Real) / (x : Real))) :=
        one_div_le_one_div_of_le hBaseDenomPos hDenom
      _ = (x : Real) / (T * ((x - n : Nat) : Real)) := by
        field_simp [ne_of_gt hxReal, ne_of_gt hT, ne_of_gt hDistPos]
  have hRatioNe : Ne ((x : Real) / (n : Real)) 1 := by
    intro hRatio
    have heq := (div_eq_one_iff_eq (ne_of_gt hnReal)).mp hRatio
    nlinarith
  rw [sourcePerronErrorMajorantTerm, if_neg (Nat.ne_of_gt hn), if_neg hRatioNe]
  calc
    ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          min 1 (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) <=
      ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) := by
      gcongr
      exact min_le_right (1 : Real) _
    _ <= Real.log (2 * (x : Real)) *
        (8 * ((x : Real) / (T * ((x - n : Nat) : Real)))) := by
      exact mul_le_mul hLambdaLog
        (mul_le_mul hPow hReciprocal (by positivity) (by norm_num))
        (mul_nonneg (Real.rpow_nonneg hRatioPos.le c) (by positivity))
        hLogTwoXNonneg
    _ = 8 * (x : Real) * Real.log (2 * (x : Real)) /
        (T * ((x - n : Nat) : Real)) := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem sourcePerronErrorMajorantTerm_le_upperNear
    {x n : Nat} (hx : 0 < x) (hxn : x < n) (hnTwice : n <= 2 * x)
    {c T : Real} (hc0 : 0 <= c) (hT : 0 < T) :
    sourcePerronErrorMajorantTerm x c T n <=
      8 * (x : Real) * Real.log (2 * (x : Real)) /
        (T * ((n - x : Nat) : Real)) := by
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hn : 0 < n := lt_trans hx hxn
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hxnReal : (x : Real) < (n : Real) := by exact_mod_cast hxn
  have hnTwiceReal : (n : Real) <= 2 * (x : Real) := by exact_mod_cast hnTwice
  have hRatioPos : 0 < (x : Real) / (n : Real) := div_pos hxReal hnReal
  have hDivMul : ((x : Real) / (n : Real)) * (n : Real) = (x : Real) := by
    field_simp [ne_of_gt hnReal]
  have hRatioOne : (x : Real) / (n : Real) <= 1 := by
    nlinarith [hnReal, hDivMul, hxnReal]
  have hPow : ((x : Real) / (n : Real)) ^ c <= 1 := by
    simpa using Real.rpow_le_rpow hRatioPos.le hRatioOne hc0
  have hLambdaLog : ArithmeticFunction.vonMangoldt n <=
      Real.log (2 * (x : Real)) := by
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hnReal hnTwiceReal)
  have hLogTwoXNonneg : 0 <= Real.log (2 * (x : Real)) := by
    apply Real.log_nonneg
    have hxOne : (1 : Real) <= (x : Real) := by exact_mod_cast hx
    nlinarith [hxOne]
  have hDistance := cast_sub_div_le_abs_log_ratio_of_gt hx hxn
  have hAbsNonneg : 0 <= abs (Real.log ((x : Real) / (n : Real))) := abs_nonneg _
  have hPiOne : (1 : Real) <= Real.pi := by
    linarith [Real.pi_gt_three]
  have hPiLog : ((n - x : Nat) : Real) / (n : Real) <=
      Real.pi * abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      ((n - x : Nat) : Real) / (n : Real) <=
          abs (Real.log ((x : Real) / (n : Real))) := hDistance
      _ = 1 * abs (Real.log ((x : Real) / (n : Real))) := by ring
      _ <= Real.pi * abs (Real.log ((x : Real) / (n : Real))) :=
        mul_le_mul_of_nonneg_right hPiOne hAbsNonneg
  have hDenom : T * (((n - x : Nat) : Real) / (n : Real)) <=
      Real.pi * T * abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      T * (((n - x : Nat) : Real) / (n : Real)) <=
          T * (Real.pi * abs (Real.log ((x : Real) / (n : Real)))) :=
        mul_le_mul_of_nonneg_left hPiLog hT.le
      _ = Real.pi * T * abs (Real.log ((x : Real) / (n : Real))) := by ring
  have hDistPos : 0 < ((n - x : Nat) : Real) := by
    exact_mod_cast Nat.sub_pos_of_lt hxn
  have hBaseDenomPos : 0 <
      T * (((n - x : Nat) : Real) / (n : Real)) := by
    positivity
  have hReciprocal :
      1 / (Real.pi * T * abs (Real.log ((x : Real) / (n : Real)))) <=
        (n : Real) / (T * ((n - x : Nat) : Real)) := by
    calc
      1 / (Real.pi * T * abs (Real.log ((x : Real) / (n : Real)))) <=
          1 / (T * (((n - x : Nat) : Real) / (n : Real))) :=
        one_div_le_one_div_of_le hBaseDenomPos hDenom
      _ = (n : Real) / (T * ((n - x : Nat) : Real)) := by
        field_simp [ne_of_gt hnReal, ne_of_gt hT, ne_of_gt hDistPos]
  have hScaled : (n : Real) / (T * ((n - x : Nat) : Real)) <=
      8 * ((x : Real) / (T * ((n - x : Nat) : Real))) := by
    have hnEight : (n : Real) <= 8 * (x : Real) := by
      nlinarith [hnTwiceReal]
    have hUnitNonneg : 0 <= 1 / (T * ((n - x : Nat) : Real)) := by
      positivity
    calc
      (n : Real) / (T * ((n - x : Nat) : Real)) =
          (n : Real) * (1 / (T * ((n - x : Nat) : Real))) := by ring
      _ <= (8 * (x : Real)) *
          (1 / (T * ((n - x : Nat) : Real))) :=
        mul_le_mul_of_nonneg_right hnEight hUnitNonneg
      _ = 8 * ((x : Real) / (T * ((n - x : Nat) : Real))) := by ring
  have hRatioNe : Ne ((x : Real) / (n : Real)) 1 := by
    intro hRatio
    have heq := (div_eq_one_iff_eq (ne_of_gt hnReal)).mp hRatio
    nlinarith
  rw [sourcePerronErrorMajorantTerm, if_neg (Nat.ne_of_gt hn), if_neg hRatioNe]
  calc
    ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          min 1 (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) <=
      ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) := by
      gcongr
      exact min_le_right (1 : Real) _
    _ <= Real.log (2 * (x : Real)) *
        (1 * ((n : Real) / (T * ((n - x : Nat) : Real)))) := by
      exact mul_le_mul hLambdaLog
        (mul_le_mul hPow hReciprocal (by positivity) (by norm_num))
        (mul_nonneg (Real.rpow_nonneg hRatioPos.le c) (by positivity))
        hLogTwoXNonneg
    _ <= Real.log (2 * (x : Real)) *
        (8 * ((x : Real) / (T * ((n - x : Nat) : Real)))) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_left hScaled hLogTwoXNonneg
    _ = 8 * (x : Real) * Real.log (2 * (x : Real)) /
        (T * ((n - x : Nat) : Real)) := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem sourcePerronErrorMajorantTerm_le_decomposition
    {x : Nat} (hx : 0 < x) {c T : Real}
    (hc0 : 0 <= c) (hc3 : c <= 3) (hT : 0 < T) (n : Nat) :
    sourcePerronErrorMajorantTerm x c T n <=
      farSourcePerronErrorTerm x c T n +
        lowerNearPerronBound x T n +
        endpointPerronBound x c T n +
        upperNearPerronBound x T n := by
  by_cases hfar : n <= x / 2 \/ 2 * x <= n
  case pos =>
    rw [farSourcePerronErrorTerm, if_pos hfar]
    have hLower := lowerNearPerronBound_nonneg hx hT n
    have hEndpoint := endpointPerronBound_nonneg x hc0 hT n
    have hUpper := upperNearPerronBound_nonneg hx hT n
    linarith
  case neg =>
    rw [farSourcePerronErrorTerm, if_neg hfar]
    by_cases hnZero : n = 0
    case pos =>
      subst n
      have hxNe : Ne 0 x := Ne.symm (Nat.ne_of_gt hx)
      have hLower := lowerNearPerronBound_nonneg hx hT 0
      simpa [sourcePerronErrorMajorantTerm, endpointPerronBound,
        upperNearPerronBound, hxNe] using hLower
    case neg =>
      have hn : 0 < n := Nat.pos_of_ne_zero hnZero
      rcases lt_trichotomy n x with hnx | hnx | hxn
      case inl =>
        have hnHalf : x / 2 < n := by
          by_contra hnot
          exact hfar (Or.inl (Nat.le_of_not_gt hnot))
        have hBound := sourcePerronErrorMajorantTerm_le_lowerNear
          hn hnHalf hnx hc0 hc3 hT
        have hne : Ne n x := Nat.ne_of_lt hnx
        have hnotUpper : Not (And (x < n) (n <= 2 * x)) := by
          intro h
          exact (Nat.not_lt_of_ge hnx.le) h.1
        rw [lowerNearPerronBound, if_pos hnx,
          endpointPerronBound, if_neg hne,
          upperNearPerronBound, if_neg hnotUpper]
        simpa only [zero_add, add_zero] using hBound
      case inr.inl =>
        subst n
        have hnotLower : Not (x < x) := Nat.lt_irrefl x
        have hnotUpper : Not (And (x < x) (x <= 2 * x)) := by
          intro h
          exact hnotLower h.1
        rw [lowerNearPerronBound, if_neg hnotLower,
          endpointPerronBound, if_pos rfl,
          upperNearPerronBound, if_neg hnotUpper]
        simpa only [zero_add, add_zero] using
          le_of_eq (sourcePerronErrorMajorantTerm_self hx c T)
      case inr.inr =>
        have hnTwice : n <= 2 * x := by
          by_contra hnot
          exact hfar (Or.inr (Nat.le_of_not_ge hnot))
        have hBound := sourcePerronErrorMajorantTerm_le_upperNear
          hx hxn hnTwice hc0 hT
        have hnotLower : Not (n < x) := Nat.not_lt_of_ge hxn.le
        have hne : Ne n x := Ne.symm (Nat.ne_of_lt hxn)
        have hnear : And (x < n) (n <= 2 * x) := And.intro hxn hnTwice
        rw [lowerNearPerronBound, if_neg hnotLower,
          endpointPerronBound, if_neg hne,
          upperNearPerronBound, if_pos hnear]
        simpa only [zero_add, add_zero] using hBound

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem tsum_sourcePerronErrorMajorantTerm_le_ranges
    {x : Nat} (hx : 0 < x) {c T : Real}
    (hc1 : 1 < c) (hc3 : c <= 3) (hT : 0 < T) :
    tsum (sourcePerronErrorMajorantTerm x c T) <=
      ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c +
        2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
          (harmonic x : Real)) +
        ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) := by
  have hSource := summable_sourcePerronErrorMajorantTerm hx hc1 hT
  have hFar := summable_farSourcePerronErrorTerm hx hc1 hT
  have hLower := summable_lowerNearPerronBound x T
  have hEndpoint := summable_endpointPerronBound x c T
  have hUpper := summable_upperNearPerronBound x T
  have hAll := ((hFar.add hLower).add hEndpoint).add hUpper
  have hDecomposition :
      tsum (sourcePerronErrorMajorantTerm x c T) <=
        tsum (farSourcePerronErrorTerm x c T) +
          tsum (lowerNearPerronBound x T) +
          tsum (endpointPerronBound x c T) +
          tsum (upperNearPerronBound x T) := by
    calc
      tsum (sourcePerronErrorMajorantTerm x c T) <=
          tsum (fun n : Nat =>
            farSourcePerronErrorTerm x c T n +
              lowerNearPerronBound x T n +
              endpointPerronBound x c T n +
              upperNearPerronBound x T n) :=
        hSource.tsum_le_tsum
          (sourcePerronErrorMajorantTerm_le_decomposition hx
            (le_trans zero_lt_one.le hc1.le) hc3 hT) hAll
      _ = tsum (fun n : Nat =>
            farSourcePerronErrorTerm x c T n +
              lowerNearPerronBound x T n +
              endpointPerronBound x c T n) +
            tsum (upperNearPerronBound x T) :=
        ((hFar.add hLower).add hEndpoint).tsum_add hUpper
      _ = (tsum (fun n : Nat =>
            farSourcePerronErrorTerm x c T n +
              lowerNearPerronBound x T n) +
            tsum (endpointPerronBound x c T)) +
            tsum (upperNearPerronBound x T) := by
        rw [(hFar.add hLower).tsum_add hEndpoint]
      _ = ((tsum (farSourcePerronErrorTerm x c T) +
            tsum (lowerNearPerronBound x T)) +
            tsum (endpointPerronBound x c T)) +
            tsum (upperNearPerronBound x T) := by
        rw [hFar.tsum_add hLower]
  rw [tsum_lowerNearPerronBound_eq,
    tsum_endpointPerronBound_eq, tsum_upperNearPerronBound_eq] at hDecomposition
  calc
    tsum (sourcePerronErrorMajorantTerm x c T) <=
        tsum (farSourcePerronErrorTerm x c T) +
          (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
            (harmonic x : Real) +
          ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) +
          (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
            (harmonic x : Real) := hDecomposition
    _ <= ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c +
          (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
            (harmonic x : Real) +
          ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) +
          (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
            (harmonic x : Real) := by
      gcongr
      exact tsum_farSourcePerronErrorTerm_le hx hc1 hT
    _ = ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c +
        2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
          (harmonic x : Real)) +
        ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem exists_tsum_sourcePerronErrorMajorantTerm_le_scale :
    Exists fun C : Real => And (0 < C) (forall x : Nat, 2 < x ->
      forall c T : Real, 1 < c -> c <= 3 -> 0 < T ->
        tsum (sourcePerronErrorMajorantTerm x c T) <=
          C * (((x : Real) ^ c / (T * (c - 1))) +
            ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T))) := by
  have hExist := exists_vonMangoldtLSeriesNormSum_le_div_le_three
  let C0 : Real := hExist.choose
  have hSpec := hExist.choose_spec
  have hC0 : 0 < C0 := hSpec.1
  have hSeries := hSpec.2
  refine Exists.intro (C0 + 51) (And.intro (by linarith) ?_)
  intro x hx c T hc1 hc3 hT
  have hxPos : 0 < x := lt_trans zero_lt_two hx
  have hLogOne := one_le_log_two_mul hx
  have hLogNonneg : 0 <= Real.log (2 * (x : Real)) :=
    le_trans zero_le_one hLogOne
  have hRange := tsum_sourcePerronErrorMajorantTerm_le_ranges
    hxPos hc1 hc3 hT
  have hSeriesAt := hSeries c hc1 hc3
  have hcDenom : Ne (c - 1) 0 := ne_of_gt (sub_pos.mpr hc1)
  have hFar : ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c <=
      C0 * ((x : Real) ^ c / (T * (c - 1))) := by
    calc
      ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c <=
          ((x : Real) ^ c / T) * (C0 / (c - 1)) :=
        mul_le_mul_of_nonneg_left hSeriesAt (by positivity)
      _ = C0 * ((x : Real) ^ c / (T * (c - 1))) := by
        field_simp [ne_of_gt hT, hcDenom]
  have hHarmonic := harmonic_le_three_log_two_mul hxPos
  have hNear :
      2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        (harmonic x : Real)) <=
      48 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by
    calc
      2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
          (harmonic x : Real)) <=
        2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
          (3 * Real.log (2 * (x : Real)))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hHarmonic (by positivity)) (by norm_num)
      _ = 48 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by
        ring
  have hEndpoint := endpointPerronBoundValue_le_logSquared hx
    (le_trans zero_lt_one.le hc1.le) hc3 hT
  have hCombined : tsum (sourcePerronErrorMajorantTerm x c T) <=
      C0 * ((x : Real) ^ c / (T * (c - 1))) +
        51 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by
    calc
      tsum (sourcePerronErrorMajorantTerm x c T) <=
          ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c +
            2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
              (harmonic x : Real)) +
            ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) := hRange
      _ <= C0 * ((x : Real) ^ c / (T * (c - 1))) +
            48 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) +
            3 * (x : Real) * Real.log (2 * (x : Real)) ^ 2 / T := by
        gcongr
      _ = C0 * ((x : Real) ^ c / (T * (c - 1))) +
          51 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by ring
  have hFirstNonneg : 0 <= (x : Real) ^ c / (T * (c - 1)) := by
    positivity
  have hSecondNonneg :
      0 <= (x : Real) * Real.log (2 * (x : Real)) ^ 2 / T := by
    positivity
  calc
    tsum (sourcePerronErrorMajorantTerm x c T) <=
        C0 * ((x : Real) ^ c / (T * (c - 1))) +
          51 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := hCombined
    _ <= (C0 + 51) * (((x : Real) ^ c / (T * (c - 1))) +
        ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T)) := by
      nlinarith [mul_nonneg hC0.le hSecondNonneg,
        mul_nonneg (by norm_num : (0 : Real) <= 51) hFirstNonneg]

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem exists_norm_explicitFormulaVerticalIntegral_sub_halfSum_le_scale :
    Exists fun C : Real => And (0 < C) (forall N : Nat, forall [NeZero N],
      forall chi : DirichletCharacter Complex N, forall x : Nat, 2 < x ->
      forall c T : Real, 1 < c -> c <= 3 -> 0 < T ->
        norm (explicitFormulaVerticalIntegral chi x c T -
          characterChebyshevHalfSum x chi) <=
          C * (((x : Real) ^ c / (T * (c - 1))) +
            ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T))) := by
  have hExist := exists_tsum_sourcePerronErrorMajorantTerm_le_scale
  let C : Real := hExist.choose
  have hSpec := hExist.choose_spec
  refine Exists.intro C (And.intro hSpec.1 ?_)
  intro N hNe chi x hx c T hc1 hc3 hT
  exact (norm_explicitFormulaVerticalIntegral_sub_halfSum_le_source chi
    (lt_trans zero_lt_two hx) hc1 hT).trans
      (hSpec.2 x hx c T hc1 hc3 hT)

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem optimizedPerronScale_le
    {x : Nat} (hx : 2 < x) {T : Real} (hT : 0 < T) :
    ((x : Real) ^ optimizedPerronLine x /
        (T * (optimizedPerronLine x - 1))) +
      ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) <=
    4 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by
  have hxPos : 0 < x := lt_trans zero_lt_two hx
  have hxReal : 0 < (x : Real) := by exact_mod_cast hxPos
  have hLogOne := one_le_log_natCast hx
  have hLogPos : 0 < Real.log (x : Real) := lt_of_lt_of_le zero_lt_one hLogOne
  have hLogTwoOne := one_le_log_two_mul hx
  have hLogTwoNonneg : 0 <= Real.log (2 * (x : Real)) :=
    le_trans zero_le_one hLogTwoOne
  have hLogMono : Real.log (x : Real) <=
      Real.log (2 * (x : Real)) := by
    apply Real.log_le_log hxReal
    nlinarith [hxReal]
  have hLogSquare : Real.log (x : Real) <=
      Real.log (2 * (x : Real)) ^ 2 := by
    calc
      Real.log (x : Real) <= Real.log (2 * (x : Real)) := hLogMono
      _ = Real.log (2 * (x : Real)) * 1 := by ring
      _ <= Real.log (2 * (x : Real)) *
          Real.log (2 * (x : Real)) :=
        mul_le_mul_of_nonneg_left hLogTwoOne hLogTwoNonneg
      _ = Real.log (2 * (x : Real)) ^ 2 := by ring
  have hPower := rpow_optimizedPerronLine_eq hx
  have hLineSub : optimizedPerronLine x - 1 =
      1 / Real.log (x : Real) := by
    unfold optimizedPerronLine
    ring
  have hFirstEq :
      (x : Real) ^ optimizedPerronLine x /
          (T * (optimizedPerronLine x - 1)) =
        (x : Real) * Real.exp 1 * Real.log (x : Real) / T := by
    rw [hPower, hLineSub]
    field_simp [ne_of_gt hLogPos, ne_of_gt hT]
  have hExp : Real.exp 1 <= 3 := Real.exp_one_lt_three.le
  have hFirst :
      (x : Real) ^ optimizedPerronLine x /
          (T * (optimizedPerronLine x - 1)) <=
        3 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by
    rw [hFirstEq]
    have hXTNonneg : 0 <= (x : Real) / T := by positivity
    calc
      (x : Real) * Real.exp 1 * Real.log (x : Real) / T =
          ((x : Real) / T) * (Real.exp 1 * Real.log (x : Real)) := by ring
      _ <= ((x : Real) / T) *
          (3 * Real.log (2 * (x : Real)) ^ 2) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hExp hLogSquare hLogPos.le (by norm_num)) hXTNonneg
      _ = 3 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by ring
  linarith

end BombieriVinogradov.SiegelWalfisz

end
end

section

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz

theorem exists_norm_explicitFormulaVerticalIntegral_sub_halfSum_le_optimized :
    Exists fun C : Real => And (0 < C) (forall N : Nat, forall [NeZero N],
      forall chi : DirichletCharacter Complex N, forall x : Nat, 2 < x ->
      forall T : Real, 0 < T ->
        norm (explicitFormulaVerticalIntegral chi x (optimizedPerronLine x) T -
          characterChebyshevHalfSum x chi) <=
          C * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T)) := by
  have hExist := exists_norm_explicitFormulaVerticalIntegral_sub_halfSum_le_scale
  let C0 : Real := hExist.choose
  have hSpec := hExist.choose_spec
  have hC0 : 0 < C0 := hSpec.1
  refine Exists.intro (4 * C0) (And.intro (by positivity) ?_)
  intro N hNe chi x hx T hT
  have hLineLower := optimizedPerronLine_gt_one hx
  have hLineUpper : optimizedPerronLine x <= 3 :=
    (optimizedPerronLine_le_two hx).trans (by norm_num)
  have hGeneral := hSpec.2 N chi x hx (optimizedPerronLine x) T
    hLineLower hLineUpper hT
  have hScale := optimizedPerronScale_le hx hT
  calc
    norm (explicitFormulaVerticalIntegral chi x (optimizedPerronLine x) T -
        characterChebyshevHalfSum x chi) <=
      C0 * (((x : Real) ^ optimizedPerronLine x /
          (T * (optimizedPerronLine x - 1))) +
        ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T)) := hGeneral
    _ <= C0 *
        (4 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T)) :=
      mul_le_mul_of_nonneg_left hScale hC0.le
    _ = (4 * C0) *
        ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by ring

end BombieriVinogradov.SiegelWalfisz

end
end

namespace BVShort
open Complex DirichletCharacter

theorem local_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x M t : ℝ} (hx : 0 < x) (hM : 0 < M) (hs : 16*M^8*x < 1)
    (hp : ‖LFunctionTrivChar q (1+x)‖ ≤ M/x)
    (hd : ‖(χ^2).LFunction (1+x+2*I*t)‖ ≤ M) :
    2*M*x < ‖χ.LFunction (1+x+I*t)‖ := by
  by_contra! h
  have H := χ.norm_LFunction_product_ge_one hx t
  simp only [norm_mul,norm_pow] at H
  have H' : (1:ℝ) ≤ (M/x)^3*(2*M*x)^4*M := H.trans (by gcongr)
  have e : (M/x)^3*(2*M*x)^4*M = 16*M^8*x := by field_simp; ring
  linarith [e]

theorem local_disk {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1)
    {x M t : ℝ} (hx : 0 < x) (hM : 0 < M) (hs : 16*M^8*x < 1)
    (hp : ‖LFunctionTrivChar q (1+x)‖ ≤ M/x)
    (hd : ‖(χ^2).LFunction (1+x+2*I*t)‖ ≤ M)
    (D : ∀ z ∈ Metric.closedBall (1+x+I*t) (3*x/2), ‖deriv χ.LFunction z‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall (1+x+I*t) (3*x/2)) :
    M*x/2 < ‖χ.LFunction z‖ ∧ ‖deriv χ.LFunction z / χ.LFunction z‖ ≤ 2/x := by
  let c : ℂ := 1+x+I*t
  have hc : c ∈ Metric.closedBall c (3*x/2) := Metric.mem_closedBall_self (by positivity)
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (differentiable_LFunction hn z)) D (convex_closedBall c _) hz hc
  have hb : ‖c-z‖ ≤ 3*x/2 := by rw [←dist_eq_norm,dist_comm]; exact hz
  have hh := local_lower χ hx hM hs hp hd
  change 2*M*x < ‖χ.LFunction c‖ at hh
  have hl : M*x/2 < ‖χ.LFunction z‖ := by
    linarith [norm_sub_norm_le (χ.LFunction c) (χ.LFunction z), mul_le_mul_of_nonneg_left hb hM.le]
  refine ⟨hl, ?_⟩
  rw [norm_div, div_le_div_iff₀ (lt_trans (by positivity) hl) hx]
  nlinarith [mul_le_mul_of_nonneg_right (D z hz) hx.le]
end BVShort

namespace BVShort
open Complex DirichletCharacter Filter
open scoped Topology
lemma principal_le_zeta {q : ℕ} [NeZero q] {u : ℝ} (hu : 1 < u) :
    ‖LFunctionTrivChar q u‖ ≤ ‖riemannZeta u‖ := by
  have h : (u:ℂ) ≠ 1 := by exact_mod_cast hu.ne'
  rw [LFunctionTrivChar_eq_mul_riemannZeta h, norm_mul, norm_prod]
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro p hp
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
  have ha : 0 ≤ (p:ℝ)^(-u) := by positivity
  have hb := Real.rpow_le_one_of_one_le_of_nonpos h1 (show -u ≤ 0 by linarith)
  have e : (1:ℂ) - (p:ℂ)^(-(u:ℂ)) = ((1-(p:ℝ)^(-u):ℝ):ℂ) := by
    push_cast; rw [Complex.ofReal_cpow (by positivity)]; simp
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
lemma principal_uniform : ∀ᶠ u : ℝ in 𝓝[>] 1, ∀ (q : ℕ) [NeZero q],
    ‖LFunctionTrivChar q u‖ ≤ 2 / (u-1) := by
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (by
      intro x hx; change (x:ℂ) ≠ 1; exact_mod_cast (show 1 < x from hx).ne')
  have hh := (riemannZeta_residue_one.comp ht).norm.eventually (gt_mem_nhds (show ‖(1:ℂ)‖ < 2 by norm_num))
  filter_upwards [hh, eventually_mem_nhdsWithin] with u hu hu1
  have hu' : 1 < u := hu1
  intro q _
  apply (principal_le_zeta hu').trans
  apply (le_div_iff₀ (sub_pos.mpr hu')).mpr
  change ‖((u:ℂ)-1)*riemannZeta u‖ < 2 at hu
  rw [norm_mul, ←ofReal_one, ←ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hu')] at hu
  simpa [mul_comm] using hu.le
end BVShort

end

section

open Complex Filter LSeries Metric Set Topology
namespace BVHeight
noncomputable section
variable (t : ℝ)
lemma hre {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : 1/4 < s.re := by
  have h := Complex.abs_re_le_norm (s-(2+I*t))
  rw [mem_ball, dist_eq_norm] at hs
  norm_num [sub_re, add_re, mul_re] at h
  linarith [neg_abs_le (s.re-2)]
lemma hnorm {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : ‖s‖ ≤ (4+|t|) := by
  rw [mem_ball, dist_eq_norm] at hs
  have h := norm_sub_norm_le s (2+I*t)
  have h' := norm_add_le (2:ℂ) (I*t)
  simp [Real.norm_eq_abs] at h'
  linarith

noncomputable def characterLBlock {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : ZMod N, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)

theorem characterLBlock_recenter {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    characterLBlock χ k s =
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) := by
  rw [characterLBlock]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [χ.sum_eq_zero_of_ne_one hχ, zero_mul, sub_zero]

theorem characterLBlock_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) :
    DifferentiableOn ℂ (characterLBlock χ k) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [show characterLBlock χ k = fun s ↦
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) by
    funext s
    exact characterLBlock_recenter χ hχ k s]
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    rw [χ.map_zero' hN]
    simp
  · have hx : ((k * N + j.val : ℕ) : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by
        have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        omega)
    have hy : ((((k + 1) * N : ℕ) : ℂ)) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (NeZero.ne N))
    exact (((differentiableAt_id.neg).const_cpow (Or.inl hx)).sub
      ((differentiableAt_id.neg).const_cpow (Or.inl hy))).const_mul (χ j)

theorem norm_cpow_neg_sub_le {s : ℂ} {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hre : (1 / 4 : ℝ) ≤ s.re) (hs : ‖s‖ ≤ (4+|t|)) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤
      (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    subst s
    norm_num at hre
  have hderiv (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivWithinAt (fun u : ℝ ↦ (u : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s - 1)) (Icc x y) t := by
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (lt_of_lt_of_le zero_lt_one (hx.trans ht.1)))
      hs0).hasDerivWithinAt
  have hbound (u : ℝ) (ht : u ∈ Icc x y) :
      ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ (4+|t|) * x ^ (-5 / 4 : ℝ) := by
    have htpos : 0 < u := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
    have hpow_exp : u ^ (-s.re - 1) ≤ u ^ (-5 / 4 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact hx.trans ht.1
      · linarith
    have hpow_base : u ^ (-5 / 4 : ℝ) ≤ x ^ (-5 / 4 : ℝ) := by
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) ht.1 (by norm_num)
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    exact mul_le_mul hs (hpow_exp.trans hpow_base) (Real.rpow_nonneg htpos.le _) (by positivity)
  have hmv := (convex_Icc x y : Convex ℝ (Icc x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hmv
  calc
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖
        ≤ ((4+|t|) * x ^ (-5 / 4 : ℝ)) * (y - x) := hmv
    _ = (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by ring

noncomputable def characterLBlockMajorant (N k : ℕ) : ℝ :=
  (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)

theorem norm_characterLBlock_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) {s : ℂ}
    (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) :
    ‖characterLBlock χ k s‖ ≤ characterLBlockMajorant t N k := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [characterLBlock_recenter χ hχ]
  calc
    ‖∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ j : ZMod N, ‖χ j *
          (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : ZMod N,
        (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        rw [χ.map_zero' hN]
        simp only [zero_mul, norm_zero]
        positivity
      · have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        have hxoneNat : 1 ≤ k * N + j.val := by omega
        have hxyNat : k * N + j.val ≤ (k + 1) * N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hlenNat : (k + 1) * N - (k * N + j.val) ≤ N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hxkNat : k + 1 ≤ k * N + j.val := by
          have hNp := NeZero.pos N
          have hk : k ≤ k * N := by
            simpa using Nat.mul_le_mul_left k hNp
          omega
        have hxone : (1 : ℝ) ≤ (k * N + j.val : ℕ) := by exact_mod_cast hxoneNat
        have hxy : ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) := by
          exact_mod_cast hxyNat
        have hlen : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
          rw [← Nat.cast_sub hxyNat]
          exact_mod_cast hlenNat
        have hxk : (((k + 1 : ℕ) : ℝ)) ≤ (k * N + j.val : ℕ) := by
          exact_mod_cast hxkNat
        have hpow : ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hxk (by norm_num)
        have hvar := norm_cpow_neg_sub_le t hxone hxy
          (le_of_lt (hre t hs))
          (hnorm t hs)
        rw [norm_mul]
        calc
          ‖χ j‖ * ‖((k * N + j.val : ℕ) : ℂ) ^ (-s) -
              (((k + 1) * N : ℕ) : ℂ) ^ (-s)‖
              ≤ ‖χ j‖ * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hvar (norm_nonneg _)
          _ ≤ 1 * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) := by
            gcongr
            exact χ.norm_le_one j
          _ = (4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by ring
          _ ≤ (4+|t|) * (N : ℝ) *
                ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlen (by positivity)) (Real.rpow_nonneg (by positivity) _)
          _ ≤ (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = characterLBlockMajorant t N k := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [characterLBlockMajorant]
      ring

noncomputable def characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' k : ℕ, characterLBlock χ k s

theorem characterLBlockMajorant_summable (N : ℕ) :
    Summable (characterLBlockMajorant t N) := by
  have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hshift := (summable_nat_add_iff 1).mpr hp
  change Summable (fun k : ℕ ↦
    (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ))
  exact hshift.mul_left ((4+|t|) * (N : ℝ) ^ 2)

theorem characterLBlockSeries_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (characterLBlockSeries χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  change DifferentiableOn ℂ (fun s ↦ ∑' k : ℕ, characterLBlock χ k s)
    (ball (2+I*t : ℂ) (7/4 : ℝ))
  exact Complex.differentiableOn_tsum_of_summable_norm
    (characterLBlockMajorant_summable t N)
    (fun k ↦ characterLBlock_differentiableOn t χ hχ k)
    (by exact Metric.isOpen_ball)
    (fun k s hs ↦ norm_characterLBlock_le t χ hχ k hs)

theorem LFunction_eq_characterLBlockSeries_of_one_lt_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hN : N ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = characterLBlockSeries χ s ∧ Summable (fun k => characterLBlock χ k s) := by
  have hzero : (fun n : ℕ ↦ χ n) 0 = 0 := by
    simpa using χ.map_zero' hN
  have hsum : Summable (fun n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) := by
    rw [← funext (LSeries.term_def₀ hzero s)]
    exact DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hterm (j : ZMod N) (k : ℕ) :
      χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) =
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
    have hcast : ((j.val + N * k : ℕ) : ZMod N) = j := by
      simp [Nat.cast_add, Nat.cast_mul]
    rw [hcast]
    congr 2
    simp only [Nat.add_comm, Nat.mul_comm]
  have hsub (j : ZMod N) :
      Summable (fun k : ℕ ↦ χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun k : ℕ ↦ j.val + N * k) := by
      intro a b hab
      exact Nat.mul_left_cancel (NeZero.pos N) (Nat.add_left_cancel hab)
    have h := hsum.comp_injective hinj
    exact h.congr (hterm j)
  have hswap := Summable.tsum_finsetSum (s := Finset.univ)
    (fun j _hj ↦ hsub j)
  refine ⟨?_, ?_⟩
  · exact calc
    χ.LFunction s = LSeries (χ ·) s := DirichletCharacter.LFunction_eq_LSeries χ hs
    _ = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by
      rw [LSeries_def₀ hzero]
      congr 1
      funext n
      rw [Complex.cpow_neg, div_eq_mul_inv]
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) :=
      Nat.sumByResidueClasses hsum N
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact tsum_congr (hterm j)
    _ = ∑' k : ℕ, ∑ j : ZMod N,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      simpa only [Finset.mem_univ, ↓reduceIte] using hswap.symm
    _ = characterLBlockSeries χ s := rfl

  · classical
    have aux (S : Finset (ZMod N)) : Summable (fun k : ℕ => ∑ j ∈ S, χ j * ((k*N+j.val:ℕ):ℂ)^(-s)) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih => simpa [Finset.sum_insert hj] using (hsub j).add ih
    exact aux _

theorem LFunction_eq_characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : χ.LFunction s = characterLBlockSeries χ s := by
  have hL : AnalyticOnNhd ℂ (χ.LFunction) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd
      Metric.isOpen_ball
  have hB : AnalyticOnNhd ℂ (characterLBlockSeries χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (characterLBlockSeries_differentiableOn t χ hχ).analyticOnNhd Metric.isOpen_ball
  have h2 : (2+I*t : ℂ) ∈ (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
    rw [mem_ball]
    norm_num
  have heq : χ.LFunction =ᶠ[𝓝 (2+I*t : ℂ)] characterLBlockSeries χ := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2+I*t : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num [mul_re])
    filter_upwards [hV] with z hz
    exact (LFunction_eq_characterLBlockSeries_of_one_lt_re χ (by rintro rfl; exact hχ (Subsingleton.elim _ _)) hz).1
  exact hL.eqOn_of_preconnected_of_eventuallyEq hB
    (convex_ball (2+I*t : ℂ) (7 / 4 : ℝ)).isPreconnected h2 heq hs

private theorem sum_zmod_val_inv_le_harmonic_bv622 (N : ℕ) [NeZero N] :
    ∑ j : ZMod N, ((j.val : ℝ)⁻¹) ≤ 2 * (harmonic N : ℝ) := by
  calc
    ∑ j : ZMod N, ((j.val : ℝ)⁻¹) = ∑ i : Fin N, ((i.val : ℝ)⁻¹) := by
      symm
      apply Fintype.sum_equiv (ZMod.finEquiv N).toEquiv
      intro i
      change ((i.val : ℝ)⁻¹) = ((((ZMod.finEquiv N) i).val : ℝ)⁻¹)
      congr 2
      obtain _ | n := N
      · exact (NeZero.ne 0 rfl).elim
      · rfl
    _ ≤ ∑ i : Fin N, 2 * ((((i.val + 1 : ℕ) : ℝ))⁻¹) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · have hipos : (0 : ℝ) < i.val := by exact_mod_cast Nat.pos_of_ne_zero hi0
        have hisucc : (0 : ℝ) < i.val + 1 := by positivity
        rw [← one_div, ← div_eq_mul_inv]
        norm_num only [Nat.cast_add, Nat.cast_one]
        rw [div_le_div_iff₀ hipos hisucc]
        norm_num
        have hiNat : i.val + 1 ≤ 2 * i.val := by omega
        exact_mod_cast hiNat
    _ = 2 * (harmonic N : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_fin_eq_sum_range, harmonic, Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro x hx
      simp [Finset.mem_range.mp hx]

private lemma weight {s : ℂ} {x U : ℝ} (hx : 1 ≤ x) (hxU : x ≤ U)
    (h : (1-s.re)*Real.log U ≤ 1) : ‖(x:ℂ)^(-s)‖ ≤ Real.exp 1 / x := by
  have xp : 0 < x := by linarith
  rw [norm_cpow_eq_rpow_re_of_pos xp, neg_re, le_div_iff₀ xp]
  nth_rw 2 [← Real.rpow_one x]
  rw [← Real.rpow_add xp]
  rw [Real.rpow_def_of_pos xp, Real.exp_le_exp]
  by_cases hs : 0 ≤ 1-s.re
  · nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_log xp hxU) hs]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) (Real.log_nonneg hx)]

private lemma first {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hn1 : N ≠ 1)
    {s : ℂ} {U : ℝ} (hN : (N:ℝ) ≤ U) (h : (1-s.re)*Real.log U ≤ 1) :
    ‖characterLBlock χ 0 s‖ ≤ Real.exp 1 * (2*(1+Real.log N)) := by
  simp only [characterLBlock, zero_mul, zero_add]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j : ZMod N, Real.exp 1 * (j.val : ℝ)⁻¹ := by
      apply Finset.sum_le_sum; intro j _
      by_cases hj : j = 0
      · subst j; simp [χ.map_zero' hn1]
      have hv : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero j).mpr hj)
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one j)).trans
      simpa only [ofReal_natCast, div_eq_mul_inv] using weight (s:=s) (x:=(j.val:ℝ)) (by exact_mod_cast hv)
        ((show (j.val:ℝ) ≤ N by exact_mod_cast j.val_lt.le).trans hN) h
    _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact (sum_zmod_val_inv_le_harmonic_bv622 N).trans (by gcongr; exact harmonic_le_one_add_log N)

private lemma middle {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (k : ℕ) {s : ℂ} {U : ℝ} (hN : ((k+2:ℕ):ℝ)*N ≤ U) (h : (1-s.re)*Real.log U ≤ 1) :
    ‖characterLBlock χ (k+1) s‖ ≤ Real.exp 1 / (k+1) := by
  have hp : 0 < ((k+1)*N) := Nat.mul_pos (by omega) (NeZero.pos N)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : ZMod N, Real.exp 1 / (((k+1)*N:ℕ):ℝ) := by
      apply Finset.sum_le_sum; intro j _
      let n := (k+1)*N+j.val
      have hn : 1 ≤ n := by dsimp [n]; omega
      have hnu : n ≤ (k+2)*N := by
        dsimp [n]
        have hj := j.val_lt
        nlinarith
      rw [norm_mul]; apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one j)).trans
      change ‖(n:ℂ)^(-s)‖ ≤ _
      rw [← Complex.ofReal_natCast n]
      apply (weight (s:=s) (x:=(n:ℝ)) (by exact_mod_cast hn) ((show (n:ℝ) ≤ ((k+2:ℕ):ℝ)*N by exact_mod_cast hnu).trans hN) h).trans
      gcongr; first | exact_mod_cast hp | exact_mod_cast Nat.le_add_right ((k+1)*N) j.val
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [NeZero.ne N]

noncomputable def tailC : ℝ := ∑' i : ℕ, ((i+1:ℕ):ℝ)^(-9/8:ℝ)
private lemma tail_sum : Summable (fun i : ℕ => ((i+1:ℕ):ℝ)^(-9/8:ℝ)) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))

theorem split_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hn : χ ≠ 1)
    {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (K : ℕ) {U : ℝ} (hU : ((K+2:ℕ):ℝ)*N ≤ U)
    (h : (1-s.re)*Real.log U ≤ 1) (hK : ((4+|t|)*(N:ℝ)^2)^8 ≤ K) :
    ‖χ.LFunction s‖ ≤ Real.exp 1 * (2*(1+Real.log N) + (1+Real.log K)) + tailC := by
  let f := fun i => ‖characterLBlock χ i s‖
  have hf : Summable f := (characterLBlockMajorant_summable t N).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun i => norm_characterLBlock_le t χ hn i hs)
  rw [LFunction_eq_characterLBlockSeries t χ hn hs, characterLBlockSeries]
  apply (norm_tsum_le_tsum_norm hf).trans
  change ∑' i, f i ≤ _
  rw [← hf.sum_add_tsum_nat_add (K+1), Finset.sum_range_succ' f K]
  have hfirst := first χ (by rintro rfl; exact hn (Subsingleton.elim _ _)) (show (N:ℝ) ≤ U by apply le_trans _ hU; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) K, Nat.cast_nonneg (α:=ℝ) N, mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) N)]) h
  have hmid : ∑ i ∈ Finset.range K, f (i+1) ≤ Real.exp 1 * (1+Real.log K) := by
    calc
      _ ≤ ∑ i ∈ Finset.range K, Real.exp 1 * (((i+1:ℕ):ℝ)⁻¹) := by
        apply Finset.sum_le_sum; intro i hi
        simpa only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using middle χ i (s:=s) (U:=U) (by apply le_trans _ hU; gcongr; exact (Finset.mem_range.mp hi).le) h
      _ = Real.exp 1 * (harmonic K : ℝ) := by simp [harmonic, Finset.mul_sum]
      _ ≤ _ := by gcongr; exact harmonic_le_one_add_log K
  have htail : (∑' i : ℕ, f (i+(K+1))) ≤ tailC := by
    apply Summable.tsum_le_tsum _ ((summable_nat_add_iff _).mpr hf) tail_sum
    intro i
    let y : ℝ := ((i+(K+1)+1:ℕ):ℝ)
    have yp : 0 < y := by dsimp [y]; positivity
    have hy : (K:ℝ) ≤ y := by dsimp [y]; exact_mod_cast (by omega : K ≤ i+(K+1)+1)
    have hco : (4+|t|)*(N:ℝ)^2 ≤ y^(1/8:ℝ) := by
      have hh := Real.rpow_le_rpow (show 0 ≤ ((4+|t|)*(N:ℝ)^2)^8 by positivity) (hK.trans hy) (by norm_num : 0 ≤ (1/8:ℝ))
      rwa [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity), show (↑(8:ℕ):ℝ)*(1/8)=1 by norm_num, Real.rpow_one] at hh
    apply (norm_characterLBlock_le t χ hn _ hs).trans
    change (4+|t|)*(N:ℝ)^2*y^(-5/4:ℝ) ≤ _
    calc
      _ ≤ y^(1/8:ℝ)*y^(-5/4:ℝ) := by gcongr
      _ = y^(-9/8:ℝ) := by rw [← Real.rpow_add yp]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) (by dsimp [y]; exact_mod_cast (by omega : i+1 ≤ i+(K+1)+1)) (by norm_num)
  change f 0 ≤ _ at hfirst
  linarith

noncomputable def Q (N : ℕ) (t : ℝ) := 2+(N:ℝ)*(2+|t|)
noncomputable def C := 30*Real.exp 1 + |tailC|
lemma Q_ge {N : ℕ} [NeZero N] : 4+|t| ≤ Q N t := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  unfold Q; nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ 2+|t| by positivity)]
lemma logQ_ge {N : ℕ} [NeZero N] : 1 ≤ Real.log (Q N t) := by
  rw [← Real.exp_le_exp, Real.exp_log (by linarith [Q_ge (N:=N) t, abs_nonneg t])]
  linarith [Real.exp_one_lt_d9, Q_ge (N:=N) t, abs_nonneg t]

theorem disk_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hn : χ ≠ 1)
    {s : ℂ} (hs : dist s (1+I*t) ≤ 1/(26*Real.log (Q N t))) :
    ‖χ.LFunction s‖ ≤ C*Real.log (Q N t) := by
  let A := Q N t
  have hA : 4 ≤ A := by linarith [Q_ge (N:=N) t, abs_nonneg t]
  have ha : 1 ≤ Real.log A := logQ_ge t
  have hN : (N:ℝ) ≤ A := by dsimp [A,Q]; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (abs_nonneg t)]
  let K := ⌈A^24⌉₊
  have hk : A^24 ≤ (K:ℝ) := Nat.le_ceil _
  have hk' : (K:ℝ) < A^24 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk2 : (K:ℝ)+2 ≤ A^25 := by
    rw [pow_succ]; nlinarith [show (1:ℝ) ≤ A^24 by exact one_le_pow₀ (by linarith) ]
  have hk0 : (0:ℝ) < K := lt_of_lt_of_le (by positivity) hk
  have hlk := Real.log_le_log hk0 (show (K:ℝ) ≤ A^25 by linarith)
  rw [Real.log_pow] at hlk
  have hln := Real.log_le_log (show (0:ℝ) < N by exact_mod_cast NeZero.pos N) hN
  change dist s _ ≤ 1/(26*Real.log A) at hs
  have hw := (le_div_iff₀ (by positivity : 0 < 26*Real.log A)).mp hs
  have hd : dist s (1+I*t) ≤ 1/26 := by nlinarith [mul_le_mul_of_nonneg_left ha (dist_nonneg (x:=s) (y:=1+I*t))]
  have hD : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
    have H := dist_triangle s (1+I*t) (2+I*t)
    rw [dist_add_right] at H; norm_num [dist_eq_norm] at H hd ⊢; linarith
  apply (split_bound t χ hn hD K (U:=A^26) (by
    push_cast; rw [pow_succ A 25]; gcongr) (by
    rw [Real.log_pow]; have hv := abs_re_le_norm (s-(1+I*t))
    norm_num [sub_re, add_re, mul_re] at hv
    rw [dist_eq_norm] at hw
    norm_num only [Nat.cast_ofNat]
    apply le_trans _ hw
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [neg_le_abs (s.re-1)]) (by
    apply le_trans _ hk
    calc
      _ ≤ (A*A^2)^8 := by gcongr; exact Q_ge t
      _ = _ := by ring)).trans
  change _ ≤ C*Real.log A
  norm_num only [Nat.cast_ofNat] at hlk
  unfold C; have he := Real.exp_pos 1
  nlinarith [mul_le_mul_of_nonneg_left hln he.le, mul_le_mul_of_nonneg_left hlk he.le,
    mul_le_mul_of_nonneg_left ha (abs_nonneg tailC), le_abs_self tailC,
    mul_le_mul_of_nonneg_left ha he.le]

theorem deriv_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hn : χ ≠ 1)
    {s : ℂ} (hs : dist s (1+I*t) ≤ 1/(52*Real.log (Q N t))) :
    ‖deriv χ.LFunction s‖ ≤ 52*C*(Real.log (Q N t))^2 := by
  have h := logQ_ge (N:=N) t
  let R := 1/(52*Real.log (Q N t))
  have hr : 0 < R := by dsimp [R]; positivity
  have H := norm_deriv_le_of_forall_mem_sphere_norm_le (f:=χ.LFunction) (c:=s) hr
    (DirichletCharacter.differentiable_LFunction hn).diffContOnCl (C:=C*Real.log (Q N t)) (by
      intro z hz; apply disk_bound t χ hn
      apply (dist_triangle z s _).trans
      rw [mem_sphere_iff_norm] at hz
      rw [dist_eq_norm z s, hz]; change R+_ ≤ _
      have hh : R+R = 1/(26*Real.log (Q N t)) := by dsimp [R]; ring
      rw [← hh]; gcongr)
  apply H.trans_eq; dsimp [R]; rw [div_div_eq_mul_div, div_one]; ring

private noncomputable def mean {N : ℕ} (χ : DirichletCharacter ℂ N) [NeZero N] : ℂ :=
  (∑ j : ZMod N, χ j) / N
private lemma mean_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ‖mean χ‖ ≤ 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [mean, norm_div, Complex.norm_natCast, div_le_iff₀ hn, one_mul]
  apply (norm_sum_le _ _).trans
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun (j : ZMod N) _ => χ.norm_le_one j)
private noncomputable def prim (N k : ℕ) (s : ℂ) : ℂ :=
  (((k*N:ℕ):ℂ)^(-s+1))/(-s+1)
private lemma prim_le {N k : ℕ} (hk : 0 < k*N) {s : ℂ} (hs : 1 < s.re) :
    ‖prim N k s‖ ≤ 1/‖-s+1‖ := by
  rw [prim,norm_div]; gcongr
  rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hk)]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk); simp; linarith

private lemma error_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (hr : 1 < s.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖characterLBlock χ k s - mean χ * (prim N (k+1) s - prim N k s)‖ ≤
    2*(4+|t|)*(N:ℝ)^2*(k:ℝ)^(-5/4:ℝ) := by
  let a : ℝ := (k*N:ℕ)
  let b : ℝ := ((k+1)*N:ℕ)
  let F := fun x : ℝ => (x:ℂ)^(-s)
  have hka : (k:ℝ) ≤ a := by dsimp [a]; exact_mod_cast (Nat.le_mul_of_pos_right k (NeZero.pos N))
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hab : b-a=N := by dsimp [a,b]; push_cast; ring
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hab' : a ≤ b := by linarith
  have var (x : ℝ) (hx : x ∈ Icc a b) : ‖F x - F b‖ ≤ (4+|t|)*N*(k:ℝ)^(-5/4:ℝ) := by
    apply (norm_cpow_neg_sub_le t (hk1.trans (hka.trans hx.1)) hx.2 (hre t hs).le (hnorm t hs)).trans
    apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by positivity))
      (Real.rpow_le_rpow_of_nonpos (by positivity) (hka.trans hx.1) (by norm_num)) (Real.rpow_nonneg (by linarith [hx.1]) _) (by positivity)
  let S := ∑ j : ZMod N, χ j
  have H1 : ‖characterLBlock χ k s-S*F b‖ ≤ N*((4+|t|)*N*(k:ℝ)^(-5/4:ℝ)) := by
    unfold characterLBlock; dsimp only [S]; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : ZMod N, (4+|t|)*N*(k:ℝ)^(-5/4:ℝ) := by
        apply Finset.sum_le_sum; intro j _; rw [← mul_sub,norm_mul]
        apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one j)).trans
        simpa only [F,ofReal_natCast] using var ((k*N+j.val:ℕ):ℝ) (by
          change _ ≤ _ ∧ _ ≤ _; dsimp [a,b]; exact_mod_cast (show k*N ≤ k*N+j.val ∧ k*N+j.val ≤ (k+1)*N by have := j.val_lt; constructor <;> nlinarith))
      _ = _ := by simp
  have intF : IntervalIntegrable F MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x hx; apply (hasDerivAt_ofReal_cpow_const (x:=x) _ _).continuousAt.continuousWithinAt
    · rw [uIcc_of_le hab'] at hx; linarith [hx.1]
    · intro H; have H' := congrArg Complex.re H; simp at H'; linarith
  have H2 := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (f:=fun x => F b - F x) (C:=(4+|t|)*N*(k:ℝ)^(-5/4:ℝ)) (by
    intro x hx; rw [uIoc_of_le hab'] at hx; rw [norm_sub_rev]; exact var _ ⟨hx.1.le,hx.2⟩)
  rw [intervalIntegral.integral_sub intervalIntegrable_const intF, intervalIntegral.integral_const, hab,abs_of_pos hn] at H2
  have he : (∫ x in a..b, F x) = prim N (k+1) s - prim N k s := by
    dsimp only [F]; rw [integral_cpow (Or.inr ⟨by intro H; have hh := congrArg Complex.re H; simp at hh; linarith, by rw [uIcc_of_le hab']; intro hh; linarith [hh.1]⟩),sub_div]; simp [prim,a,b]
  rw [he, Complex.real_smul] at H2
  have he' : mean χ*(N:ℂ)=S := by dsimp [mean,S]; field_simp [NeZero.ne N]
  calc
    _ = ‖(characterLBlock χ k s-S*F b)+mean χ*((N:ℂ)*F b-(prim N (k+1) s-prim N k s))‖ := by congr 1; rw [← he']; ring
    _ ≤ _ := by apply (norm_add_le _ _).trans; rw [norm_mul]; have hm := mean_le χ; push_cast at H2; nlinarith [mul_le_of_le_one_left (norm_nonneg ((N:ℂ)*F b-(prim N (k+1) s-prim N k s))) hm]

private lemma sum_tail_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (hr : 1 < s.re) (K m : ℕ) (hK : ((4+|t|)*(N:ℝ)^2)^8 ≤ K) :
    ‖∑ i ∈ Finset.range m, characterLBlock χ (K+1+i) s‖ ≤ 2*tailC+2/‖-s+1‖ := by
  let p := fun i => prim N (K+1+i) s
  let f := fun i => characterLBlock χ (K+1+i) s
  let e := fun i => f i-mean χ*(p (i+1)-p i)
  have err (i : ℕ) : ‖e i‖ ≤ 2*((i+1:ℕ):ℝ)^(-9/8:ℝ) := by
    let y : ℝ := ((K+1+i:ℕ):ℝ)
    have yp : 0 < y := by dsimp [y]; positivity
    have hy : (K:ℝ) ≤ y := by dsimp [y]; exact_mod_cast (by omega : K ≤ K+1+i)
    have hco : (4+|t|)*(N:ℝ)^2 ≤ y^(1/8:ℝ) := by
      have hh := Real.rpow_le_rpow (show 0 ≤ ((4+|t|)*(N:ℝ)^2)^8 by positivity) (hK.trans hy) (by norm_num : 0 ≤ (1/8:ℝ))
      rwa [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity), show (↑(8:ℕ):ℝ)*(1/8)=1 by norm_num, Real.rpow_one] at hh
    apply (error_le t χ hs hr (k:=K+1+i) (by omega)).trans
    change 2*(4+|t|)*(N:ℝ)^2*y^(-5/4:ℝ) ≤ _
    calc
      _ = 2*(((4+|t|)*(N:ℝ)^2)*y^(-5/4:ℝ)) := by ring
      _ ≤ 2*(y^(1/8:ℝ)*y^(-5/4:ℝ)) := by gcongr
      _ = 2*y^(-9/8:ℝ) := by rw [← Real.rpow_add yp]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by dsimp [y]; exact_mod_cast (by omega : i+1 ≤ K+1+i)) (by norm_num)) (by norm_num)
  have he : ‖∑ i ∈ Finset.range m, e i‖ ≤ 2*tailC := by
    apply (norm_sum_le _ _).trans; apply (Finset.sum_le_sum (fun i _ => err i)).trans
    rw [← Finset.mul_sum]; gcongr; exact tail_sum.sum_le_tsum _ (by intros; positivity)
  have hp (i : ℕ) : ‖p i‖ ≤ 1/‖-s+1‖ := prim_le (Nat.mul_pos (by omega) (NeZero.pos N)) hr
  have H : ‖mean χ*(p m-p 0)‖ ≤ 2/‖-s+1‖ := by
    rw [norm_mul]; apply (mul_le_of_le_one_left (norm_nonneg _) (mean_le χ)).trans
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hp m) (hp 0)).trans_eq; ring
  have eqn : ∑ i ∈ Finset.range m, e i = ∑ i ∈ Finset.range m, f i-mean χ*(p m-p 0) := by
    dsimp only [e]; rw [Finset.sum_sub_distrib,← Finset.mul_sum, Finset.sum_range_sub]
  change ‖∑ i ∈ Finset.range m, f i‖ ≤ _
  rw [← sub_add_cancel (∑ i ∈ Finset.range m, f i) (mean χ*(p m-p 0)), ← eqn]
  exact (norm_add_le _ _).trans (add_le_add he H)

theorem right_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hn1 : N ≠ 1)
    {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (hr : 1 < s.re) :
    ‖χ.LFunction s‖ ≤ 2*C*Real.log (Q N t) + 2/‖-s+1‖ := by
  let A := Q N t
  have hA : 4 ≤ A := by linarith [Q_ge (N:=N) t, abs_nonneg t]
  have ha : 1 ≤ Real.log A := logQ_ge t
  have hN : (N:ℝ) ≤ A := by dsimp [A,Q]; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (abs_nonneg t)]
  let K := ⌈A^24⌉₊
  have hk : A^24 ≤ (K:ℝ) := Nat.le_ceil _
  have hk' : (K:ℝ) < A^24 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk2 : (K:ℝ)+2 ≤ A^25 := by
    rw [pow_succ]; nlinarith [show (1:ℝ) ≤ A^24 by exact one_le_pow₀ (by linarith) ]
  have hk0 : (0:ℝ) < K := lt_of_lt_of_le (by positivity) hk
  have hlk := Real.log_le_log hk0 (show (K:ℝ) ≤ A^25 by linarith)
  rw [Real.log_pow] at hlk
  have hln := Real.log_le_log (show (0:ℝ) < N by exact_mod_cast NeZero.pos N) hN
  let U := A^26
  have hU : ((K+2:ℕ):ℝ)*N ≤ U := by dsimp [U]; push_cast; rw [pow_succ A 25]; gcongr
  have h : (1-s.re)*Real.log U ≤ 1 := by
    apply le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_nonneg (one_le_pow₀ (by linarith)))) (by norm_num)
  let f := fun k => ‖characterLBlock χ k s‖
  have hfirst := first χ hn1 (show (N:ℝ) ≤ U by apply le_trans _ hU; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) K, Nat.cast_nonneg (α:=ℝ) N, mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) N)]) h
  have hmid : ∑ i ∈ Finset.range K, f (i+1) ≤ Real.exp 1 * (1+Real.log K) := by
    calc
      _ ≤ ∑ i ∈ Finset.range K, Real.exp 1 * (((i+1:ℕ):ℝ)⁻¹) := by
        apply Finset.sum_le_sum; intro i hi
        simpa only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using middle χ i (s:=s) (U:=U) (by apply le_trans _ hU; gcongr; exact (Finset.mem_range.mp hi).le) h
      _ = Real.exp 1 * (harmonic K : ℝ) := by simp [harmonic, Finset.mul_sum]
      _ ≤ _ := by gcongr; exact harmonic_le_one_add_log K
  have hK : ((4+|t|)*(N:ℝ)^2)^8 ≤ K := by
    apply le_trans _ hk
    calc
      _ ≤ (A*A^2)^8 := by gcongr; exact Q_ge t
      _ = _ := by ring
  obtain ⟨he,hf⟩ := LFunction_eq_characterLBlockSeries_of_one_lt_re χ hn1 hr
  rw [he,characterLBlockSeries,← hf.sum_add_tsum_nat_add (K+1)]
  apply (norm_add_le _ _).trans
  have hpre := norm_sum_le (Finset.range (K+1)) (fun i => characterLBlock χ i s)
  change _ ≤ ∑ i ∈ Finset.range (K+1), f i at hpre
  rw [Finset.sum_range_succ' f K] at hpre; change f 0 ≤ _ at hfirst
  have H := ((summable_nat_add_iff (K+1)).mpr hf).tendsto_sum_tsum_nat.norm
  have ht := le_of_tendsto H (Eventually.of_forall (fun m => by simpa only [Nat.add_comm _ (K+1)] using sum_tail_bound t χ hs hr K m hK))
  change _ ≤ 2*C*Real.log A + _
  have HC : Real.exp 1 * (2*(1+Real.log N)+(1+Real.log K)) + 2*tailC ≤ 2*C*Real.log A := by
    norm_num only [Nat.cast_ofNat] at hlk
    unfold C; have he := Real.exp_pos 1
    nlinarith [mul_le_mul_of_nonneg_left hln he.le, mul_le_mul_of_nonneg_left hlk he.le,
      mul_le_mul_of_nonneg_left ha (abs_nonneg tailC), le_abs_self tailC,
      mul_le_mul_of_nonneg_left ha he.le]
  linarith

theorem doubled_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hn : χ ≠ 1)
    {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (ht : t ≠ 0) :
    ‖(χ^2).LFunction (1+x+2*I*t)‖ ≤ 2*C*Real.log (Q N (2*t)) + 1/|t| := by
  let s : ℂ := 1+x+2*I*t
  have hN : N ≠ 1 := by rintro rfl; exact hn (Subsingleton.elim _ _)
  have hr : 1 < s.re := by dsimp [s]; norm_num [add_re,mul_re,mul_im]; linarith
  have hs : s ∈ ball (2+I*(2*t:ℝ):ℂ) (7/4:ℝ) := by
    rw [mem_ball,dist_eq_norm]; have eqn : s-(2+I*(2*t:ℝ)) = ((x-1:ℝ):ℂ) := by dsimp [s]; push_cast; ring
    rw [eqn,norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]; linarith
  apply (right_bound (2*t) (χ^2) hN hs hr).trans; apply add_le_add le_rfl
  have hb := abs_im_le_norm (-s+1)
  have hi : (-s+1).im = -(2*t) := by dsimp [s]; norm_num [add_im,mul_im,mul_re]
  rw [hi, abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  have htp := abs_pos.mpr ht
  exact (div_le_div_iff₀ (by linarith : 0 < ‖-s+1‖) htp).mpr (by linarith)

theorem strip_bounds {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hn : χ ≠ 1)
    (s : ℂ) (hs : |s.re-1| ≤ 1/(52*Real.log (Q N s.im))) :
    ‖χ.LFunction s‖ ≤ C*Real.log (Q N s.im) ∧
    ‖deriv χ.LFunction s‖ ≤ 52*C*(Real.log (Q N s.im))^2 := by
  have e : dist s (1+I*s.im) = |s.re-1| := by
    rw [dist_eq_norm]; have hh : s-(1+I*s.im) = ((s.re-1:ℝ):ℂ) := by apply Complex.ext <;> simp [mul_re,mul_im]
    rw [hh,norm_real,Real.norm_eq_abs]
  rw [← e] at hs
  refine ⟨disk_bound s.im χ hn (hs.trans ?_),deriv_bound s.im χ hn hs⟩
  have := logQ_ge (N:=N) s.im
  apply one_div_le_one_div_of_le (by positivity); linarith

end
end BVHeight

end

section
namespace BVShort
open Complex Metric DirichletCharacter BVHeight
private lemma Cnonneg : 0 ≤ C := by unfold C; positivity

theorem uniform_box {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1)
    {x r T L D M : ℝ} (hx : 0 < x) (hx1 : x ≤ 1/4) (hr : 0 < r) (hr1 : r ≤ 1/2)
    (_hL : 0 < L) (hD : 0 < D) (hM : 2 ≤ M) (hDM : D ≤ M)
    (hlog : ∀ t : ℝ, |t| ≤ 2*|T|+2 → Real.log (Q q t) ≤ L)
    (hnarrow : 3*x ≤ 1/(52*L)) (hsmall : 16*M^8*x < 1)
    (hder : 52*C*L^2 ≤ D) (hdbl : 2*C*L+1/r ≤ M)
    (hp : ‖LFunctionTrivChar q (1+x)‖ ≤ M/x)
    (hreal : χ^2 = 1 → 2*D*(x+r) ≤ ‖χ.LFunction 1‖)
    {s : ℂ} (hs : |s.re-1| ≤ x/2) (ht : |s.im| ≤ T) :
    χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ 2/x := by
  have hT := (abs_nonneg _).trans ht
  have H {z : ℂ} (a : |z.re-1| ≤ 3*x) (b : |z.im| ≤ 2*|T|+2) :=
    strip_bounds χ hn z (a.trans (hnarrow.trans (one_div_le_one_div_of_le
      (by have := logQ_ge (N:=q) z.im; positivity) (mul_le_mul_of_nonneg_left (hlog _ b) (by norm_num)))))
  have der {z : ℂ} (a : |z.re-1| ≤ 3*x) (b : |z.im| ≤ 2*|T|+2) : ‖deriv χ.LFunction z‖ ≤ D := by
    apply (H a b).2.trans; apply le_trans _ hder; gcongr; exact mul_nonneg (by norm_num) Cnonneg; exact (logQ_ge (N:=q) z.im).trans' (by norm_num); exact hlog _ b
  have b0 : |s.im| ≤ 2*|T|+2 := by rw [abs_of_nonneg hT]; linarith
  have ds := der (by linarith : |s.re-1| ≤ 3*x) b0
  by_cases low : χ^2 = 1 ∧ |s.im| ≤ r
  · let K := {z : ℂ | |z.re-1| ≤ x ∧ |z.im| ≤ r}
    have cv : Convex ℝ K := by
      intro a ha b hb u v hu hv huv
      obtain ⟨ha,ha'⟩ := ha; obtain ⟨hb,hb'⟩ := hb
      change |(u • a + v • b).re-1| ≤ x ∧ |(u • a + v • b).im| ≤ r
      simp only [add_re,add_im,smul_re,smul_im,smul_eq_mul]
      rw [show u*a.re+v*b.re-1=u*(a.re-1)+v*(b.re-1) by linear_combination huv]
      constructor <;> apply (abs_add_le ..).trans <;> rw [abs_mul, abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
      · calc _ ≤ u*x+v*x := by gcongr
             _ = x := by linear_combination x*huv
      · calc _ ≤ u*r+v*r := by gcongr
             _ = r := by linear_combination r*huv
    have dK : ∀ z ∈ K, ‖deriv χ.LFunction z‖ ≤ D := fun z hz => der (hz.1.trans (by linarith)) (hz.2.trans (by linarith [abs_nonneg T]))
    have oneK : (1:ℂ) ∈ K := by change |(1:ℂ).re-1| ≤ x ∧ |(1:ℂ).im| ≤ r; simpa using And.intro hx.le hr.le
    have sk : s ∈ K := ⟨hs.trans (by linarith),low.2⟩
    have lip := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => (differentiable_LFunction hn z)) dK cv sk oneK
    have d : ‖1-s‖ ≤ x+r := by
      apply (norm_le_abs_re_add_abs_im _).trans
      simp only [sub_re,one_re,sub_im,one_im,zero_sub,abs_neg,abs_sub_comm 1 s.re]; linarith [low.2]
    have lo : D*(x+r) ≤ ‖χ.LFunction s‖ := by linarith [norm_sub_norm_le (χ.LFunction 1) (χ.LFunction s),mul_le_mul_of_nonneg_left d hD.le,hreal low.1]
    have pos : 0 < ‖χ.LFunction s‖ := lt_of_lt_of_le (by positivity) lo
    refine ⟨norm_pos_iff.mp pos, ?_⟩
    rw [norm_div,div_le_div_iff₀ pos hx]; nlinarith [mul_le_mul_of_nonneg_right ds hx.le,mul_pos hD hr]
  · let c : ℂ := 1+x+I*s.im
    have cr : c.re = 1+x := by simp [c,mul_re]
    have ci : c.im = s.im := by simp [c,mul_im]
    have dd : ∀ z ∈ closedBall c (3*x/2), ‖deriv χ.LFunction z‖ ≤ M := by
      intro z hz; rw [mem_closedBall,dist_eq_norm] at hz
      have a := (abs_re_le_norm (z-c)).trans hz; have b := (abs_im_le_norm (z-c)).trans hz
      rw [sub_re,cr] at a; rw [sub_im,ci] at b
      apply (der _ _).trans hDM
      · rw [abs_le] at a ⊢; constructor <;> linarith [a.1,a.2]
      · have := abs_add_le (z.im-s.im) s.im; rw [sub_add_cancel] at this; linarith [le_abs_self T]
    have hz : s ∈ closedBall c (3*x/2) := by
      rw [mem_closedBall,dist_eq_norm]; apply (norm_le_abs_re_add_abs_im _).trans; rw [sub_re,sub_im,cr,ci,sub_self,abs_zero,add_zero,abs_le]; rw [abs_le] at hs; constructor <;> linarith [hs.1,hs.2]
    have dbl : ‖(χ^2).LFunction (1+x+2*I*s.im)‖ ≤ M := by
      by_cases sq : χ^2 = 1
      · have rr : r < |s.im| := lt_of_not_ge (fun h => low ⟨sq,h⟩)
        apply (doubled_bound s.im χ hn hx (by linarith) (abs_pos.mp (hr.trans rr))).trans
        apply le_trans _ hdbl; apply add_le_add
        · exact mul_le_mul_of_nonneg_left (hlog _ (by rw [abs_mul]; norm_num; linarith [le_abs_self T])) (by positivity [Cnonneg])
        · exact one_div_le_one_div_of_le hr rr.le
      · let z : ℂ := 1+x+2*I*s.im
        have zr : z.re = 1+x := by simp [z,mul_re,mul_im]
        have zi : z.im = 2*s.im := by simp [z,mul_re,mul_im]
        have B := hlog z.im (by rw [zi,abs_mul]; norm_num; linarith [le_abs_self T])
        have V := (strip_bounds (χ^2) sq z (by rw [zr,add_sub_cancel_left,abs_of_pos hx]; apply le_trans (by linarith : x ≤ 1/(52*L)); apply one_div_le_one_div_of_le (by have := logQ_ge (N:=q) z.im; positivity); gcongr)).1
        apply V.trans; nlinarith [mul_le_mul_of_nonneg_left B Cnonneg, mul_nonneg Cnonneg _hL.le,one_div_pos.mpr hr]
    obtain ⟨a,b⟩ := local_disk χ hn hx (by linarith) hsmall hp dbl dd hz
    exact ⟨norm_pos_iff.mp (lt_trans (by positivity) a), b⟩
end BVShort

end


section

open Complex Set Filter DirichletCharacter
open BombieriVinogradov.SiegelWalfisz
namespace BVRect
lemma shift {n q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : 2 < n) (hχ : χ ≠ 1)
    {a b T M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hT : 0 < T) (hM : 0 ≤ M)
    (H : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| ≤ T → χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) :
    ‖explicitFormulaVerticalIntegral χ n b T‖ ≤
    2*T*(M*(n:ℝ)^a/a) + 2*(b-a)*(M*(n:ℝ)^b/T) := by
  let f := explicitFormulaIntegrand χ n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have ht : -T ≤ T := by linarith
  have hd := differentiable_LFunction hχ
  have E : RectangleIntegral f (a + (-T:ℝ)*I) (b + T*I) = 0 := by
    apply HolomorphicOn.vanishesOnRectangle (U := Rectangle _ _) _ (Subset.rfl)
    intro s hs
    have hs' : s.re ∈ Icc a b ∧ s.im ∈ Icc (-T) T := by
      simp [Rectangle,uIcc_of_le,hab,ht] at hs
      exact hs
    have nz := (H s hs'.1.1 hs'.1.2 (abs_le.mpr hs'.2)).1
    have sz : s ≠ 0 := fun e => by simp [e] at hs'; linarith [hs'.1.1]
    apply ((hd.deriv.differentiableAt.div (hd s) nz).differentiableWithinAt.mul _)
    apply DifferentiableWithinAt.neg
    change DifferentiableWithinAt ℂ (perronKernelIntegrand (n:ℝ)) _ s
    exact (holomorphicOn_perronKernelIntegrand (show 0 < (n:ℝ) by positivity) s
      (ha.trans_le hs'.1.1)).mono (by intro z hz; simp [Rectangle,uIcc_of_le,hab,ht] at hz; exact ha.trans_le hz.1.1)
  simp [RectangleIntegral] at E
  have e : VIntegral f b (-T) T = VIntegral f a (-T) T + HIntegral f a b T - HIntegral f a b (-T) := by linear_combination E
  have normF (s : ℂ) (h1 : a ≤ s.re) (h2 : s.re ≤ b) (h3 : |s.im| ≤ T) :
      ‖f s‖ ≤ M*(n:ℝ)^s.re/‖s‖ := by
    simp only [f, explicitFormulaIntegrand,logDeriv_apply,norm_mul,norm_neg,norm_div,
      Complex.norm_natCast_cpow_of_re_ne_zero n (ne_of_gt (ha.trans_le h1)),mul_div_assoc]
    gcongr
    simpa only [norm_div] using (H s h1 h2 h3).2
  have hor (t : ℝ) (ht' : |t| = T) : ‖HIntegral f a b t‖ ≤ (M*(n:ℝ)^b/T)*(b-a) := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const _).trans_eq
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    · intro u hu
      rw [uIoc_of_le hab] at hu
      let z : ℂ := u+t*I
      have zr : z.re = u := by simp [z]
      have zi : z.im = t := by simp [z]
      have hz := normF z (zr ▸ hu.1.le) (zr ▸ hu.2) (by rw [zi,ht'])
      have hden : T ≤ ‖z‖ := by simpa [zi,ht'] using abs_im_le_norm z
      apply hz.trans
      rw [zr]; gcongr; exact hu.2
  have ver : ‖VIntegral f a (-T) T‖ ≤ (M*(n:ℝ)^a/a)*(T- -T) := by
    rw [VIntegral,norm_smul,norm_I,one_mul]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const _).trans_eq
    · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    · intro t ht'
      rw [uIoc_of_le ht] at ht'
      let z : ℂ := a+t*I
      have zr : z.re = a := by simp [z]
      have hz := normF z zr.ge (zr.trans_le hab) (by simpa [z] using abs_le.mpr ⟨ht'.1.le,ht'.2⟩)
      exact hz.trans (by rw [zr]; gcongr; simpa [zr] using re_le_norm z)
  change ‖(1/(2*Real.pi*I):ℂ) • VIntegral f b (-T) T‖ ≤ _
  have hpi : ‖(1/(2*Real.pi*I):ℂ)‖ ≤ 1 := by
    simp [abs_of_pos Real.pi_pos]; apply mul_le_one₀ _ (by positivity) (by norm_num); exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  rw [norm_smul,e]
  apply (mul_le_of_le_one_left (norm_nonneg _) hpi).trans
  calc
    _ ≤ (‖VIntegral f a (-T) T‖ + ‖HIntegral f a b T‖) + ‖HIntegral f a b (-T)‖ :=
      (norm_sub_le ..).trans (by gcongr; exact norm_add_le ..)
    _ ≤ _ := by linarith [ver,hor T (abs_of_pos hT),hor (-T) (by simp [abs_of_pos hT])]
end BVRect
open Filter Real Complex DirichletCharacter
open BombieriVinogradov.SiegelWalfisz
namespace BVRect
lemma power_absorb (k : ℝ) : ∀ᶠ x : ℝ in atTop, x^k ≤ Real.exp x := by
  filter_upwards [(tendsto_exp_div_rpow_atTop k).eventually_ge_atTop 1, eventually_gt_atTop (0:ℝ)] with x hx hx0
  exact (one_mul _).symm.le.trans ((le_div_iff₀ (Real.rpow_pos_of_pos hx0 k)).mp hx)
lemma scalar (A : ℝ) (_hA : 0 < A) : ∀ᶠ n : ℕ in atTop,
    let L := Real.log n
    let a := 1-1/Real.sqrt L
    let T := L^(A+5)
    0 < a ∧ a ≤ optimizedPerronLine n ∧ 0 < T ∧ 0 ≤ L ∧
    2*T*(L*(n:ℝ)^a/a) ≤ 4*n/L^A ∧
    2*(optimizedPerronLine n-a)*(L*(n:ℝ)^(optimizedPerronLine n)/T) ≤ 4*Real.exp 1*n/L^A ∧
    (n:ℝ)*Real.log (2*(n:ℝ))^2/T ≤ 4*n/L^A ∧ L ≤ n/L^A := by
  have lim := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have slim := Real.tendsto_sqrt_atTop.comp lim
  filter_upwards [slim.eventually_ge_atTop 2, lim.eventually_ge_atTop 4,
    slim.eventually (power_absorb (2*(2*A+6))),lim.eventually (power_absorb (A+1)), eventually_gt_atTop 2] with n hs hL hpow hend hn
  let L := Real.log (n:ℝ)
  let r := Real.sqrt L
  change 2 ≤ r at hs
  change 4 ≤ L at hL
  have hL0 : 0 < L := by linarith
  have hr : 0 < r := by linarith
  have hrr : r^2 = L := Real.sq_sqrt hL0.le
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha : 1/2 ≤ 1-1/r := by apply sub_le_sub_left (show 1/r ≤ 1/2 by gcongr) 1 |>.trans' (by norm_num)
  have ha0 : 0 < 1-1/r := by linarith
  have hb := optimizedPerronLine_le_two hn
  have he : (n:ℝ)^(1-1/r) = n/Real.exp r := by
    rw [Real.rpow_def_of_pos hn0]; change Real.exp (L*(1-1/r)) = _
    have : L*(1-1/r)=L-r := by field_simp; nlinarith [hrr]
    rw [this,Real.exp_sub,Real.exp_log hn0]
  have p : L^(2*A+6) ≤ Real.exp r := by
    rw [← hrr, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]; exact hpow
  let D := L^A
  have dpos : 0 < D := Real.rpow_pos_of_pos hL0 _
  have te : L^(A+5) = D*L^5 := by simp [D,Real.rpow_add hL0]
  have pe : D^2*L^6 ≤ Real.exp r := by
    convert p using 1
    rw [Real.rpow_add hL0, mul_comm 2 A,Real.rpow_mul hL0.le];simp [D]
  have l1 : 1 ≤ L := by linarith
  have l5 : L ≤ L^5 := by simpa using pow_le_pow_right₀ l1 (show 1 ≤ 5 by decide)
  have l25 : L^2 ≤ L^5 := pow_le_pow_right₀ l1 (by decide)
  have hl2 : Real.log (2*(n:ℝ))^2 ≤ 4*L^2 := by
    rw [Real.log_mul (by norm_num) hn0.ne']; change (Real.log 2+L)^2 ≤ _
    have log2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [log2, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2), sq_nonneg (L-Real.log 2),mul_nonneg (show 0 ≤ L-Real.log 2 by linarith [log2]) (show 0 ≤ 3*L+Real.log 2 by positivity)]
  dsimp only
  change 0 < 1-1/r ∧ _
  refine ⟨ha0, (show 1-1/r ≤ 1 by linarith [one_div_pos.mpr hr]).trans (optimizedPerronLine_gt_one hn).le, Real.rpow_pos_of_pos hL0 _,hL0.le,?_,?_,?_,?_⟩
  · change 2*L^(A+5)*(L*(n:ℝ)^(1-1/r)/(1-1/r)) ≤ 4*n/D
    rw [te,he]; apply (le_div_iff₀ dpos).mpr
    rw [mul_div_assoc', ← mul_div_right_comm, div_le_iff₀ ha0]
    field_simp [ne_of_gt (Real.exp_pos r)]
    nlinarith only [mul_le_mul_of_nonneg_right pe hr.le,mul_nonneg (sub_nonneg.mpr hs) (Real.exp_pos r).le]
  · change 2*(_-(1-1/r))*(L*_ / L^(A+5)) ≤ _ / D
    rw [te,rpow_optimizedPerronLine_eq hn]; field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hb hr.le,hs,mul_le_mul_of_nonneg_left (show 1 ≤ L^4 from one_le_pow₀ l1) hr.le]
  · change (n:ℝ)*_ / L^(A+5) ≤ _ / D
    rw [te]; field_simp
    rw [mul_comm (n:ℝ) 2]; linarith
  · apply (le_div_iff₀ dpos).mpr
    change L^(A+1) ≤ Real.exp L at hend
    simpa [Real.rpow_add hL0,Real.exp_log hn0,D,mul_comm,L] using hend
end BVRect
open Filter Complex DirichletCharacter
open BombieriVinogradov.SiegelWalfisz
namespace BVRect

def Strip : Prop := ∀ A B : ℝ, 0 < A → 0 < B → ∀ᶠ n : ℕ in atTop,
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
  (q:ℝ) ≤ (Real.log n)^B → ∀ s : ℂ, 1-1/Real.sqrt (Real.log n) ≤ s.re →
  s.re ≤ 1+1/Real.log n → |s.im| ≤ (Real.log n)^(A+5) →
  χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ Real.log n
open Finset in
lemma endpoint {n q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : 1 ≤ n) :
  ‖∑ k ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt k:ℂ)*χ k‖ ≤
  ‖characterChebyshevHalfSum n χ‖ + Real.log n := by
  classical
  let f := twistedMangoldtSequence χ
  have e : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by ext k; simp; omega
  have eq : ∑ k ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt k:ℂ)*χ k = characterChebyshevHalfSum n χ + (1/2:ℂ)*f n := by
    rw [e,sum_insert (by simp),characterChebyshevHalfSum]; simp only [f,twistedMangoldtSequence]; simp_rw [mul_comm (ArithmeticFunction.vonMangoldt _:ℂ)]; ring_nf; rfl
  rw [eq]; apply (norm_add_le ..).trans; gcongr
  rw [norm_mul]; apply (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
  exact (norm_twistedMangoldtSequence_le_vonMangoldt χ n).trans ArithmeticFunction.vonMangoldt_le_log
end BVRect
end
end BVDirichletPerron


namespace HLQuantPNT

open Finset Filter Real Complex
open scoped Topology ArithmeticFunction

theorem psi_sub_x_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n - (N : ℝ)| ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
  obtain ⟨C_pnt, hCpnt, hpnt⟩ := Erdos1100H1Proof.zR Erdos1100H1Proof.zm
  refine ⟨C_pnt + 2, by positivity, ?_⟩
  have hlo := (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).def
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hloN : ∀ᶠ N : ℕ in atTop,
      ‖(Real.log (N : ℝ)) ^ (6 : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖((N : ℝ)) ^ (1 / 2 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually hlo
  filter_upwards [eventually_ge_atTop 3, hloN] with N hN hsmall
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hpsi_eq : ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n = Chebyshev.psi (N : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    have hsplit : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [hpsi_eq]
  have htheta := hpnt (N : ℝ) hN2
  have hdiff := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hN1
  have hlog_pow : (Real.log (N : ℝ)) ^ 5 ≤ (Real.log (N : ℝ)) ^ 10 :=
    pow_le_pow_right₀ hlog_ge1 (by norm_num)
  have htheta5 : |Chebyshev.theta (N : ℝ) - (N : ℝ)| ≤ C_pnt * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 :=
    htheta.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_pow)
  have hsmall' : (Real.log (N : ℝ)) ^ 6 ≤ (1 / 2 : ℝ) * Real.sqrt (N : ℝ) := by
    have h1 : ‖(Real.log (N : ℝ)) ^ (6 : ℝ)‖ = (Real.log (N : ℝ)) ^ 6 := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2 : ‖((N : ℝ)) ^ (1 / 2 : ℝ)‖ = Real.sqrt (N : ℝ) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _), ← Real.sqrt_eq_rpow]
    rwa [h1, h2] at hsmall
  have hdiff5 : |Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)| ≤
      2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
    refine hdiff.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have hpow6 : Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 5 = (Real.log (N : ℝ)) ^ 6 := by ring
    calc 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 5
        = 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 6 := by rw [mul_assoc, hpow6]
      _ ≤ 2 * Real.sqrt (N : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (N : ℝ)) := by gcongr
      _ = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by ring
      _ = (N : ℝ) := hsq
      _ ≤ 2 * (N : ℝ) := by linarith
  have htri : |Chebyshev.psi (N : ℝ) - (N : ℝ)| ≤
      |Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)| + |Chebyshev.theta (N : ℝ) - (N : ℝ)| := by
    have : Chebyshev.psi (N : ℝ) - (N : ℝ) =
        (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) + (Chebyshev.theta (N : ℝ) - (N : ℝ)) := by ring
    rw [this]
    exact abs_add_le _ _
  calc |Chebyshev.psi (N : ℝ) - (N : ℝ)|
      ≤ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 + C_pnt * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by linarith
    _ = (C_pnt + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by ring

theorem fixed_char_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop,
      ∀ s : ℂ, 1 - 1 / Real.sqrt (Real.log (n : ℝ)) ≤ s.re →
        s.re ≤ 1 + 1 / Real.log (n : ℝ) → |s.im| ≤ (Real.log (n : ℝ)) ^ (A + 5) →
        χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ Real.log (n : ℝ) := by
  have hL1_ne : χ.LFunction 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simp)
  have hL1_pos : 0 < ‖χ.LFunction 1‖ := norm_pos_iff.mpr hL1_ne
  have hC_pos : 0 < BVHeight.C := by
    unfold BVHeight.C
    have := Real.exp_pos 1
    have := abs_nonneg BVHeight.tailC
    linarith
  have hlim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1x : Tendsto (fun n : ℕ => 1 + 2 / Real.sqrt (Real.log (n : ℝ))) atTop (𝓝[>] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hinv : Tendsto (fun n : ℕ => 2 / Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlim)
      simpa using tendsto_const_nhds.add hinv
    · filter_upwards [hlim.eventually_gt_atTop (0 : ℝ)] with n hn
      have : 0 < 2 / Real.sqrt (Real.log (n : ℝ)) := by positivity
      show (1 : ℝ) < 1 + 2 / Real.sqrt (Real.log (n : ℝ))
      linarith
  have hprin := h1x.eventually BVShort.principal_uniform
  have hlog_small : ∀ᶠ y : ℝ in atTop,
      Real.log (2 + (q : ℝ) * (2 + (2 * y ^ (A + 5) + 2))) ≤ y ^ (1 / 100 : ℝ) := by
    have hpoly : ∀ᶠ y : ℝ in atTop,
        2 + (q : ℝ) * (2 + (2 * y ^ (A + 5) + 2)) ≤ y ^ (A + 6) := by
      have hdiv : Tendsto (fun y : ℝ => (2 + (q : ℝ) * (2 + (2 * y ^ (A + 5) + 2))) / y ^ (A + 6))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun y : ℝ => (2 + 4 * (q : ℝ)) / y ^ (A + 6)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))
        have h2 : Tendsto (fun y : ℝ => (2 * (q : ℝ)) / y) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hsum : Tendsto (fun y : ℝ => (2 + 4 * (q : ℝ)) / y ^ (A + 6) + (2 * (q : ℝ)) / y)
            atTop (𝓝 (0 + 0)) := h1.add h2
        rw [add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        have hpow : y ^ (A + 6) = y ^ (A + 5) * y := by
          rw [show A + 6 = (A + 5) + 1 by ring, Real.rpow_add hy, Real.rpow_one]
        rw [hpow]
        have hyne : y ≠ 0 := hy.ne'
        have hpne : y ^ (A + 5) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
        field_simp [hyne, hpne]
        ring
      filter_upwards [hdiv.eventually_le_const (show (0 : ℝ) < 1 by norm_num),
        eventually_gt_atTop (0 : ℝ)] with y hy hy0
      exact (div_le_one (Real.rpow_pos_of_pos hy0 _)).mp hy
    have hlogr := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 / 100 by norm_num)).def
      (show (0 : ℝ) < 1 / (A + 6) by positivity)
    filter_upwards [hpoly, hlogr, eventually_gt_atTop (1 : ℝ)] with y hy hlr hy1
    have hy0 : 0 < y := by linarith
    have hq_pos : 0 < 2 + (q : ℝ) * (2 + (2 * y ^ (A + 5) + 2)) := by positivity
    have h1 : Real.log (2 + (q : ℝ) * (2 + (2 * y ^ (A + 5) + 2))) ≤ Real.log (y ^ (A + 6)) :=
      Real.log_le_log hq_pos hy
    rw [Real.log_rpow hy0] at h1
    have hlr' : Real.log y ≤ (1 / (A + 6)) * y ^ (1 / 100 : ℝ) := by
      have ha : ‖(Real.log y) ^ (1 : ℝ)‖ = Real.log y := by
        rw [Real.rpow_one, Real.norm_of_nonneg (Real.log_nonneg hy1.le)]
      have hb : ‖y ^ (1 / 100 : ℝ)‖ = y ^ (1 / 100 : ℝ) :=
        Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)
      rwa [ha, hb] at hlr
    calc Real.log (2 + (q : ℝ) * (2 + (2 * y ^ (A + 5) + 2)))
        ≤ (A + 6) * Real.log y := h1
      _ ≤ (A + 6) * ((1 / (A + 6)) * y ^ (1 / 100 : ℝ)) := by gcongr
      _ = y ^ (1 / 100 : ℝ) := by field_simp [show A + 6 ≠ 0 by linarith]
  have hYbig : ∀ᶠ y : ℝ in atTop,
      (64 : ℝ) ≤ y ∧
      2 * (52 * BVHeight.C) * (y ^ (1 / 50 : ℝ) * (2 * y ^ (-(1 / 2 : ℝ)) + y ^ (-(1 / 20 : ℝ)))) ≤ ‖χ.LFunction 1‖ ∧
      4 * (y ^ (-(1 / 2 : ℝ)) + y ^ (-(1 / 20 : ℝ))) ≤ ‖χ.LFunction 1‖ ∧
      52 * BVHeight.C * y ^ (1 / 50 : ℝ) ≤ y ^ (1 / 20 : ℝ) ∧
      2 * BVHeight.C * y ^ (1 / 100 : ℝ) ≤ y ^ (1 / 20 : ℝ) ∧
      16 * (2 * y ^ (1 / 20 : ℝ)) ^ 8 * (2 * y ^ (-(1 / 2 : ℝ))) < 1 ∧
      6 * 52 * y ^ (1 / 100 : ℝ) ≤ y ^ (1 / 2 : ℝ) ∧
      2 ≤ y ^ (1 / 20 : ℝ) := by
    have ht1 : Tendsto (fun y : ℝ => y ^ (-(3 / 100 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have ht2 : Tendsto (fun y : ℝ => y ^ (-(1 / 20 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have ht3 : Tendsto (fun y : ℝ => y ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have ht4 : Tendsto (fun y : ℝ => y ^ (3 / 100 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have ht5 : Tendsto (fun y : ℝ => y ^ (1 / 25 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have ht6 : Tendsto (fun y : ℝ => y ^ (49 / 100 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have ht7 : Tendsto (fun y : ℝ => y ^ (1 / 20 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    filter_upwards [eventually_ge_atTop (64 : ℝ),
      ht1.eventually_le_const (show (0 : ℝ) < ‖χ.LFunction 1‖ / (6 * 52 * BVHeight.C) by positivity),
      ht2.eventually_le_const (show (0 : ℝ) < ‖χ.LFunction 1‖ / 12 by positivity),
      ht3.eventually_lt_const (show (0 : ℝ) < 1 / 8192 by norm_num),
      ht4.eventually_ge_atTop (52 * BVHeight.C),
      ht5.eventually_ge_atTop (2 * BVHeight.C),
      ht6.eventually_ge_atTop (6 * 52 : ℝ),
      ht7.eventually_ge_atTop (2 : ℝ)] with y hy h1 h2 h3 h4 h5 h6 h7
    have hy0 : 0 < y := by linarith
    have hy1 : 1 ≤ y := by linarith
    have hle_exp : y ^ (-(1 / 2 : ℝ)) ≤ y ^ (-(1 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
    refine ⟨hy, ?_, ?_, ?_, ?_, ?_, ?_, h7⟩
    · have hmul : y ^ (1 / 50 : ℝ) * y ^ (-(1 / 20 : ℝ)) = y ^ (-(3 / 100 : ℝ)) := by
        rw [← Real.rpow_add hy0]; norm_num
      have hcomb : y ^ (1 / 50 : ℝ) * (2 * y ^ (-(1 / 2 : ℝ)) + y ^ (-(1 / 20 : ℝ))) ≤
          3 * y ^ (-(3 / 100 : ℝ)) := by
        calc y ^ (1 / 50 : ℝ) * (2 * y ^ (-(1 / 2 : ℝ)) + y ^ (-(1 / 20 : ℝ)))
            ≤ y ^ (1 / 50 : ℝ) * (3 * y ^ (-(1 / 20 : ℝ))) := by
              gcongr; linarith
          _ = 3 * (y ^ (1 / 50 : ℝ) * y ^ (-(1 / 20 : ℝ))) := by ring
          _ = 3 * y ^ (-(3 / 100 : ℝ)) := by rw [hmul]
      have h1' : (6 * 52 * BVHeight.C) * y ^ (-(3 / 100 : ℝ)) ≤ ‖χ.LFunction 1‖ :=
        (le_div_iff₀' (by positivity)).mp h1
      calc 2 * (52 * BVHeight.C) * (y ^ (1 / 50 : ℝ) * (2 * y ^ (-(1 / 2 : ℝ)) + y ^ (-(1 / 20 : ℝ))))
          ≤ 2 * (52 * BVHeight.C) * (3 * y ^ (-(3 / 100 : ℝ))) := by gcongr
        _ = (6 * 52 * BVHeight.C) * y ^ (-(3 / 100 : ℝ)) := by ring
        _ ≤ ‖χ.LFunction 1‖ := h1'
    · have h2' : 12 * y ^ (-(1 / 20 : ℝ)) ≤ ‖χ.LFunction 1‖ := by linarith
      linarith
    · calc 52 * BVHeight.C * y ^ (1 / 50 : ℝ)
          ≤ y ^ (3 / 100 : ℝ) * y ^ (1 / 50 : ℝ) := by gcongr
        _ = y ^ (1 / 20 : ℝ) := by rw [← Real.rpow_add hy0]; norm_num
    · calc 2 * BVHeight.C * y ^ (1 / 100 : ℝ)
          ≤ y ^ (1 / 25 : ℝ) * y ^ (1 / 100 : ℝ) := by gcongr
        _ = y ^ (1 / 20 : ℝ) := by rw [← Real.rpow_add hy0]; norm_num
    · have hpow8 : (2 * y ^ (1 / 20 : ℝ)) ^ 8 = 256 * y ^ (2 / 5 : ℝ) := by
        rw [mul_pow, show (2 : ℝ) ^ 8 = 256 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul hy0.le]; norm_num
      have hmul : y ^ (2 / 5 : ℝ) * y ^ (-(1 / 2 : ℝ)) = y ^ (-(1 / 10 : ℝ)) := by
        rw [← Real.rpow_add hy0]; norm_num
      calc 16 * (2 * y ^ (1 / 20 : ℝ)) ^ 8 * (2 * y ^ (-(1 / 2 : ℝ)))
          = 8192 * (y ^ (2 / 5 : ℝ) * y ^ (-(1 / 2 : ℝ))) := by rw [hpow8]; ring
        _ = 8192 * y ^ (-(1 / 10 : ℝ)) := by rw [hmul]
        _ < 8192 * (1 / 8192) := by gcongr
        _ = 1 := by norm_num
    · calc 6 * 52 * y ^ (1 / 100 : ℝ)
          ≤ y ^ (49 / 100 : ℝ) * y ^ (1 / 100 : ℝ) := by gcongr
        _ = y ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hy0]; norm_num
  filter_upwards [hprin, hlim.eventually hlog_small, hlim.eventually hYbig] with n hpr hLsmall hYb
  obtain ⟨hy64, hDr1, hDr2, hDle, hLle, hM8, hnar, hr2⟩ := hYb
  set y := Real.log (n : ℝ)
  have hy0 : 0 < y := by linarith
  have hsy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hsy8 : 8 ≤ Real.sqrt y := by
    have : Real.sqrt 64 = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt hy64
  have hsy_le_y : Real.sqrt y ≤ y := by
    nlinarith [Real.sq_sqrt hy0.le]
  set x : ℝ := 2 / Real.sqrt y
  set r : ℝ := y ^ (-(1 / 20 : ℝ))
  set T : ℝ := y ^ (A + 5)
  set L : ℝ := Real.log (2 + (q : ℝ) * (2 + (2 * T + 2)))
  set D : ℝ := max 1 (52 * BVHeight.C * L ^ 2)
  set M : ℝ := 2 * y ^ (1 / 20 : ℝ)
  have hx_eq : x = 2 * y ^ (-(1 / 2 : ℝ)) := by
    simp only [x, Real.sqrt_eq_rpow, Real.rpow_neg hy0.le, div_eq_mul_inv]
  have hx_pos : 0 < x := by positivity
  have hx1 : x ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hsy_pos (by norm_num)]; linarith
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hy0 _
  have hinv_r : 1 / r = y ^ (1 / 20 : ℝ) := by
    simp only [r, Real.rpow_neg hy0.le, one_div, inv_inv]
  have hr1 : r ≤ 1 / 2 := by
    rw [show r = (y ^ (1 / 20 : ℝ))⁻¹ by rw [← hinv_r, one_div, inv_inv]]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hL_ge1 : 1 ≤ L := by
    have hqge : (4 : ℝ) ≤ 2 + (q : ℝ) * (2 + (2 * T + 2)) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
      have hT0 : 0 ≤ T := Real.rpow_nonneg hy0.le _
      nlinarith
    have := Real.log_le_log (by norm_num) hqge
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
    linarith
  have hL_pos : 0 < L := by linarith
  have hL_sq : L ^ 2 ≤ y ^ (1 / 50 : ℝ) := by
    calc L ^ 2 ≤ (y ^ (1 / 100 : ℝ)) ^ 2 := by gcongr
      _ = y ^ (1 / 50 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM2 : 2 ≤ M := by simp only [M]; linarith
  have hDM : D ≤ M := by
    apply max_le
    · linarith
    · calc 52 * BVHeight.C * L ^ 2 ≤ 52 * BVHeight.C * y ^ (1 / 50 : ℝ) := by gcongr
        _ ≤ y ^ (1 / 20 : ℝ) := hDle
        _ ≤ M := by simp only [M]; linarith [Real.rpow_nonneg hy0.le (1 / 20 : ℝ)]
  have hlog_Q : ∀ t : ℝ, |t| ≤ 2 * |T| + 2 → Real.log (BVHeight.Q q t) ≤ L := by
    intro t ht
    have hT0 : 0 ≤ T := Real.rpow_nonneg hy0.le _
    rw [abs_of_nonneg hT0] at ht
    apply Real.log_le_log (by unfold BVHeight.Q; positivity)
    unfold BVHeight.Q
    gcongr
  have hnarrow : 3 * x ≤ 1 / (52 * L) := by
    rw [le_div_iff₀ (by positivity)]
    have hsy_rpow : Real.sqrt y = y ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow y
    calc 3 * x * (52 * L) = (6 * 52 * L) / Real.sqrt y := by simp only [x]; ring
      _ ≤ (6 * 52 * y ^ (1 / 100 : ℝ)) / Real.sqrt y := by gcongr
      _ ≤ y ^ (1 / 2 : ℝ) / y ^ (1 / 2 : ℝ) := by rw [hsy_rpow]; gcongr
      _ = 1 := div_self (Real.rpow_pos_of_pos hy0 _).ne'
  have hsmall : 16 * M ^ 8 * x < 1 := by
    rw [hx_eq]; exact hM8
  have hder : 52 * BVHeight.C * L ^ 2 ≤ D := le_max_right _ _
  have hdbl : 2 * BVHeight.C * L + 1 / r ≤ M := by
    rw [hinv_r]
    have : 2 * BVHeight.C * L ≤ 2 * BVHeight.C * y ^ (1 / 100 : ℝ) := by gcongr
    simp only [M]; linarith
  have hp : ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ≤ M / x := by
    have hpr' := hpr q
    rw [add_sub_cancel_left] at hpr'
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using hpr'.trans (div_le_div_of_nonneg_right hM2 hx_pos.le)
  have hreal : χ ^ 2 = 1 → 2 * D * (x + r) ≤ ‖χ.LFunction 1‖ := by
    intro _
    rcases le_total (1 : ℝ) (52 * BVHeight.C * L ^ 2) with hmax | hmax
    · have hDeq : D = 52 * BVHeight.C * L ^ 2 := max_eq_right hmax
      rw [hDeq, hx_eq]
      calc 2 * (52 * BVHeight.C * L ^ 2) * (2 * y ^ (-(1 / 2 : ℝ)) + r)
          ≤ 2 * (52 * BVHeight.C * y ^ (1 / 50 : ℝ)) * (2 * y ^ (-(1 / 2 : ℝ)) + r) := by gcongr
        _ = 2 * (52 * BVHeight.C) * (y ^ (1 / 50 : ℝ) * (2 * y ^ (-(1 / 2 : ℝ)) + y ^ (-(1 / 20 : ℝ)))) := by
            simp only [r]; ring
        _ ≤ ‖χ.LFunction 1‖ := hDr1
    · have hDeq : D = 1 := max_eq_left hmax
      rw [hDeq, hx_eq]
      have hnonneg : 0 ≤ y ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hy0.le _
      have hr_nonneg : 0 ≤ y ^ (-(1 / 20 : ℝ)) := Real.rpow_nonneg hy0.le _
      simp only [r]
      linarith
  intro s hs_lo hs_hi hs_im
  have hs_abs : |s.re - 1| ≤ x / 2 := by
    have hx2 : x / 2 = 1 / Real.sqrt y := by simp only [x]; ring
    rw [hx2, abs_le]
    have h1 : 1 / y ≤ 1 / Real.sqrt y := one_div_le_one_div_of_le hsy_pos hsy_le_y
    constructor <;> linarith
  obtain ⟨hne, hbd⟩ := BVShort.uniform_box χ hχ hx_pos hx1 hr_pos hr1 hL_pos hD_pos hM2 hDM
    hlog_Q hnarrow hsmall hder hdbl hp hreal hs_abs hs_im
  refine ⟨hne, hbd.trans ?_⟩
  have : 2 / x = Real.sqrt y := by
    simp only [x]; field_simp [hsy_pos.ne']
  rw [this]
  exact hsy_le_y

theorem fixed_char_sum_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ‖∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k : ℂ) * χ k‖ ≤
        K * (n : ℝ) / (Real.log (n : ℝ)) ^ A := by
  obtain ⟨C, hC, P⟩ := BombieriVinogradov.SiegelWalfisz.exists_norm_explicitFormulaVerticalIntegral_sub_halfSum_le_optimized
  refine ⟨5 + 4 * Real.exp 1 + 4 * C, by positivity, ?_⟩
  filter_upwards [BVRect.scalar A hA, fixed_char_strip χ hχ A hA, eventually_gt_atTop 2] with n S H hn
  obtain ⟨ha, hab, hT, hM, hleft, hhor, herr, hend⟩ := S
  have hH' : ∀ s : ℂ, 1 - 1 / Real.sqrt (Real.log (n : ℝ)) ≤ s.re →
      s.re ≤ BombieriVinogradov.SiegelWalfisz.optimizedPerronLine n →
      |s.im| ≤ (Real.log (n : ℝ)) ^ (A + 5) →
      χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ Real.log (n : ℝ) := by
    intro s hs1 hs2 hs3
    exact H s hs1 hs2 hs3
  have sh := BVRect.shift χ hn hχ ha hab hT hM hH'
  have per := P q χ n hn _ hT
  have tri := norm_sub_le
    (BombieriVinogradov.SiegelWalfisz.explicitFormulaVerticalIntegral χ n
      (BombieriVinogradov.SiegelWalfisz.optimizedPerronLine n) ((Real.log (n : ℝ)) ^ (A + 5)))
    (BombieriVinogradov.SiegelWalfisz.explicitFormulaVerticalIntegral χ n
      (BombieriVinogradov.SiegelWalfisz.optimizedPerronLine n) ((Real.log (n : ℝ)) ^ (A + 5)) -
      BombieriVinogradov.SiegelWalfisz.characterChebyshevHalfSum n χ)
  rw [sub_sub_cancel] at tri
  have ep := BVRect.endpoint χ (show 1 ≤ n by omega)
  linarith only [ep, tri, per, sh, hleft, hhor, hend, mul_le_mul_of_nonneg_left herr hC.le,
    show (5 + 4 * Real.exp 1 + 4 * C) * (n : ℝ) / (Real.log (n : ℝ)) ^ A =
      4 * (n : ℝ) / (Real.log (n : ℝ)) ^ A + 4 * Real.exp 1 * (n : ℝ) / (Real.log (n : ℝ)) ^ A +
      C * (4 * (n : ℝ) / (Real.log (n : ℝ)) ^ A) + (n : ℝ) / (Real.log (n : ℝ)) ^ A by ring]

lemma nonCoprime_vonMangoldt_sum_le (W N : ℕ) (hW : 0 < W) (hN : 1 ≤ N) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n W),
      ArithmeticFunction.vonMangoldt n ≤ (W : ℝ) * (2 * Real.log (N : ℝ) + 1) * Real.log (N : ℝ) := by
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hsub : ∀ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n W),
      ArithmeticFunction.vonMangoldt n ≤
        ∑ p ∈ W.primeFactors, if p ∣ n then ArithmeticFunction.vonMangoldt n else 0 := by
    intro n hn
    have hncop := (Finset.mem_filter.mp hn).2
    have hgcd_gt : 1 < Nat.gcd n W := by
      have hne1 : Nat.gcd n W ≠ 1 := hncop
      have hpos : 0 < Nat.gcd n W := Nat.gcd_pos_of_pos_right n hW
      omega
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd n W ≠ 1)
    have hpn : p ∣ n := dvd_trans hpdvd (Nat.gcd_dvd_left n W)
    have hpW : p ∣ W := dvd_trans hpdvd (Nat.gcd_dvd_right n W)
    have hpmem : p ∈ W.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpW, hW.ne'⟩
    calc ArithmeticFunction.vonMangoldt n
        = (if p ∣ n then ArithmeticFunction.vonMangoldt n else 0) := by simp [hpn]
      _ ≤ ∑ q ∈ W.primeFactors, (if q ∣ n then ArithmeticFunction.vonMangoldt n else 0) :=
          Finset.single_le_sum
            (f := fun q => if q ∣ n then ArithmeticFunction.vonMangoldt n else 0)
            (fun q _ => by split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl])
            hpmem
  calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n W), ArithmeticFunction.vonMangoldt n
      ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n W),
          ∑ p ∈ W.primeFactors, if p ∣ n then ArithmeticFunction.vonMangoldt n else 0 :=
        Finset.sum_le_sum hsub
    _ ≤ ∑ n ∈ Finset.Icc 1 N,
          ∑ p ∈ W.primeFactors, if p ∣ n then ArithmeticFunction.vonMangoldt n else 0 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro n _ _; exact Finset.sum_nonneg fun p _ => by
          split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
    _ = ∑ p ∈ W.primeFactors,
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), ArithmeticFunction.vonMangoldt n := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_filter]
    _ ≤ ∑ p ∈ W.primeFactors, (2 * Real.log (N : ℝ) + 1) * Real.log (N : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp2 : 2 ≤ p := hp_prime.two_le
        let K := Nat.log 2 N + 1
        have hsupp : ∀ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n),
            ArithmeticFunction.vonMangoldt n ≠ 0 →
            n ∈ (Finset.Icc 1 K).image (fun k => p ^ k) := by
          intro n hn hne
          have hmem := Finset.mem_filter.mp hn
          have hnN : n ≤ N := (Finset.mem_Icc.mp hmem.1).2
          have hpn : p ∣ n := hmem.2
          have hpp : IsPrimePow n := by
            by_contra hnot
            exact hne (by simp [ArithmeticFunction.vonMangoldt_apply, hnot])
          obtain ⟨q, k, hq, hk, hqk⟩ := hpp
          have hq_nat : q.Prime := Nat.prime_iff.mpr hq
          have hpq : p = q := by
            have : p ∣ q ^ k := hqk ▸ hpn
            exact (Nat.prime_dvd_prime_iff_eq hp_prime hq_nat).mp (hp_prime.dvd_of_dvd_pow this)
          subst hpq
          rw [Finset.mem_image]
          refine ⟨k, Finset.mem_Icc.mpr ⟨hk, ?_⟩, hqk⟩
          have h2k : 2 ^ k ≤ N := by
            calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
              _ = n := hqk
              _ ≤ N := hnN
          have hklog : k ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h2k
          omega
        have hsum_le :
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), ArithmeticFunction.vonMangoldt n ≤
              ∑ n ∈ ((Finset.Icc 1 K).image (fun k => p ^ k)).filter (· ≤ N),
                ArithmeticFunction.vonMangoldt n := by
          rw [← Finset.sum_filter_ne_zero]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            have hn' := Finset.mem_filter.mp hn
            exact Finset.mem_filter.mpr ⟨hsupp n hn'.1 hn'.2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hn'.1).1).2⟩
          · intro n _ _; exact ArithmeticFunction.vonMangoldt_nonneg
        refine hsum_le.trans ?_
        have hterm_le : ∀ n ∈ ((Finset.Icc 1 K).image (fun k => p ^ k)).filter (· ≤ N),
            ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := by
          intro n hn
          have hnN : n ≤ N := (Finset.mem_filter.mp hn).2
          rcases Nat.eq_zero_or_pos n with rfl | hn0
          · simp [hlogN_nn]
          · exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hnN))
        refine (Finset.sum_le_sum hterm_le).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (((Finset.Icc 1 K).image (fun k => p ^ k)).filter (· ≤ N)).card ≤ K := by
          calc (((Finset.Icc 1 K).image (fun k => p ^ k)).filter (· ≤ N)).card
              ≤ ((Finset.Icc 1 K).image (fun k => p ^ k)).card := Finset.card_filter_le _ _
            _ ≤ (Finset.Icc 1 K).card := Finset.card_image_le
            _ = K := by simp
        have hK_le : (K : ℝ) ≤ 2 * Real.log (N : ℝ) + 1 := by
          have h2log : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
          have hlog2 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
            have := Real.log_le_log (by positivity) h2log
            rwa [Real.log_pow] at this
          have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
            have := Real.exp_one_lt_d9
            rw [Real.lt_log_iff_exp_lt (by norm_num)]
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
              rw [← Real.exp_nat_mul]; norm_num; linarith
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          have hnat : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by nlinarith
          simp only [K]; push_cast; linarith
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans hK_le) hlogN_nn
    _ ≤ (W : ℝ) * (2 * Real.log (N : ℝ) + 1) * Real.log (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right
        · apply mul_le_mul_of_nonneg_right
          · have hsubW : W.primeFactors ⊆ Finset.Icc 1 W := by
              intro p hp
              exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
                Nat.le_of_dvd hW (Nat.dvd_of_mem_primeFactors hp)⟩
            have hcardW : W.primeFactors.card ≤ W :=
              (Finset.card_le_card hsubW).trans (by simp)
            exact_mod_cast hcardW
          · positivity
        · exact hlogN_nn

theorem quantitative_psiAP (W : ℕ) (hW : 0 < W) (a : ZMod W) (ha : IsUnit a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod W) = a),
          ArithmeticFunction.vonMangoldt n - (N : ℝ) / (W.totient : ℝ)| ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
  classical
  have : NeZero W := ⟨hW.ne'⟩
  have hphi_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  obtain ⟨C0, hC0_pos, hpsi0⟩ := psi_sub_x_bound
  let nonprin : Finset (DirichletCharacter ℂ W) := Finset.univ.erase 1
  have hchar_ex : ∀ χ ∈ nonprin, ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      ‖∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt k : ℂ) * χ k‖ ≤
        K * (N : ℝ) / (Real.log (N : ℝ)) ^ (5 : ℝ) := by
    intro χ hχ
    have hne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    exact fixed_char_sum_bound χ hne 5 (by norm_num)
  choose K_fun hK_pos hK_ev using hchar_ex
  let Ksum : ℝ := ∑ χ ∈ nonprin.attach, K_fun χ.1 χ.2
  have hKsum_nn : 0 ≤ Ksum := Finset.sum_nonneg fun χ _ => (hK_pos χ.1 χ.2).le
  have hall_ev : ∀ᶠ N : ℕ in atTop, ∀ χ ∈ nonprin.attach,
      ‖∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt k : ℂ) * χ.1 k‖ ≤
        K_fun χ.1 χ.2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (5 : ℝ) :=
    Filter.eventually_all_finset nonprin.attach |>.mpr fun χ _ => hK_ev χ.1 χ.2
  have hlog7_lo := (isLittleO_log_rpow_rpow_atTop (7 : ℝ) (show (0 : ℝ) < 1 by norm_num)).def
    (show (0 : ℝ) < 1 / (3 * (W : ℝ)) by positivity)
  have hlog7N : ∀ᶠ N : ℕ in atTop,
      ‖(Real.log (N : ℝ)) ^ (7 : ℝ)‖ ≤ (1 / (3 * (W : ℝ))) * ‖(N : ℝ) ^ (1 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually hlog7_lo
  refine ⟨(C0 + Ksum + 1) / (W.totient : ℝ), by positivity, ?_⟩
  filter_upwards [hpsi0, hall_ev, hlog7N, eventually_ge_atTop 3] with N hpsiN hcharN hlog7 hN3
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have horth :
      (W.totient : ℂ) *
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod W) = a),
          (ArithmeticFunction.vonMangoldt n : ℂ)) =
      ∑ χ : DirichletCharacter ℂ W,
        χ a⁻¹ * ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    have hinner :
        ∑ χ : DirichletCharacter ℂ W, χ a⁻¹ * ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n) =
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          ∑ χ : DirichletCharacter ℂ W, χ a⁻¹ * χ n := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro χ _; ring
    rw [hinner, DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha]
    by_cases h : (n : ZMod W) = a
    · simp [h, mul_comm]
    · have h' : a ≠ (n : ZMod W) := Ne.symm h
      simp [h, h']
  have hsplit :
      ∑ χ : DirichletCharacter ℂ W,
        χ a⁻¹ * ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n =
      (∑ χ ∈ nonprin,
        χ a⁻¹ * ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) +
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
        (1 : DirichletCharacter ℂ W) n := by
    have h1 : (1 : DirichletCharacter ℂ W) a⁻¹ = 1 := by
      obtain ⟨u, rfl⟩ := ha
      rw [ZMod.inv_coe_unit]
      exact MulChar.one_apply_coe u⁻¹
    have hse := Finset.sum_erase_add (Finset.univ : Finset (DirichletCharacter ℂ W))
      (fun χ => χ a⁻¹ * ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n)
      (Finset.mem_univ (1 : DirichletCharacter ℂ W))
    rw [h1, one_mul] at hse
    exact hse.symm
  have hprin_diff :
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) -
        ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (1 : DirichletCharacter ℂ W) n =
      ((∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n W),
        ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
    rw [← Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hcop : Nat.Coprime n W
    · have hu : IsUnit ((n : ℕ) : ZMod W) := (ZMod.isUnit_iff_coprime n W).mpr hcop
      obtain ⟨u, hu'⟩ := hu
      have h1 : (1 : DirichletCharacter ℂ W) (n : ZMod W) = 1 := by
        rw [← hu']; exact MulChar.one_apply_coe u
      simp [hcop, h1]
    · have hnu : ¬ IsUnit ((n : ℕ) : ZMod W) := fun hu => hcop ((ZMod.isUnit_iff_coprime n W).mp hu)
      have h0 : (1 : DirichletCharacter ℂ W) (n : ZMod W) = 0 := MulChar.map_nonunit _ hnu
      simp [hcop, h0]
  have hmain_eq :
      (((W.totient : ℝ) *
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod W) = a),
          ArithmeticFunction.vonMangoldt n) - (N : ℝ) : ℝ) : ℂ) =
      (((∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n - (N : ℝ) : ℝ) : ℂ)) -
      ((∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n W),
        ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) +
      ∑ χ ∈ nonprin,
        χ a⁻¹ * ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n := by
    push_cast
    rw [horth, hsplit]
    have hpd :
        ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (1 : DirichletCharacter ℂ W) n =
        ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) -
        ((∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n W),
          ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
      linear_combination -hprin_diff
    rw [hpd, Complex.ofReal_sum]
    ring
  have hnorm_tot :
      |(W.totient : ℝ) *
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod W) = a),
          ArithmeticFunction.vonMangoldt n) - (N : ℝ)| ≤
      |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n - (N : ℝ)| +
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n W),
        ArithmeticFunction.vonMangoldt n) +
      ∑ χ ∈ nonprin,
        ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ := by
    have hlhs :
        |(W.totient : ℝ) *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod W) = a),
            ArithmeticFunction.vonMangoldt n) - (N : ℝ)| =
        ‖(((W.totient : ℝ) *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod W) = a),
            ArithmeticFunction.vonMangoldt n) - (N : ℝ) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hlhs, hmain_eq]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ?_ ?_
    · refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)]
    · refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro χ _
      rw [norm_mul]
      have hχa : ‖χ a⁻¹‖ ≤ 1 := χ.norm_le_one _
      exact mul_le_of_le_one_left (norm_nonneg _) hχa
  have hnoncop_bd :
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n W),
        ArithmeticFunction.vonMangoldt n ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
    refine (nonCoprime_vonMangoldt_sum_le W N hW (by omega)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have hlog7' : (Real.log (N : ℝ)) ^ 7 ≤ (1 / (3 * (W : ℝ))) * (N : ℝ) := by
      have ha' : ‖(Real.log (N : ℝ)) ^ (7 : ℝ)‖ = (Real.log (N : ℝ)) ^ 7 := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _), show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hb' : ‖(N : ℝ) ^ (1 : ℝ)‖ = (N : ℝ) := by
        rw [Real.rpow_one, Real.norm_of_nonneg hNpos.le]
      rwa [ha', hb'] at hlog7
    have h21 : 2 * Real.log (N : ℝ) + 1 ≤ 3 * Real.log (N : ℝ) := by linarith
    calc (W : ℝ) * (2 * Real.log (N : ℝ) + 1) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 5
        ≤ (W : ℝ) * (3 * Real.log (N : ℝ)) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 5 := by gcongr
      _ = (3 * (W : ℝ)) * (Real.log (N : ℝ)) ^ 7 := by ring
      _ ≤ (3 * (W : ℝ)) * ((1 / (3 * (W : ℝ))) * (N : ℝ)) := by gcongr
      _ = (N : ℝ) := by field_simp [show (W : ℝ) ≠ 0 by positivity]
  have hchar_sum_bd :
      ∑ χ ∈ nonprin, ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ ≤
        Ksum * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
    rw [← Finset.sum_attach nonprin, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_le_sum
    intro χ _
    have h := hcharN χ (Finset.mem_attach _ _)
    rwa [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have htot_bd :
      |(W.totient : ℝ) *
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod W) = a),
          ArithmeticFunction.vonMangoldt n) - (N : ℝ)| ≤
        (C0 + Ksum + 1) * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
    calc |(W.totient : ℝ) *
            (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod W) = a),
              ArithmeticFunction.vonMangoldt n) - (N : ℝ)|
        ≤ C0 * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 + (N : ℝ) / (Real.log (N : ℝ)) ^ 5 +
            Ksum * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by linarith
      _ = (C0 + Ksum + 1) * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by ring
  have hdiv_eq :
      |(W.totient : ℝ) *
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod W) = a),
          ArithmeticFunction.vonMangoldt n) - (N : ℝ)| =
      (W.totient : ℝ) *
        |∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod W) = a),
          ArithmeticFunction.vonMangoldt n - (N : ℝ) / (W.totient : ℝ)| := by
    calc |(W.totient : ℝ) *
            (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod W) = a),
              ArithmeticFunction.vonMangoldt n) - (N : ℝ)|
        = |(W.totient : ℝ) *
            ((∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod W) = a),
              ArithmeticFunction.vonMangoldt n) - (N : ℝ) / (W.totient : ℝ))| := by
          congr 1; rw [mul_sub, mul_div_cancel₀ _ hphi_pos.ne']
      _ = (W.totient : ℝ) *
            |∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod W) = a),
              ArithmeticFunction.vonMangoldt n - (N : ℝ) / (W.totient : ℝ)| := by
          rw [abs_mul, abs_of_pos hphi_pos]
  rw [hdiv_eq] at htot_bd
  calc |∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod W) = a),
          ArithmeticFunction.vonMangoldt n - (N : ℝ) / (W.totient : ℝ)|
      ≤ ((C0 + Ksum + 1) * (N : ℝ) / (Real.log (N : ℝ)) ^ 5) / (W.totient : ℝ) :=
        (le_div_iff₀' hphi_pos).mpr htot_bd
    _ = (C0 + Ksum + 1) / (W.totient : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by ring


lemma card_Ioc_filter_zmod_sub_le (W N : ℕ) (hW : 0 < W) (r : ZMod W) :
    |(((Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)).card : ℝ) -
      (N : ℝ) / (W : ℝ)| ≤ 1 := by
  have : NeZero W := ⟨hW.ne'⟩
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  let r₀ : ℕ := if r.val = 0 then W else r.val
  have hr₀_pos : 1 ≤ r₀ := by
    dsimp [r₀]; split_ifs with h
    · omega
    · omega
  have hr₀_le : r₀ ≤ W := by
    dsimp [r₀]; split_ifs with h
    · exact le_rfl
    · exact le_of_lt r.val_lt
  have hr₀_cast : (r₀ : ZMod W) = r := by
    dsimp [r₀]; split_ifs with h
    · rw [ZMod.natCast_self]
      have : r.val = (0 : ZMod W).val := by simp [h]
      exact (ZMod.val_injective W this).symm
    · exact ZMod.natCast_zmod_val r
  have hmem_iff : ∀ n : ℕ, (n : ZMod W) = r ↔ n % W = r₀ % W := by
    intro n
    rw [← hr₀_cast, ZMod.natCast_eq_natCast_iff']
  let q := N / W
  have hqW_le : q * W ≤ N := Nat.div_mul_le_self N W
  have hN_lt : N < (q + 1) * W := by
    rw [add_mul, one_mul]
    have h1 := Nat.div_add_mod N W
    have h2 := Nat.mod_lt N hW
    have h3 : q * W = W * (N / W) := mul_comm q W
    omega
  -- Elements in Ioc 0 (q * W) matching r are bijectively {k * W + r₀ | k ∈ range q}
  have hblock : ((Finset.Ioc 0 (q * W)).filter (fun n : ℕ => (n : ZMod W) = r)).card = q := by
    have heq : (Finset.Ioc 0 (q * W)).filter (fun n : ℕ => (n : ZMod W) = r) =
        (Finset.range q).image (fun k => k * W + r₀) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hn0, hnle⟩, hnr⟩
        have hmod : n % W = r₀ % W := (hmem_iff n).mp hnr
        refine ⟨(n - r₀) / W, ?_, ?_⟩
        · have hge : r₀ ≤ n := by
            by_contra hlt
            push Not at hlt
            by_cases hrW : r₀ = W
            · have : n % W = 0 := by rw [hmod, hrW, Nat.mod_self]
              have hltW : n < W := by omega
              rw [Nat.mod_eq_of_lt hltW] at this; omega
            · have hrlt : r₀ < W := by omega
              have hnlt : n < W := by omega
              rw [Nat.mod_eq_of_lt hnlt, Nat.mod_eq_of_lt hrlt] at hmod; omega
          have hdvd : W ∣ n - r₀ := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have h1 : (n - r₀ + r₀) % W = n % W := by rw [Nat.sub_add_cancel hge]
            have h2 := Nat.add_mod (n - r₀) r₀ W
            rw [h1, hmod] at h2
            have hlt1 : (n - r₀) % W < W := Nat.mod_lt _ hW
            have hlt2 : r₀ % W < W := Nat.mod_lt _ hW
            by_cases hsum : (n - r₀) % W + r₀ % W < W
            · rw [Nat.mod_eq_of_lt hsum] at h2; omega
            · have hsub : ((n - r₀) % W + r₀ % W) % W = (n - r₀) % W + r₀ % W - W := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at h2; omega
          have hmul : (n - r₀) / W * W = n - r₀ := Nat.div_mul_cancel hdvd
          have hltq : (n - r₀) / W * W < q * W := by omega
          exact (Nat.mul_lt_mul_right hW).mp hltq
        · have hge : r₀ ≤ n := by
            by_contra hlt
            push Not at hlt
            by_cases hrW : r₀ = W
            · have : n % W = 0 := by rw [hmod, hrW, Nat.mod_self]
              have hltW : n < W := by omega
              rw [Nat.mod_eq_of_lt hltW] at this; omega
            · have hrlt : r₀ < W := by omega
              have hnlt : n < W := by omega
              rw [Nat.mod_eq_of_lt hnlt, Nat.mod_eq_of_lt hrlt] at hmod; omega
          have hdvd : W ∣ n - r₀ := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have h1 : (n - r₀ + r₀) % W = n % W := by rw [Nat.sub_add_cancel hge]
            have h2 := Nat.add_mod (n - r₀) r₀ W
            rw [h1, hmod] at h2
            have hlt1 : (n - r₀) % W < W := Nat.mod_lt _ hW
            have hlt2 : r₀ % W < W := Nat.mod_lt _ hW
            by_cases hsum : (n - r₀) % W + r₀ % W < W
            · rw [Nat.mod_eq_of_lt hsum] at h2; omega
            · have hsub : ((n - r₀) % W + r₀ % W) % W = (n - r₀) % W + r₀ % W - W := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at h2; omega
          have hmul : (n - r₀) / W * W = n - r₀ := Nat.div_mul_cancel hdvd
          omega
      · rintro ⟨k, hk, rfl⟩
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have : (k + 1) * W ≤ q * W := Nat.mul_le_mul_right W hk
          rw [add_mul, one_mul] at this
          omega
        · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, hr₀_cast]
    rw [heq, Finset.card_image_of_injective]
    · exact Finset.card_range q
    · intro k₁ k₂ h
      dsimp only at h
      have : k₁ * W = k₂ * W := by omega
      exact Nat.eq_of_mul_eq_mul_right hW this
  -- Tail Ioc (q * W) N has at most 1 element matching r
  have htail_le : ((Finset.Ioc (q * W) N).filter (fun n : ℕ => (n : ZMod W) = r)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have ha_ioc := Finset.mem_Ioc.mp ha'.1
    have hb_ioc := Finset.mem_Ioc.mp hb'.1
    have hmoda : a % W = b % W := by
      rw [(hmem_iff a).mp ha'.2, (hmem_iff b).mp hb'.2]
    have hlt_diff : a < b + W ∧ b < a + W := by
      have h1 : (q + 1) * W = q * W + W := by ring
      omega
    have ha_eq := Nat.div_add_mod a W
    have hb_eq := Nat.div_add_mod b W
    have hdiv_eq : a / W = b / W := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : W * (a / W + 1) ≤ W * (b / W) := Nat.mul_le_mul_left W hlt
        rw [mul_add, mul_one] at this; omega
      · have : W * (b / W + 1) ≤ W * (a / W) := Nat.mul_le_mul_left W hgt
        rw [mul_add, mul_one] at this; omega
    rw [hdiv_eq] at ha_eq
    omega
  have hsplit_ioc :
      (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r) =
      (Finset.Ioc 0 (q * W)).filter (fun n : ℕ => (n : ZMod W) = r) ∪
      (Finset.Ioc (q * W) N).filter (fun n : ℕ => (n : ZMod W) = r) := by
    ext n; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]; by_cases h : (n : ZMod W) = r <;> simp [h]; omega
  have hdisj : Disjoint
      ((Finset.Ioc 0 (q * W)).filter (fun n : ℕ => (n : ZMod W) = r))
      ((Finset.Ioc (q * W) N).filter (fun n : ℕ => (n : ZMod W) = r)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn2).1).1
    omega
  have hcard_eq :
      ((Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)).card =
      q + ((Finset.Ioc (q * W) N).filter (fun n : ℕ => (n : ZMod W) = r)).card := by
    rw [hsplit_ioc, Finset.card_union_of_disjoint hdisj, hblock]
  have hq_lo : (q : ℝ) ≤ (N : ℝ) / (W : ℝ) := by
    rw [le_div_iff₀ hWpos]; exact_mod_cast hqW_le
  have hq_hi : (N : ℝ) / (W : ℝ) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hWpos]
    have : (N : ℝ) < ((q + 1 : ℕ) : ℝ) * (W : ℝ) := by exact_mod_cast hN_lt
    push_cast at this; linarith
  rw [hcard_eq, Nat.cast_add, abs_le]
  have htail_r : (((Finset.Ioc (q * W) N).filter (fun n : ℕ => (n : ZMod W) = r)).card : ℝ) ≤ 1 := by
    exact_mod_cast htail_le
  have htail_nn : (0 : ℝ) ≤ (((Finset.Ioc (q * W) N).filter (fun n : ℕ => (n : ZMod W) = r)).card : ℝ) :=
    Nat.cast_nonneg _
  constructor <;> linarith

lemma card_Ioc_filter_dvd_add_le (N c d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Ioc 0 N).filter (fun n : ℕ => d ∣ n + c)).card ≤ (N + c) / d := by
  have hinj : Set.InjOn (fun n : ℕ => (n + c) / d)
      (((Finset.Ioc 0 N).filter (fun n : ℕ => d ∣ n + c) : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    have hda : d ∣ a + c := (Finset.mem_filter.mp ha).2
    have hdb : d ∣ b + c := (Finset.mem_filter.mp hb).2
    have h1 := Nat.mul_div_cancel' hda
    have h2 := Nat.mul_div_cancel' hdb
    dsimp only at hab; rw [hab] at h1
    omega
  have hmaps : Set.MapsTo (fun n : ℕ => (n + c) / d)
      (((Finset.Ioc 0 N).filter (fun n : ℕ => d ∣ n + c) : Finset ℕ) : Set ℕ)
      ((Finset.Icc 1 ((N + c) / d) : Finset ℕ) : Set ℕ) := by
    intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hn_ioc := Finset.mem_Ioc.mp hmem.1
    have hdvd : d ∣ n + c := hmem.2
    simp only [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, Nat.div_le_div_right (by omega)⟩
    have hpos : 0 < n + c := by omega
    have hge : d ≤ n + c := Nat.le_of_dvd hpos hdvd
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hle := Finset.card_le_card_of_injOn (fun n : ℕ => (n + c) / d) hmaps hinj
  simpa using hle

theorem sum_f2_bound (W c : ℕ) (hW : 0 < W) (r : ZMod W) (hunit : IsUnit (r + (c : ZMod W))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + c) - 1)| ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hphi_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hphi_le : (W.totient : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
  obtain ⟨Cap, hCap_pos, hap⟩ := quantitative_psiAP W hW (r + (c : ZMod W)) hunit
  have hlo6 := (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (show (0 : ℝ) < 1 by norm_num)).def
    (show (0 : ℝ) < 1 / ((c : ℝ) + 2) by positivity)
  have hlo6N : ∀ᶠ N : ℕ in atTop,
      ‖(Real.log (N : ℝ)) ^ (6 : ℝ)‖ ≤ (1 / ((c : ℝ) + 2)) * ‖(N : ℝ) ^ (1 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually hlo6
  refine ⟨Cap + 2, by positivity, ?_⟩
  filter_upwards [hap, hlo6N, eventually_ge_atTop (max (c + 3) 3)] with N hN_ap hlog6 hNbig
  have hNc : c + 3 ≤ N := le_trans (le_max_left _ _) hNbig
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hNbig
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set a : ZMod W := r + (c : ZMod W)
  have hshift :
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt (n + c) =
      ∑ k ∈ (Finset.Icc (1 + c) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a),
        ArithmeticFunction.vonMangoldt k := by
    refine Finset.sum_bij (fun n _ => n + c) ?_ ?_ ?_ ?_
    · intro n hn
      have hmem := Finset.mem_filter.mp hn
      have hioc := Finset.mem_Ioc.mp hmem.1
      simp only [Finset.mem_filter, Finset.mem_Icc, a]
      exact ⟨⟨by omega, by omega⟩, by rw [Nat.cast_add, hmem.2]⟩
    · intro n₁ _ n₂ _ h; omega
    · intro k hk
      have hmem := Finset.mem_filter.mp hk
      have hicc := Finset.mem_Icc.mp hmem.1
      refine ⟨k - c, ?_, by omega⟩
      simp only [S, Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hadd : ((k - c : ℕ) : ZMod W) + (c : ZMod W) = r + (c : ZMod W) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), hmem.2]
      exact add_right_cancel hadd
    · intro n _; rfl
  -- Compare Icc (1+c) (N+c) with Icc 1 N
  have hdiff_shift :
      |∑ k ∈ (Finset.Icc (1 + c) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a),
          ArithmeticFunction.vonMangoldt k -
        ∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod W) = a),
          ArithmeticFunction.vonMangoldt k| ≤
        (c : ℝ) * Real.log ((N + c : ℕ) : ℝ) := by
    have hU1 : (Finset.Icc (1 + c) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a) =
        (Finset.Icc (1 + c) N).filter (fun k : ℕ => (k : ZMod W) = a) ∪
        (Finset.Icc (N + 1) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a) := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; by_cases h : (k : ZMod W) = a <;> simp [h]; omega
    have hD1 : Disjoint
        ((Finset.Icc (1 + c) N).filter (fun k : ℕ => (k : ZMod W) = a))
        ((Finset.Icc (N + 1) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
    have hU2 : (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod W) = a) =
        (Finset.Icc 1 c).filter (fun k : ℕ => (k : ZMod W) = a) ∪
        (Finset.Icc (1 + c) N).filter (fun k : ℕ => (k : ZMod W) = a) := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; by_cases h : (k : ZMod W) = a <;> simp [h]; omega
    have hD2 : Disjoint
        ((Finset.Icc 1 c).filter (fun k : ℕ => (k : ZMod W) = a))
        ((Finset.Icc (1 + c) N).filter (fun k : ℕ => (k : ZMod W) = a)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
    rw [hU1, Finset.sum_union hD1, hU2, Finset.sum_union hD2]
    have hsub :
        (∑ k ∈ (Finset.Icc (1 + c) N).filter (fun k : ℕ => (k : ZMod W) = a),
            ArithmeticFunction.vonMangoldt k +
          ∑ k ∈ (Finset.Icc (N + 1) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a),
            ArithmeticFunction.vonMangoldt k) -
        (∑ k ∈ (Finset.Icc 1 c).filter (fun k : ℕ => (k : ZMod W) = a),
            ArithmeticFunction.vonMangoldt k +
          ∑ k ∈ (Finset.Icc (1 + c) N).filter (fun k : ℕ => (k : ZMod W) = a),
            ArithmeticFunction.vonMangoldt k) =
        ∑ k ∈ (Finset.Icc (N + 1) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a),
            ArithmeticFunction.vonMangoldt k -
        ∑ k ∈ (Finset.Icc 1 c).filter (fun k : ℕ => (k : ZMod W) = a),
            ArithmeticFunction.vonMangoldt k := by ring
    rw [hsub]
    have hnn1 : 0 ≤ ∑ k ∈ (Finset.Icc (N + 1) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a),
        ArithmeticFunction.vonMangoldt k := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hnn2 : 0 ≤ ∑ k ∈ (Finset.Icc 1 c).filter (fun k : ℕ => (k : ZMod W) = a),
        ArithmeticFunction.vonMangoldt k := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hlogNc_nn : 0 ≤ Real.log ((N + c : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + c by omega))
    have hbd1 : ∑ k ∈ (Finset.Icc (N + 1) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a),
        ArithmeticFunction.vonMangoldt k ≤ (c : ℝ) * Real.log ((N + c : ℕ) : ℝ) := by
      calc ∑ k ∈ (Finset.Icc (N + 1) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a),
              ArithmeticFunction.vonMangoldt k
          ≤ ∑ k ∈ (Finset.Icc (N + 1) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a),
              Real.log ((N + c : ℕ) : ℝ) := by
            apply Finset.sum_le_sum; intro k hk
            have hk_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hk_icc.2))
        _ = (((Finset.Icc (N + 1) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a)).card : ℝ) *
              Real.log ((N + c : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (c : ℝ) * Real.log ((N + c : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hlogNc_nn
            have hcard : ((Finset.Icc (N + 1) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a)).card ≤ c :=
              (Finset.card_filter_le _ _).trans (by simp)
            exact_mod_cast hcard
    have hbd2 : ∑ k ∈ (Finset.Icc 1 c).filter (fun k : ℕ => (k : ZMod W) = a),
        ArithmeticFunction.vonMangoldt k ≤ (c : ℝ) * Real.log ((N + c : ℕ) : ℝ) := by
      calc ∑ k ∈ (Finset.Icc 1 c).filter (fun k : ℕ => (k : ZMod W) = a),
              ArithmeticFunction.vonMangoldt k
          ≤ ∑ k ∈ (Finset.Icc 1 c).filter (fun k : ℕ => (k : ZMod W) = a),
              Real.log ((N + c : ℕ) : ℝ) := by
            apply Finset.sum_le_sum; intro k hk
            have hk_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast (show k ≤ N + c by omega)))
        _ = (((Finset.Icc 1 c).filter (fun k : ℕ => (k : ZMod W) = a)).card : ℝ) *
              Real.log ((N + c : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (c : ℝ) * Real.log ((N + c : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hlogNc_nn
            have hcard : ((Finset.Icc 1 c).filter (fun k : ℕ => (k : ZMod W) = a)).card ≤ c :=
              (Finset.card_filter_le _ _).trans (by simp)
            exact_mod_cast hcard
    rw [abs_le]; constructor <;> linarith
  -- Now combine
  have hsum_eq :
      ∑ n ∈ S, ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + c) - 1) =
      (W.totient : ℝ) / (W : ℝ) *
        (∑ k ∈ (Finset.Icc (1 + c) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a),
            ArithmeticFunction.vonMangoldt k -
          ∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod W) = a),
            ArithmeticFunction.vonMangoldt k) +
      (W.totient : ℝ) / (W : ℝ) *
        (∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod W) = a),
            ArithmeticFunction.vonMangoldt k - (N : ℝ) / (W.totient : ℝ)) -
      ((S.card : ℝ) - (N : ℝ) / (W : ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, hshift]
    field_simp [hWpos.ne', hphi_pos.ne']
    ring
  have hratio_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hWpos).mpr hphi_le
  have hratio_nn : 0 ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
  have hcard_bd := card_Ioc_filter_zmod_sub_le W N hW r
  have hlogNc_le : Real.log ((N + c : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h2N : ((N + c : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show N + c ≤ 2 * N by omega)
    have h1 := Real.log_le_log (by exact_mod_cast (show 0 < N + c by omega)) h2N
    rw [Real.log_mul (by norm_num) hNpos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlog6' : (Real.log (N : ℝ)) ^ 6 ≤ (1 / ((c : ℝ) + 2)) * (N : ℝ) := by
    have ha' : ‖(Real.log (N : ℝ)) ^ (6 : ℝ)‖ = (Real.log (N : ℝ)) ^ 6 := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
        show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hb' : ‖(N : ℝ) ^ (1 : ℝ)‖ = (N : ℝ) := by
      rw [Real.rpow_one, Real.norm_of_nonneg hNpos.le]
    rwa [ha', hb'] at hlog6
  have herr_small : (c : ℝ) * (2 * Real.log (N : ℝ)) + 1 ≤ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (c : ℝ) * (2 * Real.log (N : ℝ)) + 1 ≤ 2 * ((c : ℝ) + 2) * Real.log (N : ℝ) := by
      nlinarith
    calc ((c : ℝ) * (2 * Real.log (N : ℝ)) + 1) * (Real.log (N : ℝ)) ^ 5
        ≤ (2 * ((c : ℝ) + 2) * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 5 := by gcongr
      _ = 2 * ((c : ℝ) + 2) * (Real.log (N : ℝ)) ^ 6 := by ring
      _ ≤ 2 * ((c : ℝ) + 2) * ((1 / ((c : ℝ) + 2)) * (N : ℝ)) := by gcongr
      _ = 2 * (N : ℝ) := by field_simp [show (c : ℝ) + 2 ≠ 0 by positivity]
  rw [hsum_eq]
  have htri1 := abs_sub
    ((W.totient : ℝ) / (W : ℝ) *
      (∑ k ∈ (Finset.Icc (1 + c) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a),
          ArithmeticFunction.vonMangoldt k -
        ∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod W) = a),
          ArithmeticFunction.vonMangoldt k) +
    (W.totient : ℝ) / (W : ℝ) *
      (∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod W) = a),
          ArithmeticFunction.vonMangoldt k - (N : ℝ) / (W.totient : ℝ)))
    ((S.card : ℝ) - (N : ℝ) / (W : ℝ))
  have htri2 := abs_add_le
    ((W.totient : ℝ) / (W : ℝ) *
      (∑ k ∈ (Finset.Icc (1 + c) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a),
          ArithmeticFunction.vonMangoldt k -
        ∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod W) = a),
          ArithmeticFunction.vonMangoldt k))
    ((W.totient : ℝ) / (W : ℝ) *
      (∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod W) = a),
          ArithmeticFunction.vonMangoldt k - (N : ℝ) / (W.totient : ℝ)))
  rw [abs_mul, abs_of_nonneg hratio_nn, abs_mul, abs_of_nonneg hratio_nn] at htri2
  have hb1 : (W.totient : ℝ) / (W : ℝ) *
      |∑ k ∈ (Finset.Icc (1 + c) (N + c)).filter (fun k : ℕ => (k : ZMod W) = a),
          ArithmeticFunction.vonMangoldt k -
        ∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod W) = a),
          ArithmeticFunction.vonMangoldt k| ≤ (c : ℝ) * (2 * Real.log (N : ℝ)) := by
    calc _ ≤ 1 * ((c : ℝ) * Real.log ((N + c : ℕ) : ℝ)) :=
            mul_le_mul hratio_le hdiff_shift (abs_nonneg _) zero_le_one
      _ = (c : ℝ) * Real.log ((N + c : ℕ) : ℝ) := one_mul _
      _ ≤ (c : ℝ) * (2 * Real.log (N : ℝ)) := by gcongr
  have hb2 : (W.totient : ℝ) / (W : ℝ) *
      |∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => (k : ZMod W) = a),
          ArithmeticFunction.vonMangoldt k - (N : ℝ) / (W.totient : ℝ)| ≤
      Cap * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
    calc _ ≤ 1 * (Cap * (N : ℝ) / (Real.log (N : ℝ)) ^ 5) :=
            mul_le_mul hratio_le hN_ap (abs_nonneg _) zero_le_one
      _ = Cap * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := one_mul _
  calc _ ≤ (c : ℝ) * (2 * Real.log (N : ℝ)) + Cap * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 + 1 := by linarith
    _ ≤ Cap * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 + 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by linarith
    _ = (Cap + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by ring

end HLQuantPNT



namespace HLTypeIbZero

open HardyLittlewood Filter Finset ArithmeticFunction Complex Real
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

lemma abs_moebius_real_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  have h : |μ d| ≤ 1 := by
    by_cases hsf : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
  exact_mod_cast h

lemma sum_inv_Icc_le (U : ℕ) (hU : 1 ≤ U) :
    ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) ≤ Real.log (U : ℝ) + 1 :=
  Erdos1100H1Proof.vz U hU

lemma abs_sum_fIb_interchanged_le (W U c N : ℕ) (hW : 0 < W) (hU : 1 ≤ U) (S : Finset ℕ)
    (hS : S ⊆ Finset.Ioc 0 N) :
    |-((W.totient : ℝ) / (W : ℝ)) *
      ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
          (μ d : ℝ) * Λ b *
            ∑ _n ∈ S.filter (fun n => U < n + c ∧ b * d ∣ n + c), (1 : ℝ)| ≤
    ((N + c : ℕ) : ℝ) * Real.log (U : ℝ) * (Real.log (U : ℝ) + 1) ^ 2 := by
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hratio_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 :=
    (div_le_one hWpos).mpr (by exact_mod_cast Nat.totient_le W)
  have hratio_nn : 0 ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
  have hlogU_nn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast hU)
  rw [abs_mul, abs_neg, abs_of_nonneg hratio_nn]
  refine (mul_le_of_le_one_left (abs_nonneg _) hratio_le).trans ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
          |∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
            (μ d : ℝ) * Λ b *
              ∑ _n ∈ S.filter (fun n => U < n + c ∧ b * d ∣ n + c), (1 : ℝ)|
      ≤ ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
            Real.log (U : ℝ) * (((N + c : ℕ) : ℝ) * ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (d : ℝ))) := by
        apply Finset.sum_le_sum; intro b hb
        have hb_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum; intro d hd
        have hd_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        have hcard_abs : |((S.filter (fun n => U < n + c ∧ b * d ∣ n + c)).card : ℝ)| =
            ((S.filter (fun n => U < n + c ∧ b * d ∣ n + c)).card : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, abs_mul, abs_mul,
          abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := b)), hcard_abs]
        have hΛ_le : Λ b ≤ Real.log (U : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast (show 0 < b by omega)) (by exact_mod_cast hb_icc.2))
        have hcard_le : (S.filter (fun n => U < n + c ∧ b * d ∣ n + c)).card ≤ (N + c) / (b * d) := by
          have hsub : S.filter (fun n => U < n + c ∧ b * d ∣ n + c) ⊆
              (Finset.Ioc 0 N).filter (fun n : ℕ => b * d ∣ n + c) := by
            intro n hn
            have hn' := Finset.mem_filter.mp hn
            exact Finset.mem_filter.mpr ⟨hS hn'.1, hn'.2.2⟩
          exact (Finset.card_le_card hsub).trans
            (HLQuantPNT.card_Ioc_filter_dvd_add_le N c (b * d) (Nat.mul_pos (by omega) (by omega)))
        have hcard_r : ((S.filter (fun n => U < n + c ∧ b * d ∣ n + c)).card : ℝ) ≤
            ((N + c : ℕ) : ℝ) * ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
          have h1 : ((S.filter (fun n => U < n + c ∧ b * d ∣ n + c)).card : ℝ) ≤
              (((N + c) / (b * d) : ℕ) : ℝ) := by exact_mod_cast hcard_le
          refine h1.trans ?_
          have hbd_pos : (0 : ℝ) < (b : ℝ) * (d : ℝ) := by
            have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
            have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
            positivity
          rw [show ((N + c : ℕ) : ℝ) * ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (d : ℝ)) =
              ((N + c : ℕ) : ℝ) / ((b : ℝ) * (d : ℝ)) by ring, le_div_iff₀ hbd_pos]
          have hmul : ((N + c) / (b * d)) * (b * d) ≤ N + c := Nat.div_mul_le_self (N + c) (b * d)
          exact_mod_cast hmul
        calc |(μ d : ℝ)| * Λ b * ((S.filter (fun n => U < n + c ∧ b * d ∣ n + c)).card : ℝ)
            ≤ 1 * Real.log (U : ℝ) *
                (((N + c : ℕ) : ℝ) * ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (d : ℝ))) := by
              apply mul_le_mul
              · exact mul_le_mul (abs_moebius_real_le_one d) hΛ_le
                  ArithmeticFunction.vonMangoldt_nonneg zero_le_one
              · exact hcard_r
              · exact Nat.cast_nonneg _
              · positivity
          _ = Real.log (U : ℝ) *
                (((N + c : ℕ) : ℝ) * ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (d : ℝ))) := by ring
    _ ≤ ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W), ∑ d ∈ Finset.Icc 1 U,
          Real.log (U : ℝ) * (((N + c : ℕ) : ℝ) * ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (d : ℝ))) := by
        apply Finset.sum_le_sum; intro b _
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ ∑ b ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 U,
          Real.log (U : ℝ) * (((N + c : ℕ) : ℝ) * ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (d : ℝ))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro b _ _; exact Finset.sum_nonneg fun _ _ => by positivity
    _ = ((N + c : ℕ) : ℝ) * Real.log (U : ℝ) *
          (∑ b ∈ Finset.Icc 1 U, (1 : ℝ) / (b : ℝ)) *
          (∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ)) := by
        have h1 : ∀ b ∈ Finset.Icc 1 U,
            ∑ d ∈ Finset.Icc 1 U,
              Real.log (U : ℝ) * (((N + c : ℕ) : ℝ) * ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (d : ℝ))) =
            (((N + c : ℕ) : ℝ) * Real.log (U : ℝ) * ((1 : ℝ) / (b : ℝ))) *
              ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by
          intro b _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ((N + c : ℕ) : ℝ) * Real.log (U : ℝ) * (Real.log (U : ℝ) + 1) ^ 2 := by
        rw [sq, ← mul_assoc]
        have hinv := sum_inv_Icc_le U hU
        have hsum_nn : 0 ≤ ∑ b ∈ Finset.Icc 1 U, (1 : ℝ) / (b : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hlog1_nn : 0 ≤ Real.log (U : ℝ) + 1 := by linarith
        gcongr

end HLTypeIbZero

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k m _hzero _heven _hinj _hlocal i₁ i₂ _hne ε hε
  filter_upwards with s
  intro W r hr
  have hWpos : 0 < W := mul_pos two_pos (Finset.prod_pos fun q _ => q.2.1.pos)
  have hWr : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWpos
  obtain ⟨C, hCpos, hCev⟩ := HLQuantPNT.sum_f2_bound W (m i₂) hWpos r (hr i₂)
  have hlim : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hCev,
    hlim.eventually_gt_atTop (max 2 (8 * (W : ℝ) * C / ε)),
    Filter.eventually_ge_atTop (max (m i₁ + 16) 16)] with N hNf2 hlogBig hNbig
  have hNm1 : m i₁ + 16 ≤ N := le_trans (le_max_left _ _) hNbig
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hNbig
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog2 : (2 : ℝ) < Real.log (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlogBig
  have hlog_eps : 8 * (W : ℝ) * C / ε < Real.log (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlogBig
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set fIb : ℕ → ℝ := fun n =>
    if U < n + m i₁ then
      -((W.totient : ℝ) / (W : ℝ)) *
        ∑ a ∈ (n + m i₁).divisors.filter (fun a => (n + m i₁) / a ≤ U),
          (∑ d ∈ a.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℝ)) *
            ArithmeticFunction.vonMangoldt ((n + m i₁) / a)
    else 0
  set f₂ : ℕ → ℝ := fun n => (W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₂) - 1
  have hU_le_N : U ≤ N := by
    have h1 : Nat.sqrt (Nat.sqrt N) ≤ Nat.sqrt N := Nat.sqrt_le_self _
    have h2 : Nat.sqrt N + 1 ≤ N := by
      have : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
      have hge4 : 4 ≤ Nat.sqrt N := (Nat.le_sqrt).mpr (by omega)
      nlinarith
    omega
  have hU_pos : 1 ≤ U := by omega
  have hlogU_le : Real.log (U : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast hU_pos) (by exact_mod_cast hU_le_N)
  have hsum_fIb_eq :
      ∑ n ∈ S, fIb n =
      -((W.totient : ℝ) / (W : ℝ)) *
        ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt b *
              ∑ _n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ n + m i₁), (1 : ℝ) := by
    have h := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.sum_typeIb_interchange
      W U (m i₁) r (hr i₁) S (fun n hn => (Finset.mem_filter.mp hn).2) (fun _ => (1 : ℝ))
    simpa only [fIb, mul_one] using h
  have hfIb_bd : |∑ n ∈ S, fIb n| ≤ 8 * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    rw [hsum_fIb_eq]
    refine (HLTypeIbZero.abs_sum_fIb_interchanged_le W U (m i₁) N hWpos hU_pos S (Finset.filter_subset _ _)).trans ?_
    have hNc2 : ((N + m i₁ : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show N + m i₁ ≤ 2 * N by omega)
    have hlogU1 : Real.log (U : ℝ) + 1 ≤ 2 * Real.log (N : ℝ) := by linarith
    have hlogU_nn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast hU_pos)
    calc ((N + m i₁ : ℕ) : ℝ) * Real.log (U : ℝ) * (Real.log (U : ℝ) + 1) ^ 2
        ≤ (2 * (N : ℝ)) * Real.log (N : ℝ) * (2 * Real.log (N : ℝ)) ^ 2 := by gcongr
      _ = 8 * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
  have hNp1 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
  dsimp only
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
  calc (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * |∑ n ∈ S, fIb n| * |∑ n ∈ S, f₂ n|
      ≤ (W : ℝ) / ((N : ℝ) * (N : ℝ)) * (8 * (N : ℝ) * (Real.log (N : ℝ)) ^ 3) *
          (C * (N : ℝ) / (Real.log (N : ℝ)) ^ 5) := by
        have hdiv : (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) ≤ (W : ℝ) / ((N : ℝ) * (N : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
        have hA : (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * |∑ n ∈ S, fIb n| ≤
            (W : ℝ) / ((N : ℝ) * (N : ℝ)) * (8 * (N : ℝ) * (Real.log (N : ℝ)) ^ 3) :=
          mul_le_mul hdiv hfIb_bd (abs_nonneg _) (by positivity)
        exact mul_le_mul hA hNf2 (abs_nonneg _) (by positivity)
    _ = 8 * (W : ℝ) * C / (Real.log (N : ℝ)) ^ 2 := by
        field_simp [hNpos.ne', hlog_pos.ne']
    _ ≤ 8 * (W : ℝ) * C / Real.log (N : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) hlog_pos
        have : (Real.log (N : ℝ)) ^ 1 ≤ (Real.log (N : ℝ)) ^ 2 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        simpa using this
    _ < ε := by
        rw [div_lt_iff₀ hlog_pos]
        exact (div_lt_iff₀ hε).mp hlog_eps |>.trans_eq (mul_comm _ _)
