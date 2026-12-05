import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1_H4_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R1.H2.R2.H4.R1.H4.R1.H1
-- Credit: @RGerhardt-Pressmind

/-!
# Phase-specific high edges of the binary source in the fixed 991 branch

The proof combines exact binary-source recovery, the finite-forest and prime-interval
bounds, compactness for finite source forests, and the irrational Euler product
of a single prime ray. Modular rank certificates exclude the digits 3 and 7
on an infinite prime ray. Congruences on a finite source force every vertex
in phase 3 with successor divisible by four to reach a fork or a ledger payer.
All numerical row certificates are reduced by the ordinary kernel.

The rational mass and dyadic-forest conventions follow the QIndex research
for #50486. Binary-source recovery uses the allocation already considered
in #62857. The finite-forest and ray arguments apply them to the 991 source.
-/

section
namespace OMA.Weight257Raw991
def F : Finset ℕ := {4111,7927,8191}
def indicator (p : ℕ) (S : Finset ℕ) : ℕ := if p∈S then 1 else 0
def blockTwos (S : Finset ℕ) : ℕ := 4*indicator 4111 S+3*indicator 7927 S+13*indicator 8191 S
end OMA.Weight257Raw991

/- Rational mass of a finite set of ordinary primes. -/
namespace OMA.QIndex
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

abbrev mass (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))

theorem mass_mono {T S : Finset ℕ} (sub : T⊆S) : mass T≤ mass S := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; positivity
  · intro p _ _
    have : 0≤1/(p:ℚ) := by positivity
    linarith

end OMA.QIndex

/- Exact recovery of the pre-normalized sources. A wrong floor loses more than the joint mass permits. -/
namespace OMA.Weight257Large
open Finset
open OMA.Weight257Raw991 (F indicator blockTwos)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
abbrev P (S : Finset ℕ) := ∏p∈S,p
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
abbrev M (S : Finset ℕ) := ∏p∈S,(p+1)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
abbrev records : Finset (ℕ×ℕ) :=
  {(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private abbrev eff (g k : ℕ) := (g/991^k)*991^k

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block (S : Finset ℕ) (s : S⊆F) :
    M S=2^blockTwos S*257^(indicator 4111 S)*991^(indicator 7927 S) := by
  have tab : ∀S∈F.powerset,M S=2^blockTwos S*257^(indicator 4111 S)*991^(indicator 7927 S) := by decide +kernel
  exact tab S (mem_powerset.mpr s)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem split (S T : Finset ℕ) (f : ℕ→ℕ) :
    (∏p∈S,f p)=(∏p∈T∩S,f p)*(∏p∈S\T,f p) := by
  calc _ = ∏p∈(S\T)∪(S∩T),f p := by rw [sdiff_union_inter]
       _ = _ := by rw [prod_union (disjoint_sdiff_inter _ _),inter_comm S T]; exact Nat.mul_comm _ _

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem attach {S : Finset ℕ} {T h i z g : ℕ} (enough : indicator 4111 (F∩S)≤z)
    (eq : T*2^(h+blockTwos (F∩S))*M (S\F) =
      2^i*257^(z-indicator 4111 (F∩S))*(g/991^(indicator 7927 (F∩S)))*P (F∩S)*P (S\F)) :
    T*2^h*M S=2^i*257^z*eff g (indicator 7927 (F∩S))*P S := by
  let B:=F∩S
  have blockB := block B inter_subset_left
  have sum : 257^z=257^(z-indicator 4111 B)*257^(indicator 4111 B) := by rw [←pow_add,Nat.sub_add_cancel enough]
  have cutM : M S=M B*M (S\F) := split S F (fun p=>p+1)
  have cutP : P S=P B*P (S\F) := split S F (fun p=>p)
  calc _ = (T*2^(h+blockTwos B)*M (S\F))*(257^(indicator 4111 B)*991^(indicator 7927 B)) := by
            rw [cutM,blockB,pow_add]; ring
       _ = _ := by rw [eq,sum,cutP]; unfold eff; change _=2^i*(257^(z-indicator 4111 B)*257^(indicator 4111 B))*((g/991^(indicator 7927 B))*991^(indicator 7927 B))*(P B*P (S\F)); ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem mass_le (S : Finset ℕ) : P S≤M S := prod_le_prod' (fun p _ => Nat.le_succ p)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem mass_pos {S : Finset ℕ} (pr : ∀p∈S,0<p) : 0<P S := prod_pos pr

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem mass_global {a e d j h g t : ℕ} {U V : Finset ℕ}
    (da : d≤a) (je : j≤e) (hu : h≤26) (up : ∀p∈U,0<p) (vp : ∀p∈V,0<p)
    (left : (2^a+1)*2^h*M U=2^(a-d)*257^j*g*P U)
    (right : (257^e+1)*2^(26-h)*M V=2^(d+1)*257^(e-j)*t*P V) :
    33554432*(M U*M V)<g*t*(P U*P V) := by
  have powers : 2^h*2^(26-h)=2^26 := by rw [←pow_add,Nat.add_sub_of_le hu]
  have I : 2^(a-d)*2^(d+1)=2^(a+1) := by rw [←pow_add]; congr 1; omega
  have J : 257^j*257^(e-j)=257^e := by rw [←pow_add,Nat.add_sub_of_le je]
  have both : (2^a+1)*(257^e+1)*2^26*(M U*M V)=2^(a+1)*257^e*(g*t)*(P U*P V) := by
    calc _ = ((2^a+1)*2^h*M U)*((257^e+1)*2^(26-h)*M V) := by rw [←powers]; ring
         _ = (2^(a-d)*2^(d+1))*(257^j*257^(e-j))*(g*t)*(P U*P V) := by rw [left,right]; ring
         _ = _ := by rw [I,J]
  have mup := lt_of_lt_of_le (mass_pos up) (mass_le U)
  have mvp := lt_of_lt_of_le (mass_pos vp) (mass_le V)
  have gap : 2^a*257^e<(2^a+1)*(257^e+1) := by
    calc _ ≤ 2^a*(257^e+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
         _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(a+1)*257^e)
  calc _ = 2^a*257^e*2^26*(M U*M V) := by rw [pow_succ 2]; ring
       _ < (2^a+1)*(257^e+1)*2^26*(M U*M V) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right gap (by positivity)) (Nat.mul_pos mup mvp)
       _ = _ := by rw [both]; ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem subset_mass {U V : Finset ℕ} (all : 33554432*(M U*M V)<33572107*(P U*P V)) {S : Finset ℕ} (sub : S⊆U) :
    33554432*M S<33572107*P S := by
  have along : U∩S=S := inter_eq_right.mpr sub
  have pcut : P U=P S*P (U\S) := by simpa [inter_comm S U,along] using split U S (fun p=>p)
  have mcut : M U=M S*M (U\S) := by simpa [inter_comm S U,along] using split U S (fun p=>p+1)
  by_contra! no
  have left := Nat.mul_le_mul no (Nat.mul_le_mul (mass_le (U\S)) (mass_le V))
  rw [pcut,mcut] at all
  exact (not_lt_of_ge (by simpa only [Nat.mul_assoc] using left)) (by simpa only [Nat.mul_assoc] using all)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
abbrev Raw (a e j : ℕ) (U V : Finset ℕ) (w : ℕ×ℕ) : Prop :=
  (2^a+1)*2^w.1*M U=2^(a-(257^j:ℕ).log2)*257^j*w.2*P U ∧
  (257^e+1)*2^(26-w.1)*M V=2^((257^j:ℕ).log2+1)*257^(e-j)*(33572107/w.2)*P V

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem recover {a e j : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (big : 0<j) (da : (257^j:ℕ).log2≤a) (je : j≤e)
    (ej : e=j+∑p∈V,(p+1).factorization 257)
    (up : ∀p∈U,0<p) (vp : ∀p∈V,0<p) (wr : w∈records)
    (l : (2^a+1)*2^(w.1+blockTwos (F∩U))*M (U\F) =
      2^(a-(257^j:ℕ).log2)*257^(j-indicator 4111 (F∩U))*(w.2/991^(indicator 7927 (F∩U)))*P (F∩U)*P (U\F))
    (r : (257^e+1)*2^(26-w.1+blockTwos (F∩V))*M (V\F) =
      2^((257^j:ℕ).log2+1)*257^(e-j-indicator 4111 (F∩V))*((33572107/w.2)/991^(indicator 7927 (F∩V)))*P (F∩V)*P (V\F)) :
    Raw a e j U V w ∧ (∀S⊆U,33554432*M S<33572107*P S) := by
  have hu : indicator 4111 (F∩U)≤j := by unfold indicator; split <;> omega
  have hv : indicator 4111 (F∩V)≤e-j := by
    by_cases m : 4111∈V
    · have charge := single_le_sum (s:=V) (f:=fun p:ℕ=>(p+1).factorization 257) (fun _ _ => Nat.zero_le _) m
      rw [show (4111+1:ℕ).factorization 257=1 by decide +kernel] at charge
      have positive : 1≤e-j := by omega
      simpa [indicator,F,m] using positive
    · simp [indicator,F,m]
  have left := attach hu l
  have right := attach hv r
  have hw : ∀w∈records,w.1≤26 := by decide +kernel
  have mg := mass_global da je (hw _ wr) up vp left right
  have base : P U*P V≤M U*M V := Nat.mul_le_mul (mass_le U) (mass_le V)
  have paid : 33554432<eff w.2 (indicator 7927 (F∩U))*eff (33572107/w.2) (indicator 7927 (F∩V)) := by
    by_contra! lo
    exact (not_lt_of_ge (Nat.mul_le_mul lo base)) mg
  have table : ∀w∈records,∀b∈([0,1]:List ℕ),∀c∈([0,1]:List ℕ),
      33554432<eff w.2 b*eff (33572107/w.2) c →
      eff w.2 b=w.2 ∧ eff (33572107/w.2) c=33572107/w.2 ∧ w.2*(33572107/w.2)=33572107 := by decide +kernel
  have ib (S : Finset ℕ) : indicator 7927 S∈([0,1]:List ℕ) := by unfold indicator; split <;> decide
  obtain ⟨g,h,gh⟩ := table _ wr _ (ib _) _ (ib _) paid
  rw [g] at left
  rw [h] at right
  rw [g,h,gh] at mg
  exact ⟨⟨left,right⟩,fun _ sub => subset_mass mg sub⟩

end OMA.Weight257Large

end

section
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 12000 in
theorem exceptional_capacity {D i g : ℕ} {S : Finset ℕ}
    (go : g.Coprime 2) (gp : 0<g) (cop : ∀p∈S,g.Coprime p)
    (bal : D*M S=2^i*g*P S) :
    2^(S.filter (fun p=>¬g.Coprime (p+1))).card≤g ∧
    (S.filter (fun p=>¬g.Coprime (p+1))).card≤ArithmeticFunction.cardFactors g := by
  let E:=S.filter (fun p=>¬g.Coprime (p+1))
  let A:=∏p∈E,g.gcd (p+1)
  have sub : E⊆S := filter_subset _ _
  have lo : 2^E.card≤A := by
    have each (p : ℕ) (hp : p∈E) : 2≤g.gcd (p+1) := by
      have ne := (mem_filter.mp hp).2
      have pos := Nat.gcd_pos_of_pos_left (p+1) gp
      change g.gcd (p+1)≠1 at ne
      omega
    simpa [A] using prod_le_prod' each
  have du : A∣M S := by
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.gcd_dvd_right _ _)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  have dg : A∣g^E.card := by
    have h := Finset.prod_dvd_prod_of_dvd (s:=E) (fun p=>g.gcd (p+1)) (fun _=>g) (fun p _=>Nat.gcd_dvd_left _ _)
    simpa only [prod_const] using h
  have cp : (g^E.card).Coprime (2^i*P S) :=
    ((go.pow_right _).mul_right (Nat.Coprime.prod_right (fun p hp=>cop _ hp))).pow_left _
  have right := du.mul_left D
  rw [bal,show 2^i*g*P S=(2^i*P S)*g by ring] at right
  have winner := (cp.coprime_dvd_left dg).dvd_of_dvd_mul_left right
  refine ⟨lo.trans (Nat.le_of_dvd gp winner),?_⟩
  obtain ⟨z,gz⟩:=winner
  have hp : 0<A := (Nat.two_pow_pos _).trans_le lo
  have zp : z≠0 := by rintro rfl;simp_all
  have factorBound : ArithmeticFunction.cardFactors A≤ArithmeticFunction.cardFactors g := by
    rw [gz,ArithmeticFunction.cardFactors_mul hp.ne' zp];omega
  have sum (X : Finset ℕ) (incl : X⊆E) :
      X.card≤ArithmeticFunction.cardFactors (∏p∈X,g.gcd (p+1)) := by
    induction X using Finset.induction_on with
    | empty => simp
    | @insert p X fresh ih =>
      have sx:=insert_subset_iff.mp incl
      have ne := (mem_filter.mp sx.1).2
      change g.gcd (p+1)≠1 at ne
      have pg := Nat.gcd_pos_of_pos_left (p+1) gp
      have one := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega : 1<g.gcd (p+1))
      have prod : 0<∏q∈X,g.gcd (q+1):=prod_pos (fun q _=>Nat.gcd_pos_of_pos_left _ gp)
      rw [card_insert_of_notMem fresh,prod_insert fresh,ArithmeticFunction.cardFactors_mul pg.ne' prod.ne']
      have less := ih sx.2
      omega
  exact (sum E Subset.rfl).trans factorBound

end OMA.Weight257Frontier

/- A paid seed component of appreciable mass contains an ordinary vertex in a fixed interval. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem local_val {D i g : ℕ} {S : Finset ℕ} (gp : 0<g)
    (pr : ∀p∈S,p.Prime) (bal : D*M S=2^i*g*P S)
    {r : ℕ} (_rp : r.Prime) (r2 : r≠2) (rg : ¬r∣g) :
    D.factorization r+(∑p∈S,(p+1).factorization r)=if r∈S then 1 else 0 := by
  have den : P S≠0 := (prod_pos (fun p hp=>(pr _ hp).pos)).ne'
  have num : M S≠0 := (prod_pos (fun p _=>Nat.succ_pos p)).ne'
  have rhs : 0<2^i*g*P S := Nat.mul_pos (Nat.mul_pos (by positivity) gp) (Nat.pos_of_ne_zero den)
  have dp := (Nat.pos_of_mul_pos_right (bal ▸ rhs)).ne'
  have vec := congrArg Nat.factorization bal
  rw [Nat.factorization_mul dp num,Nat.factorization_mul (Nat.mul_ne_zero (by positivity) gp.ne') den,
      Nat.factorization_mul (a:=2^i) (by positivity) gp.ne',Nat.prime_two.factorization_pow,
      Nat.factorization_prod (fun p (_:p∈S)=>Nat.succ_ne_zero p),
      Nat.factorization_prod (fun p h=>(pr _ h).ne_zero)] at vec
  have val := congrArg (fun f : ℕ→₀ℕ=>f r) vec
  have simple : (∑p∈S,p.factorization r)=if r∈S then 1 else 0 := by
    calc _ = ∑p∈S,(if p=r then 1 else 0) := by
           apply sum_congr rfl;intro p hp;rw [(pr _ hp).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,simple,
    Ne.symm r2,if_false,Nat.factorization_eq_zero_of_not_dvd rg,zero_add] using val

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem powers_separate {A : Finset ℕ} (dy : ∀q∈A,∃k:ℕ,q+1=2^k) :
    ∀p∈A,∀q∈A,p<q → 2*p+1≤q := by
  intro p mp q mq less
  obtain ⟨k,pk⟩:=dy p mp
  obtain ⟨l,ql⟩:=dy q mq
  have kl : k<l := by
    by_contra! no
    have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) no
    omega
  have step := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show k+1≤l by omega)
  rw [pow_succ] at step
  omega

/- If all ordinary vertices exceed L, the pure dyadic leaves occupy a geometric
tail; at most g other leaves can spend an odd endpoint. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem mass_ceiling_of_count {D i g L N : ℕ} {S : Finset ℕ}
    (_go : g.Coprime 2) (gp : 0<g) (cop : ∀p∈S,g.Coprime p)
    (pr : ∀p∈S,p.Prime ∧ p≠2) (bal : D*M S=2^i*g*P S)
    (floor : 5≤L) (large : ∀p∈S,L≤p) (count : (S.filter (fun p=>¬g.Coprime (p+1))).card≤N) :
    OMA.QIndex.mass S ≤ ((L:ℚ)+1)/(L-3) * (1+2/(L-1))^N := by
  classical
  obtain ⟨f,hf⟩ := exists_child (∅:Finset ℕ)
  let β := fun p : ℕ=>((p:ℚ)+1)/(p-1)
  let R:=S.filter (fun p=>f p∉S)
  have sub : R⊆S := filter_subset _ _
  have sq (c : ℕ) (mc : c∈S) := local_val gp (fun p m=>(pr p m).1) bal
    (pr c mc).1 (pr c mc).2 (fun h=>(pr c mc).1.not_dvd_one (by
      have cp: c.Coprime g:=(cop c mc).symm
      exact (Nat.coprime_iff_gcd_eq_one.mp cp) ▸ Nat.dvd_gcd (dvd_refl c) h))
  have unique (p : ℕ) (mp : p∈S) (q : ℕ) (mq : q∈S) (mc : f p∈S) (eq : f p=f q) : p=q := by
    by_contra ne
    have ub := sq _ mc
    rw [if_pos mc] at ub
    have ppos := (pr _ mc).1.factorization_pos_of_dvd (Nat.succ_ne_zero p) (hf p).1
    have qpos := (pr _ mc).1.factorization_pos_of_dvd (Nat.succ_ne_zero q) (eq ▸ (hf q).1)
    have qle := single_le_sum (s:=S.erase p) (f:=fun r:ℕ=>(r+1).factorization (f p))
      (fun _ _=>Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm ne,mq⟩)
    change 0<(p+1).factorization (f p) at ppos
    change 0<(q+1).factorization (f p) at qpos
    have cut:=sum_erase_add S (fun r:ℕ=>(r+1).factorization (f p)) mp
    omega
  have step (p : ℕ) (hp : p∈S) (mc : f p∈S) : 2*f p≤p+1 :=
    two_mul_le (pr _ mc).1 (pr _ mc).2 (pr _ hp).1 (pr _ hp).2 (hf p).1
  have paths : OMA.QIndex.mass S≤∏p∈R,β p :=
    path_bound f β S.card S rfl (fun p hp=>(pr _ hp).1.pos)
      (fun p hp mc=>by have:=step p hp mc;have:=(pr _ mc).1.two_le;omega) unique
      (fun p hp=>one_add_le_B (pr _ hp).1.two_le) (fun p hp mc=>B_step (pr _ mc).1.two_le (step p hp mc))
  let A:=R.filter (fun p=>g.Coprime (p+1))
  let E:=R\A
  have sa : A⊆R := filter_subset _ _
  have se : E⊆R := sdiff_subset
  have pure (p : ℕ) (hp : p∈A) : ∃k:ℕ,p+1=2^k := by
    have mp:=sub (sa hp)
    have cap := (mem_filter.mp hp).2
    have missing := (mem_filter.mp (sa hp)).2
    have unit : f p=1 := by
      by_contra no
      obtain ⟨fc,f2,_⟩ := (hf p).2.2.1 no
      have cg : ¬f p∣g := fun h=>fc.not_dvd_one ((Nat.coprime_iff_gcd_eq_one.mp cap) ▸ Nat.dvd_gcd h (hf p).1)
      have val:=local_val gp (fun r h=>(pr _ h).1) bal fc f2 cg
      rw [if_neg missing] at val
      have valP:=fc.factorization_pos_of_dvd (Nat.succ_ne_zero p) (hf p).1
      change 0<(p+1).factorization (f p) at valP
      have le:=single_le_sum (s:=S) (f:=fun r:ℕ=>(r+1).factorization (f p)) (fun _ _=>Nat.zero_le _) mp
      omega
    obtain ⟨k,t,nt,id⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (by omega) 2 (by decide)
    have one : t=1 := by
      by_contra n
      have prime:=Nat.minFac_prime n
      have d:=Nat.minFac_dvd t
      have n2 : t.minFac≠2 := fun e=>nt (e ▸ d)
      simpa using (hf p).2.1 unit _ prime n2 (id ▸ d.mul_left _)
    exact ⟨k,by simpa only [one,mul_one] using id⟩
  have included : E⊆S.filter (fun p=>¬g.Coprime (p+1)) := by
    intro p hp
    obtain ⟨mem,n⟩:=mem_sdiff.mp hp
    exact mem_filter.mpr ⟨sub mem,fun cp=>n (mem_filter.mpr ⟨mem,cp⟩)⟩
  have size : E.card≤N := (card_le_card included).trans count
  have dy := tail_bound A.card A L rfl (by omega) (fun p h=>large _ (sub (sa h))) (powers_separate pure)
  have other : (∏p∈E,β p)≤(1+2/((L:ℚ)-1))^E.card := by
    have bound (p : ℕ) (hp : p∈E) : β p≤1+2/((L:ℚ)-1) := by
      have le:=B_anti (show 2≤L by omega) (large p (sub (se hp)))
      have lp : (5:ℚ)≤L := by exact_mod_cast floor
      calc β p ≤ ((L:ℚ)+1)/(L-1) := le
           _ = _ := by field_simp [show (L:ℚ)-1≠0 by linarith];ring
    have nonneg (p : ℕ) (hp : p∈E) : 0≤β p := by
      have h : (2:ℚ)≤p:=by exact_mod_cast (pr p (sub (se hp))).1.two_le
      exact div_nonneg (by linarith) (by linarith)
    simpa only [prod_const] using prod_le_prod nonneg bound
  have lp : (5:ℚ)≤L := by exact_mod_cast floor
  have xpos : (0:ℚ)≤2/(L-1) := div_nonneg (by norm_num) (by linarith)
  have lift := pow_le_pow_right₀ (show (1:ℚ)≤1+2/(L-1) by linarith) size
  have expense := other.trans lift
  have combined : A∪E=R := union_sdiff_of_subset sa
  have dis : Disjoint A E := Finset.disjoint_sdiff
  rw [←combined,prod_union dis] at paths
  have loR : 0≤∏p∈E,β p := prod_nonneg (fun p hp=>by
    have v : (2:ℚ)≤p:=by exact_mod_cast (pr p (sub (se hp))).1.two_le
    exact div_nonneg (by linarith) (by linarith))
  exact paths.trans (mul_le_mul dy expense loR (div_nonneg (by linarith) (by linarith)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem mass_omega_ceiling {D i g L : ℕ} {S : Finset ℕ}
    (go : g.Coprime 2) (gp : 0<g) (cop : ∀p∈S,g.Coprime p)
    (pr : ∀p∈S,p.Prime ∧ p≠2) (bal : D*M S=2^i*g*P S)
    (floor : 5≤L) (large : ∀p∈S,L≤p) :
    OMA.QIndex.mass S ≤ ((L:ℚ)+1)/(L-3) * (1+2/(L-1))^(ArithmeticFunction.cardFactors g) :=
  mass_ceiling_of_count go gp cop pr bal floor large (exceptional_capacity go gp cop bal).2

end OMA.Weight257Frontier

end

section
/-
# Uniform mass tails and occupied prime intervals for the fixed 991 companion

For the registered data of Left to Solve #62857.H4, G = 257^j w₂ depends only
on the finite companion V. As the cutoff L grows, the product of (1+1/p)
over all binary vertices p≥L tends to one uniformly in a and the binary support.
The explicit envelope uses the fixed number Ω(G) and the prime count π(L).

For a given H, let A be the finite set of all admissible ordinary primes
up to H outside V. Set K = G times the product of A and
L = 64 K (Ω(G)+|A|+1)+4. If 2^a is at least 4 K, the binary forest
contains an actual prime in the open interval from H to L. The two registered
theorems near the end give the same hypotheses as the original fixed-companion
problem.
-/

/- A uniform upper envelope for the abundance of all ordinary primes beyond a cutoff. -/
namespace OMA.Weight257Frontier
open Finset OMA.QIndex OMA.Weight257Large

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
private theorem card_factor_product (A : Finset ℕ) (pr : ∀p∈A,p.Prime) :
    ArithmeticFunction.cardFactors (P A)=A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A fresh ih =>
    have prime:=pr p (mem_insert_self ..)
    have prs : ∀q∈A,q.Prime:=fun q h=>pr q (mem_insert_of_mem h)
    have nz : (P A)≠0:=(prod_pos fun r h=>(prs r h).pos).ne'
    rw [P,prod_insert fresh,ArithmeticFunction.cardFactors_mul prime.ne_zero nz,
        card_insert_of_notMem fresh,ArithmeticFunction.cardFactors_apply_prime prime]
    change 1+ArithmeticFunction.cardFactors (P A)=A.card+1
    rw [ih prs,Nat.add_comm]

/- The forest tail has only as many exceptional leaves as there are spent
prime factors of g and distinct ordinary primes on the small side of the cut. -/
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
theorem tail_mass {D i g L : ℕ} {S : Finset ℕ}
    (go : g.Coprime 2) (gp : 0<g) (cop : ∀p∈S,g.Coprime p)
    (pr : ∀p∈S,p.Prime ∧ p≠2) (bal : D*M S=2^i*g*P S) (floor : 5≤L) :
    let B:=S.filter (fun p=>p<L)
    mass (S\B)≤((L:ℚ)+1)/(L-3)*(1+2/(L-1))^(ArithmeticFunction.cardFactors g+B.card) := by
  let B:=S.filter (fun p=>p<L)
  let T:=S\B
  have bs : B⊆S:=filter_subset _ _
  have ts : T⊆S:=sdiff_subset
  have eqS : B∪T=S:=union_sdiff_of_subset bs
  have dis : Disjoint B T:=Finset.disjoint_sdiff
  have divs (f : ℕ→ℕ) : (∏r∈S,f r)=(∏r∈B,f r)*(∏r∈T,f r) := by
    conv_lhs=>rw [←eqS,prod_union dis]
  have source : (D*M B)*M T=2^i*(g*P B)*P T := by
    have h := bal
    rw [show M S=M B*M T from divs _,show P S=P B*P T from divs _] at h
    simpa only [Nat.mul_assoc] using h
  have pB : ∀r∈B,r.Prime:=fun r h=>(pr r (bs h)).1
  have oddB : (P B).Coprime 2 := (Nat.Coprime.prod_right fun r h=>
    ((pB r h).coprime_iff_not_dvd.mpr fun d=>(pr r (bs h)).2 ((Nat.prime_dvd_prime_iff_eq (pB r h) Nat.prime_two).mp d)).symm).symm
  have bp : 0<P B:=prod_pos fun r h=>(pB r h).pos
  have co (r : ℕ) (hr : r∈T) : (g*P B).Coprime r := by
    apply (cop r (ts hr)).mul_left
    apply Nat.Coprime.symm
    apply Nat.Coprime.prod_right
    intro q hq
    exact (Nat.coprime_primes (pr r (ts hr)).1 (pB q hq)).mpr (fun e=> (mem_sdiff.mp hr).2 (e ▸ hq))
  have low (r : ℕ) (h : r∈T) : L≤r := by
    by_contra! neg
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨ts h,neg⟩)
  have cap := mass_omega_ceiling (go.mul_left oddB) (Nat.mul_pos gp bp) co
    (fun r h=>pr r (ts h)) source floor low
  rw [ArithmeticFunction.cardFactors_mul gp.ne' bp.ne',card_factor_product B pB] at cap
  exact cap

/- The admissible tail estimate now depends on the integer cutoff alone,
in addition to the fixed odd payment. -/
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
theorem blind_tail_mass {D i g L : ℕ} {S : Finset ℕ}
    (go : g.Coprime 2) (gp : 0<g) (cop : ∀p∈S,g.Coprime p)
    (pr : ∀p∈S,p.Prime ∧ p≠2) (bal : D*M S=2^i*g*P S) (floor : 5≤L) :
    mass (S\S.filter (fun p=>p<L))≤((L:ℚ)+1)/(L-3)*(1+2/(L-1))^(ArithmeticFunction.cardFactors g+Nat.primeCounting L) := by
  let B:=S.filter (fun p=>p<L)
  have bs : B⊆L.primesLE := by
    intro r h
    obtain ⟨hr,below⟩:=mem_filter.mp h
    exact Nat.mem_primesLE.mpr ⟨below.le,(pr r hr).1⟩
  have card:=card_le_card bs
  rw [Nat.primesLE_card_eq_primeCounting] at card
  have lp : (5:ℚ)≤L:=by exact_mod_cast floor
  have plus : (1:ℚ)≤1+2/(L-1):=by have h : (0:ℚ)≤2/(L-1):=div_nonneg (by norm_num) (by linarith);linarith
  exact (tail_mass go gp cop pr bal floor).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ plus (Nat.add_le_add_left card _)) (div_nonneg (by linarith) (by linarith)))

end OMA.Weight257Frontier

/- The prime-counting bound makes the tail mass tend uniformly to one. -/
namespace OMA.Weight257Frontier
open Filter Finset OMA.QIndex OMA.Weight257Large
open scoped Topology

set_option maxHeartbeats 1600000 in
private theorem prime_density :
    Tendsto (fun N : ℕ=>(N.primeCounting:ℝ)/N) atTop (𝓝 0) := by
  have law := Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num)
  have emb : Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have rn := emb.eventually law
  have dom : ∀ᶠ N : ℕ in atTop, (N.primeCounting:ℝ)/N≤(Real.log 4+1)/Real.log N := by
    filter_upwards [rn,eventually_ge_atTop 2] with N hn hN
    have nz : (0:ℝ)<N:=by exact_mod_cast (by omega : 0<N)
    have cmp : (N.primeCounting:ℝ)≤(Real.log 4+1)*N/Real.log N:=by simpa using hn
    rw [div_le_iff₀ nz]
    calc _ ≤ _ := cmp
         _ = _ := by ring
  exact squeeze_zero' (Eventually.of_forall fun N=>by positivity) dom
    (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp emb))

set_option maxHeartbeats 1600000 in
private theorem tail_exponent (G : ℕ) : Tendsto
    (fun N : ℕ => ((G+N.primeCounting:ℕ):ℝ)*(2/(N-1))) atTop (𝓝 0) := by
  have emb : Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have cn : Tendsto (fun N:ℕ=>(4*(G:ℝ))/N) atTop (𝓝 0):=tendsto_const_nhds.div_atTop emb
  have pn : Tendsto (fun N:ℕ=>4*((N.primeCounting:ℝ)/N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using prime_density.const_mul (4:ℝ)
  have dom : ∀ᶠ N : ℕ in atTop, ((G+N.primeCounting:ℕ):ℝ)*(2/(N-1))≤
      4*(G:ℝ)/N+4*((N.primeCounting:ℝ)/N) := by
    filter_upwards [eventually_ge_atTop 2] with N h
    have nr : (2:ℝ)≤N:=by exact_mod_cast h
    have npos : (0:ℝ)<N:=by linarith
    have one : (0:ℝ)<N-1:=by linarith
    have b : (2:ℝ)/(N-1)≤4/N := by rw [div_le_div_iff₀ one npos];linarith
    push_cast
    calc _ ≤ ((G:ℝ)+N.primeCounting)*(4/N) := mul_le_mul_of_nonneg_left b (by positivity)
         _ = _ := by ring
  apply squeeze_zero' _ dom (by simpa only [add_zero] using cn.add pn)
  filter_upwards [eventually_ge_atTop 2] with N h
  have nr : (2:ℝ)≤N:=by exact_mod_cast h
  exact mul_nonneg (by positivity) (div_nonneg (by norm_num) (by linarith))

set_option maxHeartbeats 1600000 in
theorem uniform_tail (g : ℕ) (ε : ℝ) (pos : 0<ε) :
    ∃L₀:ℕ,∀L≥L₀,∀(D i:ℕ)(S:Finset ℕ),
      g.Coprime 2 → 0<g → (∀p∈S,g.Coprime p) → (∀p∈S,p.Prime ∧ p≠2) →
      D*M S=2^i*g*P S →
      (mass (S\S.filter (fun p=>p<L)):ℝ)≤1+ε := by
  let F:ℕ→ℝ:=fun L=>(L+1)/(L-3)
  let E:ℕ→ℝ:=fun L=>((ArithmeticFunction.cardFactors g+L.primeCounting:ℕ):ℝ)*(2/((L:ℝ)-1))
  have emb:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have div : Tendsto (fun N:ℕ=>(4:ℝ)/(N-3)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-3:ℝ) emb)
  have pre : Tendsto F atTop (𝓝 1) := by
    have start:Tendsto (fun N:ℕ=>1+(4:ℝ)/(N-3)) atTop (𝓝 1):=by simpa only [add_zero] using div.const_add 1
    apply start.congr'
    filter_upwards [eventually_ge_atTop 4] with N h
    have nr : (4:ℝ)≤N:=by exact_mod_cast h
    dsimp [F]
    field_simp [show (N:ℝ)-3≠0 by linarith];ring
  have growth : Tendsto (fun L=>Real.exp (E L)) atTop (𝓝 1) := by
    simpa only [E,Function.comp_def,Real.exp_zero] using (Real.continuous_exp.tendsto (0:ℝ)).comp (tail_exponent (ArithmeticFunction.cardFactors g))
  have joint : Tendsto (fun L=>F L*Real.exp (E L)) atTop (𝓝 1) := by simpa only [mul_one] using pre.mul growth
  have cut := joint.eventually_lt_const (show (1:ℝ)<1+ε by linarith)
  obtain ⟨b,hb⟩:=eventually_atTop.1 cut
  refine ⟨max b 5,?_⟩
  intro L h D i S go gp cop ordinary eq
  have lf : 5≤L:=le_trans (le_max_right _ _) h
  have lr : (5:ℝ)≤L:=by exact_mod_cast lf
  have cap:=blind_tail_mass go gp cop ordinary eq lf
  have cap' : (mass (S\S.filter (fun p=>p<L)):ℝ)≤F L*(1+2/((L:ℝ)-1))^(ArithmeticFunction.cardFactors g+L.primeCounting) := by
    dsimp [F]
    exact_mod_cast cap
  have nz : (0:ℝ)≤1+2/(L-1):=by have:=div_nonneg (by norm_num : 0≤(2:ℝ)) (by linarith : 0≤(L:ℝ)-1);linarith
  have ex := pow_le_pow_left₀ nz (show 1+2/((L:ℝ)-1)≤Real.exp (2/((L:ℝ)-1)) by simpa only [add_comm] using Real.add_one_le_exp (2/((L:ℝ)-1))) (ArithmeticFunction.cardFactors g+L.primeCounting)
  rw [←Real.exp_nat_mul] at ex
  have fn : 0≤F L:=div_nonneg (by linarith) (by linarith)
  exact (cap'.trans (mul_le_mul_of_nonneg_left (by simpa only [E,add_comm] using ex) fn)).trans (hb L ((le_max_left _ _).trans h)).le

end OMA.Weight257Frontier

/- A fixed companion is detected to arbitrary relative accuracy using a finite prime prefix. -/
namespace OMA.Weight257Frontier
open Finset OMA.QIndex OMA.Weight257Large OMA.Weight257Raw991

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 14000 in
theorem raw_owners {U : Finset ℕ} {N : ℕ} {w : ℕ×ℕ} (wr : w∈records)
    (pr : ∀r∈U,607≤r ∧ r.Prime) (no991 : 991∉U) (no1783 : 1783∉U) :
    ∀r∈U,(257^N*w.2).Coprime r := by
  have hd : ∀w∈records,w.2∣33572107 := by decide +kernel
  intro r hr
  have rp:=(pr _ hr).2
  have low:=(pr _ hr).1
  apply Nat.Coprime.symm
  apply rp.coprime_iff_not_dvd.mpr
  intro h
  rcases rp.dvd_mul.mp h with b|c
  · have l:=Nat.le_of_dvd (by decide : 0<257) (rp.dvd_of_dvd_pow b);omega
  · have parts : r∣19*991*1783:=c.trans (hd _ wr)
    rcases rp.dvd_mul.mp parts with d|d
    · rcases rp.dvd_mul.mp d with f|f
      · have l:=Nat.le_of_dvd (by decide : 0<19) f;omega
      · exact no991 (((Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 991)).mp f) ▸ hr)
    · exact no1783 (((Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 1783)).mp d) ▸ hr)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 14000 in
private theorem score (S : Finset ℕ) (pos : ∀p∈S,0<p) :
    (mass S:ℝ)*(P S:ℝ)=(M S:ℝ) := by
  have rat : mass S*(P S:ℚ)=(M S:ℚ) := by
    dsimp only [mass,M,P]
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have n : (p:ℚ)≠0:=by exact_mod_cast (pos _ hp).ne'
    field_simp
  exact_mod_cast rat

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 14000 in
theorem prefix_interval {a d u G L : ℕ} {S : Finset ℕ} {ε:ℝ} (da : d≤a)
    (pr : ∀r∈S,0<r)
    (source : (2^a+1)*2^u*M S=2^(a-d)*G*P S)
    (tail : (mass (S\S.filter (fun p=>p<L)):ℝ)≤1+ε) :
    let B:=S.filter (fun p=>p<L)
    ((2:ℝ)^a+1)*2^(d+u)*(mass B:ℝ)≤2^a*G ∧
    (2:ℝ)^a*G≤(1+ε)*((2^a+1)*2^(d+u)*(mass B:ℝ)) := by
  let B:=S.filter (fun p=>p<L)
  let T:=S\B
  have bt : B∪T=S:=union_sdiff_of_subset (filter_subset _ _)
  have cut : mass S=mass B*mass T:=by unfold mass;conv_lhs=>rw [←bt,prod_union Finset.disjoint_sdiff]
  have pows: (2:ℕ)^d*2^(a-d)=2^a:=by rw [←pow_add];congr 1;omega
  have prod : (2^a+1)*2^(d+u)*M S=2^a*G*P S := by
    calc _ = 2^d*((2^a+1)*2^u*M S) := by rw [pow_add];ring
         _ = _ := by rw [source,←pows];ring
  have realProd : ((2:ℝ)^a+1)*2^(d+u)*(M S:ℝ)=2^a*G*(P S:ℝ) := by exact_mod_cast prod
  have den : (P S:ℝ)≠0:=by exact_mod_cast (prod_pos pr).ne'
  have eq : ((2:ℝ)^a+1)*2^(d+u)*(mass S:ℝ)=2^a*G := by
    apply mul_right_cancel₀ den
    rw [mul_assoc,score S pr]
    exact realProd
  rw [cut,Rat.cast_mul,←mul_assoc] at eq
  have one (V : Finset ℕ) : (1:ℝ)≤ mass V:=by
    have q : (1:ℚ)≤ mass V:=by simpa only [mass,prod_empty] using mass_mono (empty_subset V)
    exact_mod_cast q
  have pos : (0:ℝ)≤(2^a+1)*2^(d+u)*(mass B:ℝ):=by have:=one B;positivity
  have low:=mul_le_mul_of_nonneg_left (one T) pos
  rw [mul_one,eq] at low
  have high:=mul_le_mul_of_nonneg_left tail pos
  change _*(mass T:ℝ)≤_ at high
  rw [eq] at high
  exact ⟨low,high.trans_eq (mul_comm _ _)⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 14000 in
private theorem at_cut {a e j L : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ} {ε : ℝ}
    (small : ∀ (D i:ℕ) (S:Finset ℕ), (257^j*w.2).Coprime 2 → 0<257^j*w.2 →
      (∀p∈S,(257^j*w.2).Coprime p) → (∀p∈S,p.Prime ∧ p≠2) →
      D*M S=2^i*(257^j*w.2)*P S → (mass (S\S.filter (fun p=>p<L)):ℝ)≤1+ε)
    (da : (257^j:ℕ).log2≤a) (pr : ∀r∈U,607≤r ∧ r.Prime) (no991 : 991∉U) (no1783 : 1783∉U)
    (wr : w∈records) (raw : Raw a e j U V w) :
    let B:=U.filter (fun p=>p<L)
    (mass (U\B):ℝ)≤1+ε ∧
    ((2:ℝ)^a+1)*2^((257^j:ℕ).log2+w.1)*(mass B:ℝ)≤(2:ℝ)^a*(257^j*w.2:ℕ) ∧
    (2:ℝ)^a*(257^j*w.2:ℕ)≤(1+ε)*((2^a+1)*2^((257^j:ℕ).log2+w.1)*(mass B:ℝ)) := by
  have data : ∀v∈records,Odd v.2 ∧ 0<v.2:=by decide +kernel
  have o:Odd (257^j*w.2):=((by decide : Odd (257:ℕ)).pow (n:=j)).mul (data w wr).1
  have go: (257^j*w.2).Coprime 2:=Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by have:=Nat.odd_iff.mp o;omega))
  have eq : (2^a+1)*2^w.1*M U=2^(a-(257^j:ℕ).log2)*(257^j*w.2)*P U:=by
    simpa only [Nat.mul_assoc] using raw.1
  have tail:=small _ _ U go (Nat.mul_pos (by positivity) (data _ wr).2)
    (raw_owners wr pr no991 no1783) (fun r hr=>⟨(pr _ hr).2,by have:=(pr _ hr).1;omega⟩) eq
  exact ⟨tail,prefix_interval da (fun r hr=>(pr _ hr).2.pos) eq tail⟩

/- A single cutoff suffices for every binary witness a,U of the fixed companion V. -/
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 14000 in
theorem registered_prefix :
∀ V : Finset ℕ,
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 19+10*s 991+11*s 1783
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
    let e := j+s 257
    ∀ε : ℝ,0<ε → ∃L₀:ℕ,∀cutoff≥L₀,∀ (a : ℕ) (U : Finset ℕ),
    let F : Finset ℕ := {4111,7927,8191}
    let B := F∩U
    let C := F∩V
    let t := fun (p : ℕ) (S : Finset ℕ) => if p∈S then 1 else 0
    let k := fun S => 4*t 4111 S+3*t 7927 S+13*t 8191 S
    let P := fun S : Finset ℕ => ∏r∈S,r
    let M := fun S : Finset ℕ => ∏r∈S,(r+1)
    let d := (257^j).log2
    let R := U∪V
    2000<j → a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e → Disjoint U V →
    607∉R → 991∉R → 1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) → w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}:Finset (ℕ×ℕ)) →
    ((∀p∈V,4111≤p) ∧ (∀p∈V,p<16383 → p∈([4111,7927,8191,8221,16381]:List ℕ))) → (7927∈V → (∃!r, r∈V ∧ 7927∣r+1 ∧ ((r=19278463 ∧ ¬19∣w.2) ∨ (r=129860113 ∧ 8191∈V) ∨ 129860113<r)) ∧ ∃p∈V,129860113≤p) →
    (2^a+1)*2^(w.1+k B)*M (U\F)=2^(a-d)*257^(j-t 4111 B)*(w.2/991^t 7927 B)*P B*P (U\F) →
    (257^e+1)*2^(26-w.1+k C)*M (V\F)=2^(d+1)*257^(e-j-t 4111 C)*((33572107/w.2)/991^t 7927 C)*P C*P (V\F) →
    j=1+t 4111 B+∑p∈U\F,(p+1).factorization 257 →
    let Z:=U.filter (fun p=>p<cutoff)
    (mass (U\Z):ℝ)≤1+ε ∧
    ((2:ℝ)^a+1)*2^(d+w.1)*(mass Z:ℝ)≤(2:ℝ)^a*(257^j*w.2:ℕ) ∧
    (2:ℝ)^a*(257^j*w.2:ℕ)≤(1+ε)*((2^a+1)*2^(d+w.1)*(mass Z:ℝ)) := by
  intro V
  let s:=fun p:ℕ=>∑r∈V,(r+1).factorization p
  let l:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+l+1))
  let G:=257^j*(33572107/(19^s 19*991^s 991*1783^s 1783))
  dsimp only
  intro ε ep
  obtain ⟨H,bounded⟩:=uniform_tail G ε ep
  refine ⟨H,?_⟩
  intro L hl a U big phase da _ _ _ je _ _ nn991 nn1783 _ _ pr wr _ _ one two _
  have pu (r : ℕ) (hr : r∈U) : 607≤r ∧ r.Prime := ⟨(pr r (mem_union_left _ hr)).1,(pr r (mem_union_left _ hr)).2.1⟩
  obtain ⟨raw,_⟩ := recover (by omega) da je rfl
    (fun r hr=> (pu _ hr).2.pos) (fun r hr=> (pr _ (mem_union_right _ hr)).2.1.pos) wr one two
  exact at_cut (bounded L hl) da pu
    (fun h=>nn991 (mem_union_left _ h)) (fun h=>nn1783 (mem_union_left _ h)) wr raw

end OMA.Weight257Frontier

/- At large dyadic exponents every prescribed prime prefix must acquire another vertex
inside an explicit finite interval, whose endpoints depend only on the fixed odd payment. -/
namespace OMA.Weight257Frontier
open Finset OMA.QIndex OMA.Weight257Large

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 16000 in
def scale (G : ℕ) (A : Finset ℕ) := G*P A
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 16000 in
def endOfBand (G : ℕ) (A : Finset ℕ) := 64*scale G A*(ArithmeticFunction.cardFactors G+A.card+1)+4

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 16000 in
private theorem integer_shortfall {A C Y K : ℕ} (cp : 0<C) (yk : Y≤K) (wide : 4*K≤A)
    (low : (A+1)*C≤A*Y) (high : 4*K*(A*Y)≤(4*K+1)*((A+1)*C)) : False := by
  have lt : C<Y := by
    by_contra! no
    have:=Nat.mul_le_mul_left A no
    nlinarith only [this,low,cp]
  have a1:=Nat.mul_le_mul_left (4*K*A) (show C+1≤Y by omega)
  have up:=Nat.mul_le_mul_left (A+4*K+1) (show C≤K by omega)
  have kA:=Nat.mul_le_mul_right K wide
  nlinarith only [a1,up,kA,high,cp,lt,yk]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 16000 in
private theorem bernoulli_band (n : ℕ) {x : ℚ} (xp : 0≤x) :
    (1-(n:ℚ)*x)*(1+x)^n≤1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have positive : 0≤(1+x)^n:=by positivity
    have side : (1-((n:ℚ)+1)*x)*(1+x)≤1-n*x := by
      nlinarith only [mul_nonneg (show 0≤(n:ℚ)+1 by positivity) (sq_nonneg x)]
    have mul:=mul_le_mul_of_nonneg_right side positive
    nlinarith only [mul,ih]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 16000 in
private theorem band_envelope {K n L : ℕ} (kp : 0<K) (lower : 64*K*(n+1)+4≤L) :
    ((L:ℚ)+1)/(L-3)*(1+2/(L-1))^n ≤ 1+1/(4*K) := by
  have k : (1:ℚ)≤K:=by exact_mod_cast kp
  have n0 : (0:ℚ)≤n:=by positivity
  have length : 64*(K:ℚ)*(n+1)+4≤L:=by exact_mod_cast lower
  have room : 64*(K:ℚ)+4≤L := by nlinarith only [length,mul_nonneg (le_trans (by norm_num) k) n0]
  have lf : (5:ℚ)≤L:=by linarith
  let x:ℚ:=2/(L-1)
  have xp : 0≤x:=div_nonneg (by norm_num) (by linarith)
  have small : (n:ℚ)*x≤1/(32*K):=by
    dsimp [x];rw [←mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [length,k]
  have halve : (n:ℚ)*x≤1/2:=small.trans ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
  have bench := bernoulli_band n xp
  have bounded : (1+x)^n≤1+2*(n:ℚ)*x:=by
    apply le_of_mul_le_mul_left _ (show 0<1-(n:ℚ)*x by linarith)
    refine bench.trans ?_
    nlinarith only [mul_nonneg (mul_nonneg n0 xp) (show 0≤1-2*(n:ℚ)*x by linarith)]
  have two : 1+2*(n:ℚ)*x≤1+1/(16*K):=by
    calc _ = 1+2*((n:ℚ)*x) := by ring
         _ ≤ 1+2*(1/(32*K)) := add_le_add_right (mul_le_mul_of_nonneg_left small (by norm_num)) _
         _ = _ := by field_simp;ring
  have one : ((L:ℚ)+1)/(L-3)≤1+1/(16*K):=by
    apply (div_le_iff₀ (by linarith)).mpr
    field_simp;nlinarith only [room]
  refine (mul_le_mul one (bounded.trans two) (by positivity) (by positivity)).trans ?_
  field_simp
  nlinarith only [k]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 16000 in
private theorem mass_score (S : Finset ℕ) (pos : ∀p∈S,0<p) :
    mass S*(P S:ℚ)=(M S:ℚ) := by
  dsimp only [mass,M,P]
  push_cast
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have nz : (p:ℚ)≠0:=by exact_mod_cast (pos p hp).ne'
  field_simp

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 16000 in
theorem forced_band {a d u G : ℕ} {S : Finset ℕ} (H : ℕ) (A : Finset ℕ)
    (apos : ∀r∈A,0<r) (allowed : ∀r∈S,r≤H → r∈A) (da : d≤a) (go : G.Coprime 2) (gp : 0<G) (cop : ∀p∈S,G.Coprime p)
    (pr : ∀p∈S,p.Prime ∧ p≠2)
    (bal : (2^a+1)*2^u*M S=2^(a-d)*G*P S) :
    2^a<4*scale G A ∨ ∃r∈S,H<r ∧ r < endOfBand G A := by
  let K:=scale G A
  let L:=endOfBand G A
  let N:=ArithmeticFunction.cardFactors G+A.card
  have ks : 0<K:=Nat.mul_pos gp (prod_pos apos)
  by_cases sm : 2^a<4*K
  · exact Or.inl sm
  right
  by_contra! gap
  let B:=S.filter (fun p=>p<L)
  let T:=S\B
  have bs : B⊆S:=filter_subset _ _
  have bp : 0<P B:=prod_pos fun r h=>(pr r (bs h)).1.pos
  have small (r : ℕ) (h : r∈B) : r≤H:=by
    by_contra! neg
    exact (not_le_of_gt (mem_filter.mp h).2) (gap r (bs h) neg)
  have smallSet : B⊆A:=fun r hr=>allowed r (bs hr) (small r hr)
  have card := card_le_card smallSet
  have pBound : P B≤P A:=Nat.le_of_dvd (prod_pos apos) (prod_dvd_prod_of_subset B A (fun p:ℕ=>p) smallSet)
  have yk : G*P B≤K:=Nat.mul_le_mul_left _ pBound
  have lower : 64*K*(ArithmeticFunction.cardFactors G+B.card+1)+4≤L := by
    change _≤64*K*(ArithmeticFunction.cardFactors G+A.card+1)+4
    have w := Nat.mul_le_mul_left (64*K) (show ArithmeticFunction.cardFactors G+B.card+1≤ArithmeticFunction.cardFactors G+A.card+1 by omega)
    omega
  have lf : 5≤L:=by
    change 5≤64*K*(N+1)+4
    nlinarith only [Nat.mul_le_mul_left (N+1) ks,Nat.zero_le N]
  have ceil:mass T≤1+1/(4*(K:ℚ)):=(tail_mass go gp cop pr bal lf).trans (band_envelope ks lower)
  have tpos : 0<P T:=prod_pos fun r hr=>(pr r ((mem_sdiff.mp hr).1)).1.pos
  have weights:=mass_score T (fun r hr=>(pr r ((mem_sdiff.mp hr).1)).1.pos)
  have upper : 4*K*M T≤(4*K+1)*P T:=by
    have realP : (0:ℚ)<P T:=by exact_mod_cast tpos
    have kr : (0:ℚ)<K:=by exact_mod_cast ks
    have eff:=mul_le_mul_of_nonneg_right ceil realP.le
    rw [weights] at eff
    field_simp at eff
    have folded : M T*4*K≤(4*K+1)*P T:=by exact_mod_cast eff
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using folded
  have cut : ∀f : ℕ→ℕ,(∏p∈S,f p)=(∏p∈B,f p)*(∏p∈T,f p):=by
    intro f
    have all : B∪T=S:=union_sdiff_of_subset bs
    conv_lhs=>rw [←all,prod_union Finset.disjoint_sdiff]
  let C:=2^(d+u)*M B
  let Y:=G*P B
  have v : 2^d*2^(a-d)=2^a:=by rw [←pow_add];congr 1;omega
  have exacts : (2^a+1)*C*M T=2^a*Y*P T:=by
    have m:=bal
    rw [show M S=M B*M T from cut _,show P S=P B*P T from cut _] at m
    calc _=2^d*((2^a+1)*2^u*(M B*M T)):=by dsimp [C];rw [pow_add];ring
         _=_:=by rw [m];dsimp [Y];rw [←v];ring
  have low : (2^a+1)*C≤2^a*Y:=by
    have m:=Nat.mul_le_mul_left ((2^a+1)*C) (mass_le T)
    rw [exacts] at m
    exact Nat.le_of_mul_le_mul_right m tpos
  have high : 4*K*(2^a*Y)≤(4*K+1)*((2^a+1)*C):=by
    have weighted : 4*K*(2^a*Y)*P T≤(4*K+1)*((2^a+1)*C)*P T := by
      calc _=4*K*((2^a+1)*C*M T):=by rw [exacts];ring
           _≤(4*K+1)*((2^a+1)*C)*P T:=by
             have m:=Nat.mul_le_mul_left ((2^a+1)*C) upper
             simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using m
    exact Nat.le_of_mul_le_mul_right weighted tpos
  have cp:0<C:=Nat.mul_pos (by positivity) (prod_pos fun r _=>Nat.succ_pos r)
  exact integer_shortfall cp yk (by omega) low high

end OMA.Weight257Frontier

/- Every fixed companion and finite prime cutoff yields another explicitly bounded prime interval. -/
namespace OMA.Weight257Frontier
open Finset OMA.QIndex OMA.Weight257Large

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 16000 in
def ordinarySet (V : Finset ℕ) (H : ℕ) : Finset ℕ :=
  H.primesLE.filter (fun r=>607≤r ∧ r∉V ∧ r≠607 ∧ r≠991 ∧ r≠1783 ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1)

/- A large source cannot skip the full computed interval above H. -/
set_option maxHeartbeats 1900000 in
set_option maxRecDepth 16000 in
theorem registered_band :
∀ V : Finset ℕ,
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 19+10*s 991+11*s 1783
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
    let e := j+s 257
    ∀ (a : ℕ) (U : Finset ℕ),
    let F : Finset ℕ := {4111,7927,8191}
    let B := F∩U
    let C := F∩V
    let t := fun (p : ℕ) (S : Finset ℕ) => if p∈S then 1 else 0
    let k := fun S => 4*t 4111 S+3*t 7927 S+13*t 8191 S
    let P := fun S : Finset ℕ => ∏r∈S,r
    let M := fun S : Finset ℕ => ∏r∈S,(r+1)
    let d := (257^j).log2
    let R := U∪V
    2000<j → a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e → Disjoint U V →
    607∉R → 991∉R → 1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) → w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}:Finset (ℕ×ℕ)) →
    ((∀p∈V,4111≤p) ∧ (∀p∈V,p<16383 → p∈([4111,7927,8191,8221,16381]:List ℕ))) → (7927∈V → (∃!r, r∈V ∧ 7927∣r+1 ∧ ((r=19278463 ∧ ¬19∣w.2) ∨ (r=129860113 ∧ 8191∈V) ∨ 129860113<r)) ∧ ∃p∈V,129860113≤p) →
    (2^a+1)*2^(w.1+k B)*M (U\F)=2^(a-d)*257^(j-t 4111 B)*(w.2/991^t 7927 B)*P B*P (U\F) →
    (257^e+1)*2^(26-w.1+k C)*M (V\F)=2^(d+1)*257^(e-j-t 4111 C)*((33572107/w.2)/991^t 7927 C)*P C*P (V\F) →
    j=1+t 4111 B+∑p∈U\F,(p+1).factorization 257 →
    ∀H : ℕ, let A:=ordinarySet V H
      2^a<4*scale (257^j*w.2) A ∨ ∃r∈U,H<r ∧ r < endOfBand (257^j*w.2) A := by
  intro V
  dsimp only
  intro a U big phase da _ _ _ je dis n607 n991 n1783 _ _ pr wr _ _ one two _ H
  have pu (r : ℕ) (hr : r∈U) : 607≤r ∧ r.Prime :=
    ⟨(pr r (mem_union_left _ hr)).1,(pr r (mem_union_left _ hr)).2.1⟩
  obtain ⟨raw,_⟩ := recover (by omega) da je rfl
    (fun r hr=> (pu _ hr).2.pos) (fun r hr=> (pr _ (mem_union_right _ hr)).2.1.pos) wr one two
  have opts : ∀w∈records,Odd w.2 ∧ 0<w.2:=by decide +kernel
  have wo:=(opts _ wr).1
  have pG:=(opts _ wr).2
  have allOdd (j : ℕ) := ((by decide : Odd (257:ℕ)).pow (n:=j)).mul wo
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let u:=26-(5*s 19+10*s 991+11*s 1783)
  refine forced_band (u:=u) H (ordinarySet V H) ?_ ?_ da ?_ (Nat.mul_pos (by positivity) pG)
    (raw_owners wr pu (fun h=>n991 (mem_union_left _ h)) (fun h=>n1783 (mem_union_left _ h)))
    (fun r h=>⟨(pu _ h).2,by have:=(pu _ h).1;omega⟩) ?_
  · intro r hr
    exact (Nat.prime_of_mem_primesLE (mem_filter.mp hr).1).pos
  · intro r hr small
    have ru:=mem_union_left V hr
    have props:=pr r ru
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨small,props.2.1⟩,props.1,fun v=>Finset.disjoint_left.mp dis hr v,
      fun e=>n607 (e ▸ ru),fun e=>n991 (e ▸ ru),fun e=>n1783 (e ▸ ru),props.2.2⟩
  · have copOdd {n:ℕ} (o:Odd n) : n.Coprime 2:=Nat.Coprime.symm
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by have par:=Nat.odd_iff.mp o;omega))
    exact copOdd (allOdd _)
  · simpa only [Nat.mul_assoc] using raw.1

end OMA.Weight257Frontier

end

section
/-
# Forced pure dyadic chains in the 991 fixed-companion problem

For every fixed V and any two prescribed integers k and m, the interval formulas
give bounds H and E that are independent of a and U. Every source with 2^a at least E
has either more than m actual Mersenne primes below H or a chain of k edges below H.
On every edge, p and q are actual ordinary primes and p+1 = 2^t q for an odd t.
The final theorem gives a sufficient finite arithmetic test involving V alone.
It makes no assertion that a prescribed choice of k,m passes this test.

Only the previous fixed-companion interval module is needed.
-/

/- Explicit horizons for finding as many binary support primes as prescribed. -/
namespace OMA.Weight257Frontier
open Finset

/- Pair (cutoff, threshold on 2^a) after k occupied intervals. -/
set_option maxHeartbeats 1000000 in
def prefixHorizon (G : ℕ) (allowed : ℕ→Finset ℕ) : ℕ→ℕ×ℕ
  | 0 => (0,0)
  | k+1 =>
    let old:=prefixHorizon G allowed k
    let A:=allowed old.1
    (max (old.1+1) (endOfBand G A),max old.2 (4*scale G A))

set_option maxHeartbeats 1000000 in
theorem many_small_primes {S : Finset ℕ} {G E : ℕ} {allowed : ℕ→Finset ℕ}
    (bands : ∀H:ℕ, E<4*scale G (allowed H) ∨ ∃r∈S,H<r ∧ r < endOfBand G (allowed H)) :
    ∀k : ℕ, let w:=prefixHorizon G allowed k
      E<w.2 ∨ k≤(S.filter (fun r=>r<w.1)).card := by
  intro k
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
    let old:=prefixHorizon G allowed k
    let F:=max (old.1+1) (endOfBand G (allowed old.1))
    let B:=max old.2 (4*scale G (allowed old.1))
    change E<B ∨ k+1≤(S.filter (fun r=>r<F)).card
    by_cases small : E<B
    · exact Or.inl small
    right
    have previous := ih.resolve_left (fun lt => small (lt_of_lt_of_le lt (le_max_left _ _)))
    obtain ⟨p,mp,hp,hi⟩:=(bands old.1).resolve_left (fun lt=>small (lt_of_lt_of_le lt (le_max_right _ _)))
    have next : old.1<F:=lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    let T:=S.filter (fun r=>r<old.1)
    have fresh : p∉T:=fun h=>(not_lt_of_ge hp.le) (mem_filter.mp h).2
    have inc : insert p T⊆S.filter (fun r=>r<F):=by
      apply insert_subset_iff.mpr
      refine ⟨mem_filter.mpr ⟨mp,hi.trans_le (le_max_right _ _)⟩,?_⟩
      intro r hr
      exact mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.trans next⟩
    have nr:=card_le_card inc
    rw [card_insert_of_notMem fresh] at nr
    change k≤T.card at previous
    omega

end OMA.Weight257Frontier

/- A finite predecessor map with unique parents has at most (height times leaf count) vertices. -/
namespace OMA.Weight257Frontier
open Finset Function

set_option maxHeartbeats 1300000 in
def inPath (f : ℕ→ℕ) (S : Finset ℕ) (n p : ℕ) : Prop :=
  ∀i≤n,f^[i] p∈S

set_option maxHeartbeats 1300000 in
private theorem reach_leaf {f : ℕ→ℕ} {S : Finset ℕ}
    (decr : ∀p∈S,f p∈S → f p<p) :
    ∀p∈S,∃n:ℕ,inPath f S n p ∧ f (f^[n] p)∉S := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_cases step : f p∈S
    · obtain ⟨n,walk,leaf⟩:=ih (f p) (decr p hp step) step
      refine ⟨n+1,?_,?_⟩
      · intro i hi
        cases i with
        | zero=>exact hp
        | succ i=>exact walk i (by omega)
      · simpa only [Function.iterate_succ_apply] using leaf
    · refine ⟨0,?_,by simpa using step⟩
      intro n h
      have z : n=0:=by omega
      simpa [z] using hp

set_option maxHeartbeats 1300000 in
private theorem same_origin {f : ℕ→ℕ} {S : Finset ℕ}
    (unique : ∀p∈S,∀q∈S,f p∈S → f p=f q → p=q) :
    ∀n p q : ℕ,inPath f S n p → inPath f S n q → f^[n] p=f^[n] q → p=q := by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
    intro p q hP hQ eq
    have first : f p=f q:=ih (f p) (f q)
      (fun i hi=>hP (i+1) (by omega)) (fun i hi=>hQ (i+1) (by omega)) eq
    exact unique p (hP 0 (Nat.zero_le _)) q (hQ 0 (Nat.zero_le _)) (hP 1 (by omega)) first

set_option maxHeartbeats 1300000 in
theorem path_or_few {f : ℕ→ℕ} {S : Finset ℕ} (k : ℕ)
    (decr : ∀p∈S,f p∈S → f p<p) (unique : ∀p∈S,∀q∈S,f p∈S → f p=f q → p=q) :
    S.card≤(S.filter (fun p=>f p∉S)).card*k ∨ ∃p∈S,inPath f S k p := by
  classical
  by_cases hit : ∃p∈S,inPath f S k p
  · exact Or.inr hit
  left
  let n (p : ℕ) := if h:p∈S then (reach_leaf decr p h).choose else 0
  have endp (p : ℕ) (hp : p∈S) : inPath f S (n p) p ∧ f (f^[n p] p)∉S := by
    simpa only [n,dif_pos hp] using (reach_leaf decr p hp).choose_spec
  let pair (p : ℕ):=(f^[n p] p,n p)
  let leaves:=S.filter (fun p=>f p∉S)
  have bounds (p : ℕ) (hp : p∈S) : pair p∈leaves×ˢrange k := by
    have fin:=endp p hp
    refine mem_product.mpr ⟨mem_filter.mpr ⟨fin.1 _ le_rfl,fin.2⟩,mem_range.mpr ?_⟩
    by_contra! no
    exact hit ⟨p,hp,fun i hi=>fin.1 i (hi.trans no)⟩
  have injection : Set.InjOn pair (S:Set ℕ):=by
    intro p hp q hq val
    have same : n p=n q:=congrArg Prod.snd val
    have eq : f^[n p] p=f^[n q] q:=congrArg Prod.fst val
    exact same_origin unique (n p) p q (endp _ hp).1 (same.symm ▸ (endp _ hq).1) (same.symm ▸ eq)
  have b:=card_le_card_of_injOn pair bounds injection
  simpa only [card_product,card_range] using b

end OMA.Weight257Frontier

/- Expensive and branching vertices in a simple prime successor forest. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
theorem forest_valuation {D i g : ℕ} {S : Finset ℕ} (gp : 0<g)
    (pr : ∀p∈S,p.Prime) (bal : D*M S=2^i*g*P S)
    {r : ℕ} (_rp : r.Prime) (r2 : r≠2) (rg : ¬r∣g) :
    D.factorization r+(∑p∈S,(p+1).factorization r)=if r∈S then 1 else 0 := by
  have den : P S≠0 := (prod_pos (fun p hp=>(pr _ hp).pos)).ne'
  have num : M S≠0 := (prod_pos (fun p _=>Nat.succ_pos p)).ne'
  have rhs : 0<2^i*g*P S := Nat.mul_pos (Nat.mul_pos (by positivity) gp) (Nat.pos_of_ne_zero den)
  have dp := (Nat.pos_of_mul_pos_right (bal ▸ rhs)).ne'
  have vec := congrArg Nat.factorization bal
  rw [Nat.factorization_mul dp num,Nat.factorization_mul (Nat.mul_ne_zero (by positivity) gp.ne') den,
      Nat.factorization_mul (a:=2^i) (by positivity) gp.ne',Nat.prime_two.factorization_pow,
      Nat.factorization_prod (fun p (_:p∈S)=>Nat.succ_ne_zero p),
      Nat.factorization_prod (fun p h=>(pr _ h).ne_zero)] at vec
  have val := congrArg (fun f : ℕ→₀ℕ=>f r) vec
  have simple : (∑p∈S,p.factorization r)=if r∈S then 1 else 0 := by
    calc _ = ∑p∈S,(if p=r then 1 else 0) := by
           apply sum_congr rfl;intro p hp;rw [(pr _ hp).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,simple,
    Ne.symm r2,if_false,Nat.factorization_eq_zero_of_not_dvd rg,zero_add] using val


set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
abbrev children (S : Finset ℕ) (p : ℕ) := S.filter (fun q=>q∣p+1)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
abbrev leaves (S : Finset ℕ) := S.filter (fun p=>(children S p).card=0)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
abbrev bifurcations (S : Finset ℕ) := S.filter (fun p=>2≤(children S p).card)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
abbrev payers (G : ℕ) (S : Finset ℕ) := S.filter (fun p=>¬G.Coprime (p+1))
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
abbrev mersennes (S : Finset ℕ) := S.filter (fun p=>2^(Nat.log 2 (p+1))=p+1)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
theorem child_counts {D i G : ℕ} {S : Finset ℕ} (gp : 0<G)
    (cop : ∀r∈S,G.Coprime r) (pr : ∀r∈S,r.Prime ∧ r≠2)
    (bal : D*M S=2^i*G*P S) :
    (∑p∈S,(children S p).card)≤S.card ∧ (bifurcations S).card≤(leaves S).card := by
  classical
  have total : (∑p∈S,(children S p).card)≤S.card := by
    calc _ = ∑p∈S,∑r∈S,(if r∣p+1 then 1 else 0 : ℕ) := by simp
         _ = ∑r∈S,∑p∈S,(if r∣p+1 then 1 else 0 : ℕ) := sum_comm
         _ ≤ ∑r∈S,1 := by
           apply sum_le_sum
           intro r hr
           have no:= (pr _ hr).1.coprime_iff_not_dvd.mp (cop r hr).symm
           have val:=forest_valuation gp (fun p hp=>(pr _ hp).1) bal (pr _ hr).1 (pr _ hr).2 no
           rw [if_pos hr] at val
           calc _ ≤ ∑p∈S,(p+1).factorization r := by
                  apply sum_le_sum
                  intro p hp
                  by_cases d : r∣p+1
                  · rw [if_pos d];exact (pr _ hr).1.factorization_pos_of_dvd (by omega) d
                  · simp [d]
                _ ≤ 1 := by omega
         _ = _ := by simp
  refine ⟨total,?_⟩
  have lower := sum_le_sum (s:=S) (fun p (_:p∈S)=>show
      (if (children S p).card=0 then 0 else 1)+(if 2≤(children S p).card then 1 else 0)≤(children S p).card by
      split <;> split <;> omega)
  have rep (p : ℕ) : (if (children S p).card=0 then 0 else 1 : ℕ)=if ¬(children S p).card=0 then 1 else 0:=by
    split <;> simp_all
  simp only [rep,sum_add_distrib,sum_boole] at lower
  norm_cast at lower
  have all:=card_filter_add_card_filter_not (s:=S) (fun p=>(children S p).card=0)
  unfold bifurcations leaves
  omega

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
private theorem unique_divisor {d c : ℕ} (cd : c∣d) (off : ¬c^2∣d)
    (only : ∀q : ℕ,q.Prime→q∣d→q=c) : d=c := by
  obtain ⟨s,rfl⟩:=cd
  by_cases u : s=1
  · simp [u]
  exfalso
  have eq:=only s.minFac (Nat.minFac_prime u) ((Nat.minFac_dvd s).trans (dvd_mul_left _ _))
  have cs : c∣s:=eq ▸ Nat.minFac_dvd s
  apply off
  rw [pow_two];exact Nat.mul_dvd_mul_left _ cs

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
theorem odd_children {D i G p : ℕ} {S : Finset ℕ} (gp : 0<G)
    (cop : ∀r∈S,G.Coprime r) (pr : ∀r∈S,r.Prime ∧ r≠2)
    (bal : D*M S=2^i*G*P S) (hp : p∈S) (free : G.Coprime (p+1)) :
    ((children S p).card=0 → p∈mersennes S) ∧
    (∀r : ℕ,children S p={r} → ∃k:ℕ,1≤k ∧ p+1=2^k*r) := by
  obtain ⟨k,t,nt,eq⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (by omega) 2 (by decide)
  have all (q : ℕ) (qp : q.Prime) (hqt : q∣t) : q∈children S p := by
    have edge : q∣p+1:=eq ▸ hqt.mul_left _
    have q2 : q≠2:=fun h=>nt (h ▸ hqt)
    have ng : ¬q∣G:=fun h=>qp.not_dvd_one ((Nat.coprime_iff_gcd_eq_one.mp free) ▸ Nat.dvd_gcd h edge)
    have val:=forest_valuation gp (fun r h=>(pr _ h).1) bal qp q2 ng
    refine mem_filter.mpr ⟨?_,edge⟩
    by_contra no
    rw [if_neg no] at val
    have bit : 0<(p+1).factorization q:=qp.factorization_pos_of_dvd (Nat.succ_ne_zero _) edge
    have le:=single_le_sum (s:=S) (f:=fun r:ℕ=>(r+1).factorization q) (fun _ _=>Nat.zero_le _) hp
    omega
  have kpos : 1≤k:=by
    by_contra! zero
    have kt : k=0:=by omega
    rw [kt,pow_zero,one_mul] at eq
    have po:=Nat.odd_iff.mp ((pr _ hp).1.odd_of_ne_two (pr _ hp).2)
    omega
  refine ⟨?_,?_⟩
  · intro nil
    have only : t=1:=by
      by_contra no
      have v:=all _ (Nat.minFac_prime no) (Nat.minFac_dvd t)
      rw [card_eq_zero.mp nil] at v
      exact notMem_empty _ v
    have hz : p+1=2^k:=by simpa [only] using eq
    exact mem_filter.mpr ⟨hp,by rw [hz,Nat.log_pow (by decide : 1<2)]⟩
  · intro r one
    have mem : r∈children S p:=one ▸ mem_singleton_self r
    have rp:=(pr r (mem_filter.mp mem).1).1
    have oddR:=(pr r (mem_filter.mp mem).1).2
    have rt : r∣t:= (rp.dvd_mul.mp (eq ▸ (mem_filter.mp mem).2)).resolve_left
      (fun v=>oddR ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow v)))
    have gs:=(pr r (mem_filter.mp mem).1).1.coprime_iff_not_dvd.mp (cop _ (mem_filter.mp mem).1).symm
    have val:=forest_valuation gp (fun q h=>(pr _ h).1) bal rp oddR gs
    rw [if_pos (mem_filter.mp mem).1] at val
    have lim:=single_le_sum (s:=S) (f:=fun q:ℕ=>(q+1).factorization r) (fun _ _=>Nat.zero_le _) hp
    have off : ¬r^2∣t:=by
      intro h
      have dv : r^2∣p+1:=by rw [eq];exact h.mul_left _
      have h2 : 2≤(p+1).factorization r:=(rp.pow_dvd_iff_le_factorization (show p+1≠0 by omega)).mp dv
      omega
    have tr:=unique_divisor rt off (fun q qp h=>mem_singleton.mp (one ▸ all q qp h))
    exact ⟨k,kpos,by simpa [tr] using eq⟩

end OMA.Weight257Frontier

/- A finite unitary-successor forest either contains a pure dyadic prime chain or has bounded size. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large Function

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 15000 in
def DyadicChain (S : Finset ℕ) (k : ℕ) : Prop :=
  ∃v : ℕ→ℕ,(∀i≤k,v i∈S) ∧
    ∀i<k,v (i+1)<v i ∧ ∃t:ℕ,1≤t ∧ v i+1=2^t*v (i+1)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 15000 in
theorem dyadic_chain_or_few {D i G : ℕ} {S : Finset ℕ} (k : ℕ)
    (go : G.Coprime 2) (gp : 0<G) (cop : ∀r∈S,G.Coprime r)
    (pr : ∀r∈S,r.Prime ∧ r≠2) (bal : D*M S=2^i*G*P S) :
    S.card≤(2*(mersennes S).card+3*ArithmeticFunction.cardFactors G)*k ∨ DyadicChain S k := by
  classical
  let ok (p : ℕ):=(children S p).card=1 ∧ G.Coprime (p+1)
  let f(p : ℕ):=if h:ok p then (card_eq_one.mp h.1).choose else 0
  have same (p : ℕ) (h : ok p) : children S p={f p}:=by
    simpa only [f,dif_pos h] using (card_eq_one.mp h.1).choose_spec
  have n0 : 0∉S:=fun m=>Nat.not_prime_zero (pr 0 m).1
  have good (p : ℕ) (hf : f p∈S) : ok p:=by
    by_contra n
    exact n0 (by simpa only [f,dif_neg n] using hf)
  have next (p : ℕ) (hp : p∈S) (hf : f p∈S) : ∃z:ℕ,1≤z ∧ p+1=2^z*f p :=
    (odd_children gp cop pr bal hp (good p hf).2).2 _ (same p (good p hf))
  have divides (p : ℕ) (hp : p∈S) (hf : f p∈S) : f p∣p+1:=by
    obtain ⟨z,_,h⟩:=next p hp hf
    exact h ▸ dvd_mul_left _ _
  have decr (p : ℕ) (hp : p∈S) (hf : f p∈S) : f p<p:=by
    have b:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (pr _ hf).1 (pr _ hf).2 (pr _ hp).1 (pr _ hp).2 (divides _ hp hf)
    have:= (pr _ hf).1.two_le
    omega
  have unique (p : ℕ) (hp : p∈S) (q : ℕ) (hq : q∈S) (hf : f p∈S) (eq : f p=f q) : p=q:=by
    by_contra ne
    have qp:=(pr _ hf).1
    have off:=qp.coprime_iff_not_dvd.mp (cop _ hf).symm
    have val:=forest_valuation gp (fun r h=>(pr _ h).1) bal qp (pr _ hf).2 off
    rw [if_pos hf] at val
    have pv : 0<(p+1).factorization (f p):=qp.factorization_pos_of_dvd (by omega) (divides _ hp hf)
    have qv : 0<(q+1).factorization (f p):=qp.factorization_pos_of_dvd (by omega) (eq ▸ divides _ hq (eq ▸ hf))
    have le:=single_le_sum (s:=S.erase p) (f:=fun t:ℕ=>(t+1).factorization (f p)) (fun _ _=>Nat.zero_le _)
      (mem_erase.mpr ⟨Ne.symm ne,hq⟩)
    have cut:=sum_erase_add S (fun t:ℕ=>(t+1).factorization (f p)) hp
    omega
  rcases path_or_few k decr unique with few|⟨p,hp,walk⟩
  · left
    have pmax : (payers G S).card≤ArithmeticFunction.cardFactors G:=(exceptional_capacity go gp cop bal).2
    have primitive : leaves S⊆mersennes S ∪ payers G S := by
      intro p h
      obtain ⟨hp,nil⟩:=mem_filter.mp h
      by_cases c : G.Coprime (p+1)
      · exact mem_union_left _ ((odd_children gp cop pr bal hp c).1 nil)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,c⟩)
    have leafMax := (card_le_card primitive).trans (card_union_le _ _)
    have forks:=(child_counts gp cop pr bal).2
    have subset : S.filter (fun p=>f p∉S) ⊆ (leaves S ∪ bifurcations S) ∪ payers G S := by
      intro p h
      obtain ⟨hp,bad⟩:=mem_filter.mp h
      by_cases c : G.Coprime (p+1)
      · by_cases nil : (children S p).card=0
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,nil⟩))
        · have two : 2≤(children S p).card:=by
            by_contra! small
            have gd : ok p:=⟨by omega,c⟩
            have m : f p∈children S p:=(same p gd) ▸ mem_singleton_self _
            exact bad (mem_filter.mp m).1
          exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,two⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,c⟩)
    have comp := (card_le_card subset).trans (card_union_le _ _)
    have ab:=card_union_le (leaves S) (bifurcations S)
    exact few.trans (Nat.mul_le_mul_right _ (by omega))
  · right
    refine ⟨fun t=>f^[t] p,walk,?_⟩
    intro t ht
    have pt:=walk t ht.le
    have nx : f (f^[t] p)∈S:=by simpa only [Function.iterate_succ_apply'] using walk (t+1) ht
    change f^[t+1] p<f^[t] p ∧ ∃e:ℕ,1≤e ∧ f^[t] p+1=2^e*(f^[t+1] p)
    simpa only [Function.iterate_succ_apply'] using And.intro (decr _ pt nx) (next _ pt nx)

end OMA.Weight257Frontier

/- A bounded initial prime set inherits the same right-hand scalar from the larger source. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large

set_option maxHeartbeats 1800000 in
theorem trim_ordinary_source {S : Finset ℕ} {D A : ℕ} (L : ℕ)
    (pr : ∀r∈S,r.Prime ∧ r≠2) (eq : D*M S=A*P S) :
    ∃D' : ℕ,D'*M (S.filter (fun r=>r<L))=A*P (S.filter (fun r=>r<L)) := by
  classical
  induction S using Finset.induction_on_max generalizing D with
  | empty => exact ⟨D,by simpa using eq⟩
  | insert p T top ih =>
    have np : p∉T:=fun h=>(lt_irrefl p) (top p h)
    have pp:=(pr p (mem_insert_self ..)).1
    have ps:=(pr p (mem_insert_self ..)).2
    have pT : ∀r∈T,r.Prime ∧ r≠2:=fun r h=>pr r (mem_insert_of_mem h)
    by_cases inc : p<L
    · have all : (insert p T).filter (fun r=>r<L)=insert p T:=by
        apply filter_true_of_mem
        intro r hr
        rcases mem_insert.mp hr with rfl|h
        · exact inc
        · exact (top _ h).trans inc
      exact ⟨D,by rw [all]; exact eq⟩
    · have missing : ¬p∣M T:=by
        intro dvd
        obtain ⟨r,hr,dv⟩:=(Prime.dvd_finsetProd_iff pp.prime _).mp dvd
        have rp:=top r hr
        have l:=Nat.le_of_dvd (Nat.succ_pos _) dv
        have one:=Nat.odd_iff.mp (pp.odd_of_ne_two ps)
        have two:=Nat.odd_iff.mp ((pT r hr).1.odd_of_ne_two (pT r hr).2)
        omega
      have self : ¬p∣p+1:=fun h=>pp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp h))
      have raw : D*((p+1)*M T)=A*(p*P T):=by
        simpa only [M,P,prod_insert np] using eq
      have dg : p∣D:=by
        have h : p∣D*((p+1)*M T):=raw ▸ (dvd_mul_right p _).mul_left _
        exact (pp.dvd_mul.mp h).resolve_right (fun v=>(pp.dvd_mul.mp v).elim self missing)
      obtain ⟨d,ed⟩:=dg
      have rest : (d*(p+1))*M T=A*P T:=by
        apply Nat.eq_of_mul_eq_mul_left pp.pos
        calc _ = D*((p+1)*M T):=by rw [ed];ring
             _ = A*(p*P T):=raw
             _ = _ := by ring
      have trimmed:=ih pT rest
      simpa only [filter_insert,if_neg inc] using trimmed

/- Either the bounded prefix contains many actual Mersenne primes or it
already contains a pure dyadic successor path of the prescribed length. -/
set_option maxHeartbeats 1800000 in
theorem bounded_chains {a d u G : ℕ} {S : Finset ℕ} (bounds : ℕ→Finset ℕ) (k m : ℕ)
    (pr : ∀r∈S,r.Prime ∧ r≠2) (co : ∀r∈S,G.Coprime r) (go : G.Coprime 2) (gp : 0<G)
    (bal : (2^a+1)*2^u*M S=2^(a-d)*G*P S)
    (bands : ∀H,2^a<4*scale G (bounds H) ∨ ∃r∈S,H<r ∧ r < endOfBand G (bounds H)) :
    let w:=prefixHorizon G bounds ((2*m+3*ArithmeticFunction.cardFactors G)*k+1)
    let T:=S.filter (fun r=>r<w.1)
    2^a<w.2 ∨ m<(mersennes T).card ∨ DyadicChain T k := by
  let n:=(2*m+3*ArithmeticFunction.cardFactors G)*k+1
  let w:=prefixHorizon G bounds n
  let T:=S.filter (fun r=>r<w.1)
  obtain small|many:=many_small_primes bands n
  · exact Or.inl small
  right
  change n≤T.card at many
  obtain ⟨D,cut⟩:=trim_ordinary_source w.1 pr bal
  have sub : T⊆S:=filter_subset _ _
  rcases dyadic_chain_or_few k go gp (fun r hr=>co r (sub hr)) (fun r hr=>pr r (sub hr)) cut with rel|long
  · left
    by_contra! cap
    change (mersennes T).card ≤ m at cap
    have compare:=Nat.mul_le_mul_right k (Nat.add_le_add_right (Nat.mul_le_mul_left 2 cap) (3*ArithmeticFunction.cardFactors G))
    change T.card≤(2*(mersennes T).card+3*ArithmeticFunction.cardFactors G)*k at rel
    change (2*m+3*ArithmeticFunction.cardFactors G)*k+1≤T.card at many
    exact (Nat.not_succ_le_self _) (many.trans (rel.trans compare))
  · exact Or.inr long

end OMA.Weight257Frontier

/- In the restricted 991 forest every exact dyadic step has an odd exponent. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large OMA.QIndex

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 18000 in
def OddDyadicChain (S : Finset ℕ) (k : ℕ) : Prop :=
  ∃v : ℕ→ℕ,(∀i≤k,v i∈S) ∧
    ∀i<k,v (i+1)<v i ∧ ∃t:ℕ,Odd t ∧ v i+1=2^t*v (i+1)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 18000 in
private theorem odd_step {x y t : ℕ} (hx : x%3=1) (hy : y%3=1)
    (step : x+1=2^t*y) : Odd t := by
  rcases Nat.even_or_odd t with ⟨z,hz⟩|odd
  · have tz : t=2*z:=by omega
    have two : (2:ℕ)^t ≡ 1 [MOD 3] :=by
      rw [tz,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow z
    have yy : y ≡ 1 [MOD 3] :=hy
    have prod : (2^t*y)%3=1:=by
      simpa only [Nat.ModEq,one_mul] using two.mul yy
    omega
  · exact odd

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 18000 in
theorem odd_of_dyadic {S : Finset ℕ} {k : ℕ} (one : ∀r∈S,r%3=1)
    (path : DyadicChain S k) : OddDyadicChain S k := by
  obtain ⟨f,mem,steps⟩:=path
  refine ⟨f,mem,fun i hi=>?_⟩
  obtain ⟨smaller,t,_,step⟩:=steps i hi
  exact ⟨smaller,t,odd_step (one _ (mem i (by omega))) (one _ (mem (i+1) hi)) step,step⟩

/- For the fixed companion, every sufficiently large source has many Mersenne
primes or a long pure odd-exponent chain in an explicitly bounded prefix. -/
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 18000 in
theorem registered_chains :
∀ V : Finset ℕ,
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 19+10*s 991+11*s 1783
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
    let e := j+s 257
    ∀ (a : ℕ) (U : Finset ℕ),
    let F : Finset ℕ := {4111,7927,8191}
    let B := F∩U
    let C := F∩V
    let t := fun (p : ℕ) (S : Finset ℕ) => if p∈S then 1 else 0
    let k := fun S => 4*t 4111 S+3*t 7927 S+13*t 8191 S
    let P := fun S : Finset ℕ => ∏r∈S,r
    let M := fun S : Finset ℕ => ∏r∈S,(r+1)
    let d := (257^j).log2
    let R := U∪V
    2000<j → a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e → Disjoint U V →
    607∉R → 991∉R → 1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) → w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}:Finset (ℕ×ℕ)) →
    ((∀p∈V,4111≤p) ∧ (∀p∈V,p<16383 → p∈([4111,7927,8191,8221,16381]:List ℕ))) → (7927∈V → (∃!r, r∈V ∧ 7927∣r+1 ∧ ((r=19278463 ∧ ¬19∣w.2) ∨ (r=129860113 ∧ 8191∈V) ∨ 129860113<r)) ∧ ∃p∈V,129860113≤p) →
    (2^a+1)*2^(w.1+k B)*M (U\F)=2^(a-d)*257^(j-t 4111 B)*(w.2/991^t 7927 B)*P B*P (U\F) →
    (257^e+1)*2^(26-w.1+k C)*M (V\F)=2^(d+1)*257^(e-j-t 4111 C)*((33572107/w.2)/991^t 7927 C)*P C*P (V\F) →
    j=1+t 4111 B+∑p∈U\F,(p+1).factorization 257 →
    ∀k m : ℕ,
      let G:=257^j*w.2
      let b:=prefixHorizon G (ordinarySet V) ((2*m+3*ArithmeticFunction.cardFactors G)*k+1)
      let T:=U.filter (fun r=>r<b.1)
      2^a<b.2 ∨ m<(mersennes T).card ∨ OddDyadicChain T k := by
  intro V
  dsimp only
  intro a U big phase da low ep mult je dis n607 n991 n1783 got4111 got pr wr vr special one two charge k m
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  let w:ℕ×ℕ:=(26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
  have bands:=registered_band V a U big phase da low ep mult je dis n607 n991 n1783 got4111 got pr wr vr special one two charge
  have pu (r : ℕ) (hr : r∈U) : 607≤r ∧ r.Prime :=
    ⟨(pr r (mem_union_left _ hr)).1,(pr r (mem_union_left _ hr)).2.1⟩
  obtain ⟨raw,_⟩ := recover (by omega) da je rfl
    (fun r hr=> (pu _ hr).2.pos) (fun r hr=> (pr _ (mem_union_right _ hr)).2.1.pos) wr one two
  have opts : ∀z∈records,Odd z.2 ∧ 0<z.2:=by decide +kernel
  have op:=opts w wr
  have Gpos : 0<257^j*w.2:=Nat.mul_pos (by positivity) op.2
  have oddG : Odd (257^j*w.2):=((by decide : Odd (257:ℕ)).pow (n:=j)).mul op.1
  have copG := Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬2∣257^j*w.2 by have h:=Nat.odd_iff.mp oddG;omega))
  have prime (r : ℕ) (hr : r∈U) : r.Prime ∧ r≠2:=⟨(pu _ hr).2,by have:=(pu _ hr).1;omega⟩
  have oneMod (r : ℕ) (hr : r∈U) : r%3=1:=by
    have h:=(pr r (mem_union_left _ hr))
    have nd : ¬3∣r:=by
      intro dv
      have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three h.2.1).mp dv
      omega
    have succ:=h.2.2.1
    omega
  rcases bounded_chains (d:=(257^j).log2) (u:=w.1) (ordinarySet V) k m prime
    (raw_owners wr pu (fun h=>n991 (mem_union_left _ h)) (fun h=>n1783 (mem_union_left _ h)))
    copG Gpos (by simpa only [Nat.mul_assoc] using raw.1) bands with small|many|path
  · exact Or.inl small
  · exact Or.inr (Or.inl many)
  · exact Or.inr (Or.inr (odd_of_dyadic (fun r hr=>oneMod r (mem_filter.mp hr).1) path))

end OMA.Weight257Frontier

/- Test the descending chain at each starting vertex by removing exactly the two-part. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large

set_option maxHeartbeats 1800000 in
def dyadicChild (p : ℕ) := (p+1)/2^((p+1).factorization 2)

set_option maxHeartbeats 1800000 in
def chainStarts (A : Finset ℕ) : ℕ→Finset ℕ
  | 0 => A
  | n+1 => A.filter (fun p=>
      Odd ((p+1).factorization 2) ∧ dyadicChild p<p ∧ dyadicChild p∈chainStarts A n)

set_option maxHeartbeats 1800000 in
private theorem identify_child {p q t : ℕ} (qp : 0<q) (qo : ¬2∣q) (step : p+1=2^t*q) :
    (p+1).factorization 2=t ∧ dyadicChild p=q := by
  have v : (p+1).factorization 2=t :=by
    rw [step,Nat.factorization_mul (by positivity) qp.ne',Nat.prime_two.factorization_pow,
      Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd qo,add_zero]
  exact ⟨v,by rw [dyadicChild,v,step,Nat.mul_div_cancel_left _ (by positivity)]⟩

set_option maxHeartbeats 1800000 in
theorem chainStarts_iff {A : Finset ℕ} (pos : ∀p∈A,0<p) (odd : ∀p∈A,¬2∣p)
    (k p : ℕ) : p∈chainStarts A k ↔ ∃v : ℕ→ℕ,v 0=p ∧ (∀i≤k,v i∈A) ∧
      ∀i<k,v (i+1)<v i ∧ ∃t:ℕ,Odd t ∧ v i+1=2^t*v (i+1) := by
  induction k generalizing p with
  | zero =>
    constructor
    · intro hp
      exact ⟨fun _=>p,rfl,fun _ _=>hp,fun _ h=>(Nat.not_lt_zero _ h).elim⟩
    · rintro ⟨v,rfl,mem,_⟩
      exact mem 0 le_rfl
  | succ k ih =>
    constructor
    · intro hp
      obtain ⟨mp,odd2,smaller,continues⟩:=mem_filter.mp hp
      obtain ⟨v,v0,mem,edges⟩:=(ih _).mp continues
      let f : ℕ→ℕ
        | 0 => p
        | j+1 => v j
      refine ⟨f,rfl,?_,?_⟩
      · intro i hi
        cases i with
        | zero => exact mp
        | succ i => exact mem i (by omega)
      · intro i hi
        cases i with
        | zero =>
          change v 0<p ∧ ∃t:ℕ,Odd t ∧ p+1=2^t*v 0
          rw [v0]
          exact ⟨smaller,_,odd2,(Nat.mul_div_cancel' (Nat.ordProj_dvd (p+1) 2)).symm⟩
        | succ i => exact edges i (by omega)
    · rintro ⟨v,rfl,mem,edges⟩
      have tail:= (ih (v 1)).mpr ⟨fun i=>v (i+1),rfl,
        fun i hi=>mem (i+1) (by omega),fun i hi=>edges (i+1) (by omega)⟩
      obtain ⟨smaller,t,ot,step⟩:=edges 0 (by omega)
      have h1:=mem 1 (by omega)
      obtain ⟨vt,child⟩:=identify_child (pos _ h1) (odd _ h1) step
      exact mem_filter.mpr ⟨mem 0 (by omega),vt ▸ ot,child ▸ smaller,child ▸ tail⟩

set_option maxHeartbeats 1800000 in
theorem chainStarts_nonempty {A : Finset ℕ} (pos : ∀p∈A,0<p) (odd : ∀p∈A,¬2∣p)
    (k : ℕ) : (chainStarts A k).Nonempty ↔ OddDyadicChain A k := by
  constructor
  · rintro ⟨p,mp⟩
    obtain ⟨v,_,mem,edges⟩:=(chainStarts_iff pos odd k p).mp mp
    exact ⟨v,mem,edges⟩
  · rintro ⟨v,mem,edges⟩
    exact ⟨v 0,(chainStarts_iff pos odd k (v 0)).mpr ⟨v,rfl,mem,edges⟩⟩

set_option maxHeartbeats 1800000 in
theorem chain_mono {S A : Finset ℕ} {k : ℕ} (sub : S⊆A) (path : OddDyadicChain S k) :
    OddDyadicChain A k := by
  obtain ⟨v,mem,edge⟩:=path
  exact ⟨v,fun i hi=>sub (mem i hi),edge⟩

end OMA.Weight257Frontier

/- A finite test for the fixed-companion exponent bound. -/

namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large

/- A certificate involving only a fixed finite set of admissible ordinary
primes yields an explicit exponent bound for all sources sharing V. -/
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 18000 in
theorem registered_finite_test :
∀ V : Finset ℕ,
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 19+10*s 991+11*s 1783
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
    let e := j+s 257
    ∀ (a : ℕ) (U : Finset ℕ),
    let F : Finset ℕ := {4111,7927,8191}
    let B := F∩U
    let C := F∩V
    let t := fun (p : ℕ) (S : Finset ℕ) => if p∈S then 1 else 0
    let k := fun S => 4*t 4111 S+3*t 7927 S+13*t 8191 S
    let P := fun S : Finset ℕ => ∏r∈S,r
    let M := fun S : Finset ℕ => ∏r∈S,(r+1)
    let d := (257^j).log2
    let R := U∪V
    2000<j → a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e → Disjoint U V →
    607∉R → 991∉R → 1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) → w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}:Finset (ℕ×ℕ)) →
    ((∀p∈V,4111≤p) ∧ (∀p∈V,p<16383 → p∈([4111,7927,8191,8221,16381]:List ℕ))) → (7927∈V → (∃!r, r∈V ∧ 7927∣r+1 ∧ ((r=19278463 ∧ ¬19∣w.2) ∨ (r=129860113 ∧ 8191∈V) ∨ 129860113<r)) ∧ ∃p∈V,129860113≤p) →
    (2^a+1)*2^(w.1+k B)*M (U\F)=2^(a-d)*257^(j-t 4111 B)*(w.2/991^t 7927 B)*P B*P (U\F) →
    (257^e+1)*2^(26-w.1+k C)*M (V\F)=2^(d+1)*257^(e-j-t 4111 C)*((33572107/w.2)/991^t 7927 C)*P C*P (V\F) →
    j=1+t 4111 B+∑p∈U\F,(p+1).factorization 257 →
    ∀k m : ℕ,
      let G:=257^j*w.2
      let b:=prefixHorizon G (ordinarySet V) ((2*m+3*ArithmeticFunction.cardFactors G)*k+1)
      let A:=ordinarySet V b.1
      (mersennes A).card ≤ m → chainStarts A k=∅ → 2^a<b.2 := by
  intro V
  dsimp only
  intro a U big phase da low ep mult je dis n607 n991 n1783 got4111 got pr wr vr special one two charge k m cap empty
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  let w:ℕ×ℕ:=(26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
  let G:=257^j*w.2
  let b:=prefixHorizon G (ordinarySet V) ((2*m+3*ArithmeticFunction.cardFactors G)*k+1)
  let T:=U.filter (fun r=>r<b.1)
  let A:=ordinarySet V b.1
  have sub : T⊆A:=by
    intro r hr
    obtain ⟨hu,small⟩:=mem_filter.mp hr
    have ru:=mem_union_left V hu
    have props:=pr r ru
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_of_lt small,props.2.1⟩,props.1,
      fun v=>Finset.disjoint_left.mp dis hu v,fun e=>n607 (e ▸ ru),fun e=>n991 (e ▸ ru),
      fun e=>n1783 (e ▸ ru),props.2.2⟩
  rcases registered_chains V a U big phase da low ep mult je dis n607 n991 n1783 got4111 got pr wr vr special one two charge k m with small|many|path
  · exact small
  · have msub : mersennes T⊆mersennes A:=filter_subset_filter _ sub
    exact False.elim (Nat.not_lt_of_ge ((card_le_card msub).trans cap) many)
  · have prime (r : ℕ) (hr : r∈A) : r.Prime ∧ 607≤r:=
      ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hr).1,(mem_filter.mp hr).2.1⟩
    have odd (r : ℕ) (hr : r∈A) : ¬2∣r:=by
      intro dv
      have v:=prime r hr
      have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_two v.1).mp dv
      omega
    have actual := (chainStarts_nonempty (fun r hr=>(prime r hr).1.pos) odd k).mpr (chain_mono sub path)
    change chainStarts A k=∅ at empty
    rw [empty] at actual
    exact False.elim (not_nonempty_empty actual)

end OMA.Weight257Frontier

end

section
/-
# A coherent infinite prime ray for the fixed 991 companion

An unbounded family of exponents for one fixed V produces one of two prime
configurations. There are infinitely many admissible Mersenne primes, every
finite subset occurring together at arbitrarily large exponents; or there is a
strictly increasing infinite sequence of admissible primes with exact relations
p(i+1)+1 = 2^t(i) p(i), all t(i) odd, whose every finite initial segment occurs
together at arbitrarily large exponents.

Along any such sequence, from any prime q onward, no block of k exponent
residues modulo q-1 repeats q consecutive times. The finite-segment result
uses the period bound for an injective affine map of the finite field.
-/

/- An infinite set of integers with a decreasing child map, unique parents and
finitely many endpoints contains one infinite, strictly increasing parent ray. -/
namespace OMA.Weight257Frontier
open Finset Function

theorem ray_of_finite_ends {L : Set ℕ} {f : ℕ→ℕ} (large : L.Infinite)
    (ends : {p∈L | f p∉L}.Finite)
    (down : ∀p∈L,f p∈L → f p<p)
    (unique : ∀p∈L,∀q∈L,f p∈L → f p=f q → p=q) :
    ∃v : ℕ→ℕ,(∀i,v i∈L) ∧ ∀i,v i<v (i+1) ∧ f (v (i+1))=v i := by
  classical
  let up (q : ℕ):=if h:∃p∈L,f p=q then h.choose else q
  have inverse {p : ℕ} (hp : p∈L) (hc : f p∈L) : up (f p)=p:=by
    have existsP : ∃t∈L,f t=f p:=⟨p,hp,rfl⟩
    dsimp only [up]
    rw [dif_pos existsP]
    obtain ⟨parent,edge⟩:=existsP.choose_spec
    exact unique _ parent _ hp (edge.symm ▸ hc) edge
  have step {q : ℕ} (hq : q∈L) : up q∈L ∧ (up q=q ∨ q<up q ∧ f (up q)=q):=by
    by_cases e:∃p∈L,f p=q
    · dsimp only [up]
      rw [dif_pos e]
      obtain ⟨parent,edge⟩:=e.choose_spec
      have small : q<e.choose:=Eq.trans_lt edge.symm (down _ parent (edge.symm ▸ hq))
      exact ⟨parent,Or.inr ⟨small,edge⟩⟩
    · simpa only [up,dif_neg e,eq_self, true_or, and_true] using hq
  let ends' : Set ℕ:={p∈L | f p∉L}
  have attached : ∀p∈L,∃e∈ends',∃n:ℕ,up^[n] e=p:=by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp
      by_cases hc:f p∈L
      · obtain ⟨e,he,n,atP⟩:=ih (f p) (down p hp hc) hc
        exact ⟨e,he,n+1,by rw [iterate_succ_apply',atP,inverse hp hc]⟩
      · exact ⟨p,⟨hp,hc⟩,0,rfl⟩
  have someInfinite : ∃e∈ends',(Set.range (fun n:ℕ=>up^[n] e)).Infinite:=by
    by_contra! none
    have unionFinite := ends.biUnion (fun e he=>none e he)
    apply large (unionFinite.subset ?_)
    intro p hp
    obtain ⟨e,he,n,eq⟩:=attached p hp
    exact Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨he,⟨n,eq⟩⟩⟩
  obtain ⟨e,he,inf⟩:=someInfinite
  let v (i : ℕ) := up^[i] e
  have vs (i : ℕ) : v (i+1)=up (v i):=iterate_succ_apply' _ _ _
  have inside : ∀i,v i∈L:=by
    intro i
    induction i with
    | zero=>exact he.1
    | succ i ih=>rw [vs];exact (step ih).1
  refine ⟨v,inside,?_⟩
  intro i
  rw [vs]
  rcases (step (inside i)).2 with fixed|growth
  · exfalso
    have stable (d : ℕ) : v (i+d)=v i:=by
      induction d with
      | zero=>rfl
      | succ d ih=>rw [Nat.add_succ,vs,ih,fixed]
    apply inf (((range (i+1)).image v).finite_toSet.subset ?_)
    rintro q ⟨k,rfl⟩
    by_cases small : k ≤ i
    · exact mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩
    · have same : i+(k-i)=k:=by omega
      have eq:= (stable (k-i)).symm
      rw [same] at eq
      exact mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_self _),eq⟩
  · exact growth

end OMA.Weight257Frontier

/- A locally realized infinite prime support from finite witnesses with occupied fixed bands. -/
namespace OMA.Weight257Frontier
open Filter Finset

theorem limit_support (S : ℕ→Finset ℕ) (B : ℕ→ℕ)
    (occupied : ∀H,∀ᶠ n in atTop,∃r∈S n,H<r ∧ r<B H) :
    ∃L : Set ℕ,L.Infinite ∧
      ∀H N:ℕ,∃n≥N,∀r<H,(r∈S n ↔ r∈L) := by
  classical
  let u:=Ultrafilter.of (atTop : Filter ℕ)
  let L : Set ℕ:={r | ∀ᶠ n in u,r∈S n}
  have agrees (r : ℕ) : ∀ᶠ n in u,r∈S n ↔ r∈L:=by
    by_cases yes : r∈L
    · exact (show ∀ᶠ n in u,r∈S n from yes).mono fun _ h=>iff_of_true h yes
    · have no : ∀ᶠ n in u,r∉S n:=Ultrafilter.eventually_not.mpr yes
      exact no.mono fun _ h=>iff_of_false h yes
  have cut (H : ℕ) : ∀ᶠ n in u,∀r<H,(r∈S n ↔ r∈L):=by
    simpa only [mem_range] using (Filter.eventually_all_finset (range H)).mpr (fun r _=>agrees r)
  have mono {P : ℕ→Prop} (e : ∀ᶠ n in atTop,P n) : ∀ᶠ n in u,P n:=
    e.filter_mono (Ultrafilter.of_le atTop)
  refine ⟨L,?_,?_⟩
  · intro fin
    obtain ⟨h,hi⟩:=fin.bddAbove
    obtain ⟨n,⟨r,hr,rh,rb⟩,same⟩:=((mono (occupied h)).and (cut (B h))).exists
    exact rh.not_ge (hi ((same r rb).mp hr))
  · intro H N
    exact ((mono (eventually_ge_atTop N)).and (cut H)).exists

end OMA.Weight257Frontier

/- Uniformly few exceptions to the deterministic dyadic successor map. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large

set_option maxHeartbeats 1800000 in
def pureChild (p : ℕ) := if dyadicChild p<p then dyadicChild p else 0

set_option maxHeartbeats 1800000 in
theorem pureChild_le (p : ℕ) : pureChild p≤p:=by
  unfold pureChild
  split <;> omega

set_option maxHeartbeats 1800000 in
theorem pureChild_active {p : ℕ} (nz : pureChild p≠0) :
    pureChild p<p ∧ p+1=2^((p+1).factorization 2)*pureChild p:=by
  have good : dyadicChild p<p:=by
    by_contra no
    exact nz (if_neg no)
  rw [pureChild,if_pos good]
  exact ⟨good,(Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm⟩

set_option maxHeartbeats 1800000 in
private theorem actual_child {p q z : ℕ} (qp : q.Prime) (qo : q≠2) (sm : q<p)
    (edge : p+1=2^z*q) : pureChild p=q:=by
  have qo' : ¬2∣q:=fun d=>qo ((Nat.prime_dvd_prime_iff_eq Nat.prime_two qp).mp d).symm
  have val : (p+1).factorization 2=z:=by
    rw [edge,Nat.factorization_mul (by positivity) qp.ne_zero,Nat.prime_two.factorization_pow,
      Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd qo',add_zero]
  have child : dyadicChild p=q:=by
    rw [dyadicChild,val,edge,Nat.mul_div_cancel_left _ (by positivity)]
  exact (if_pos (show dyadicChild p<p by simpa only [child] using sm)).trans child

set_option maxHeartbeats 1800000 in
theorem pure_unique {D i G : ℕ} {S : Finset ℕ} (gp : 0<G) (cop : ∀r∈S,G.Coprime r)
    (pr : ∀r∈S,r.Prime ∧ r≠2) (bal : D*M S=2^i*G*P S) :
    ∀p∈S,∀q∈S,pureChild p∈S → pureChild p=pureChild q → p=q:=by
  intro p hp q hq hc same
  by_contra ne
  have cp:=(pr _ hc).1
  have off:=cp.coprime_iff_not_dvd.mp (cop _ hc).symm
  have val:=forest_valuation gp (fun r h=>(pr _ h).1) bal cp (pr _ hc).2 off
  rw [if_pos hc] at val
  have divides (z : ℕ) (nz : pureChild z≠0) : pureChild z∣z+1:=
    (pureChild_active nz).2 ▸ dvd_mul_left _ _
  have pv : 0<(p+1).factorization (pureChild p):=cp.factorization_pos_of_dvd (Nat.succ_ne_zero p) (divides _ cp.ne_zero)
  have dv : pureChild p∣q+1:=same ▸ divides q (same ▸ cp.ne_zero)
  have qv : 0<(q+1).factorization (pureChild p):=cp.factorization_pos_of_dvd (Nat.succ_ne_zero q) dv
  have le:=single_le_sum (s:=S.erase p) (f:=fun t:ℕ=>(t+1).factorization (pureChild p)) (fun _ _=>Nat.zero_le _)
    (mem_erase.mpr ⟨Ne.symm ne,hq⟩)
  have cut:=sum_erase_add S (fun t:ℕ=>(t+1).factorization (pureChild p)) hp
  omega

set_option maxHeartbeats 1800000 in
theorem pure_end_bound {D i G : ℕ} {S : Finset ℕ} (go : G.Coprime 2) (gp : 0<G)
    (cop : ∀r∈S,G.Coprime r) (pr : ∀r∈S,r.Prime ∧ r≠2) (bal : D*M S=2^i*G*P S) :
    (S.filter (fun r=>pureChild r∉S)).card ≤ 2*(mersennes S).card+3*ArithmeticFunction.cardFactors G := by
  have pmax : (payers G S).card≤ArithmeticFunction.cardFactors G:=(exceptional_capacity go gp cop bal).2
  have primitive : leaves S⊆mersennes S ∪ payers G S := by
    intro p h
    obtain ⟨hp,nil⟩:=mem_filter.mp h
    by_cases c : G.Coprime (p+1)
    · exact mem_union_left _ ((odd_children gp cop pr bal hp c).1 nil)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,c⟩)
  have leafMax := (card_le_card primitive).trans (card_union_le _ _)
  have forks:=(child_counts gp cop pr bal).2
  have subset : S.filter (fun p=>pureChild p∉S) ⊆ (leaves S ∪ bifurcations S) ∪ payers G S := by
    intro p h
    obtain ⟨hp,bad⟩:=mem_filter.mp h
    by_cases c : G.Coprime (p+1)
    · by_cases nil : (children S p).card=0
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,nil⟩))
      · have two : 2≤(children S p).card:=by
          by_contra! small
          obtain ⟨q,single⟩:=card_eq_one.mp (show (children S p).card=1 by omega)
          obtain ⟨hq,dv⟩:=mem_filter.mp (show q∈children S p from single ▸ mem_singleton_self _)
          obtain ⟨z,_,ed⟩:=(odd_children gp cop pr bal hp c).2 q single
          have sm:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (pr _ hq).1 (pr _ hq).2 (pr _ hp).1 (pr _ hp).2 dv
          have ge:=(pr _ hq).1.two_le
          exact bad ((actual_child (pr _ hq).1 (pr _ hq).2 (by omega) ed).symm ▸ hq)
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,two⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,c⟩)
  have comp := (card_le_card subset).trans (card_union_le _ _)
  have ab:=card_union_le (leaves S) (bifurcations S)
  omega

end OMA.Weight257Frontier

/- A coherent infinite prime chain, with each finite segment recurring in arbitrarily late finite supports. -/
namespace OMA.Weight257Frontier
open Finset Filter

private theorem limiting_odd {p q t : ℕ} (x : p%3=1) (y : q%3=1) (edge : p+1=2^t*q) :
    Odd t:=by
  rcases Nat.even_or_odd t with ⟨j,h⟩|h
  · have tj : t=2*j:=by omega
    have two : (2:ℕ)^t ≡ 1 [MOD 3] :=by
      rw [tj,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j
    have y' : q ≡ 1 [MOD 3] :=y
    have prod : (2^t*q)%3=1:=by simpa only [Nat.ModEq,one_mul] using two.mul y'
    omega
  · exact h

theorem coherent_ray {S : ℕ→Finset ℕ} {A : Set ℕ} {B : ℕ→ℕ} {C : ℕ}
    (occupied : ∀H,∀ᶠ n in atTop,∃r∈S n,H<r ∧ r<B H)
    (admiss : ∀n r,r∈S n → r∈A) (ordinary : ∀r∈A,0<r ∧ r%3=1)
    (endcap : ∀n,((S n).filter (fun p=>pureChild p∉S n)).card≤C)
    (uniq : ∀n,∀p∈S n,∀q∈S n,pureChild p∈S n → pureChild p=pureChild q → p=q) :
    ∃v : ℕ→ℕ,(∀i,v i∈A) ∧
      (∀i,v i<v (i+1) ∧ ∃t:ℕ,Odd t ∧ v (i+1)+1=2^t*v i) ∧
      ∀k N:ℕ,∃n≥N,∀i≤k,v i∈S n:=by
  classical
  obtain ⟨L,inf,recur⟩:=limit_support S B occupied
  have allA {r : ℕ} (hr : r∈L) : r∈A:=by
    obtain ⟨n,_,agree⟩:=recur (r+1) 0
    exact admiss n r ((agree r (by omega)).mpr hr)
  have finiteEnd : {p∈L | pureChild p∉L}.Finite:=by
    by_contra infinite
    obtain ⟨W,sub,size⟩:=(show {p∈L | pureChild p∉L}.Infinite from infinite).exists_subset_card_eq (C+1)
    obtain ⟨n,_,agree⟩:=recur (W.sup id+1) 0
    have side : W⊆(S n).filter (fun p=>pureChild p∉S n):=by
      intro p hp
      have low : p≤W.sup id:=Finset.le_sup (f:=id) hp
      have pp:=sub hp
      have ch:=pureChild_le p
      exact mem_filter.mpr ⟨(agree p (by omega)).mpr pp.1,fun ins=>pp.2 ((agree _ (by omega)).mp ins)⟩
    have limit:=(card_le_card side).trans (endcap n)
    omega
  have inject : ∀p∈L,∀q∈L,pureChild p∈L → pureChild p=pureChild q → p=q:=by
    intro p hp q hq hc same
    have ch:=pureChild_le p
    obtain ⟨n,_,agree⟩:=recur (p+q+1) 0
    exact uniq n p ((agree p (by omega)).mpr hp) q ((agree q (by omega)).mpr hq)
      ((agree _ (by omega)).mpr hc) same
  have down (p : ℕ) (_hp : p∈L) (hc : pureChild p∈L) : pureChild p<p:=
    (pureChild_active (ordinary _ (allA hc)).1.ne').1
  obtain ⟨v,inside,rise⟩:=ray_of_finite_ends inf finiteEnd down inject
  have asc:=strictMono_nat_of_lt_succ (fun i=>(rise i).1)
  refine ⟨v,fun i=>allA (inside i),?_,?_⟩
  · intro i
    obtain ⟨up,child⟩:=rise i
    have nonzero : pureChild (v (i+1))≠0:=child.symm ▸ (ordinary _ (allA (inside i))).1.ne'
    have edge:=(pureChild_active nonzero).2
    rw [child] at edge
    exact ⟨up,_,limiting_odd (ordinary _ (allA (inside (i+1)))).2 (ordinary _ (allA (inside i))).2 edge,edge⟩
  · intro k N
    obtain ⟨n,nN,agree⟩:=recur (v k+1) N
    exact ⟨n,nN,fun i hi=>(agree _ (Nat.lt_succ_of_le (asc.monotone hi))).mpr (inside i)⟩

end OMA.Weight257Frontier

/- The exact fixed 991 arithmetic hypotheses and a coherent infinite-path obstruction. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large Filter

/- The arithmetic premises of #62857.H4 for a particular a and U. -/
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 18000 in
def Source991 (V : Finset ℕ) (a : ℕ) (U : Finset ℕ) : Prop :=
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 19+10*s 991+11*s 1783
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
    let e := j+s 257
    let F : Finset ℕ := {4111,7927,8191}
    let B := F∩U
    let C := F∩V
    let t := fun (p : ℕ) (S : Finset ℕ) => if p∈S then 1 else 0
    let k := fun S => 4*t 4111 S+3*t 7927 S+13*t 8191 S
    let P := fun S : Finset ℕ => ∏r∈S,r
    let M := fun S : Finset ℕ => ∏r∈S,(r+1)
    let d := (257^j).log2
    let R := U∪V
    2000<j ∧
    a%16=8 ∧
    d≤a ∧
    488≤a ∧
    0<e ∧
    1024∣e ∧
    j≤e ∧
    Disjoint U V ∧
    607∉R ∧
    991∉R ∧
    1783∉R ∧
    4111∈R ∧
    (7927∈R ∨ 8191∈R) ∧
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) ∧
    w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}:Finset (ℕ×ℕ)) ∧
    ((∀p∈V,4111≤p) ∧ (∀p∈V,p<16383 → p∈([4111,7927,8191,8221,16381]:List ℕ))) ∧
    (7927∈V → (∃!r, r∈V ∧ 7927∣r+1 ∧ ((r=19278463 ∧ ¬19∣w.2) ∨ (r=129860113 ∧ 8191∈V) ∨ 129860113<r)) ∧ ∃p∈V,129860113≤p) ∧
    (2^a+1)*2^(w.1+k B)*M (U\F)=2^(a-d)*257^(j-t 4111 B)*(w.2/991^t 7927 B)*P B*P (U\F) ∧
    (257^e+1)*2^(26-w.1+k C)*M (V\F)=2^(d+1)*257^(e-j-t 4111 C)*((33572107/w.2)/991^t 7927 C)*P C*P (V\F) ∧
    j=1+t 4111 B+∑p∈U\F,(p+1).factorization 257

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 18000 in
def admissible991 (V : Finset ℕ) : Set ℕ :=
  {p | p∉V ∧ 607≤p ∧ p.Prime ∧ p≠607 ∧ p≠991 ∧ p≠1783 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1}

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 18000 in
def ledger991 (V : Finset ℕ) : ℕ :=
  let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  257^j*(33572107/(19^s 19*991^s 991*1783^s 1783))

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 18000 in
theorem source_fields {V U : Finset ℕ} {a : ℕ} (witness : Source991 V a U) :
    let G:=ledger991 V
    (∀p∈U,p∈admissible991 V) ∧ G.Coprime 2 ∧ 0<G ∧ (∀r∈U,G.Coprime r) ∧
      (∃D i:ℕ,D*M U=2^i*G*P U) ∧
      ∀H:ℕ,2^a<4*scale G (ordinarySet V H) ∨ ∃r∈U,H<r ∧ r<endOfBand G (ordinarySet V H) := by
  obtain ⟨big,phase,da,low,ep,mult,je,dis,n607,n991,n1783,got4111,got,pr,wr,vr,special,one,two,charge⟩:=witness
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  let w:ℕ×ℕ:=(26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
  have bands:=registered_band V a U big phase da low ep mult je dis n607 n991 n1783 got4111 got pr wr vr special one two charge
  have pu (r : ℕ) (hr : r∈U) : 607≤r ∧ r.Prime :=
    ⟨(pr r (mem_union_left _ hr)).1,(pr r (mem_union_left _ hr)).2.1⟩
  obtain ⟨raw,_⟩:=recover (by omega) da je rfl
    (fun r hr=>(pu _ hr).2.pos) (fun r hr=>(pr _ (mem_union_right _ hr)).2.1.pos) wr one two
  have opts : ∀z∈records,Odd z.2 ∧ 0<z.2:=by decide +kernel
  have op:=opts w wr
  have oddG : Odd (257^j*w.2):=((by decide : Odd (257:ℕ)).pow (n:=j)).mul op.1
  have copG := Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬2∣257^j*w.2 by have h:=Nat.odd_iff.mp oddG;omega))
  refine ⟨?_,copG,Nat.mul_pos (by positivity) op.2,raw_owners wr pu
    (fun h=>n991 (mem_union_left _ h)) (fun h=>n1783 (mem_union_left _ h)),
    ⟨(2^a+1)*2^w.1,a-(257^j).log2,?_⟩,bands⟩
  · intro p hp
    have ru:=mem_union_left V hp
    obtain ⟨hmin,prime,good⟩:=pr p ru
    exact ⟨fun v=>Finset.disjoint_left.mp dis hp v,hmin,prime, fun e=>n607 (e ▸ ru),
      fun e=>n991 (e ▸ ru),fun e=>n1783 (e ▸ ru),good⟩
  · simpa only [ledger991,Nat.mul_assoc] using raw.1

/- If a single fixed companion admits arbitrarily large exponents, then there
are infinitely many admissible Mersenne primes or one strictly increasing ray
of admissible primes with exact odd-exponent dyadic edges. Every finite segment
of the ray occurs in witnesses with arbitrarily large exponents. -/
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 18000 in
theorem registered_infinite_ray (V : Finset ℕ)
    (unbounded : ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U) :
    {p∈admissible991 V | 2^(Nat.log 2 (p+1))=p+1}.Infinite ∨
    ∃v : ℕ→ℕ,(∀i,v i∈admissible991 V) ∧
      (∀i,v i<v (i+1) ∧ ∃t:ℕ,Odd t ∧ v (i+1)+1=2^t*v i) ∧
      ∀k N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ ∀i≤k,v i∈U:=by
  classical
  choose expo S large actual using unbounded
  have fields (n : ℕ):=source_fields (actual n)
  let A:=admissible991 V
  let G:=ledger991 V
  let B (H : ℕ):=endOfBand G (ordinarySet V H)
  have admiss (n r : ℕ) : r∈S n → r∈A:=(fields n).1 r
  have basic (r : ℕ) (hr : r∈A) : 0<r ∧ r%3=1:=by
    obtain ⟨_,low,prime,_,_,_,suc,_,_⟩:=hr
    have nd : ¬3∣r:=by
      intro dv
      have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp dv
      omega
    omega
  have primes (n r : ℕ) (hr : r∈S n) : r.Prime ∧ r≠2:=by
    have dat:=admiss n r hr
    exact ⟨dat.2.2.1,by have:=dat.2.1;omega⟩
  have occupied (H : ℕ) : ∀ᶠ n in atTop,∃r∈S n,H<r ∧ r<B H:=by
    filter_upwards [eventually_ge_atTop (4*scale G (ordinarySet V H))] with n high
    rcases (fields n).2.2.2.2.2 H with tooSmall|inBand
    · exact False.elim (tooSmall.not_ge (high.trans ((large n).trans (expo n).lt_two_pow_self.le)))
    · exact inBand
  by_cases inf : {p∈A | 2^(Nat.log 2 (p+1))=p+1}.Infinite
  · exact Or.inl inf
  right
  have fin : {p∈A | 2^(Nat.log 2 (p+1))=p+1}.Finite:=not_not.mp inf
  let M:=fin.toFinset
  have ecap (n : ℕ) :((S n).filter (fun p=>pureChild p∉S n)).card
      ≤ 2*M.card+3*ArithmeticFunction.cardFactors G:=by
    have sub : mersennes (S n)⊆M:=by
      intro p h
      obtain ⟨mp,shape⟩:=mem_filter.mp h
      exact fin.mem_toFinset.mpr ⟨admiss n p mp,shape⟩
    obtain ⟨_,go,gp,cop,⟨D,i,bal⟩,_⟩:=fields n
    exact (pure_end_bound go gp cop (primes n) bal).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (card_le_card sub)) _)
  have unique (n : ℕ) : ∀p∈S n,∀q∈S n,pureChild p∈S n → pureChild p=pureChild q → p=q:=by
    obtain ⟨_,_,gp,cop,⟨D,i,bal⟩,_⟩:=fields n
    exact pure_unique gp cop (primes n) bal
  obtain ⟨v,mem,growth,real⟩:=coherent_ray occupied admiss basic ecap unique
  refine ⟨v,mem,growth,?_⟩
  intro k N
  obtain ⟨n,hn,vals⟩:=real k N
  exact ⟨expo n,S n,hn.trans (large n),actual n,vals⟩

end OMA.Weight257Frontier

/- Both infinite alternatives consist of primes occurring together in actual fixed-companion witnesses. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large Filter

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 18000 in
theorem registered_realized_obstruction (V : Finset ℕ)
    (unbounded : ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U) :
    (∃K : Set ℕ,K.Infinite ∧ (∀p∈K,p∈admissible991 V ∧ 2^(Nat.log 2 (p+1))=p+1) ∧
      ∀W : Finset ℕ,(W:Set ℕ)⊆K → ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ W⊆U) ∨
    ∃v : ℕ→ℕ,(∀i,v i∈admissible991 V) ∧
      (∀i,v i<v (i+1) ∧ ∃t:ℕ,Odd t ∧ v (i+1)+1=2^t*v i) ∧
      ∀k N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ ∀i≤k,v i∈U :=by
  classical
  choose expo S large actual using unbounded
  have fields (n : ℕ):=source_fields (actual n)
  let A:=admissible991 V
  let G:=ledger991 V
  let B (H : ℕ):=endOfBand G (ordinarySet V H)
  have admiss (n r : ℕ) : r∈S n → r∈A:=(fields n).1 r
  have basic (r : ℕ) (hr : r∈A) : 0<r ∧ r%3=1:=by
    obtain ⟨_,low,prime,_,_,_,suc,_,_⟩:=hr
    have nd : ¬3∣r:=by
      intro dv
      have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp dv
      omega
    omega
  have primes (n r : ℕ) (hr : r∈S n) : r.Prime ∧ r≠2:=by
    have dat:=admiss n r hr
    exact ⟨dat.2.2.1,by have:=dat.2.1;omega⟩
  have occupied (H : ℕ) : ∀ᶠ n in atTop,∃r∈S n,H<r ∧ r<B H:=by
    filter_upwards [eventually_ge_atTop (4*scale G (ordinarySet V H))] with n high
    rcases (fields n).2.2.2.2.2 H with tooSmall|inBand
    · exact False.elim (tooSmall.not_ge (high.trans ((large n).trans (expo n).lt_two_pow_self.le)))
    · exact inBand
  obtain ⟨L,inf,recur⟩:=limit_support S B occupied
  have inside {p : ℕ} (hp : p∈L) : p∈A:=by
    obtain ⟨n,_,agree⟩:=recur (p+1) 0
    exact admiss n p ((agree p (by omega)).mpr hp)
  have witnessed (W : Finset ℕ) (sub : (W:Set ℕ)⊆L) (N : ℕ) :
      ∃a U,N≤a ∧ Source991 V a U ∧ W⊆U:=by
    obtain ⟨n,hn,agree⟩:=recur (W.sup id+1) N
    refine ⟨expo n,S n,hn.trans (large n),actual n,?_⟩
    intro p hp
    have low : p≤W.sup id:=Finset.le_sup (f:=id) hp
    exact (agree p (by omega)).mpr (sub hp)
  let K : Set ℕ:={p∈L | 2^(Nat.log 2 (p+1))=p+1}
  by_cases mi:K.Infinite
  · exact Or.inl ⟨K,mi,fun p hp=>⟨inside hp.1,hp.2⟩,fun W sub=>witnessed W (fun r hr=>(sub hr).1)⟩
  right
  have finiteK : K.Finite:=not_not.mp mi
  let M:=finiteK.toFinset
  let T (H : ℕ):=(range H).filter (fun p=>p∈L)
  have trunc (H : ℕ) : (∀p∈T H,p∈L) ∧ (∀p∈T H,p.Prime ∧ p≠2) ∧ (∀p∈T H,G.Coprime p) ∧
      ∃D i:ℕ,D*OMA.Weight257Large.M (T H)=2^i*G*P (T H):=by
    obtain ⟨n,_,agree⟩:=recur H 0
    have eq : (S n).filter (fun p=>p<H)=T H:=by
      ext p
      simp only [T,mem_filter,mem_range]
      by_cases low : p<H
      · simp only [low,and_true,true_and,agree p low]
      · simp [low]
    have sub : T H⊆S n:=eq ▸ filter_subset _ _
    obtain ⟨_,_,_,cop,⟨D,i,bal⟩,_⟩:=fields n
    obtain ⟨D',trim⟩:=trim_ordinary_source H (primes n) bal
    exact ⟨fun p hp=>(mem_filter.mp hp).2,fun p hp=>primes n p (sub hp),
      fun p hp=>cop p (sub hp),D',i,by simpa only [eq] using trim⟩
  have nextExists (H : ℕ) : ∃r∈L,H<r:=by
    by_contra! none
    exact inf ((Set.finite_le_nat H).subset none)
  choose nx nxL gt using nextExists
  have cutBands (H : ℕ) : ∀ᶠ n in atTop,∃r∈T n,H<r ∧ r<nx H+1:=by
    filter_upwards [eventually_ge_atTop (nx H+1)] with n high
    exact ⟨nx H,mem_filter.mpr ⟨mem_range.mpr (by omega),nxL H⟩,gt H,Nat.lt_succ_self _⟩
  have go : G.Coprime 2 := (fields 0).2.1
  have gp : 0<G := (fields 0).2.2.1
  have ecap (n : ℕ) : ((T n).filter (fun p=>pureChild p∉T n)).card
      ≤ 2*M.card+3*ArithmeticFunction.cardFactors G:=by
    obtain ⟨_,pr,cop,⟨D,i,bal⟩⟩:=trunc n
    have sub : mersennes (T n)⊆M:=by
      intro p h
      obtain ⟨mp,shape⟩:=mem_filter.mp h
      exact finiteK.mem_toFinset.mpr ⟨(trunc n).1 p mp,shape⟩
    exact (pure_end_bound go gp cop pr bal).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (card_le_card sub)) _)
  have unique (n : ℕ) : ∀p∈T n,∀q∈T n,pureChild p∈T n → pureChild p=pureChild q → p=q:=by
    obtain ⟨_,pr,cop,⟨D,i,bal⟩⟩:=trunc n
    exact pure_unique gp cop pr bal
  obtain ⟨v,mem,growth,_⟩:=coherent_ray cutBands (fun n _=> (trunc n).1 _) (fun p hp=>basic p (inside hp)) ecap unique
  refine ⟨v,fun i=>inside (mem i),growth,?_⟩
  intro k N
  let W:=(range (k+1)).image v
  have sub : (W:Set ℕ)⊆L:=by
    rintro p hp
    obtain ⟨i,_,rfl⟩:=mem_image.mp hp
    exact mem i
  obtain ⟨a,U,hn,act,su⟩:=witnessed W sub N
  exact ⟨a,U,hn,act,fun i hi=>su (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)⟩

end OMA.Weight257Frontier

/- A pure chain must change its power pattern modulo each initial prime. -/
namespace OMA.Weight257Frontier
open Function

private def affineSteps (q : ℕ) (t : ℕ→ℕ) : ℕ→ZMod q→ZMod q
  | 0,x => x
  | i+1,x => 2^(t i)*affineSteps q t i x-1

/- A block of k exponent residues modulo q-1 cannot recur q consecutive
times starting from the prime q, even in a finite segment of a pure chain. -/
theorem varying_block (v t : ℕ→ℕ) (k : ℕ) (kp : 0 < k) (big : 2 < v 0)
    (prime : ∀i ≤ v 0*k,(v i).Prime) (rise : ∀i,0 < i → i ≤ v 0*k → v 0 < v i)
    (edge : ∀i < v 0*k,v (i+1)+1=2^(t i)*v i) :
    ∃b < v 0,∃i < k,t (b*k+i) % (v 0-1) ≠ t i % (v 0-1) := by
  let q:=v 0
  have qp : q.Prime:=prime 0 (Nat.zero_le _)
  let : Fact q.Prime := ⟨qp⟩
  have two : (2:ZMod q)≠0:=by
    intro zero
    have div : q∣2:=(ZMod.natCast_eq_zero_iff 2 q).mp zero
    exact (Nat.not_le_of_lt big) (Nat.le_of_dvd (by decide) div)
  have fermat : (2:ZMod q)^(q-1)=1:=by
    simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one (2:ZMod q) two
  have initial : (v 0 : ZMod q)=0:=(ZMod.natCast_eq_zero_iff (v 0) q).mpr (dvd_refl _)
  let F:=affineSteps q t k
  have inj (n : ℕ) : Injective (affineSteps q t n):=by
    induction n with
    | zero=>exact injective_id
    | succ n ih=>
      intro x y eq
      change 2^(t n)*affineSteps q t n x-1=2^(t n)*affineSteps q t n y-1 at eq
      exact ih (mul_left_cancel₀ (pow_ne_zero _ two) (sub_left_inj.mp eq))
  by_contra! same
  have block (b : ℕ) (hb : b < q) (i : ℕ) (hi : i≤k) :
      (v (b*k+i):ZMod q)=affineSteps q t i (v (b*k)):=by
    induction i with
    | zero=>simp [affineSteps]
    | succ i ih=>
      have ik : i < k:=by omega
      have within : b*k+i < q*k:=by
        calc _ < b*k+k:=Nat.add_lt_add_left ik _
             _ = (b+1)*k:=by rw [Nat.add_mul,one_mul]
             _ ≤ _:=Nat.mul_le_mul_right _ hb
      have val:=congrArg (fun z : ℕ=>(z:ZMod q)) (edge _ within)
      push_cast at val
      have changePow : (2:ZMod q)^(t (b*k+i))=2^(t i):=
        pow_eq_pow_of_modEq (same b hb i ik) fermat
      change ((v (b*k+i+1)):ZMod q)=2^(t i)*affineSteps q t i (v (b*k))-1
      rw [changePow,ih ik.le] at val
      linear_combination val
  have blocks (b : ℕ) (hb : b < q) : (v ((b+1)*k) : ZMod q)=F (v (b*k)):=by
    simpa only [Nat.add_mul,one_mul,F] using block b hb k le_rfl
  have orbit (b : ℕ) (hb : b ≤ q) : (v (b*k):ZMod q)=F^[b] 0:=by
    induction b with
    | zero=>simpa only [Nat.zero_mul,iterate_zero_apply] using initial
    | succ b ih=>
      rw [blocks b (by omega),ih (by omega),iterate_succ_apply']
  let h:=minimalPeriod F 0
  have pos : 0<h:=minimalPeriod_pos_of_mem_periodicPts ((inj k).mem_periodicPts 0)
  have top : h ≤ q:=by
    simpa only [ZMod.card] using (minimalPeriod_le_card (f:=F) (x:=(0:ZMod q)))
  have hit : (v (h*k):ZMod q)=0:=(orbit h top).trans (iterate_minimalPeriod (f:=F) (x:=0))
  have dvd : q∣v (h*k):=(ZMod.natCast_eq_zero_iff _ _).mp hit
  have hk:=Nat.mul_le_mul_right k top
  have equal := (Nat.prime_dvd_prime_iff_eq qp (prime (h*k) hk)).mp dvd
  exact (rise _ (Nat.mul_pos pos kp) hk).ne equal

/- At each vertex and for every proposed block length, a residue already
differs before the first q blocks end. -/
theorem ray_varies {v t : ℕ→ℕ} (big : ∀i,2 < v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (edge : ∀i,v (i+1)+1=2^(t i)*v i) (N k : ℕ) (hk : 0 < k) :
    ∃b < v N,∃i < k,t (N+b*k+i) % (v N-1) ≠ t (N+i) % (v N-1) :=by
  let u (i : ℕ):=v (N+i)
  let s (i : ℕ):=t (N+i)
  have res:=varying_block u s k hk (by simpa only [u,Nat.add_zero] using big N)
    (fun i _=>prime _) (fun i hi _=>by
      apply asc
      omega
    ) (fun i _=>edge (N+i))
  simpa only [u,s,Nat.add_zero,Nat.add_assoc] using res

end OMA.Weight257Frontier

end

section
/-
# Irrational Euler products on pure prime chains

Let p(0), p(1), ... be strictly increasing odd primes greater than two with
p(n+1)+1 = 2^t(n) p(n) and t(n)>0. Their product of 1+1/p(n) converges
to an irrational real. The exponents need not themselves be odd.

For every positive block length k, from any prime q on the sequence the
k-block of exponents modulo q-1 changes within q blocks, since a repeated
affine map on the finite field returns to its initial residue. Any rational
Euler product limit would make a bounded sequence of integer remainders
determine the exponents by a finite deterministic rule. This would force
eventual periodicity and contradict the block result.
-/

/- A pure chain must change its power pattern modulo each initial prime. -/
namespace OMA.PrimeRayEuler
open Function

private def affineSteps (q : ℕ) (t : ℕ→ℕ) : ℕ→ZMod q→ZMod q
  | 0,x => x
  | i+1,x => 2^(t i)*affineSteps q t i x-1

/- A block of k exponent residues modulo q-1 cannot recur q consecutive
times starting from the prime q, even in a finite segment of a pure chain. -/
theorem varying_block (v t : ℕ→ℕ) (k : ℕ) (kp : 0 < k) (big : 2 < v 0)
    (prime : ∀i ≤ v 0*k,(v i).Prime) (rise : ∀i,0 < i → i ≤ v 0*k → v 0 < v i)
    (edge : ∀i < v 0*k,v (i+1)+1=2^(t i)*v i) :
    ∃b < v 0,∃i < k,t (b*k+i) % (v 0-1) ≠ t i % (v 0-1) := by
  let q:=v 0
  have qp : q.Prime:=prime 0 (Nat.zero_le _)
  let : Fact q.Prime := ⟨qp⟩
  have two : (2:ZMod q)≠0:=by
    intro zero
    have div : q∣2:=(ZMod.natCast_eq_zero_iff 2 q).mp zero
    exact (Nat.not_le_of_lt big) (Nat.le_of_dvd (by decide) div)
  have fermat : (2:ZMod q)^(q-1)=1:=by
    simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one (2:ZMod q) two
  have initial : (v 0 : ZMod q)=0:=(ZMod.natCast_eq_zero_iff (v 0) q).mpr (dvd_refl _)
  let F:=affineSteps q t k
  have inj (n : ℕ) : Injective (affineSteps q t n):=by
    induction n with
    | zero=>exact injective_id
    | succ n ih=>
      intro x y eq
      change 2^(t n)*affineSteps q t n x-1=2^(t n)*affineSteps q t n y-1 at eq
      exact ih (mul_left_cancel₀ (pow_ne_zero _ two) (sub_left_inj.mp eq))
  by_contra! same
  have block (b : ℕ) (hb : b < q) (i : ℕ) (hi : i≤k) :
      (v (b*k+i):ZMod q)=affineSteps q t i (v (b*k)):=by
    induction i with
    | zero=>simp [affineSteps]
    | succ i ih=>
      have ik : i < k:=by omega
      have within : b*k+i < q*k:=by
        calc _ < b*k+k:=Nat.add_lt_add_left ik _
             _ = (b+1)*k:=by rw [Nat.add_mul,one_mul]
             _ ≤ _:=Nat.mul_le_mul_right _ hb
      have val:=congrArg (fun z : ℕ=>(z:ZMod q)) (edge _ within)
      push_cast at val
      have changePow : (2:ZMod q)^(t (b*k+i))=2^(t i):=
        pow_eq_pow_of_modEq (same b hb i ik) fermat
      change ((v (b*k+i+1)):ZMod q)=2^(t i)*affineSteps q t i (v (b*k))-1
      rw [changePow,ih ik.le] at val
      linear_combination val
  have blocks (b : ℕ) (hb : b < q) : (v ((b+1)*k) : ZMod q)=F (v (b*k)):=by
    simpa only [Nat.add_mul,one_mul,F] using block b hb k le_rfl
  have orbit (b : ℕ) (hb : b ≤ q) : (v (b*k):ZMod q)=F^[b] 0:=by
    induction b with
    | zero=>simpa only [Nat.zero_mul,iterate_zero_apply] using initial
    | succ b ih=>
      rw [blocks b (by omega),ih (by omega),iterate_succ_apply']
  let h:=minimalPeriod F 0
  have pos : 0<h:=minimalPeriod_pos_of_mem_periodicPts ((inj k).mem_periodicPts 0)
  have top : h ≤ q:=by
    simpa only [ZMod.card] using (minimalPeriod_le_card (f:=F) (x:=(0:ZMod q)))
  have hit : (v (h*k):ZMod q)=0:=(orbit h top).trans (iterate_minimalPeriod (f:=F) (x:=0))
  have dvd : q∣v (h*k):=(ZMod.natCast_eq_zero_iff _ _).mp hit
  have hk:=Nat.mul_le_mul_right k top
  have equal := (Nat.prime_dvd_prime_iff_eq qp (prime (h*k) hk)).mp dvd
  exact (rise _ (Nat.mul_pos pos kp) hk).ne equal

/- At each vertex and for every proposed block length, a residue already
differs before the first q blocks end. -/
theorem ray_varies {v t : ℕ→ℕ} (big : ∀i,2 < v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (edge : ∀i,v (i+1)+1=2^(t i)*v i) (N k : ℕ) (hk : 0 < k) :
    ∃b < v N,∃i < k,t (N+b*k+i) % (v N-1) ≠ t (N+i) % (v N-1) :=by
  let u (i : ℕ):=v (N+i)
  let s (i : ℕ):=t (N+i)
  have res:=varying_block u s k hk (by simpa only [u,Nat.add_zero] using big N)
    (fun i _=>prime _) (fun i hi _=>by
      apply asc
      omega
    ) (fun i _=>edge (N+i))
  simpa only [u,s,Nat.add_zero,Nat.add_assoc] using res

end OMA.PrimeRayEuler

/- A rational value cannot belong to all nested intervals cut out by a pure prime ray. -/
namespace OMA.PrimeRayEuler
open Function

def rayScale (t : ℕ→ℕ) : ℕ→ℕ
  | 0=>1
  | n+1=>2^(t n)*rayScale t n

theorem rayScale_pos (t : ℕ→ℕ) (n : ℕ) : 0<rayScale t n:=by
  induction n with
  | zero=>exact Nat.zero_lt_one
  | succ n ih=>exact Nat.mul_pos (by positivity) ih

private theorem window_unique {u v c B : ℕ} (lu : B<2^u*c) (uu : 2^u*c≤2*B)
    (lv : B<2^v*c) (uv : 2^v*c≤2*B) : u=v:=by
  have no {s d : ℕ} (lo : B<2^s*c) (up : 2^d*c≤2*B) : ¬s<d:=by
    intro lt
    have powers:=Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide : 0<2) (show s+1≤d from lt))
    rw [pow_succ] at powers
    have same : (2^s*2)*c=2*(2^s*c):=by ring
    omega
  exact Nat.le_antisymm (Nat.le_of_not_gt (no lv uu)) (Nat.le_of_not_gt (no lu uv))

/- For every rational A/B, some dyadic interval of a strictly increasing
prime chain misses A/B. The endpoints are (v n - 1)/rayScale t n and
v n/rayScale t n, with the latter excluded. -/
theorem ray_rational_gap {v t : ℕ→ℕ} (big : ∀i,2<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (edge : ∀i,v (i+1)+1=2^(t i)*v i) (A B : ℕ) :
    ∃n,B*v n≤A*rayScale t n ∨ A*rayScale t n+B<B*v n:=by
  by_contra! all
  let r (n : ℕ):=B*v n-A*rayScale t n
  have inside (n : ℕ) : 0<r n ∧ r n≤B:=by
    have w:=all n
    dsimp [r]
    omega
  have restore (n : ℕ) : A*rayScale t n+r n=B*v n:=by
    have w:=all n
    dsimp [r]
    omega
  have resStep (n : ℕ) : r (n+1)+B=2^(t n)*r n:=by
    have eq : B*v (n+1)+B=2^(t n)*(B*v n):=by
      calc _=B*(v (n+1)+1):=by ring
           _=B*(2^(t n)*v n):=by rw [edge]
           _=_:=by ring
    have prev:=congrArg (fun z=>2^(t n)*z) (restore n)
    rw [Nat.mul_add] at prev
    have cur:=restore (n+1)
    have fac : A*rayScale t (n+1)=2^(t n)*(A*rayScale t n):=by
      simp only [rayScale];ring
    omega
  have deterministic {i j : ℕ} (same : r i=r j) : t i=t j ∧ r (i+1)=r (j+1):=by
    have w (n : ℕ) : B<2^(t n)*r n ∧ 2^(t n)*r n≤2*B:=by
      rw [←resStep]
      have:=inside (n+1)
      omega
    have wi:=w i
    rw [same] at wi
    have equal:=window_unique wi.1 wi.2 (w j).1 (w j).2
    exact ⟨equal,by have one:=resStep i;rw [equal,same,←resStep] at one;omega⟩
  let state (i : ℕ) : Fin (B+1):=⟨r i,Nat.lt_succ_of_le (inside i).2⟩
  obtain ⟨m,n,same,ne⟩ : ∃m n,state m=state n ∧ m≠n:=by
    simpa only [Injective,not_forall,exists_prop] using not_injective_infinite_finite state
  have eq : r m=r n:=congrArg Fin.val same
  have hit : ∃N k:ℕ,0<k ∧ r (N+k)=r N:=by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact ⟨m,n-m,by omega,by rw [show m+(n-m)=n by omega,eq]⟩
    · exact ⟨n,m-n,by omega,by rw [show n+(m-n)=m by omega,eq]⟩
  obtain ⟨N,k,kpos,matchR⟩:=hit
  have run (i : ℕ) : r (N+k+i)=r (N+i):=by
    induction i with
    | zero=>exact matchR
    | succ i ih=>exact (deterministic ih).2
  have period (i : ℕ) : t (N+k+i)=t (N+i):=(deterministic (run i)).1
  have block (b i : ℕ) : t (N+b*k+i)=t (N+i):=by
    induction b with
    | zero=>simp
    | succ b ih=>
      have s : N+(b+1)*k+i=N+k+(b*k+i):=by ring
      rw [s,period]
      simpa only [Nat.add_assoc] using ih
  obtain ⟨b,_,i,_,different⟩:=ray_varies big prime asc edge N k kpos
  exact different (by rw [block])

end OMA.PrimeRayEuler

/- The Euler product along a strictly increasing pure chain of primes has an irrational limit. -/
namespace OMA.PrimeRayEuler
open Filter Finset
open scoped Topology

noncomputable def scaledHead (v t : ℕ→ℕ) (n : ℕ) : ℝ := (v n : ℝ)/rayScale t n

private noncomputable def scaledFloor (v t : ℕ→ℕ) (n : ℕ) : ℝ := ((v n : ℝ)-1)/rayScale t n

private theorem scale_mono {v t : ℕ→ℕ} (positive : ∀i,0<t i)
    (edge : ∀i,v (i+1)+1=2^(t i)*v i) :
    (∀n,scaledHead v t (n+1)<scaledHead v t n) ∧ Monotone (scaledFloor v t) := by
  have all (n : ℕ) : scaledHead v t (n+1)<scaledHead v t n ∧
      scaledFloor v t n ≤ scaledFloor v t (n+1):=by
    have realEdge : (v (n+1):ℝ)+1=2^(t n)*(v n):=by exact_mod_cast edge n
    have sc : (0:ℝ)<(rayScale t n):=by exact_mod_cast rayScale_pos t n
    have powpos : (0:ℝ)<2^(t n):=by positivity
    have two : (2:ℝ)≤2^(t n):=by
      exact_mod_cast (show 2≤2^(t n) by simpa only [pow_one] using
        (Nat.pow_le_pow_right (by decide : 0<2) (positive n)))
    have next : ((rayScale t (n+1):ℕ):ℝ)=2^(t n)*(rayScale t n):=by simp [rayScale]
    constructor
    · unfold scaledHead
      rw [next,div_lt_div_iff₀ (mul_pos powpos sc) sc]
      nlinarith only [congrArg (fun z=>z*(rayScale t n:ℝ)) realEdge,sc]
    · unfold scaledFloor
      rw [next,div_le_div_iff₀ sc (mul_pos powpos sc)]
      have term:=mul_le_mul_of_nonneg_right two sc.le
      nlinarith only [congrArg (fun z=>z*(rayScale t n:ℝ)) realEdge,term]
  exact ⟨fun n=>(all n).1,monotone_nat_of_le_succ (fun n=>(all n).2)⟩

/- No positive-denominator rational is the limit of the normalized heads. -/
theorem scaled_head_not_rational {v t : ℕ→ℕ} (big : ∀i,2<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (positive : ∀i,0<t i) (edge : ∀i,v (i+1)+1=2^(t i)*v i)
    (A B : ℕ) (pb : 0<B) :
    ¬Tendsto (scaledHead v t) atTop (𝓝 ((A:ℝ)/(B:ℝ))) := by
  intro limit
  obtain ⟨dec,lowMono⟩:=scale_mono positive edge
  have anti:=(strictAnti_nat_of_succ_lt dec).antitone
  obtain ⟨n,miss⟩:=ray_rational_gap big prime asc edge A B
  have bp : (0:ℝ)<B:=by exact_mod_cast pb
  have sp : (0:ℝ)<rayScale t n:=by exact_mod_cast rayScale_pos t n
  rcases miss with bad|bad
  · have div : (A:ℝ)/B<scaledHead v t n:=
      (le_of_tendsto limit ((eventually_ge_atTop (n+1)).mono fun k hk=>anti hk)).trans_lt (dec n)
    have inequality:= (div_lt_div_iff₀ bp sp).mp div
    have bound : (B:ℝ)*v n≤A*(rayScale t n):=by exact_mod_cast bad
    linarith
  · have div : scaledFloor v t n≤(A:ℝ)/B:=by
      apply ge_of_tendsto limit
      filter_upwards [eventually_ge_atTop n] with k hk
      apply (lowMono hk).trans
      unfold scaledHead scaledFloor
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    have inequality:=(div_le_div_iff₀ sp bp).mp div
    have bound : (A:ℝ)*rayScale t n+B<B*v n:=by exact_mod_cast bad
    nlinarith

noncomputable def primeRayProduct (v : ℕ→ℕ) (n : ℕ) : ℝ :=
  ∏i∈range (n+1), (1+1/(v i:ℝ))

theorem ray_product_telescopes {v t : ℕ→ℕ} (bp : ∀i,0<v i)
    (edge : ∀i,v (i+1)+1=2^(t i)*v i) (n : ℕ) :
    primeRayProduct v n=((v 0:ℝ)+1)*rayScale t n/(v n:ℝ):=by
  have nz (i : ℕ) : (v i:ℝ)≠0:=by exact_mod_cast (bp i).ne'
  induction n with
  | zero=>
    simp only [primeRayProduct,Nat.zero_add,Finset.prod_range_succ,Finset.prod_range_zero,one_mul,rayScale,Nat.cast_one,mul_one]
    field_simp [nz 0]
  | succ n ih=>
    have step : primeRayProduct v (n+1)=primeRayProduct v n*(1+1/(v (n+1):ℝ)):=
      prod_range_succ _ _
    have rel : (v (n+1):ℝ)+1=2^(t n)*(v n):=by exact_mod_cast edge n
    rw [step,ih,rayScale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp [nz n,nz (n+1)]
    linear_combination (rayScale t n:ℝ)*rel

/- This Euler product cannot converge to any positive rational A/B. -/
theorem ray_euler_not_rational {v t : ℕ→ℕ} (big : ∀i,2<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (positive : ∀i,0<t i) (edge : ∀i,v (i+1)+1=2^(t i)*v i)
    (A B : ℕ) (ap : 0<A) (bp : 0<B) :
    ¬Tendsto (primeRayProduct v) atTop (𝓝 ((A:ℝ)/(B:ℝ))) := by
  intro limit
  have aa : (A:ℝ)≠0:=by exact_mod_cast ap.ne'
  have bb : (B:ℝ)≠0:=by exact_mod_cast bp.ne'
  have ratio : (A:ℝ)/(B:ℝ)≠0:=div_ne_zero aa bb
  have joined:= (tendsto_const_nhds (x:=((v 0:ℝ)+1))).div limit ratio
  have scale (n : ℕ) : ((v 0:ℝ)+1)/primeRayProduct v n=scaledHead v t n:=by
    have vp : ∀i,0<v i:=fun i=>by have:=big i;omega
    have nz (i : ℕ) : (v i:ℝ)≠0:=by exact_mod_cast (vp i).ne'
    have z : (rayScale t n:ℝ)≠0:=by exact_mod_cast (rayScale_pos t n).ne'
    rw [ray_product_telescopes vp edge n,scaledHead]
    field_simp [nz n,z,show (v 0:ℝ)+1≠0 by positivity]
  have rat : ((v 0:ℝ)+1)/((A:ℝ)/(B:ℝ))=((((v 0+1)*B:ℕ):ℝ)/(A:ℝ)):=by
    push_cast
    field_simp
  apply scaled_head_not_rational big prime asc positive edge ((v 0+1)*B) A ap
  have funs : (fun _ : ℕ=>(v 0:ℝ)+1)/primeRayProduct v=scaledHead v t:=funext scale
  rwa [funs,rat] at joined

/- The finite partial products along a pure prime ray converge to an irrational real. -/
theorem ray_euler_irrational {v t : ℕ→ℕ} (big : ∀i,2<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (positive : ∀i,0<t i) (edge : ∀i,v (i+1)+1=2^(t i)*v i) :
    ∃x:ℝ,Irrational x ∧ Tendsto (primeRayProduct v) atTop (𝓝 x):=by
  obtain ⟨dec,lowMono⟩:=scale_mono positive edge
  have near (n : ℕ) : ((v 0:ℝ)-1) ≤ scaledHead v t n:=by
    have start : scaledFloor v t 0=(v 0:ℝ)-1:=by simp [scaledFloor,rayScale]
    rw [←start]
    apply (lowMono (Nat.zero_le n)).trans
    unfold scaledHead scaledFloor
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  let y:=⨅n,scaledHead v t n
  have bounded : BddBelow (Set.range (scaledHead v t)):=by
    refine ⟨(v 0:ℝ)-1,?_⟩
    rintro _ ⟨n,rfl⟩
    exact near n
  have conv : Tendsto (scaledHead v t) atTop (𝓝 y):=
    tendsto_atTop_ciInf (strictAnti_nat_of_succ_lt dec).antitone bounded
  have yn : (v 0:ℝ)-1≤y:=ge_of_tendsto conv (Filter.Eventually.of_forall near)
  have vp : ∀i,0<v i:=fun i=>by have:=big i;omega
  have b0 : (2:ℝ)<v 0:=by exact_mod_cast big 0
  have ypos : 0<y:=by linarith
  let x:=((v 0:ℝ)+1)/y
  have xpos : 0<x:=div_pos (by linarith) ypos
  have joined:=(tendsto_const_nhds (x:=((v 0:ℝ)+1))).div conv ypos.ne'
  have funcs : (fun _ : ℕ=>(v 0:ℝ)+1)/scaledHead v t=primeRayProduct v:=by
    ext n
    change ((v 0:ℝ)+1)/scaledHead v t n=primeRayProduct v n
    rw [ray_product_telescopes vp edge n,scaledHead]
    field_simp [show (v n:ℝ)≠0 by exact_mod_cast (vp n).ne',
      show (rayScale t n:ℝ)≠0 by exact_mod_cast (rayScale_pos t n).ne']
  have limit : Tendsto (primeRayProduct v) atTop (𝓝 x):=funcs ▸ joined
  refine ⟨x,?_,limit⟩
  rintro ⟨q,hq⟩
  have qpos : 0<q:=by exact_mod_cast (show (0:ℝ)<q by rw [hq];exact xpos)
  have numpos := Rat.num_pos.mpr qpos
  have same : (q.num.toNat:ℤ)=q.num:=Int.toNat_of_nonneg numpos.le
  have poss : 0<q.num.toNat:=by omega
  have realnum : (q.num.toNat:ℝ)=(q.num:ℝ):=by exact_mod_cast same
  have rat : x=(q.num.toNat:ℝ)/q.den:=by rw [←hq,Rat.cast_def,realnum]
  exact ray_euler_not_rational big prime asc positive edge _ _ poss q.den_pos (rat ▸ limit)

end OMA.PrimeRayEuler

end

section
/-
# Two disjoint pure prime rays or infinitely many jointly realized Mersenne primes

For an unbounded family of solutions with one fixed 991 companion, local
agreement yields an infinite limiting prime support. Its Euler product equals
the exact rational value fixed by the companion. A single pure prime ray has
irrational Euler product, so removing any such ray still leaves infinitely
many primes. If the limiting support contains only finitely many Mersenne
primes, the successor valuation and uniqueness rules give a second, disjoint ray.
Every finite pair of initial segments occurs together at arbitrarily large exponents.
The theorem covers arbitrary additional predicates on the witnesses.

The last corollary bounds a uniformly for every fixed V and cutoff H whenever
the increasing sequence of binary primes above H forms just one pure chain.
-/

/- Any locally recurring infinite support has the exact rational mass of its fixed companion. -/
namespace OMA.Weight257Frontier
open Finset Filter OMA.Weight257Large OMA.QIndex
open scoped Topology

set_option maxHeartbeats 2200000 in
noncomputable def limitCut (L : Set ℕ) (H : ℕ) : Finset ℕ:=by
  classical
  exact (range H).filter (fun p=>p∈L)

set_option maxHeartbeats 2200000 in
theorem mem_limitCut {L : Set ℕ} {H p : ℕ} :
    p∈limitCut L H ↔ p<H ∧ p∈L :=by classical simp [limitCut]

set_option maxHeartbeats 2200000 in
noncomputable def limitMass (L : Set ℕ) (H : ℕ) : ℝ := (mass (limitCut L H):ℝ)

set_option maxHeartbeats 2200000 in
def shift991 (V : Finset ℕ) : ℕ :=
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  (257^j).log2+(26-L)

set_option maxHeartbeats 2200000 in
private theorem prefix_near (V : Finset ℕ) (eps : ℝ) (ep : 0<eps) :
    ∃H0,∀H≥H0,∀a U,Source991 V a U →
    (((2:ℝ)^a+1)*2^(shift991 V)*(mass (U.filter (fun r=>r<H)):ℝ)≤(2:ℝ)^a*(ledger991 V)) ∧
    (2:ℝ)^a*(ledger991 V)≤(1+eps)*((2^a+1)*2^(shift991 V)*(mass (U.filter (fun r=>r<H)):ℝ)) :=by
  obtain ⟨H0,bound⟩:=registered_prefix V eps ep
  refine ⟨H0,?_⟩
  intro H h a U w
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20⟩:=w
  exact (bound H h a U a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20).2

set_option maxHeartbeats 2200000 in
private theorem agreement_cut {S : Finset ℕ} {L : Set ℕ} {H : ℕ}
    (agree : ∀r<H,(r∈S ↔ r∈L)) : S.filter (fun r=>r<H)=limitCut L H :=by
  ext r
  simp only [mem_filter,mem_limitCut]
  by_cases hr:r<H
  · simp only [hr,and_true,true_and,agree r hr]
  · simp [hr]

set_option maxHeartbeats 2200000 in
theorem limit_mass_converges {V : Finset ℕ} {a : ℕ→ℕ} {S : ℕ→Finset ℕ} {L : Set ℕ}
    (large : ∀n,n≤a n) (actual : ∀n,Source991 V (a n) (S n))
    (recur : ∀H N:ℕ,∃n≥N,∀r<H,(r∈S n↔r∈L)) :
    Tendsto (limitMass L) atTop (𝓝 ((ledger991 V:ℝ)/(2:ℝ)^(shift991 V))) :=by
  let G:ℝ:=ledger991 V
  let D:ℝ:=(2:ℝ)^(shift991 V)
  have dp : 0<D:=by dsimp [D];positivity
  have gp : 0<G:=by dsimp only [G];exact_mod_cast (source_fields (actual 0)).2.2.1
  have intervals (eps : ℝ) (ep : 0<eps) : ∃H0,∀H≥H0,
      D*limitMass L H≤G ∧ G≤(1+eps)*(D*limitMass L H):=by
    obtain ⟨H0,valid⟩:=prefix_near V eps ep
    refine ⟨H0,?_⟩
    intro H hH
    let x:=D*limitMass L H
    have xp : 0≤x:=by
      have pos : (0:ℚ) ≤ mass (limitCut L H):=Finset.prod_nonneg fun p _=>by positivity
      exact mul_nonneg dp.le (by unfold limitMass;exact_mod_cast pos)
    have window (N : ℕ) : ∃z:ℕ,(N:ℝ)≤(2:ℝ)^z ∧
        ((2:ℝ)^z+1)*x≤2^z*G ∧ 2^z*G≤(1+eps)*((2^z+1)*x):=by
      obtain ⟨n,hn,agree⟩:=recur H N
      have p:=valid H hH (a n) (S n) (actual n)
      rw [agreement_cut agree] at p
      refine ⟨a n,?_,?_⟩
      · exact_mod_cast hn.trans ((large n).trans (a n).lt_two_pow_self.le)
      · simpa only [x,D,G,limitMass,mul_assoc] using p
    constructor
    · obtain ⟨z,_,le,_⟩:=window 0
      by_contra! tooBig
      have powPos : (0:ℝ)<2^z:=by positivity
      have impossible:=mul_lt_mul_of_pos_left tooBig powPos
      change G<x at tooBig
      nlinarith only [impossible,le,xp]
    · by_contra! short
      change (1+eps)*x<G at short
      have diff : 0<G-(1+eps)*x:=sub_pos.mpr short
      obtain ⟨N,hN⟩:=exists_nat_gt ((1+eps)*x/(G-(1+eps)*x))
      obtain ⟨z,cap,_,bound⟩:=window N
      have enough := (div_lt_iff₀ diff).mp (hN.trans_le cap)
      nlinarith only [enough,bound]
  apply Metric.tendsto_atTop.mpr
  intro delta positive
  let eps:=delta/(G/D+1)
  have rpos:=div_pos gp dp
  have ep : 0<eps:=div_pos positive (by linarith)
  obtain ⟨H0,restrict⟩:=intervals eps ep
  refine ⟨H0,?_⟩
  intro H hh
  obtain ⟨lb,ub⟩:=restrict H hh
  have mx : limitMass L H≤G/D:=(le_div_iff₀ dp).mpr (by simpa only [mul_comm] using lb)
  have distId : dist (limitMass L H) (G/D)=G/D-limitMass L H:=by
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr mx)];ring
  change dist (limitMass L H) (G/D)<delta
  rw [distId]
  have rp : 0<G/D+1:=by linarith
  have val : eps*(G/D+1)=delta:=div_mul_cancel₀ _ rp.ne'
  have left : G/D≤(1+eps)*limitMass L H:=(div_le_iff₀ dp).mpr (by nlinarith only [ub])
  have upper := mul_le_mul_of_nonneg_left mx ep.le
  nlinarith only [left,upper,val,ep]

end OMA.Weight257Frontier

/- In a rational limiting forest, the complement of each pure infinite prime ray is infinite. -/
namespace OMA.Weight257Frontier
open Finset Filter OMA.QIndex OMA.PrimeRayEuler
open scoped Topology

set_option maxHeartbeats 2200000 in
theorem remainder_infinite {V : Finset ℕ} {L : Set ℕ} {v t : ℕ→ℕ}
    (conv : Tendsto (limitMass L) atTop (𝓝 ((ledger991 V:ℝ)/(2:ℝ)^(shift991 V))))
    (into : ∀i,v i∈L) (big : ∀i,2<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (positive : ∀i,0<t i) (edge : ∀i,v (i+1)+1=2^(t i)*v i) :
    (L\Set.range v).Infinite:=by
  classical
  intro finite
  let F:=finite.toFinset
  have mf (p : ℕ) : p∈F ↔ p∈L ∧ p∉Set.range v:=finite.mem_toFinset
  let W (n : ℕ):=(range (n+1)).image v
  have dis (n : ℕ) : Disjoint F (W n):=by
    apply disjoint_left.mpr
    intro p fp wp
    obtain ⟨i,_,rfl⟩:=mem_image.mp wp
    exact (mf _ |>.mp fp).2 ⟨i,rfl⟩
  have finCut {n : ℕ} (large : F.sup id≤n) : limitCut L (v n+1)=F∪W n:=by
    ext p
    rw [mem_limitCut,mem_union]
    constructor
    · rintro ⟨pb,pl⟩
      by_cases hit : p∈Set.range v
      · obtain ⟨i,rfl⟩:=hit
        have le : i≤n:=asc.le_iff_le.mp (Nat.le_of_lt_succ pb)
        exact Or.inr (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
      · exact Or.inl ((mf _).mpr ⟨pl,hit⟩)
    · rintro (fp|wp)
      · have hp : p≤F.sup id:=Finset.le_sup (f:=id) fp
        have vn : n≤v n:=asc.id_le n
        exact ⟨by omega,((mf _).mp fp).1⟩
      · obtain ⟨i,hi,rfl⟩:=mem_image.mp wp
        have low : i≤n:=Nat.le_of_lt_succ (mem_range.mp hi)
        exact ⟨Nat.lt_succ_of_le (asc.monotone low),into i⟩
  have img (n : ℕ) : (mass (W n):ℝ)=primeRayProduct v n:=by
    unfold mass primeRayProduct W
    rw [Finset.prod_image (fun _ _ _ _ eq=>asc.injective eq)]
    push_cast
    rfl
  have agree : (fun n=>limitMass L (v n+1))=ᶠ[atTop] (fun n=>(mass F:ℝ)*primeRayProduct v n):=by
    filter_upwards [eventually_ge_atTop (F.sup id)] with n hn
    rw [limitMass,finCut hn,←img]
    norm_cast
    exact prod_union (dis n)
  have climbs : Tendsto (fun n=>v n+1) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    have grow : n≤v n:=asc.id_le n
    omega
  have exactMass:= (conv.comp climbs).congr' agree
  obtain ⟨x,irr,prodlim⟩:=ray_euler_irrational big prime asc positive edge
  have joint:= (tendsto_const_nhds (x:=(mass F:ℝ))).mul prodlim
  have same: (mass F:ℝ)*x=(ledger991 V:ℝ)/(2:ℝ)^(shift991 V):=
    tendsto_nhds_unique joint exactMass
  have mz : (mass F:ℝ)≠0:=by
    have pos : (0:ℚ) < mass F:=Finset.prod_pos fun p _=>by positivity
    exact_mod_cast pos.ne'
  apply irr
  refine ⟨(ledger991 V:ℚ)/2^(shift991 V)/mass F,?_⟩
  simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
  exact (div_eq_iff mz).mpr (by simpa only [mul_comm] using same.symm)

end OMA.Weight257Frontier

/- An infinite rational forest with finitely many pure endpoints contains two disjoint infinite rays. -/
namespace OMA.Weight257Frontier
open Finset Filter
open scoped Topology

set_option maxHeartbeats 2000000 in
def risingPure (L : Set ℕ) (v : ℕ→ℕ) : Prop :=
  ∀i,v i∈L ∧ v i<v (i+1) ∧ ∃t:ℕ,Odd t ∧ v (i+1)+1=2^t*v i

set_option maxHeartbeats 2000000 in
private theorem positive_odd_power {x y t : ℕ} (hx : x%3=1) (hy : y%3=1)
    (edge : x+1=2^t*y) : Odd t:=by
  rcases Nat.even_or_odd t with ⟨r,tr⟩|ot
  · have evenExp : t=2*r:=by omega
    have power : (2:ℕ)^t ≡ 1 [MOD 3]:=by
      rw [evenExp,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow r
    have y1 : y ≡ 1 [MOD 3]:=hy
    have val : (2^t*y)%3=1:=by simpa only [Nat.ModEq,one_mul] using power.mul y1
    omega
  · exact ot

set_option maxHeartbeats 2000000 in
theorem two_rays_in_limit {V : Finset ℕ} {L : Set ℕ} (inf : L.Infinite)
    (admiss : ∀p∈L,2<p ∧ p.Prime ∧ p%3=1) (ends : {p∈L | pureChild p∉L}.Finite)
    (unique : ∀p∈L,∀q∈L,pureChild p∈L → pureChild p=pureChild q → p=q)
    (conv : Tendsto (limitMass L) atTop (𝓝 ((ledger991 V:ℝ)/(2:ℝ)^(shift991 V)))) :
    ∃v w : ℕ→ℕ,Disjoint (Set.range v) (Set.range w) ∧ risingPure L v ∧ risingPure L w:=by
  have down {p : ℕ} (hc : pureChild p∈L) : pureChild p<p:=
    (pureChild_active (by have h:=(admiss _ hc).1;omega)).1
  have law {v : ℕ→ℕ} (mem : ∀i,v i∈L)
      (edges : ∀i,v i<v (i+1) ∧ pureChild (v (i+1))=v i) : risingPure L v:=by
    intro i
    obtain ⟨rise,child⟩:=edges i
    have nz : pureChild (v (i+1))≠0:=by have lo:=(admiss _ (mem i)).1;omega
    have step:=(pureChild_active nz).2
    rw [child] at step
    exact ⟨mem i,rise,_,positive_odd_power (admiss _ (mem (i+1))).2.2 (admiss _ (mem i)).2.2 step,step⟩
  obtain ⟨v,mv,edges⟩:=ray_of_finite_ends inf ends (fun _ _ h=>down h) unique
  have vr:=law mv edges
  choose t todd step using fun i=>(vr i).2.2
  have positive (i : ℕ) : 0<t i:=by obtain ⟨z,h⟩:=todd i;omega
  let K:=L\Set.range v
  have many : K.Infinite:=remainder_infinite conv mv (fun i=>(admiss _ (mv i)).1)
    (fun i=>(admiss _ (mv i)).2.1) (strictMono_nat_of_lt_succ (fun i=>(edges i).1)) positive step
  have newEnds : {p∈K | pureChild p∉K}.Finite:=by
    apply ends.subset
    rintro p ⟨hp,bad⟩
    refine ⟨hp.1,?_⟩
    intro hc
    by_cases hit:pureChild p∈Set.range v
    · obtain ⟨i,eq⟩:=hit
      have same := unique p hp.1 (v (i+1)) (mv _) hc (eq.symm.trans (edges i).2.symm)
      exact hp.2 ⟨i+1,same.symm⟩
    · exact bad ⟨hc,hit⟩
  obtain ⟨w,mw,links⟩:=ray_of_finite_ends many newEnds (fun _ _ h=>down h.1)
    (fun p hp q hq hc=>unique p hp.1 q hq.1 hc.1)
  refine ⟨v,w,?_,vr,law (fun i=>(mw i).1) links⟩
  apply Set.disjoint_left.mpr
  rintro p hv ⟨i,rfl⟩
  exact (mw i).2 hv

end OMA.Weight257Frontier

/- Both infinite alternatives consist of primes occurring together in actual fixed-companion witnesses. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large Filter

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 18000 in
theorem registered_two_disjoint_rays_for (V : Finset ℕ) (extra : ℕ→Finset ℕ→Prop)
    (unbounded : ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ extra a U) :
    (∃K : Set ℕ,K.Infinite ∧ (∀p∈K,p∈admissible991 V ∧ 2^(Nat.log 2 (p+1))=p+1) ∧
      ∀W : Finset ℕ,(W:Set ℕ)⊆K → ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ extra a U ∧ W⊆U) ∨
    ∃v w : ℕ→ℕ,Disjoint (Set.range v) (Set.range w) ∧
      risingPure (admissible991 V) v ∧ risingPure (admissible991 V) w ∧
      ∀k N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ extra a U ∧ ∀i≤k,v i∈U ∧ w i∈U :=by
  classical
  choose expo S large both using unbounded
  have actual (n : ℕ) := (both n).1
  have fields (n : ℕ):=source_fields (actual n)
  let A:=admissible991 V
  let G:=ledger991 V
  let B (H : ℕ):=endOfBand G (ordinarySet V H)
  have admiss (n r : ℕ) : r∈S n → r∈A:=(fields n).1 r
  have basic (r : ℕ) (hr : r∈A) : 0<r ∧ r%3=1:=by
    obtain ⟨_,low,prime,_,_,_,suc,_,_⟩:=hr
    have nd : ¬3∣r:=by
      intro dv
      have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp dv
      omega
    omega
  have primes (n r : ℕ) (hr : r∈S n) : r.Prime ∧ r≠2:=by
    have dat:=admiss n r hr
    exact ⟨dat.2.2.1,by have:=dat.2.1;omega⟩
  have occupied (H : ℕ) : ∀ᶠ n in atTop,∃r∈S n,H<r ∧ r<B H:=by
    filter_upwards [eventually_ge_atTop (4*scale G (ordinarySet V H))] with n high
    rcases (fields n).2.2.2.2.2 H with tooSmall|inBand
    · exact False.elim (tooSmall.not_ge (high.trans ((large n).trans (expo n).lt_two_pow_self.le)))
    · exact inBand
  obtain ⟨L,inf,recur⟩:=limit_support S B occupied
  have inside {p : ℕ} (hp : p∈L) : p∈A:=by
    obtain ⟨n,_,agree⟩:=recur (p+1) 0
    exact admiss n p ((agree p (by omega)).mpr hp)
  have witnessed (W : Finset ℕ) (sub : (W:Set ℕ)⊆L) (N : ℕ) :
      ∃a U,N≤a ∧ Source991 V a U ∧ extra a U ∧ W⊆U:=by
    obtain ⟨n,hn,agree⟩:=recur (W.sup id+1) N
    refine ⟨expo n,S n,hn.trans (large n),actual n,(both n).2,?_⟩
    intro p hp
    have low : p≤W.sup id:=Finset.le_sup (f:=id) hp
    exact (agree p (by omega)).mpr (sub hp)
  let K : Set ℕ:={p∈L | 2^(Nat.log 2 (p+1))=p+1}
  by_cases mi:K.Infinite
  · exact Or.inl ⟨K,mi,fun p hp=>⟨inside hp.1,hp.2⟩,fun W sub=>witnessed W (fun r hr=>(sub hr).1)⟩
  right
  have finiteK : K.Finite:=not_not.mp mi
  let M:=finiteK.toFinset
  let T (H : ℕ):=(range H).filter (fun p=>p∈L)
  have trunc (H : ℕ) : (∀p∈T H,p∈L) ∧ (∀p∈T H,p.Prime ∧ p≠2) ∧ (∀p∈T H,G.Coprime p) ∧
      ∃D i:ℕ,D*OMA.Weight257Large.M (T H)=2^i*G*P (T H):=by
    obtain ⟨n,_,agree⟩:=recur H 0
    have eq : (S n).filter (fun p=>p<H)=T H:=by
      ext p
      simp only [T,mem_filter,mem_range]
      by_cases low : p<H
      · simp only [low,and_true,true_and,agree p low]
      · simp [low]
    have sub : T H⊆S n:=eq ▸ filter_subset _ _
    obtain ⟨_,_,_,cop,⟨D,i,bal⟩,_⟩:=fields n
    obtain ⟨D',trim⟩:=trim_ordinary_source H (primes n) bal
    exact ⟨fun p hp=>(mem_filter.mp hp).2,fun p hp=>primes n p (sub hp),
      fun p hp=>cop p (sub hp),D',i,by simpa only [eq] using trim⟩
  have go : G.Coprime 2 := (fields 0).2.1
  have gp : 0<G := (fields 0).2.2.1
  have ecap (n : ℕ) : ((T n).filter (fun p=>pureChild p∉T n)).card
      ≤ 2*M.card+3*ArithmeticFunction.cardFactors G:=by
    obtain ⟨_,pr,cop,⟨D,i,bal⟩⟩:=trunc n
    have sub : mersennes (T n)⊆M:=by
      intro p h
      obtain ⟨mp,shape⟩:=mem_filter.mp h
      exact finiteK.mem_toFinset.mpr ⟨(trunc n).1 p mp,shape⟩
    exact (pure_end_bound go gp cop pr bal).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (card_le_card sub)) _)
  have unique (n : ℕ) : ∀p∈T n,∀q∈T n,pureChild p∈T n → pureChild p=pureChild q → p=q:=by
    obtain ⟨_,pr,cop,⟨D,i,bal⟩⟩:=trunc n
    exact pure_unique gp cop pr bal
  have endFinite : {p∈L | pureChild p∉L}.Finite:=by
    by_contra infinite
    obtain ⟨W,subset,size⟩:=(show {p∈L | pureChild p∉L}.Infinite from infinite).exists_subset_card_eq
      (2*M.card+3*ArithmeticFunction.cardFactors G+1)
    let H:=W.sup id+1
    have forced : W⊆(T H).filter (fun p=>pureChild p∉T H):=by
      intro p hp
      have low : p≤W.sup id:=Finset.le_sup (f:=id) hp
      have st:=subset hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le low),st.1⟩,
        fun hit=>st.2 (mem_filter.mp hit).2⟩
    have bound:=(card_le_card forced).trans (ecap H)
    omega
  have uniq : ∀p∈L,∀q∈L,pureChild p∈L → pureChild p=pureChild q → p=q:=by
    intro p hp q hq hc same
    let H:=p+q+1
    have mp : p∈T H:=mem_filter.mpr ⟨mem_range.mpr (by dsimp [H];omega),hp⟩
    have mq : q∈T H:=mem_filter.mpr ⟨mem_range.mpr (by dsimp [H];omega),hq⟩
    have ch:=pureChild_le p
    have mc : pureChild p∈T H:=mem_filter.mpr ⟨mem_range.mpr (by dsimp [H];omega),hc⟩
    exact unique H p mp q mq mc same
  have permitted (p : ℕ) (hp : p∈L) : 2<p ∧ p.Prime ∧ p%3=1:=by
    have w:=inside hp
    exact ⟨by have:=w.2.1;omega,w.2.2.1,(basic _ w).2⟩
  obtain ⟨v,w,disjoint,vr,wr⟩:=two_rays_in_limit inf permitted endFinite uniq (limit_mass_converges large actual recur)
  have lift {u : ℕ→ℕ} (uL : risingPure L u) : risingPure (admissible991 V) u:=
    fun i=>⟨inside (uL i).1,(uL i).2⟩
  refine ⟨v,w,disjoint,lift vr,lift wr,?_⟩
  intro k N
  let W:=(range (k+1)).image v ∪ (range (k+1)).image w
  have sub : (W:Set ℕ)⊆L:=by
    intro p hp
    rcases mem_union.mp hp with hv|hw
    · obtain ⟨i,_,rfl⟩:=mem_image.mp hv
      exact (vr i).1
    · obtain ⟨i,_,rfl⟩:=mem_image.mp hw
      exact (wr i).1
  obtain ⟨a,U,hn,act,more,su⟩:=witnessed W sub N
  refine ⟨a,U,hn,act,more,?_⟩
  intro i hi
  have mi : i∈range (k+1):=mem_range.mpr (by omega)
  exact ⟨su (mem_union_left _ (mem_image.mpr ⟨i,mi,rfl⟩)),su (mem_union_right _ (mem_image.mpr ⟨i,mi,rfl⟩))⟩

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 18000 in
theorem registered_two_disjoint_rays (V : Finset ℕ)
    (unbounded : ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U) :
    (∃K : Set ℕ,K.Infinite ∧ (∀p∈K,p∈admissible991 V ∧ 2^(Nat.log 2 (p+1))=p+1) ∧
      ∀W : Finset ℕ,(W:Set ℕ)⊆K → ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ W⊆U) ∨
    ∃v w : ℕ→ℕ,Disjoint (Set.range v) (Set.range w) ∧
      risingPure (admissible991 V) v ∧ risingPure (admissible991 V) w ∧
      ∀k N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ ∀i≤k,v i∈U ∧ w i∈U :=by
  have src : ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ True:=by
    intro N
    obtain ⟨a,U,hn,hw⟩:=unbounded N
    exact ⟨a,U,hn,hw,trivial⟩
  simpa only [true_and] using registered_two_disjoint_rays_for V (fun _ _=>True) src

end OMA.Weight257Frontier

/- A uniform exponent bound when the primes above a prescribed cutoff form just one pure chain. -/
namespace OMA.Weight257Frontier
open Finset

/- The increasing enumeration of the primes of U above H satisfies the pure
dyadic successor equality on each consecutive pair. The empty tail is allowed. -/
set_option maxHeartbeats 2000000 in
def OnePureTail (U : Finset ℕ) (H : ℕ) : Prop :=
  ∃n:ℕ,∃v:ℕ→ℕ,StrictMono v ∧ U.filter (fun p=>H<p)=(range n).image v ∧
    ∀i,i+1<n → ∃t:ℕ,v (i+1)+1=2^t*v i

set_option maxHeartbeats 2000000 in
private theorem no_mersenne_pair {U : Finset ℕ} {H p q : ℕ} (tail : OnePureTail U H)
    (pr : ∀r∈U,r.Prime ∧ r≠2) (pm : p∈U) (qm : q∈U) (hp : H<p) (hq : H<q)
    (ps : 2^(Nat.log 2 (p+1))=p+1) (qs : 2^(Nat.log 2 (q+1))=q+1) : p=q:=by
  obtain ⟨n,v,_,enumer,edges⟩:=tail
  have unique (x : ℕ) (mem : x∈U) (large : H<x) (shape : 2^(Nat.log 2 (x+1))=x+1) : x=v 0:=by
    have inImg:=enumer ▸ (mem_filter.mpr ⟨mem,large⟩ : x∈U.filter (fun r=>H<r))
    obtain ⟨i,ii,rfl⟩:=mem_image.mp inImg
    cases i with
    | zero=>rfl
    | succ i=>
      obtain ⟨t,line⟩:=edges i (mem_range.mp ii)
      have old : v i∈U:=by
        have s : v i∈(range n).image v:=mem_image.mpr ⟨i,mem_range.mpr (by have:=mem_range.mp ii;omega),rfl⟩
        exact (mem_filter.mp (enumer.symm ▸ s)).1
      have dv : v i∣2^(Nat.log 2 (v (i+1)+1)):=shape.symm ▸ line ▸ dvd_mul_left _ _
      have d2:=(pr _ old).1.dvd_of_dvd_pow dv
      exact False.elim ((pr _ old).2 ((Nat.prime_dvd_prime_iff_eq (pr _ old).1 Nat.prime_two).mp d2))
  exact (unique p pm hp ps).trans (unique q qm hq qs).symm

set_option maxHeartbeats 2000000 in
private theorem no_crossing {U : Finset ℕ} {H x y z t : ℕ} (tail : OnePureTail U H)
    (pr : ∀r∈U,r.Prime ∧ r≠2) (xm : x∈U) (ym : y∈U) (zm : z∈U)
    (hx : H<x) (xy : x<y) (yz : y<z) (line : z+1=2^t*x) : False:=by
  obtain ⟨n,v,asc,enumer,edges⟩:=tail
  have location (p : ℕ) (hp : p∈U) (lp : H<p) : ∃i<n,v i=p:=by
    obtain ⟨i,hi,eq⟩:=mem_image.mp (enumer ▸ (mem_filter.mpr ⟨hp,lp⟩ : p∈U.filter (fun r=>H<r)))
    exact ⟨i,mem_range.mp hi,eq⟩
  obtain ⟨i,ii,ex⟩:=location x xm hx
  obtain ⟨j,jj,ey⟩:=location y ym (by omega)
  obtain ⟨k,kk,ez⟩:=location z zm (by omega)
  have ij : i<j:=asc.lt_iff_lt.mp (by rwa [ex,ey])
  have jk : j<k:=asc.lt_iff_lt.mp (by rwa [ey,ez])
  cases k with
  | zero=>omega
  | succ k=>
    have old : v k∈U:=by
      have s : v k∈(range n).image v:=mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩
      exact (mem_filter.mp (enumer.symm ▸ s)).1
    obtain ⟨s,hstep⟩:=edges k kk
    rw [ez] at hstep
    have dx : x∣2^s*v k:=hstep ▸ line ▸ dvd_mul_left _ _
    have px:=(pr _ xm).1
    have dvd:= (px.dvd_mul.mp dx).resolve_left (fun d=>(pr _ xm).2 ((Nat.prime_dvd_prime_iff_eq px Nat.prime_two).mp (px.dvd_of_dvd_pow d)))
    have same:=(Nat.prime_dvd_prime_iff_eq px (pr _ old).1).mp dvd
    have indices:=asc.injective (ex.trans same)
    omega

set_option maxHeartbeats 2000000 in
private theorem crossing_indices {A : Set ℕ} {v w : ℕ→ℕ} (vr : risingPure A v) (wr : risingPure A w)
    (dis : Disjoint (Set.range v) (Set.range w)) (H : ℕ) :
    ∃i j:ℕ,H<v i ∧ v i<w j ∧ w j<v (i+1):=by
  have vs:=strictMono_nat_of_lt_succ (fun i=>(vr i).2.1)
  have ws:=strictMono_nat_of_lt_succ (fun i=>(wr i).2.1)
  let j:=v (H+1)+1
  have jj : v (H+1)<w j:=(show v (H+1)<j from Nat.lt_succ_self _).trans_le (ws.id_le j)
  have hi : ∃i,w j<v i:=⟨w j+1,by have h : w j+1≤v (w j+1):=vs.id_le _;omega⟩
  let k:=Nat.find hi
  have high : w j<v k:=Nat.find_spec hi
  have later : H+1<k:=vs.lt_iff_lt.mp (jj.trans high)
  obtain ⟨i,ki⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  have ne : v i≠w j:=by
    intro eq
    exact Set.disjoint_left.mp dis ⟨i,rfl⟩ ⟨j,eq.symm⟩
  have pre := Nat.find_min hi (show i<k by omega)
  have pi : H<v i:=by have b : i≤v i:=vs.id_le _;omega
  exact ⟨i,j,pi,by omega,by simpa only [ki] using high⟩

/- The fixed companion admits only bounded exponents among witnesses
whose ordinary primes above H form one pure dyadic chain. -/
set_option maxHeartbeats 2000000 in
theorem one_tail_exponent_bound (V : Finset ℕ) (H : ℕ) :
    ∃X:ℕ,∀a U,Source991 V a U → OnePureTail U H → a≤X:=by
  classical
  by_contra! unbound
  have un : ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ OnePureTail U H:=by
    intro N
    obtain ⟨a,U,w,tail,big⟩:=unbound N
    exact ⟨a,U,big.le,w,tail⟩
  have pr {a : ℕ} {U : Finset ℕ} (act : Source991 V a U) (r : ℕ) (hr : r∈U) : r.Prime ∧ r≠2:=by
    have data:=(source_fields act).1 _ hr
    exact ⟨data.2.2.1,by have:=data.2.1;omega⟩
  rcases registered_two_disjoint_rays_for V (fun _ U=>OnePureTail U H) un with
    ⟨K,many,mer,real⟩|⟨v,w,d,vr,wr,real⟩
  · have next (h : ℕ) : ∃p∈K,h<p:=by
      by_contra! none
      exact many ((Set.finite_le_nat h).subset none)
    obtain ⟨p,mp,lp⟩:=next H
    obtain ⟨q,mq,lq⟩:=next p
    have sub : (({p,q}:Finset ℕ):Set ℕ)⊆K:=by
      intro r hr
      simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with rfl|rfl
      · exact mp
      · exact mq
    obtain ⟨a,U,_,act,tail,old⟩:=real {p,q} sub 0
    exact lq.ne (no_mersenne_pair tail (pr act) (old (by simp)) (old (by simp)) lp (by omega) (mer _ mp).2 (mer _ mq).2)
  · obtain ⟨i,j,above,xy,yz⟩:=crossing_indices vr wr d H
    obtain ⟨a,U,_,act,tail,mem⟩:=real (max (i+1) j) 0
    obtain ⟨t,_,line⟩:=(vr i).2.2
    exact no_crossing tail (pr act) (mem i (by omega)).1 (mem j (by omega)).2
      (mem (i+1) (by omega)).1 above xy yz line

end OMA.Weight257Frontier

end

section
/- For each fixed companion set in the 991 branch of #62857.H4, the exponents
are bounded exactly when the ordinary dyadic source has boundedly many vertices
above an arbitrary prescribed cutoff whose successor has 2-adic valuation at
least five, odd, and odd part either one or another ordinary source vertex.
The proof uses monotonicity modulo five along a pure ray and the earlier theorem
giving recurrent Mersenne vertices or two infinite pure rays. -/

/- On an admissible pure prime ray the residues modulo five can only rise. -/
namespace OMA.Weight257Frontier

set_option maxHeartbeats 1700000 in
theorem five_transition {p q t : ℕ} (lo : 1≤p%5) (hi : p%5≤3)
    (lo' : 1≤q%5) (hi' : q%5≤3) (odd : Odd t) (edge : q+1=2^t*p) :
    p%5≤q%5 ∧ (p%5=q%5 → (p%5=1 ∧ t%4=1) ∨ (p%5=3 ∧ t%4=3)):=by
  have pc : 2^t ≡ (2:ℕ)^(t%4) [MOD 5]:=by
    conv_lhs=>rw [←Nat.mod_add_div t 4,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using
      (Nat.ModEq.refl ((2:ℕ)^(t%4))).mul ((show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow (t/4))
  have modE:=congrArg (fun n:ℕ=>n%5) edge
  change (q+1)%5=(2^t*p)%5 at modE
  rw [Nat.add_mod q 1 5,Nat.mul_mod (2^t) p 5] at modE
  change (2^t)%5=(2^(t%4))%5 at pc
  rw [pc] at modE
  have tt : t%4=1 ∨ t%4=3:=by have ht:=Nat.odd_iff.mp odd;omega
  have pv : p%5=1 ∨ p%5=2 ∨ p%5=3:=by omega
  have qv : q%5=1 ∨ q%5=2 ∨ q%5=3:=by omega
  rcases tt with a|a <;> rcases pv with u|u|u <;> rcases qv with w|w|w <;>
    rw [a,u,w] at modE <;> norm_num at modE <;> omega

set_option maxHeartbeats 1700000 in
private theorem residues5 {V : Finset ℕ} {p : ℕ} (good : p∈admissible991 V) :
    1≤p%5 ∧ p%5≤3:=by
  have low:=good.2.1
  have prime:=good.2.2.1
  have nd : ¬5∣p:=fun h=>by have e:=(Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) prime).mp h;omega
  have succ:=good.2.2.2.2.2.2.2.1
  omega

/- Starting from the first vertex, the ray is either always 1 mod 5 or
reaches 3 mod 5 permanently. In the latter case a single 2 mod 5 can occur. -/
set_option maxHeartbeats 1700000 in
theorem five_phases {V : Finset ℕ} {v t : ℕ→ℕ} (pr : ∀i,v i∈admissible991 V)
    (ot : ∀i,Odd (t i)) (edges : ∀i,v (i+1)+1=2^(t i)*v i) :
    (∀i,v i%5=1 ∧ t i%4=1) ∨ (∃N,∀i≥N,v i%5=3 ∧ t i%4=3) :=by
  have trans (i : ℕ):=five_transition (residues5 (pr i)).1 (residues5 (pr i)).2
    (residues5 (pr (i+1))).1 (residues5 (pr (i+1))).2 (ot i) (edges i)
  have mono : Monotone (fun i=>v i%5):=monotone_nat_of_le_succ (fun i=>(trans i).1)
  by_cases hit:∃N,v N%5=3
  · obtain ⟨N,n⟩:=hit
    have stable (i : ℕ) (hi : N ≤ i) : v i%5=3:=by
      have mm:=mono hi
      have upper:=(residues5 (pr i)).2
      change v N%5 ≤ v i%5 at mm
      omega
    exact Or.inr ⟨N,fun i hi=>⟨stable i hi,by
      have s:=stable i hi
      have nxt:=stable (i+1) (by omega)
      obtain a|b:=(trans i).2 (by omega)
      · omega
      · exact b.2⟩⟩
  · left
    have no3 (i : ℕ) : v i%5≠3:=fun h=>hit ⟨i,h⟩
    have first (i : ℕ) : v i%5=1:=by
      have r:=residues5 (pr i)
      have r':=residues5 (pr (i+1))
      have s:=trans i
      have n:=no3 i
      have n':=no3 (i+1)
      by_contra! skip
      have eq:v i%5=v (i+1)%5:=by omega
      rcases s.2 eq with a|b <;> omega
    intro i
    refine ⟨first i,?_⟩
    obtain a|b:=(trans i).2 ((first i).trans (first (i+1)).symm)
    · exact a.2
    · have pp:=first i;omega

/- Infinitely many steps use t≥5; in the eventual 3 mod 5 branch one may take t≥7. -/
set_option maxHeartbeats 1700000 in
theorem many_five_steps {V : Finset ℕ} {v t : ℕ→ℕ} (pr : ∀i,v i∈admissible991 V)
    (asc : StrictMono v) (ot : ∀i,Odd (t i)) (edges : ∀i,v (i+1)+1=2^(t i)*v i) :
    ∃c∈({1,3}:Finset ℕ),{i | v i%5=c ∧ t i%4=c ∧ c+4≤t i}.Infinite:=by
  have alt:=five_phases pr ot edges
  have all (c N : ℕ) (c1 : c=1 ∨ c=3) (stable : ∀i≥N,v i%5=c ∧ t i%4=c) :
      {i | v i%5=c ∧ t i%4=c ∧ c+4≤t i}.Infinite:=by
    intro fin
    obtain ⟨M,cap⟩:=fin.bddAbove
    let T:=max (M+1) N
    have later (i : ℕ) (hi : T ≤ i) : t i=c:=by
      have pn:=stable i (show N ≤ i from (le_max_right _ _).trans hi)
      have notBig : ¬c+4≤t i:=fun h=>by
        have bound:=cap (show i∈{i | v i%5=c ∧ t i%4=c ∧ c+4≤t i} from ⟨pn.1,pn.2,h⟩)
        have cutoff : M+1≤T:=le_max_left _ _
        omega
      rcases c1 with rfl|rfl <;> omega
    obtain ⟨b,_,i,_,different⟩:=ray_varies (fun i=>by have:=(pr i).2.1;omega)
      (fun i=>(pr i).2.2.1) asc edges T 1 (by decide)
    exact different (by rw [later _ (by omega : T≤T+b*1+i),later _ (by omega : T≤T+i)])
  rcases alt with one|⟨N,three⟩
  · exact ⟨1,by decide,all 1 0 (Or.inl rfl) (fun i _=>one i)⟩
  · exact ⟨3,by decide,all 3 N (Or.inr rfl) three⟩

end OMA.Weight257Frontier

/- Every unbounded family has unboundedly many precise odd-quotient dyadic vertices. -/
namespace OMA.Weight257Frontier
open Finset

set_option maxHeartbeats 2100000 in
def high32Unary (H : ℕ) (U : Finset ℕ) : Finset ℕ :=
  U.filter (fun p=>H<p ∧ 5≤(p+1).factorization 2 ∧ Odd ((p+1).factorization 2) ∧
    (dyadicChild p=1 ∨ dyadicChild p∈U))

set_option maxHeartbeats 2100000 in
private theorem value_child {p q t : ℕ} (qp : 0<q) (odd : ¬2∣q) (edge : p+1=2^t*q) :
    (p+1).factorization 2=t ∧ dyadicChild p=q:=by
  have v : (p+1).factorization 2=t:=by
    rw [edge,Nat.factorization_mul (by positivity) qp.ne',Nat.prime_two.factorization_pow,
      Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd odd,add_zero]
  exact ⟨v,by rw [dyadicChild,v,edge,Nat.mul_div_cancel_left _ (by positivity)]⟩

set_option maxHeartbeats 2100000 in
private theorem mersenne_node {p H : ℕ} {U V : Finset ℕ} (mp : p∈U) (high : H<p)
    (good : p∈admissible991 V) (mer : 2^(Nat.log 2 (p+1))=p+1) : p∈high32Unary H U:=by
  let t:=Nat.log 2 (p+1)
  have card : 5≤t:=by
    have min:=good.2.1
    by_contra! small
    have q : 2^t≤16:=Nat.pow_le_pow_right (by decide) (show t≤4 by omega)
    change 2^t=p+1 at mer
    omega
  have eq : p+1=2^t*1:=by simpa only [mul_one] using mer.symm
  have val:=value_child (by decide : 0<1) (by decide) eq
  have modP : p%3=1:=by
    have low:=good.2.1
    have np : ¬3∣p:=fun h=>by have e:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three good.2.2.1).mp h;omega
    have ns:=good.2.2.2.2.2.2.1
    omega
  have oddT : Odd t:=by
    rcases Nat.even_or_odd t with ⟨d,still⟩|yes
    · have td : t=2*d:=by omega
      have two : (2:ℕ)^t ≡ 1 [MOD 3]:=by
        rw [td,pow_mul]
        simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow d
      have z : (2^t)%3=1:=two
      change 2^t=p+1 at mer
      omega
    · exact yes
  exact mem_filter.mpr ⟨mp,high,val.1.symm ▸ card,val.1.symm ▸ oddT,Or.inl val.2⟩

set_option maxHeartbeats 2100000 in
theorem exponent_bound_of_high32_unary (V : Finset ℕ) (H C : ℕ) :
    ∃A:ℕ,∀a U,Source991 V a U → (high32Unary H U).card ≤ C → a≤A:=by
  classical
  by_contra! unbound
  have un : ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ (high32Unary H U).card ≤ C:=by
    intro N
    obtain ⟨a,U,src,num,big⟩:=unbound N
    exact ⟨a,U,big.le,src,num⟩
  rcases registered_two_disjoint_rays_for V (fun _ U=>(high32Unary H U).card≤C) un with
    ⟨K,inf,shape,recur⟩|⟨v,w,_,vr,_,recur⟩
  · obtain ⟨W,sub,size⟩:=(inf.sdiff (Set.finite_le_nat H)).exists_subset_card_eq (C+1)
    obtain ⟨a,U,_,_,cap,mem⟩:=recur W (fun p hp=>(sub hp).1) 0
    have wanted : W⊆high32Unary H U:=by
      intro p hp
      have k:=sub hp
      exact mersenne_node (mem hp) (by have h:¬p≤H:=k.2;omega) (shape _ k.1).1 (shape _ k.1).2
    have large:=(card_le_card wanted).trans cap
    omega
  · have asc:=strictMono_nat_of_lt_succ (fun i=>(vr i).2.1)
    choose t odd edges using fun i=>(vr i).2.2
    obtain ⟨c,candidates,deep⟩:=many_five_steps (fun i=>(vr i).1) asc odd edges
    have cls : c=1 ∨ c=3:=by simpa only [mem_insert,mem_singleton] using candidates
    have high : {i | 5≤t i}.Infinite:=deep.mono (by
      rintro i ⟨_,_,level⟩
      change 5≤t i
      rcases cls with rfl|rfl <;> omega)
    obtain ⟨W,sub,size⟩:=(high.sdiff (Set.finite_le_nat H)).exists_subset_card_eq (C+1)
    let f (i : ℕ):=v (i+1)
    have inj : Function.Injective f:=by
      intro i j h
      have same:=asc.injective h
      omega
    obtain ⟨a,U,_,_,cap,mem⟩:=recur (W.sup id+1) 0
    have wanted : W.image f⊆high32Unary H U:=by
      intro p hp
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
      have bounds : i≤W.sup id:=le_sup (f:=id) hi
      have height : H < f i:=by
        have idx : ¬i≤H:=(sub hi).2
        have z : i+1≤v (i+1):=asc.id_le _
        dsimp only [f];omega
      have admiss:=(vr i).1
      have low:=admiss.2.1
      have po:=admiss.2.2.1
      have nd : ¬2∣v i:=fun dvd=>by have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_two po).mp dvd;omega
      have val:=value_child po.pos nd (edges i)
      exact mem_filter.mpr ⟨(mem (i+1) (by omega)).1,height,
        val.1.symm ▸ (sub hi).1,val.1.symm ▸ odd i,Or.inr (val.2.symm ▸ (mem i (by omega)).1)⟩
    have many:=(card_le_card wanted).trans cap
    rw [card_image_of_injective _ inj,size] at many
    omega

end OMA.Weight257Frontier

/- The exceptional-prime count and the exponent are uniformly bounded together. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large

set_option maxHeartbeats 2100000 in
theorem high32_budget {V U : Finset ℕ} {a H : ℕ} (src : Source991 V a U) :
    5*(high32Unary H U).card ≤ a:=by
  let S:=high32Unary H U
  have sub : S⊆U:=filter_subset _ _
  have ed (p : ℕ) (hp : p∈S) : 2^5∣p+1:=
    (pow_dvd_pow 2 (mem_filter.mp hp).2.2.1).trans (Nat.ordProj_dvd (p+1) 2)
  have divis : 2^(5*S.card)∣M U:=by
    apply dvd_trans _ (prod_dvd_prod_of_subset S U (fun p:ℕ=>p+1) sub)
    rw [pow_mul]
    simpa only [prod_const] using (Finset.prod_dvd_prod_of_dvd (s:=S) (f:=fun _=>2^5) (g:=fun p:ℕ=>p+1) ed)
  obtain ⟨big,_,da,_,_,_,je,_,_,_,_,_,_,pr,wr,_,_,one,two,_⟩:=src
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  let w:ℕ×ℕ:=(26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
  let d:=(257^j).log2
  obtain ⟨raw,_⟩:=recover (by omega) da je rfl
    (fun r hr=>(pr _ (mem_union_left _ hr)).2.1.pos) (fun r hr=>(pr _ (mem_union_right _ hr)).2.1.pos) wr one two
  have nodiv : ¬2∣P U:=by
    intro div
    obtain ⟨p,hp,pdiv⟩:=(Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp div
    have data:=pr p (mem_union_left _ hp)
    have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_two data.2.1).mp pdiv
    omega
  have opts : ∀z∈records,¬2∣z.2:=by decide +kernel
  have co : (2:ℕ).Coprime (257^j*w.2*P U):=Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with hw|up
    · rcases Nat.prime_two.dvd_mul.mp hw with p|c
      · exact (by decide : ¬2∣257) (Nat.prime_two.dvd_of_dvd_pow p)
      · exact opts w wr c
    · exact nodiv up)
  have scaled : 2^(5*S.card)∣2^(a-d)*(257^j*w.2*P U):=by
    have yes:=divis.mul_left ((2^a+1)*2^w.1)
    rw [raw.1] at yes
    change 2^(5*S.card)∣2^(a-d)*257^j*w.2*P U at yes
    simpa only [Nat.mul_assoc] using yes
  have smaller:=Nat.le_of_dvd (by positivity : 0<2^(a-d)) ((co.pow_left _).dvd_of_dvd_mul_right scaled)
  have exps : 5*S.card≤a-d:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp smaller
  exact exps.trans (Nat.sub_le ..)

/- For fixed V, bounding the original exponent is equivalent to bounding
only these explicitly testable primes above any prescribed fixed cutoff. -/
set_option maxHeartbeats 2100000 in
theorem high32_iff (V : Finset ℕ) (H : ℕ) :
    (∃A:ℕ,∀a U,Source991 V a U → a≤A) ↔
      ∃C:ℕ,∀a U,Source991 V a U → (high32Unary H U).card ≤ C:=by
  constructor
  · rintro ⟨A,bound⟩
    exact ⟨A/5,fun a U h=>by have le:=(high32_budget (H:=H) h).trans (bound a U h);omega⟩
  · rintro ⟨C,bound⟩
    obtain ⟨A,applyBound⟩:=exponent_bound_of_high32_unary V H C
    exact ⟨A,fun a U h=>applyBound a U h (bound a U h)⟩

end OMA.Weight257Frontier

end

section
/- A strictly increasing dyadic prime ray cannot eventually use just the exponents
3 and 7. The certificate uses 7, 11, 13, 17 and 19. At each stage its explicit
integer ranks decrease along both congruence transitions. If the final rank
were even, the digits would eventually be determined by a finite state,
contradicting prime-ray aperiodicity. No odd ranks survive the fifth stage.
Only ordinary kernel calculations validate these ranks.

Applied to the registered 991 branch of #62857.H4 this narrows the Euler-product
obstruction to a high Mersenne vertex, a 1-mod-5 edge of 2-adic valuation
1 mod 4 and at least 5, or a 3-mod-5 edge of valuation 3 mod 4 and at least 11.
In each latter case both adjacent primes have the indicated residue. Bounding
the count of these vertices is equivalent to bounded exponents at each fixed
companion. The first-phase jumps after primes congruent to 1 modulo 31 or 217
also have explicit numerical lower bounds. -/

/- A word on a bounded state space with deterministic transitions on each
nonbranching rank cannot be aperiodic and remain at one of those ranks. -/
namespace OMA.Weight257Frontier
open Function

def AperiodicDigits (t : ℕ→ℕ) : Prop :=
  ∀m k:ℕ,0<k → ¬∀i:ℕ,t (m+k+i)=t (m+i)

theorem prime_ray_aperiodic {v t : ℕ→ℕ} (big : ∀i,2<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (edge : ∀i,v (i+1)+1=2^(t i)*v i) : AperiodicDigits t:=by
  intro m k kp period
  have many (b i : ℕ) : t (m+b*k+i)=t (m+i):=by
    induction b with
    | zero=>simp
    | succ b ih=>
      rw [show m+(b+1)*k+i=m+k+(b*k+i) by ring,period]
      simpa only [Nat.add_assoc] using ih
  obtain ⟨b,_,i,_,no⟩:=ray_varies big prime asc edge m k kp
  exact no (by rw [many])

private theorem late_collision {s : ℕ→ℕ} {m : ℕ} (bound : ∀i,s i < m) (N : ℕ) :
    ∃i k:ℕ,N ≤ i ∧ 0<k ∧ s (i+k)=s i:=by
  let key (i : ℕ) : Fin m:=⟨s (N+i),bound _⟩
  obtain ⟨u,v,eq,ne⟩ : ∃u v,key u=key v ∧ u≠v:=by
    simpa only [Injective,not_forall,exists_prop] using not_injective_infinite_finite key
  have same : s (N+u)=s (N+v):=congrArg Fin.val eq
  rcases lt_or_gt_of_ne ne with yes|yes
  · refine ⟨N+u,v-u,by omega,by omega,?_⟩
    simpa only [show N+u+(v-u)=N+v by omega] using same.symm
  · refine ⟨N+v,u-v,by omega,by omega,?_⟩
    rwa [show N+v+(u-v)=N+u by omega]

theorem eventually_odd_rank {s t rank : ℕ→ℕ} {M N : ℕ} (bounded : ∀i,s i<M)
    (ap : AperiodicDigits t)
    (desc : ∀i≥N,rank (s (i+1))≤rank (s i))
    (det : ∀i≥N,∀j≥N,s i=s j → rank (s i)%2=0 →
      rank (s (i+1))=rank (s i) → rank (s (j+1))=rank (s j) →
      t i=t j ∧ s (i+1)=s (j+1)) :
    ∃K≥N,∀i≥K,rank (s i)%2=1:=by
  classical
  have ex : ∃r,∃i≥N,rank (s i)=r:=⟨_,N,le_rfl,rfl⟩
  let r:=Nat.find ex
  obtain ⟨K,kn,atK⟩:=Nat.find_spec ex
  have min (i : ℕ) (hi : N ≤ i) : r≤rank (s i):=Nat.find_min' ex ⟨i,hi,rfl⟩
  have fixed (i : ℕ) (hi : K ≤ i) : rank (s i)=r:=by
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hi
    induction d with
    | zero=>exact atK
    | succ d ih=>
      have next:=desc (K+d) (by omega)
      have floor:=min (K+d+1) (by omega)
      change rank (s (K+d+1))=r
      omega
  have odd : r%2=1:=by
    by_contra! no
    have even : r%2=0:=by omega
    obtain ⟨i,k,ik,kp,same⟩:=late_collision bounded K
    have forward {j l : ℕ} (hj : K≤j) (hl : K ≤ l) (h : s j=s l) :
        t j=t l ∧ s (j+1)=s (l+1):=
      det j (kn.trans hj) l (kn.trans hl) h (by rw [fixed j hj,even])
        ((fixed _ (by omega)).trans (fixed _ hj).symm)
        ((fixed _ (by omega)).trans (fixed _ hl).symm)
    have each (d : ℕ) : s (i+k+d)=s (i+d):=by
      induction d with
      | zero=>exact same
      | succ d ih=>exact (forward (by omega) (by omega) ih).2
    exact ap i k kp (fun d=>(forward (by omega) (by omega) (each d)).1)
  exact ⟨K,kn,fun i hi=>by rw [fixed i hi,odd]⟩

end OMA.Weight257Frontier

/- Checkable rank certificates for the two allowed exponents 3 and 7. -/
namespace OMA.Weight257Frontier

set_option maxHeartbeats 1800000 in
def advanceResidue (m e x : ℕ) := (2^e*x+(m-1))%m

set_option maxHeartbeats 1800000 in
def digitRow (m : ℕ) (rank : ℕ→ℕ) (next : List ℕ) (x : ℕ) : Bool :=
  let a:=rank (advanceResidue m 3 x)
  let b:=rank (advanceResidue m 7 x)
  let c:=rank x
  decide (a≤c ∧ b≤c ∧ (c%2=0 → ¬(a=c ∧ b=c)) ∧ (c%2=1 → x∈next))

set_option maxHeartbeats 1800000 in
theorem rank_prune {s t rank : ℕ→ℕ} {m N : ℕ} {dom next : List ℕ}
    (rows : dom.all (digitRow m rank next)=true)
    (bound : ∀i,s i < m) (aper : AperiodicDigits t)
    (domain : ∀i≥N,s i∈dom) (pair : ∀i≥N,t i=3 ∨ t i=7)
    (edges : ∀i,s (i+1)=advanceResidue m (t i) (s i)) :
    ∃K≥N,∀i≥K,s i∈next:=by
  have checked (x : ℕ) (hx : x∈dom) :
      rank (advanceResidue m 3 x)≤rank x ∧ rank (advanceResidue m 7 x)≤rank x ∧
      (rank x%2=0 → ¬(rank (advanceResidue m 3 x)=rank x ∧ rank (advanceResidue m 7 x)=rank x)) ∧
      (rank x%2=1 → x∈next):=of_decide_eq_true ((List.all_eq_true.mp rows) x hx)
  have desc (i : ℕ) (h : N ≤ i) : rank (s (i+1))≤rank (s i):=by
    obtain a|b:=pair i h
    · rw [edges,a]
      exact (checked _ (domain _ h)).1
    · rw [edges,b]
      exact (checked _ (domain _ h)).2.1
  have det (i : ℕ) (hi : N ≤ i) (j : ℕ) (hj : N≤j) (same : s i=s j)
      (even : rank (s i)%2=0) (ri : rank (s (i+1))=rank (s i))
      (rj : rank (s (j+1))=rank (s j)) : t i=t j ∧ s (i+1)=s (j+1):=by
    rw [edges i] at ri
    rw [edges j,←same] at rj
    have unc:=(checked _ (domain i hi)).2.2.1 even
    have equal : t i=t j:=by
      obtain a|a:=pair i hi <;> obtain b|b:=pair j hj <;> rw [a] at ri <;> rw [b] at rj <;> omega
    exact ⟨equal,by rw [edges i,edges j,equal,same]⟩
  obtain ⟨K,kn,odd⟩:=eventually_odd_rank bound aper desc det
  exact ⟨K,kn,fun i hi=>(checked _ (domain i (kn.trans hi))).2.2.2 (odd i hi)⟩

set_option maxHeartbeats 1800000 in
def liftDomain (m l : ℕ) (old : List ℕ) : List ℕ :=
  old.flatMap (fun r=>((List.range l).map (fun k=>m*k+r)).filter (fun x=>
    x%l≠0 ∧ (x+1)%l≠0))

set_option maxHeartbeats 1800000 in
theorem mod_step {p q t m : ℕ} (mp : 0 < m) (eq : q+1=2^t*p) :
    q%m=advanceResidue m t (p%m):=by
  have same : q+m=2^t*p+(m-1):=by omega
  have rem : p ≡ p%m [MOD m]:=by change p%m=p%m%m;exact (Nat.mod_mod _ _).symm
  calc q%m=(q+m)%m:=by simp
       _=(2^t*p+(m-1))%m:=by rw [same]
       _=advanceResidue m t (p%m):=
         ((Nat.ModEq.refl (2^t)).mul rem).add_right _

set_option maxHeartbeats 1800000 in
theorem lifted_member {m l p : ℕ} {old : List ℕ} (mp : 0 < m) (lp : 0<l)
    (prev : p%m∈old) (p0 : p%l≠0) (s0 : (p+1)%l≠0) : p%(m*l)∈liftDomain m l old:=by
  let x:=p%(m*l)
  have bound : x < m*l:=Nat.mod_lt _ (Nat.mul_pos mp lp)
  have em : x%m=p%m:=Nat.mod_mod_of_dvd p (dvd_mul_right m l)
  have el : x%l=p%l:=Nat.mod_mod_of_dvd p (dvd_mul_left l m)
  have sl : (x+1)%l=(p+1)%l:=by rw [Nat.add_mod x 1 l,Nat.add_mod p 1 l,el]
  apply List.mem_flatMap.mpr
  refine ⟨p%m,prev,List.mem_filter.mpr ⟨?_,by simp only [decide_eq_true_eq];exact ⟨el ▸ p0,sl ▸ s0⟩⟩⟩
  refine List.mem_map.mpr ⟨x/m,List.mem_range.mpr ?_,?_⟩
  · exact (Nat.div_lt_iff_lt_mul mp).mpr (by simpa only [mul_comm] using bound)
  · change m*(x/m)+p%m=x
    rw [←em,add_comm,Nat.mod_add_div]

set_option maxHeartbeats 1800000 in
theorem sieve_step {v t : ℕ→ℕ} {old next : List ℕ} {m l : ℕ} (rank : ℕ→ℕ)
    (mp : 0 < m) (lp : 0<l) (rows : (liftDomain m l old).all (digitRow (m*l) rank next)=true)
    (aper : AperiodicDigits t) (edge : ∀i,v (i+1)+1=2^(t i)*v i)
    (previous : ∃N,∀i≥N,v i%m∈old) (digits : ∃N,∀i≥N,t i=3 ∨ t i=7)
    (avoid : ∀i≥1,v i%l≠0 ∧ (v i+1)%l≠0) : ∃N,∀i≥N,v i%(m*l)∈next:=by
  obtain ⟨M,prior⟩:=previous
  obtain ⟨E,pair⟩:=digits
  let N:=max 1 (max M E)
  have gM : M≤N:=(le_max_left M E).trans (le_max_right _ _)
  have gE : E≤N:=(le_max_right M E).trans (le_max_right _ _)
  have gs : 1≤N:=le_max_left _ _
  obtain ⟨K,_,kept⟩:=rank_prune rows (fun i=>Nat.mod_lt (v i) (Nat.mul_pos mp lp)) aper
    (fun i (hi:N ≤ i)=>lifted_member mp lp (prior i (gM.trans hi)) (avoid i (gs.trans hi)).1 (avoid i (gs.trans hi)).2)
    (fun i hi=>pair _ (gE.trans hi)) (fun i=>mod_step (Nat.mul_pos mp lp) (edge i))
  exact ⟨K,kept⟩

end OMA.Weight257Frontier

/- Assemble checked rows from separate congruence classes. -/
namespace OMA.Weight257Frontier

theorem rank_blocks_cons {m l r : ℕ} {old : List ℕ} {f : ℕ→Bool}
    (h : (liftDomain m l [r]).all f=true) (t : (liftDomain m l old).all f=true) :
    (liftDomain m l (r::old)).all f=true:=by
  simp only [liftDomain,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.all_append,
    Bool.and_eq_true] at *
  exact ⟨h,t⟩

end OMA.Weight257Frontier

/- Rank certificate for admissible digits 3 and 7, lifting modulus 1 by 7. -/
namespace OMA.Weight257Frontier.ThreeSeven
open OMA.Weight257Frontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def keep1 : List ℕ:=[2,3,4,5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private def key1 (x : ℕ) : ℕ:=(if x=0 then 0 else 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private def tags1 : Array ℕ:=#[0,2,5,5,5,5,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def rank1 (x : ℕ) : ℕ:=tags1.getD (key1 (x%1)*7+x/1) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem valid1 : (liftDomain 1 7 [0]).all (digitRow 7 rank1 keep1)=true:=by
  decide +kernel

end OMA.Weight257Frontier.ThreeSeven

/- Rank certificate for admissible digits 3 and 7, lifting modulus 7 by 11. -/
namespace OMA.Weight257Frontier.ThreeSeven
open OMA.Weight257Frontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def keep2 : List ℕ:=[3,5,9,16,17,23,25,26,31,39,45,51,58,59,60,61,73,75]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private def key2 (x : ℕ) : ℕ:=(if x<4 then (if x<3 then (if x=2 then 0 else 4) else (if x=3 then 1 else 4)) else (if x<5 then (if x=4 then 2 else 4) else (if x=5 then 3 else 4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private def tags2 : Array ℕ:=#[28,25,25,25,2,14,0,25,25,0,6,25,0,25,28,25,12,25,4,25,0,25,26,0,8,25,0,25,30,16,25,32,18,25,10,20,25,0,22,34,0,25,28,25]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def rank2 (x : ℕ) : ℕ:=tags2.getD (key2 (x%7)*11+x/7) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem valid2 : (liftDomain 7 11 keep1).all (digitRow 77 rank2 keep2)=true:=by
  decide +kernel

end OMA.Weight257Frontier.ThreeSeven

/- Rank certificate for admissible digits 3 and 7, lifting modulus 77 by 13. -/
namespace OMA.Weight257Frontier.ThreeSeven
open OMA.Weight257Frontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def keep3 : List ℕ:=[5,9,16,45,61,73,75,80,86,93,100,102,122,128,136,138,150,152,157,159,170,179,180,185,193,205,213,214,215,236,248,254,256,270,276,289,292,304,306,333,334,353,359,367,388,401,424,430,436,443,444,445,460,465,478,479,487,488,523,542,548,555,556,570,578,590,599,600,614,619,625,632,639,642,647,661,674,698,709,710,716,718,738,744,752,775,787,795,809,815,821,828,829,852,872,873,878,886,892,898,906,907,908,920,929,933,955,969,982,983,985,997]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private def key3 (x : ℕ) : ℕ:=(if x<39 then (if x<17 then (if x<9 then (if x<5 then (if x=3 then 0 else 18) else (if x=5 then 1 else 18)) else (if x<16 then (if x=9 then 2 else 18) else (if x=16 then 3 else 18))) else (if x<25 then (if x<23 then (if x=17 then 4 else 18) else (if x=23 then 5 else 18)) else (if x<26 then (if x=25 then 6 else 18) else (if x<31 then (if x=26 then 7 else 18) else (if x=31 then 8 else 18))))) else (if x<59 then (if x<51 then (if x<45 then (if x=39 then 9 else 18) else (if x=45 then 10 else 18)) else (if x<58 then (if x=51 then 11 else 18) else (if x=58 then 12 else 18))) else (if x<61 then (if x<60 then (if x=59 then 13 else 18) else (if x=60 then 14 else 18)) else (if x<73 then (if x=61 then 15 else 18) else (if x<75 then (if x=73 then 16 else 18) else (if x=75 then 17 else 18))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private def tags3 : Array ℕ:=#[68,63,63,0,0,63,63,63,63,74,34,86,116,63,108,63,63,120,0,0,48,124,63,63,63,63,63,63,130,6,96,144,26,63,63,0,0,14,63,63,63,63,0,0,63,63,63,63,63,38,146,138,104,20,80,63,0,0,63,63,30,63,63,44,2,4,63,32,63,54,88,106,46,63,63,0,0,22,0,63,63,63,63,148,63,132,150,63,63,63,0,0,0,63,152,63,92,63,10,63,140,126,63,154,16,156,63,100,158,0,0,63,63,40,76,63,63,0,0,63,63,36,63,118,63,98,160,63,63,122,63,63,136,63,63,63,0,0,63,63,63,63,63,0,63,63,52,63,63,8,63,112,63,63,63,0,28,102,162,63,78,63,0,0,63,18,63,42,63,50,63,63,110,63,63,164,0,0,63,63,63,63,64,166,63,90,168,63,82,63,0,0,56,63,70,63,63,63,63,60,134,63,63,170,0,0,63,63,63,63,24,63,142,12,94,172,0,0,128,63,63,63,63,58,63,66,63,114,63,84,174,0,0,72]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def rank3 (x : ℕ) : ℕ:=tags3.getD (key3 (x%77)*13+x/77) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem valid3 : (liftDomain 77 13 keep2).all (digitRow 1001 rank3 keep3)=true:=by
  decide +kernel

end OMA.Weight257Frontier.ThreeSeven

/- Sparse rank certificate, checked independently for each residue of the preceding modulus. -/
namespace OMA.Weight257Frontier.ThreeSeven
open OMA.Weight257Frontier

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
def keep4 : List ℕ:=[180,248,353,642,674,738,821,829,982,983,1017,1160,1186,1556,1601,1739,1822,1829,1893,1909,1956,1983,2154,2250,2291,2355,2558,2580,2811,2817,2823,2831,2910,2985,3048,3064,3131,3218,3251,3307,3356,3362,3370,3439,3446,3463,3622,3628,3701,3713,3778,3818,3855,3958,3986,4156,4440,4483,4910,4924,5050,5127,5162,5190,5393,5441,5465,5470,5560,5619,5630,5647,5703,5903,5925,5934,6022,6081,6128,6158,6163,6176,6262,6365,6484,6576,6631,6704,6758,6801,6835,6912,6939,7016,7107,7177,7192,7366,7374,7472,7485,7494,7626,7705,7745,7794,7816,7913,7936,8101,8136,8473,8682,8724,8726,8795,8803,8860,8900,8915,8990,9014,9109,9279,9368,9376,9487,9609,9623,9651,9725,9830,9917,10103,10162,10434,10566,10580,10588,10609,10720,10728,10839,10908,10917,10979,11056,11267,11281,11300,11476,11589,11721,11826,11940,11980,11994,12114,12150,12227,12266,12436,12472,12590,12602,12686,12730,12807,12890,13135,13163,13227,13437,13457,13613,13652,13660,13822,13834,13911,13982,14089,14107,14173,14402,14628,14646,14766,14887,14912,14920,14921,14934,15143,15271,15304,15382,15403,15585,15634,15647,15662,15767,15824,15867,15907,15998,16061,16144,16230,16231,16459,16571,16635,16648,16714,16754,16803,16868,16908,16971]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x0 : Array ℕ:=#[1162,974,1068,0,506,676,1174,520,182,649,260,0,788,1198,1222,1246,1276]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x1 : Array ℕ:=#[22,1282,1288,248,1294,0,1300,649,1314,1322,1326,1332,1334,0,138,312,698]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x2 : Array ℕ:=#[0,649,1316,16,1308,692,649,212,0,132,1462,1094,1124,1464,242,608,638]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x3 : Array ℕ:=#[892,606,746,943,1306,649,0,1460,1122,240,636,649,14,690,0,130,649]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x4 : Array ℕ:=#[490,946,1468,943,516,0,922,934,928,1408,1502,496,1420,170,0,1414,940]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x5 : Array ℕ:=#[1594,1614,1620,0,526,1626,1552,1650,1654,1672,1674,0,568,708,1680,1014,1762]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x6 : Array ℕ:=#[1788,1880,1924,1946,0,576,943,1966,1042,1972,2008,2012,0,2020,649,1700,1566]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x7 : Array ℕ:=#[2022,2024,2026,2028,1712,290,0,2030,2032,2034,2036,2038,2040,812,826,0,2042]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x8 : Array ℕ:=#[1734,0,668,2064,434,2086,2090,2142,2144,0,1524,328,2160,364,848,400,884]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x9 : Array ℕ:=#[1822,66,950,252,0,1790,2162,2164,649,2166,943,2168,1424,0,649,2170,172]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x10 : Array ℕ:=#[1344,1850,810,2000,286,1034,468,943,0,649,1938,1916,1872,662,40,720,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x11 : Array ℕ:=#[0,2172,2174,1176,196,1200,2176,1224,84,0,2178,1140,649,2180,2182,2184,618]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x12 : Array ℕ:=#[2194,2228,0,1150,1186,649,649,962,1210,2230,0,118,1234,649,94,2240,1264]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x13 : Array ℕ:=#[1496,56,486,943,1394,0,168,1354,649,1864,1404,920,772,0,62,649,943]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x14 : Array ℕ:=#[0,1628,1736,2242,886,2244,402,2246,850,0,366,436,2248,2250,330,670,1526]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x15 : Array ℕ:=#[2186,0,2232,86,620,1226,2252,2254,2256,1202,0,198,649,1178,1142,2258,2220]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x16 : Array ℕ:=#[310,20,1286,1292,1298,1312,1324,0,136,696,1280,246,2262,649,1320,1330,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x17 : Array ℕ:=#[0,144,943,2266,649,2270,649,1088,0,2272,649,1054,2208,2276,2290,2304,2326]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x18 : Array ℕ:=#[2280,2198,0,2328,578,649,943,1702,2294,1568,1044,0,2330,2340,2108,2342,2316]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x19 : Array ℕ:=#[1048,943,316,0,1596,1706,2346,2320,2350,2298,582,2284,0,1572,649,2202,2112]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x20 : Array ℕ:=#[0,1978,1836,2352,1076,1018,649,943,1438,0,2354,724,2356,2358,2360,2362,106]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x21 : Array ℕ:=#[382,346,1640,1662,2124,0,1004,1584,866,2378,1542,2394,2400,0,416,1752,1604]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x22 : Array ℕ:=#[649,1328,308,1284,1296,0,134,1278,2260,1318,2402,18,1290,1310,0,694,244]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x23 : Array ℕ:=#[498,649,1166,98,2406,649,2410,649,0,1190,1214,1238,1268,1154,966,122,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x24 : Array ℕ:=#[1992,2418,2424,0,530,1692,1558,1780,1870,1892,1936,2432,0,718,1958,1032,2446]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x25 : Array ℕ:=#[2454,0,306,298,1720,2462,414,2470,2472,0,2150,834,820,2480,2050,2072,2098]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x26 : Array ℕ:=#[2096,2486,296,2460,2468,0,832,2478,2070,2452,304,1718,412,0,2148,818,2048]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x27 : Array ℕ:=#[682,2488,2292,2274,4,0,1086,2268,2264,128,2306,2278,2196,649,0,104,649]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x28 : Array ℕ:=#[80,192,2492,649,984,270,0,1806,456,798,1358,1904,943,776,0,546,649]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x29 : Array ℕ:=#[2146,2046,2484,2458,2496,2476,2450,1716,0,816,2094,294,2466,830,2068,302,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x30 : Array ℕ:=#[649,2504,943,649,1482,0,42,2512,472,906,760,2528,1380,2536,0,2544,2552]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x31 : Array ℕ:=#[0,1132,1102,2338,2560,1510,220,250,0,1250,2314,2106,649,28,646,616,544]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x32 : Array ℕ:=#[748,0,1740,2382,894,2562,649,2564,854,0,370,649,2366,2516,334,943,1530]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x33 : Array ℕ:=#[314,1046,2200,1570,2282,2296,2318,1704,0,943,2110,649,2566,580,2348,2344,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x34 : Array ℕ:=#[356,2152,0,1516,2572,2582,2134,2588,2078,426,2056,0,2594,1726,876,392,840]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x35 : Array ℕ:=#[0,658,649,992,1766,36,1814,464,806,0,1912,943,1996,2598,554,649,282]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x36 : Array ℕ:=#[390,354,0,2570,2132,2076,2054,2592,874,838,0,1514,2580,2586,424,2602,1724]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x37 : Array ℕ:=#[1398,446,784,943,2606,1366,2610,2614,0,158,278,1338,652,408,1474,1846,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x38 : Array ℕ:=#[0,2420,1028,2428,1776,2624,2442,2628,1866,0,1988,714,1888,1688,2414,1954,1932]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x39 : Array ℕ:=#[2130,2630,388,2600,2584,0,836,2590,2074,2568,352,1722,422,2578,0,872,2052]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x40 : Array ℕ:=#[1760,1612,2634,1624,1648,1670,0,706,1012,1592,1618,524,1550,1652,0,566,1678]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x41 : Array ℕ:=#[649,88,649,649,1180,1228,1144,0,2646,2658,2222,2660,2188,1204,1258,0,2234]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x42 : Array ℕ:=#[890,0,688,649,238,1458,649,943,604,649,0,12,634,1120,2674,1304,744]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x43 : Array ℕ:=#[484,1392,166,649,1402,0,60,943,54,943,2686,1352,1862,918,0,649,1494]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x44 : Array ℕ:=#[2692,2698,912,2704,1856,649,1346,0,2680,1386,766,478,48,1488,943,649,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x45 : Array ℕ:=#[358,428,2154,2058,322,0,1518,2706,2708,1728,2710,878,2136,394,0,842,2080]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x46 : Array ℕ:=#[0,480,914,768,2712,1388,2714,2682,0,162,649,1348,943,649,1490,1858,50]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x47 : Array ℕ:=#[1638,380,1750,0,2392,2376,1582,2720,1660,344,1602,0,2398,1540,864,1002,2122]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x48 : Array ℕ:=#[1576,2302,1710,943,649,649,0,320,2206,2288,2324,142,2116,822,0,1600,1052]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x49 : Array ℕ:=#[728,0,1840,649,2724,2728,1982,1022,150,0,202,1080,1442,2618,110,2436,943]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x50 : Array ℕ:=#[572,0,2016,1784,2734,1038,2740,1562,1942,1962,0,1696,1920,943,2004,534,1876]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x51 : Array ℕ:=#[1774,1026,0,1952,1686,712,2744,2626,2622,2426,0,1930,2412,1886,1986,1844,2440]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x52 : Array ℕ:=#[1110,0,512,943,1448,649,2746,734,2664,0,2748,594,649,228,2750,2752,2754]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x53 : Array ℕ:=#[2666,1112,626,0,2756,649,596,943,649,1450,230,649,0,2760,2764,736,2768]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x54 : Array ℕ:=#[1164,0,120,1152,1236,1188,649,649,96,649,0,964,1266,1212,2770,2408,2404]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x55 : Array ℕ:=#[2558,218,0,2312,649,644,542,1130,2336,1508,0,1248,2104,26,614,2776,1100]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x56 : Array ℕ:=#[488,1412,170,494,1406,932,0,943,944,938,2778,1418,1500,926,0,514,1466]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x57 : Array ℕ:=#[880,2060,2138,324,396,664,0,1520,844,2780,2082,2782,360,1730,430,0,2156]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x58 : Array ℕ:=#[2126,2574,1664,2784,1642,1544,348,0,384,868,1606,1586,1754,1006,418,0,560]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x59 : Array ℕ:=#[2422,1990,1030,716,2430,1890,1778,1690,0,2416,2444,1956,2786,1934,1868,1556,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x60 : Array ℕ:=#[2736,2730,0,570,528,710,1684,1950,1554,1016,1772,0,1820,1976,1884,2788,1928]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x61 : Array ℕ:=#[2522,943,754,2498,900,649,0,2546,2506,2538,2790,2792,2794,2530,0,1374,649]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x62 : Array ℕ:=#[2742,1444,649,1082,1842,204,0,622,730,152,943,1024,2438,1984,112,0,2620]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x63 : Array ℕ:=#[902,2796,2500,2798,756,0,943,2540,2524,2508,649,2548,1376,0,1478,649,2532]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x64 : Array ℕ:=#[0,586,649,210,2212,2650,2638,1092,1058,0,943,649,649,2802,148,2806,2810]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x65 : Array ℕ:=#[1564,1878,1944,574,1964,1970,0,2018,1698,1786,1922,2812,943,1040,2006,0,536]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x66 : Array ℕ:=#[1770,1682,0,2010,1968,1948,558,1926,1818,1512,649,0,1974,996,700,2814,1882]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x67 : Array ℕ:=#[1184,649,1208,0,1232,92,1262,2226,1148,649,960,0,116,649,2238,2192,2818]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x68 : Array ℕ:=#[1854,0,2678,764,46,943,2822,2696,2702,649,0,1384,476,1486,649,2690,910]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x69 : Array ℕ:=#[1056,2636,2210,649,0,2804,2800,649,2824,1090,2648,208,0,2808,146,649,943]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x70 : Array ℕ:=#[258,72,178,649,1430,943,649,0,1064,956,1828,2830,2834,2840,1894,0,1796]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x71 : Array ℕ:=#[460,988,0,780,802,274,1470,442,1362,32,0,550,1908,1810,649,649,943]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x72 : Array ℕ:=#[1160,1066,504,1172,180,0,288,1220,1274,972,824,674,518,649,0,1196,1244]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x73 : Array ℕ:=#[649,2842,2826,2844,174,649,1824,0,68,943,952,2836,254,1426,1060,0,1792]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x74 : Array ℕ:=#[1020,0,1078,2616,2434,726,1838,2722,1980,0,200,1440,108,943,2846,649,2726]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x75 : Array ℕ:=#[562,386,2128,870,2576,1608,1666,1588,0,1756,1644,1008,1546,420,350,702,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x76 : Array ℕ:=#[649,1216,1168,1240,100,1270,0,1156,649,968,2848,124,649,678,0,500,1192]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x77 : Array ℕ:=#[2652,0,2214,649,222,649,649,943,588,0,1252,1134,2850,1104,2852,2640,649]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x78 : Array ℕ:=#[1610,1622,1668,704,1590,522,0,564,1758,2632,1646,2854,1010,1616,1548,0,1676]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x79 : Array ℕ:=#[1272,680,102,649,1242,126,1170,0,1218,970,649,649,1194,1158,502,0,2]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x80 : Array ℕ:=#[584,0,624,2662,732,2758,154,1446,943,649,0,1084,2766,2762,2856,206,114]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x81 : Array ℕ:=#[2490,78,0,774,1902,796,1804,268,649,190,649,0,943,1356,454,2858,982]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x82 : Array ℕ:=#[649,649,1802,1900,0,1834,1074,649,1436,188,266,794,0,76,980,452,943]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x83 : Array ℕ:=#[368,1738,438,2380,2364,888,2514,0,332,404,672,2860,1528,852,722,0,1630]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x84 : Array ℕ:=#[2286,140,0,1598,1574,1708,649,2862,2204,2322,2114,0,1050,2300,943,649,318]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x85 : Array ℕ:=#[1560,1960,1694,943,532,0,2014,2732,2738,1940,2864,1918,2002,1874,0,1782,1036]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x86 : Array ℕ:=#[1816,556,38,0,1768,1998,994,943,649,1914,660,0,1342,808,284,466,649]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x87 : Array ℕ:=#[1146,1260,1230,1206,1182,2190,649,0,649,2224,90,2866,649,2816,2236,0,958]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x88 : Array ℕ:=#[598,2868,649,2870,2872,0,6,649,628,232,1114,1452,2668,649,0,943,738]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x89 : Array ℕ:=#[0,1906,649,943,986,778,272,440,0,548,1808,649,458,82,800,194,1360]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x90 : Array ℕ:=#[943,649,649,0,592,226,2656,1108,510,649,74,0,1256,649,2218,2644,1138]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x91 : Array ℕ:=#[540,649,2876,2556,2774,24,0,1506,1128,642,2310,216,1098,612,2102,0,2334]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x92 : Array ℕ:=#[649,1896,943,2878,1432,2880,649,0,184,1830,649,976,262,1070,1798,0,790]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x93 : Array ℕ:=#[8,0,684,649,2882,2670,2884,1454,649,1116,0,234,600,630,740,649,943]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x94 : Array ℕ:=#[2372,376,860,0,1578,1746,998,2886,2716,2888,2118,0,1656,2388,1634,1536,340]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x95 : Array ℕ:=#[156,1336,406,0,1396,782,2604,2608,2890,276,650,1472,0,444,943,1364,2612]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x96 : Array ℕ:=#[214,610,2892,538,2874,2772,0,1126,2308,1096,2100,2332,649,2554,0,1504,640]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x97 : Array ℕ:=#[2482,0,300,828,292,814,1714,2474,2456,2044,0,2066,2464,2092,2894,2448,2494]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x98 : Array ℕ:=#[1422,649,170,64,0,924,1416,936,943,930,492,1410,948,0,1498,649,943]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x99 : Array ℕ:=#[264,1434,1072,2896,1800,649,450,0,792,186,649,1832,1898,649,943,978,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x100 : Array ℕ:=#[632,2672,742,0,649,1456,943,649,10,1118,1302,0,686,236,649,602,2898]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x101 : Array ℕ:=#[2700,2820,44,0,1852,2688,1484,1382,649,2694,943,762,0,908,649,474,2900]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x102 : Array ℕ:=#[2902,943,649,336,0,2518,896,2368,2384,649,1742,372,0,1370,750,856,1532]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x103 : Array ℕ:=#[2832,0,1794,70,649,943,2904,954,2828,2838,0,256,176,1428,649,1062,1826]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x104 : Array ℕ:=#[2684,1860,2906,1492,1390,649,0,943,770,1350,916,649,482,164,0,58,52]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x105 : Array ℕ:=#[1400,160,448,280,786,1340,943,654,0,410,1368,1476,2908,1848,2676,30,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x106 : Array ℕ:=#[2596,649,0,649,1764,1812,804,1910,1994,552,0,656,990,34,462,2910,943]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x107 : Array ℕ:=#[0,1372,2520,752,898,858,2370,1534,2386,0,649,943,1744,649,374,338,1632]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x108 : Array ℕ:=#[943,649,2542,2534,2526,904,2510,0,649,2502,2550,2912,1378,758,470,0,1480]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x109 : Array ℕ:=#[649,2642,943,649,590,2654,508,0,1254,2216,1136,649,2914,224,1106,649,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x110 : Array ℕ:=#[0,1538,1000,1636,1748,2390,1580,1658,0,2396,862,2120,378,2916,2374,2718,342]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row4x111 : Array ℕ:=#[846,882,2918,2062,2084,2140,0,326,362,398,1732,666,432,2088,0,1522,2158]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
def rank4 (x : ℕ) : ℕ:=
  let r:=x%1001
  let k:=x/1001
  (if r<487 then (if r<215 then (if r<136 then (if r<80 then (if r<45 then (if r<9 then (if r=5 then row4x0.getD k 0 else 0) else (if r<16 then (if r=9 then row4x1.getD k 0 else 0) else (if r=16 then row4x2.getD k 0 else 0))) else (if r<73 then (if r<61 then (if r=45 then row4x3.getD k 0 else 0) else (if r=61 then row4x4.getD k 0 else 0)) else (if r<75 then (if r=73 then row4x5.getD k 0 else 0) else (if r=75 then row4x6.getD k 0 else 0)))) else (if r<100 then (if r<86 then (if r=80 then row4x7.getD k 0 else 0) else (if r<93 then (if r=86 then row4x8.getD k 0 else 0) else (if r=93 then row4x9.getD k 0 else 0))) else (if r<122 then (if r<102 then (if r=100 then row4x10.getD k 0 else 0) else (if r=102 then row4x11.getD k 0 else 0)) else (if r<128 then (if r=122 then row4x12.getD k 0 else 0) else (if r=128 then row4x13.getD k 0 else 0))))) else (if r<179 then (if r<152 then (if r<138 then (if r=136 then row4x14.getD k 0 else 0) else (if r<150 then (if r=138 then row4x15.getD k 0 else 0) else (if r=150 then row4x16.getD k 0 else 0))) else (if r<159 then (if r<157 then (if r=152 then row4x17.getD k 0 else 0) else (if r=157 then row4x18.getD k 0 else 0)) else (if r<170 then (if r=159 then row4x19.getD k 0 else 0) else (if r=170 then row4x20.getD k 0 else 0)))) else (if r<193 then (if r<180 then (if r=179 then row4x21.getD k 0 else 0) else (if r<185 then (if r=180 then row4x22.getD k 0 else 0) else (if r=185 then row4x23.getD k 0 else 0))) else (if r<213 then (if r<205 then (if r=193 then row4x24.getD k 0 else 0) else (if r=205 then row4x25.getD k 0 else 0)) else (if r<214 then (if r=213 then row4x26.getD k 0 else 0) else (if r=214 then row4x27.getD k 0 else 0)))))) else (if r<359 then (if r<289 then (if r<254 then (if r<236 then (if r=215 then row4x28.getD k 0 else 0) else (if r<248 then (if r=236 then row4x29.getD k 0 else 0) else (if r=248 then row4x30.getD k 0 else 0))) else (if r<270 then (if r<256 then (if r=254 then row4x31.getD k 0 else 0) else (if r=256 then row4x32.getD k 0 else 0)) else (if r<276 then (if r=270 then row4x33.getD k 0 else 0) else (if r=276 then row4x34.getD k 0 else 0)))) else (if r<306 then (if r<292 then (if r=289 then row4x35.getD k 0 else 0) else (if r<304 then (if r=292 then row4x36.getD k 0 else 0) else (if r=304 then row4x37.getD k 0 else 0))) else (if r<334 then (if r<333 then (if r=306 then row4x38.getD k 0 else 0) else (if r=333 then row4x39.getD k 0 else 0)) else (if r<353 then (if r=334 then row4x40.getD k 0 else 0) else (if r=353 then row4x41.getD k 0 else 0))))) else (if r<443 then (if r<401 then (if r<367 then (if r=359 then row4x42.getD k 0 else 0) else (if r<388 then (if r=367 then row4x43.getD k 0 else 0) else (if r=388 then row4x44.getD k 0 else 0))) else (if r<430 then (if r<424 then (if r=401 then row4x45.getD k 0 else 0) else (if r=424 then row4x46.getD k 0 else 0)) else (if r<436 then (if r=430 then row4x47.getD k 0 else 0) else (if r=436 then row4x48.getD k 0 else 0)))) else (if r<460 then (if r<444 then (if r=443 then row4x49.getD k 0 else 0) else (if r<445 then (if r=444 then row4x50.getD k 0 else 0) else (if r=445 then row4x51.getD k 0 else 0))) else (if r<478 then (if r<465 then (if r=460 then row4x52.getD k 0 else 0) else (if r=465 then row4x53.getD k 0 else 0)) else (if r<479 then (if r=478 then row4x54.getD k 0 else 0) else (if r=479 then row4x55.getD k 0 else 0))))))) else (if r<752 then (if r<625 then (if r<570 then (if r<542 then (if r<488 then (if r=487 then row4x56.getD k 0 else 0) else (if r<523 then (if r=488 then row4x57.getD k 0 else 0) else (if r=523 then row4x58.getD k 0 else 0))) else (if r<555 then (if r<548 then (if r=542 then row4x59.getD k 0 else 0) else (if r=548 then row4x60.getD k 0 else 0)) else (if r<556 then (if r=555 then row4x61.getD k 0 else 0) else (if r=556 then row4x62.getD k 0 else 0)))) else (if r<599 then (if r<578 then (if r=570 then row4x63.getD k 0 else 0) else (if r<590 then (if r=578 then row4x64.getD k 0 else 0) else (if r=590 then row4x65.getD k 0 else 0))) else (if r<614 then (if r<600 then (if r=599 then row4x66.getD k 0 else 0) else (if r=600 then row4x67.getD k 0 else 0)) else (if r<619 then (if r=614 then row4x68.getD k 0 else 0) else (if r=619 then row4x69.getD k 0 else 0))))) else (if r<698 then (if r<642 then (if r<632 then (if r=625 then row4x70.getD k 0 else 0) else (if r<639 then (if r=632 then row4x71.getD k 0 else 0) else (if r=639 then row4x72.getD k 0 else 0))) else (if r<661 then (if r<647 then (if r=642 then row4x73.getD k 0 else 0) else (if r=647 then row4x74.getD k 0 else 0)) else (if r<674 then (if r=661 then row4x75.getD k 0 else 0) else (if r=674 then row4x76.getD k 0 else 0)))) else (if r<716 then (if r<709 then (if r=698 then row4x77.getD k 0 else 0) else (if r<710 then (if r=709 then row4x78.getD k 0 else 0) else (if r=710 then row4x79.getD k 0 else 0))) else (if r<738 then (if r<718 then (if r=716 then row4x80.getD k 0 else 0) else (if r=718 then row4x81.getD k 0 else 0)) else (if r<744 then (if r=738 then row4x82.getD k 0 else 0) else (if r=744 then row4x83.getD k 0 else 0)))))) else (if r<892 then (if r<828 then (if r<795 then (if r<775 then (if r=752 then row4x84.getD k 0 else 0) else (if r<787 then (if r=775 then row4x85.getD k 0 else 0) else (if r=787 then row4x86.getD k 0 else 0))) else (if r<815 then (if r<809 then (if r=795 then row4x87.getD k 0 else 0) else (if r=809 then row4x88.getD k 0 else 0)) else (if r<821 then (if r=815 then row4x89.getD k 0 else 0) else (if r=821 then row4x90.getD k 0 else 0)))) else (if r<872 then (if r<829 then (if r=828 then row4x91.getD k 0 else 0) else (if r<852 then (if r=829 then row4x92.getD k 0 else 0) else (if r=852 then row4x93.getD k 0 else 0))) else (if r<878 then (if r<873 then (if r=872 then row4x94.getD k 0 else 0) else (if r=873 then row4x95.getD k 0 else 0)) else (if r<886 then (if r=878 then row4x96.getD k 0 else 0) else (if r=886 then row4x97.getD k 0 else 0))))) else (if r<933 then (if r<907 then (if r<898 then (if r=892 then row4x98.getD k 0 else 0) else (if r<906 then (if r=898 then row4x99.getD k 0 else 0) else (if r=906 then row4x100.getD k 0 else 0))) else (if r<920 then (if r<908 then (if r=907 then row4x101.getD k 0 else 0) else (if r=908 then row4x102.getD k 0 else 0)) else (if r<929 then (if r=920 then row4x103.getD k 0 else 0) else (if r=929 then row4x104.getD k 0 else 0)))) else (if r<982 then (if r<955 then (if r=933 then row4x105.getD k 0 else 0) else (if r<969 then (if r=955 then row4x106.getD k 0 else 0) else (if r=969 then row4x107.getD k 0 else 0))) else (if r<985 then (if r<983 then (if r=982 then row4x108.getD k 0 else 0) else (if r=983 then row4x109.getD k 0 else 0)) else (if r<997 then (if r=985 then row4x110.getD k 0 else 0) else (if r=997 then row4x111.getD k 0 else 0))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def flag4 := digitRow 17017 rank4 keep4
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x0 : (liftDomain 1001 17 [5]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x1 : (liftDomain 1001 17 [9]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x2 : (liftDomain 1001 17 [16]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x3 : (liftDomain 1001 17 [45]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x4 : (liftDomain 1001 17 [61]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x5 : (liftDomain 1001 17 [73]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x6 : (liftDomain 1001 17 [75]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x7 : (liftDomain 1001 17 [80]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x8 : (liftDomain 1001 17 [86]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x9 : (liftDomain 1001 17 [93]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x10 : (liftDomain 1001 17 [100]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x11 : (liftDomain 1001 17 [102]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x12 : (liftDomain 1001 17 [122]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x13 : (liftDomain 1001 17 [128]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x14 : (liftDomain 1001 17 [136]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x15 : (liftDomain 1001 17 [138]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x16 : (liftDomain 1001 17 [150]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x17 : (liftDomain 1001 17 [152]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x18 : (liftDomain 1001 17 [157]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x19 : (liftDomain 1001 17 [159]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x20 : (liftDomain 1001 17 [170]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x21 : (liftDomain 1001 17 [179]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x22 : (liftDomain 1001 17 [180]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x23 : (liftDomain 1001 17 [185]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x24 : (liftDomain 1001 17 [193]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x25 : (liftDomain 1001 17 [205]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x26 : (liftDomain 1001 17 [213]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x27 : (liftDomain 1001 17 [214]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x28 : (liftDomain 1001 17 [215]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x29 : (liftDomain 1001 17 [236]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x30 : (liftDomain 1001 17 [248]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x31 : (liftDomain 1001 17 [254]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x32 : (liftDomain 1001 17 [256]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x33 : (liftDomain 1001 17 [270]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x34 : (liftDomain 1001 17 [276]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x35 : (liftDomain 1001 17 [289]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x36 : (liftDomain 1001 17 [292]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x37 : (liftDomain 1001 17 [304]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x38 : (liftDomain 1001 17 [306]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x39 : (liftDomain 1001 17 [333]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x40 : (liftDomain 1001 17 [334]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x41 : (liftDomain 1001 17 [353]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x42 : (liftDomain 1001 17 [359]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x43 : (liftDomain 1001 17 [367]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x44 : (liftDomain 1001 17 [388]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x45 : (liftDomain 1001 17 [401]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x46 : (liftDomain 1001 17 [424]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x47 : (liftDomain 1001 17 [430]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x48 : (liftDomain 1001 17 [436]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x49 : (liftDomain 1001 17 [443]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x50 : (liftDomain 1001 17 [444]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x51 : (liftDomain 1001 17 [445]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x52 : (liftDomain 1001 17 [460]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x53 : (liftDomain 1001 17 [465]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x54 : (liftDomain 1001 17 [478]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x55 : (liftDomain 1001 17 [479]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x56 : (liftDomain 1001 17 [487]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x57 : (liftDomain 1001 17 [488]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x58 : (liftDomain 1001 17 [523]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x59 : (liftDomain 1001 17 [542]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x60 : (liftDomain 1001 17 [548]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x61 : (liftDomain 1001 17 [555]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x62 : (liftDomain 1001 17 [556]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x63 : (liftDomain 1001 17 [570]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x64 : (liftDomain 1001 17 [578]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x65 : (liftDomain 1001 17 [590]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x66 : (liftDomain 1001 17 [599]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x67 : (liftDomain 1001 17 [600]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x68 : (liftDomain 1001 17 [614]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x69 : (liftDomain 1001 17 [619]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x70 : (liftDomain 1001 17 [625]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x71 : (liftDomain 1001 17 [632]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x72 : (liftDomain 1001 17 [639]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x73 : (liftDomain 1001 17 [642]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x74 : (liftDomain 1001 17 [647]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x75 : (liftDomain 1001 17 [661]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x76 : (liftDomain 1001 17 [674]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x77 : (liftDomain 1001 17 [698]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x78 : (liftDomain 1001 17 [709]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x79 : (liftDomain 1001 17 [710]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x80 : (liftDomain 1001 17 [716]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x81 : (liftDomain 1001 17 [718]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x82 : (liftDomain 1001 17 [738]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x83 : (liftDomain 1001 17 [744]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x84 : (liftDomain 1001 17 [752]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x85 : (liftDomain 1001 17 [775]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x86 : (liftDomain 1001 17 [787]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x87 : (liftDomain 1001 17 [795]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x88 : (liftDomain 1001 17 [809]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x89 : (liftDomain 1001 17 [815]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x90 : (liftDomain 1001 17 [821]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x91 : (liftDomain 1001 17 [828]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x92 : (liftDomain 1001 17 [829]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x93 : (liftDomain 1001 17 [852]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x94 : (liftDomain 1001 17 [872]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x95 : (liftDomain 1001 17 [873]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x96 : (liftDomain 1001 17 [878]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x97 : (liftDomain 1001 17 [886]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x98 : (liftDomain 1001 17 [892]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x99 : (liftDomain 1001 17 [898]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x100 : (liftDomain 1001 17 [906]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x101 : (liftDomain 1001 17 [907]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x102 : (liftDomain 1001 17 [908]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x103 : (liftDomain 1001 17 [920]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x104 : (liftDomain 1001 17 [929]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x105 : (liftDomain 1001 17 [933]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x106 : (liftDomain 1001 17 [955]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x107 : (liftDomain 1001 17 [969]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x108 : (liftDomain 1001 17 [982]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x109 : (liftDomain 1001 17 [983]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x110 : (liftDomain 1001 17 [985]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok4x111 : (liftDomain 1001 17 [997]).all flag4=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem valid4 : (liftDomain 1001 17 keep3).all (digitRow 17017 rank4 keep4)=true:=by
  exact (rank_blocks_cons ok4x0 (rank_blocks_cons ok4x1 (rank_blocks_cons ok4x2 (rank_blocks_cons ok4x3 (rank_blocks_cons ok4x4 (rank_blocks_cons ok4x5 (rank_blocks_cons ok4x6 (rank_blocks_cons ok4x7 (rank_blocks_cons ok4x8 (rank_blocks_cons ok4x9 (rank_blocks_cons ok4x10 (rank_blocks_cons ok4x11 (rank_blocks_cons ok4x12 (rank_blocks_cons ok4x13 (rank_blocks_cons ok4x14 (rank_blocks_cons ok4x15 (rank_blocks_cons ok4x16 (rank_blocks_cons ok4x17 (rank_blocks_cons ok4x18 (rank_blocks_cons ok4x19 (rank_blocks_cons ok4x20 (rank_blocks_cons ok4x21 (rank_blocks_cons ok4x22 (rank_blocks_cons ok4x23 (rank_blocks_cons ok4x24 (rank_blocks_cons ok4x25 (rank_blocks_cons ok4x26 (rank_blocks_cons ok4x27 (rank_blocks_cons ok4x28 (rank_blocks_cons ok4x29 (rank_blocks_cons ok4x30 (rank_blocks_cons ok4x31 (rank_blocks_cons ok4x32 (rank_blocks_cons ok4x33 (rank_blocks_cons ok4x34 (rank_blocks_cons ok4x35 (rank_blocks_cons ok4x36 (rank_blocks_cons ok4x37 (rank_blocks_cons ok4x38 (rank_blocks_cons ok4x39 (rank_blocks_cons ok4x40 (rank_blocks_cons ok4x41 (rank_blocks_cons ok4x42 (rank_blocks_cons ok4x43 (rank_blocks_cons ok4x44 (rank_blocks_cons ok4x45 (rank_blocks_cons ok4x46 (rank_blocks_cons ok4x47 (rank_blocks_cons ok4x48 (rank_blocks_cons ok4x49 (rank_blocks_cons ok4x50 (rank_blocks_cons ok4x51 (rank_blocks_cons ok4x52 (rank_blocks_cons ok4x53 (rank_blocks_cons ok4x54 (rank_blocks_cons ok4x55 (rank_blocks_cons ok4x56 (rank_blocks_cons ok4x57 (rank_blocks_cons ok4x58 (rank_blocks_cons ok4x59 (rank_blocks_cons ok4x60 (rank_blocks_cons ok4x61 (rank_blocks_cons ok4x62 (rank_blocks_cons ok4x63 (rank_blocks_cons ok4x64 (rank_blocks_cons ok4x65 (rank_blocks_cons ok4x66 (rank_blocks_cons ok4x67 (rank_blocks_cons ok4x68 (rank_blocks_cons ok4x69 (rank_blocks_cons ok4x70 (rank_blocks_cons ok4x71 (rank_blocks_cons ok4x72 (rank_blocks_cons ok4x73 (rank_blocks_cons ok4x74 (rank_blocks_cons ok4x75 (rank_blocks_cons ok4x76 (rank_blocks_cons ok4x77 (rank_blocks_cons ok4x78 (rank_blocks_cons ok4x79 (rank_blocks_cons ok4x80 (rank_blocks_cons ok4x81 (rank_blocks_cons ok4x82 (rank_blocks_cons ok4x83 (rank_blocks_cons ok4x84 (rank_blocks_cons ok4x85 (rank_blocks_cons ok4x86 (rank_blocks_cons ok4x87 (rank_blocks_cons ok4x88 (rank_blocks_cons ok4x89 (rank_blocks_cons ok4x90 (rank_blocks_cons ok4x91 (rank_blocks_cons ok4x92 (rank_blocks_cons ok4x93 (rank_blocks_cons ok4x94 (rank_blocks_cons ok4x95 (rank_blocks_cons ok4x96 (rank_blocks_cons ok4x97 (rank_blocks_cons ok4x98 (rank_blocks_cons ok4x99 (rank_blocks_cons ok4x100 (rank_blocks_cons ok4x101 (rank_blocks_cons ok4x102 (rank_blocks_cons ok4x103 (rank_blocks_cons ok4x104 (rank_blocks_cons ok4x105 (rank_blocks_cons ok4x106 (rank_blocks_cons ok4x107 (rank_blocks_cons ok4x108 (rank_blocks_cons ok4x109 (rank_blocks_cons ok4x110 (rank_blocks_cons ok4x111 (by rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end OMA.Weight257Frontier.ThreeSeven

/- Sparse rank certificate, checked independently for each residue of the preceding modulus. -/
namespace OMA.Weight257Frontier.ThreeSeven
open OMA.Weight257Frontier

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
def keep5 : List ℕ:=[]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x0 : Array ℕ:=#[68,90,96,116,0,120,218,322,370,494,496,636,654,828,836,0,868,880,946]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x1 : Array ℕ:=#[954,1008,1098,0,1120,1230,1246,1266,1270,1306,1318,0,1320,740,1354,1440,1548,1554,1594]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x2 : Array ℕ:=#[270,126,1608,1618,1622,1638,1670,0,882,1732,1768,1802,1820,1828,1910,578,1922,408,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x3 : Array ℕ:=#[426,760,1942,1962,150,0,1982,1994,2014,2034,2054,2060,2078,0,2082,2102,2122,2142,2162]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x4 : Array ℕ:=#[420,2174,138,2180,0,590,4,332,2192,2204,656,2216,2228,894,282,0,2240,2252,2264]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x5 : Array ℕ:=#[2274,2284,2288,2298,2308,0,10,2318,2328,2338,2348,2354,2364,2372,160,2382,0,770,436]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x6 : Array ℕ:=#[2566,2614,2730,2748,2754,2900,0,2904,2942,2970,3004,3016,3018,2790,3118,3134,2444,0,3166]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x7 : Array ℕ:=#[3168,1058,700,1190,1508,3176,3316,3378,3390,3424,0,3516,3522,968,3532,3536,1400,3594,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x8 : Array ℕ:=#[3032,3634,0,3654,3746,3782,3916,3816,3934,3940,0,3976,2386,3986,4022,4090,4092,2816,2470]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x9 : Array ℕ:=#[4134,848,0,474,4138,4180,350,4194,70,302,808,48,198,0,926,4202,616,4242,4276]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x10 : Array ℕ:=#[4310,1894,1804,1752,4338,1654,4380,0,254,392,562,4446,1786,1716,4452,0,4502,4506,4516]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x11 : Array ℕ:=#[3102,2714,2954,0,4536,4540,3150,4554,2774,2598,2926,0,2732,2988,4560,2884,4568,2550,4596]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x12 : Array ℕ:=#[2172,2238,2226,2190,0,418,4602,2214,330,2178,2262,280,0,2,136,2250,892,2202,588]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x13 : Array ℕ:=#[3630,4614,3028,3936,2466,3930,2812,3812,0,3912,4086,3778,4018,3742,3982,3650,0,4618,3972]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x14 : Array ℕ:=#[2256,4622,130,886,582,2232,2184,412,2208,0,274,4626,2244,2196,2166,2220,4630,0,324]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x15 : Array ℕ:=#[4666,4684,4692,4722,4802,1452,4832,0,3460,3322,1134,4842,4846,4862,3262,0,3538,4884,4920]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x16 : Array ℕ:=#[4772,4486,4942,1770,546,238,4364,4322,0,4294,4992,3226,1700,4430,376,5028,0,1736,1878]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x17 : Array ℕ:=#[1626,1720,5032,396,1596,1658,1756,1898,5036,0,5040,1790,566,258,5044,5048,1808,0,5052]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x18 : Array ℕ:=#[2056,2010,5068,1938,2158,2098,2074,2030,1978,1958,0,2118,5074,2050,1990,146,756,2138,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x19 : Array ℕ:=#[4082,3808,2462,4610,0,3978,3774,5098,3926,3024,3968,3646,4014,3908,2808,0,3626,5102,3738]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x20 : Array ℕ:=#[0,4152,5108,5118,4214,5122,5132,780,0,4248,446,5136,20,5146,4106,5150,5154,170,5164]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x21 : Array ℕ:=#[952,0,1228,1552,1316,5202,1438,1268,1006,738,1244,1592,0,1118,1546,1304,1096,1352,1264]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x22 : Array ℕ:=#[3156,0,2434,3124,3108,2780,5208,3006,2994,2960,2932,5214,0,2890,5220,2738,2720,2604,2556]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x23 : Array ℕ:=#[5222,5224,2818,4024,0,3656,5226,3034,5228,5230,5232,5234,0,5236,2472,3818,5238,5240,2388]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x24 : Array ℕ:=#[5252,5264,3274,5276,5288,3334,1014,0,5300,664,5310,5322,1146,1356,5334,1464,3550,3472,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x25 : Array ℕ:=#[0,5340,5346,4808,5352,5358,3238,4778,0,4698,5362,5368,5374,5380,5382,4642,5394,4896,3436]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x26 : Array ℕ:=#[5396,1202,5408,5420,5432,1326,1070,1278,1520,5444,0,1566,5454,712,980,5458,1412,5176,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x27 : Array ℕ:=#[844,804,4130,298,4272,0,4238,4190,612,346,4198,4176,922,0,5460,470,194,5488,44]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x28 : Array ℕ:=#[0,1284,5492,718,1418,5498,5504,1076,0,5506,5512,5518,5524,1332,1526,1572,986,5182,1208]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x29 : Array ℕ:=#[5304,1140,5328,3544,5526,5258,5270,3328,5532,0,5316,5538,1458,3466,5246,3268,5282,0,5294]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x30 : Array ℕ:=#[268,1818,1636,406,1766,1616,576,0,124,1826,1668,5548,1800,1620,1920,1730,1606,1908,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x31 : Array ℕ:=#[0,5550,3876,2416,2850,3706,5558,5608,2516,2640,5654,0,3068,5660,2680,5670,3836,4050,5712]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x32 : Array ℕ:=#[1236,1220,1110,5194,1088,998,0,1584,5716,1538,1430,1344,730,5724,0,1308,1296,5736,1256]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x33 : Array ℕ:=#[2898,2612,2442,0,2940,2752,2564,3132,3014,2902,2746,3164,3116,3002,0,2728,5744,2788,2968]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x34 : Array ℕ:=#[3734,3964,2458,3904,0,3622,3922,4078,3642,4606,2804,3770,0,3020,3804,4010,5758,5786,5094]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x35 : Array ℕ:=#[2504,5796,5700,2838,2628,2668,5812,3694,5642,0,5840,5844,5872,5888,3864,5596,3056,0,2404]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x36 : Array ℕ:=#[3050,5590,3858,5882,5866,0,5834,5898,5636,3688,5806,2662,2622,0,5694,5790,2498,5916,5926]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x37 : Array ℕ:=#[5530,0,5302,3266,5536,3326,3542,5292,5244,5314,5268,5326,0,3464,5930,5256,1138,5280,1456]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x38 : Array ℕ:=#[5934,5948,3290,0,5950,3352,1032,5964,5978,674,5992,3398,1164,1374,0,1482,3568,3490,6012]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x39 : Array ℕ:=#[3682,2656,6028,0,5910,6040,3852,5860,5828,5630,5800,0,5688,2492,5920,5584,5876,6042,5892]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x40 : Array ℕ:=#[1672,4744,6064,6078,6096,6118,6134,518,3198,1850,0,4402,4458,6156,5000,6160,4964,6182,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x41 : Array ℕ:=#[0,4442,1890,558,4306,388,4512,250,0,6186,4498,4376,6198,1650,4448,4334,1712,1748,1782]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x42 : Array ℕ:=#[6212,0,1386,6216,1176,3302,3410,6218,6234,6250,686,6264,0,3502,6276,3580,1044,1494,3364]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x43 : Array ℕ:=#[0,3122,2554,5218,2930,5206,2432,2602,2888,2958,2778,0,2718,6280,2992,3106,3154,2736,5212]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x44 : Array ℕ:=#[1276,0,5452,1324,5174,6290,5418,5456,1518,1200,710,1068,0,1564,5430,1410,5442,5406,978]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x45 : Array ℕ:=#[4066,3792,2446,6292,5746,6294,3758,5082,6296,0,3952,6298,3998,3892,2792,5774,3610,0,3722]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x46 : Array ℕ:=#[4188,842,920,6324,5486,4196,296,468,610,802,0,4236,42,4174,4270,192,344,4128,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x47 : Array ℕ:=#[0,2376,2332,2292,6328,2342,2302,764,0,6332,430,2358,6336,2268,2366,2312,2278,154,2322]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x48 : Array ℕ:=#[1874,5024,1696,4290,4360,0,4768,6340,4426,4988,4318,542,4482,0,372,3222,6346,234,4938]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x49 : Array ℕ:=#[4416,4928,4978,1864,0,5014,532,1686,4472,4280,6360,4350,0,6362,3212,4758,6376,6390,224]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x50 : Array ℕ:=#[2702,6400,2586,2976,2538,0,3138,2914,6410,4584,6420,4542,6430,2872,3090,4524,0,6440,6450]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x51 : Array ℕ:=#[0,6034,6460,2690,2526,5578,5822,2650,0,3846,4572,2860,5904,2574,5624,6022,3078,5854,3676]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x52 : Array ℕ:=#[6466,936,644,208,58,818,312,80,0,360,6470,6480,484,106,858,6490,0,870,626]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x53 : Array ℕ:=#[5320,0,5274,6494,5332,5308,1012,3272,3470,0,662,3332,5262,3548,1144,5298,5286,5250,1462]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x54 : Array ℕ:=#[122,1764,266,1728,5546,0,404,6502,1918,1666,574,1634,1906,0,1824,1614,1816,1604,1798]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x55 : Array ℕ:=#[4172,800,0,840,342,40,608,5484,4186,190,4234,466,6322,0,4268,6524,294,918,4126]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x56 : Array ℕ:=#[4232,606,0,916,6542,188,38,798,292,6320,0,340,4170,6522,464,5482,838,4124,4266]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x57 : Array ℕ:=#[0,6496,6544,1900,6546,1598,568,1722,0,1912,1758,6548,398,1792,1628,5540,1810,1660,260]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x58 : Array ℕ:=#[386,4440,1710,6196,0,4304,6556,4332,4374,248,556,1780,0,4496,4510,1888,1746,1648,6184]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x59 : Array ℕ:=#[2266,6330,2340,2374,2276,6334,0,6326,6558,2310,2356,762,2290,2320,0,428,2300,2330,152]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x60 : Array ℕ:=#[214,112,64,864,824,0,318,5998,86,876,832,632,366,0,92,942,6564,650,490]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x61 : Array ℕ:=#[4902,6570,6576,4784,6582,0,6588,4866,4814,3244,4704,6590,4648,3442,6596,6602,0,6608,6614]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x62 : Array ℕ:=#[4116,908,0,6514,4258,6534,6312,456,4224,180,0,5474,598,30,6624,6632,6634,790,4162]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x63 : Array ℕ:=#[4818,6638,6642,6646,4906,6650,0,3446,6654,3248,4870,4670,4788,6658,0,4848,6662,4652,4708]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x64 : Array ℕ:=#[1170,1488,6258,3296,3358,0,3404,6206,3496,6672,6682,6270,6228,1380,3574,6244,0,1038,680]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x65 : Array ℕ:=#[6688,0,6142,6082,6696,6104,6704,6120,4950,504,6168,3184,0,1836,6712,6720,4730,4388,6050]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x66 : Array ℕ:=#[1772,1738,1702,4324,6722,1640,6188,4366,4488,6724,0,240,6726,378,4296,548,1880,4432,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x67 : Array ℕ:=#[1074,6730,5522,5496,5180,5510,716,1570,0,1282,1330,5502,1206,5516,1416,984,0,5490,1524]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x68 : Array ℕ:=#[6734,1224,1588,6738,1240,948,734,1260,1002,1348,0,1092,1434,1300,5198,1542,1312,1114,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x69 : Array ℕ:=#[2822,6742,0,6744,5562,2392,5674,6748,5612,6752,3822,4028,6756,0,3660,6760,6764,3038,2476]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x70 : Array ℕ:=#[5606,0,3066,3704,4048,5652,2414,5668,2514,0,5658,5556,5710,6784,2848,3834,2638,3874,2678]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x71 : Array ℕ:=#[6792,694,1502,3310,3384,6800,0,3526,1394,6808,1052,1184,3170,3372,3418,3510,962,0,3588]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x72 : Array ℕ:=#[6072,6112,512,1844,4396,6150,0,6176,6812,6058,6090,6128,3192,6820,0,4994,4958,6826,4738]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x73 : Array ℕ:=#[2272,2362,0,768,2346,2296,2380,2326,2282,2370,0,434,2352,2306,6830,2336,2286,158,2316]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x74 : Array ℕ:=#[2636,5708,2512,4046,5604,0,5554,5666,3702,2676,2846,5656,2412,3064,3872,6782,0,5650,6848]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x75 : Array ℕ:=#[3300,0,1042,6852,6232,1174,6210,3578,6262,0,6214,3362,6274,684,3408,1384,1492,3500,6248]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x76 : Array ℕ:=#[0,66,6854,634,320,114,944,834,0,216,94,878,826,492,118,88,866,652,368]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x77 : Array ℕ:=#[4530,2544,6860,0,4590,6866,3144,3096,2982,4548,2708,0,2768,2948,2878,2592,6872,4562,2920]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x78 : Array ℕ:=#[2210,888,4598,2246,414,132,6874,0,2186,6876,2222,276,2234,2258,2168,0,584,326,2198]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x79 : Array ℕ:=#[4952,6084,4390,0,6122,6144,4732,3186,6878,6066,6814,6170,6106,6880,0,506,6882,6052,1838]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x80 : Array ℕ:=#[2984,0,4564,2770,3098,6884,6886,4556,3146,2546,2594,2710,0,4532,2880,4550,4592,2922,2950]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x81 : Array ℕ:=#[974,1514,5402,0,5438,5414,1406,6286,5426,5170,1560,0,6892,5448,1064,6898,706,1272,1196]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x82 : Array ℕ:=#[1582,1234,728,996,5734,1428,5192,0,5714,1218,5722,6908,1254,1342,1086,1294,1536,1108,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x83 : Array ℕ:=#[0,5996,212,364,6912,648,830,862,940,84,110,0,316,488,630,822,6562,874,62]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x84 : Array ℕ:=#[526,4410,6920,1680,4922,3206,4466,4972,4752,0,1858,6370,6354,6928,6384,4344,5008,0,6932]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x85 : Array ℕ:=#[3938,3780,3632,0,2384,3932,3744,3030,4088,3974,3814,3652,2468,4020,0,3914,6934,2814,3984]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x86 : Array ℕ:=#[0,3520,3174,3592,6938,1188,3534,3388,1056,966,3314,0,3514,1506,1398,3422,698,3530,3376]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x87 : Array ℕ:=#[300,4178,846,614,196,0,4136,4132,4200,46,4192,472,4274,924,806,348,0,4240,6940]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x88 : Array ℕ:=#[4264,462,0,36,6946,4122,6520,6318,186,604,0,4168,290,6540,4230,5480,338,796,914]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x89 : Array ℕ:=#[0,4404,1674,3200,4966,6948,6364,6922,0,6950,520,6914,6952,4460,4746,1852,6348,6378,5002]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x90 : Array ℕ:=#[2294,2360,0,2350,2280,2344,2270,2334,432,2324,766,2314,6828,0,2378,6954,156,2304,2368]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x91 : Array ℕ:=#[3918,4006,3618,3800,6964,0,3900,6976,2454,3766,3960,2800,3730,0,5090,3638,5782,4074,5754]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x92 : Array ℕ:=#[5922,5632,5912,5894,2494,5830,0,6978,5690,5862,6980,5878,2618,3854,2658,5586,5802,0,3684]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x93 : Array ℕ:=#[6138,3180,6984,6164,6684,500,6046,4946,4384,0,4726,6700,6716,6100,6708,6692,1832,0,6988]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x94 : Array ℕ:=#[6438,2870,4582,0,6398,6996,6428,6408,2536,2700,4522,0,2912,2974,6448,3088,6418,3136,2584]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x95 : Array ℕ:=#[3988,3600,0,6998,7000,3882,7002,2422,3748,3942,2756,3712,7004,0,7006,5764,4056,7008,7010]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x96 : Array ℕ:=#[1682,6372,528,4754,5010,3208,7012,0,1860,7014,4974,4346,4924,6356,4412,0,220,4468,6386]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x97 : Array ℕ:=#[4076,3732,0,3620,5784,2802,3902,4008,3640,3962,0,3920,5092,3768,7016,5756,4604,2456,3802]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x98 : Array ℕ:=#[3668,2484,6772,0,4036,7020,2830,5570,5620,7022,7030,6838,2400,7038,0,3046,7046,5682,3830]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x99 : Array ℕ:=#[3724,3894,7056,7066,6970,4000,5084,2448,3612,0,3760,3794,5776,3954,6958,4068,2794,0,5748]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x100 : Array ℕ:=#[0,3444,4816,4786,6648,4650,4868,6644,0,6652,6636,6656,7068,4706,4668,4904,6660,3246,6640]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x101 : Array ℕ:=#[3692,2502,5870,2666,0,5838,2836,5594,5640,5794,5886,5810,0,5842,2626,3054,7072,5698,3862]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x102 : Array ℕ:=#[4954,0,6068,6124,1840,7074,7076,6822,6054,6108,3188,4392,0,6172,4734,6086,508,6816,6146]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x103 : Array ℕ:=#[3114,3012,2938,2896,2726,3162,3130,0,2966,7080,2744,2562,2440,2786,3000,0,2750,2610,5742]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x104 : Array ℕ:=#[5446,5168,5412,1512,704,6890,5424,5436,972,6896,0,6284,7084,1194,1062,1558,1404,5400,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x105 : Array ℕ:=#[7090,2582,6446,4520,6426,4580,0,2972,2698,6994,2868,6416,2910,2534,6396,6436,3086,0,6406]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x106 : Array ℕ:=#[4300,0,7092,4492,6192,7096,1706,1776,4436,552,382,244,0,4370,1644,4328,1742,6552,1884]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x107 : Array ℕ:=#[1288,1212,990,1530,0,5728,1102,6902,1422,7100,1248,5186,1576,1336,7104,0,1080,7108,722]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x108 : Array ℕ:=#[6836,5568,0,3828,7112,7028,2828,6770,5680,7036,0,7018,2482,7044,2398,5618,4034,3666,3044]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x109 : Array ℕ:=#[960,0,1392,3382,6790,3508,1182,3524,3308,3586,3416,1050,0,1500,7118,3370,6806,6798,692]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x110 : Array ℕ:=#[1178,3366,3504,7114,6786,1496,0,7120,1388,1046,7122,3412,956,3582,688,3304,6794,0,6802]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x111 : Array ℕ:=#[0,356,932,480,54,6486,76,622,0,640,102,814,7128,7134,6462,6476,204,854,308]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x112 : Array ℕ:=#[0,7136,4654,4790,3448,7138,7140,4672,0,7142,4850,4872,7144,4820,1122,3250,4908,4710,7146]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x113 : Array ℕ:=#[7054,6956,2430,3720,5772,3996,0,3756,7064,4064,3608,3890,3950,5080,0,3790,6968,2764,7154]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x114 : Array ℕ:=#[5290,5528,7156,3324,5278,5266,3264,5254,5242,0,3462,3540,1454,5324,5534,1136,5312,0,5928]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x115 : Array ℕ:=#[6674,1148,6664,666,3474,1016,6200,7158,0,6236,7160,3552,3336,1358,3276,6220,0,6266,1466]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x116 : Array ℕ:=#[6572,0,6566,4700,4898,3240,6610,4810,6604,0,7162,6584,6598,7164,6592,6578,3438,4780,4644]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x117 : Array ℕ:=#[1420,0,1286,7166,5184,6900,1528,720,7102,0,1100,988,7106,1334,7098,5726,1210,1078,1574]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x118 : Array ℕ:=#[5868,2624,5592,3690,0,5836,5696,5884,2664,3052,5638,2500,0,2834,3860,5808,7168,7070,5792]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x119 : Array ℕ:=#[6678,1166,6668,676,3492,1034,0,7170,3400,6240,7172,3570,3354,1376,3292,6224,6254,0,1484]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x120 : Array ℕ:=#[5962,5932,1162,3350,3488,5990,0,1480,5976,5946,1372,1030,6010,3396,0,3566,672,3288,7184]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x121 : Array ℕ:=#[4796,4826,3454,1128,0,3256,7190,4914,4678,4716,1446,7196,0,4836,4856,7202,4878,4660,4686]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x122 : Array ℕ:=#[3554,6202,1150,6222,0,1018,6676,3278,6238,3476,1468,1360,0,668,6268,3338,7204,6666,6252]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x123 : Array ℕ:=#[3100,0,4538,2548,2924,7206,2882,2772,2712,2986,3148,4594,0,4534,4566,2596,2952,4558,4552]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x124 : Array ℕ:=#[1338,1424,1532,0,1578,6904,992,1082,5188,1104,1214,0,1250,5730,1290,7208,7210,5718,724]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x125 : Array ℕ:=#[2496,2620,5634,5864,0,5788,2660,5896,5880,5924,5692,5804,5832,3856,5914,0,3686,7212,5588]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x126 : Array ℕ:=#[2170,0,416,2200,2260,2188,2248,328,2236,0,4600,586,278,7214,890,2176,2224,134,2212]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x127 : Array ℕ:=#[4900,6600,0,4864,4782,6612,6594,4702,6586,6574,6606,3440,3242,0,6568,7216,4646,4812,6580]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x128 : Array ℕ:=#[3494,3356,1168,6242,0,6204,3294,678,3572,6680,3402,6256,1036,1378,6670,0,1486,7218,6226]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x129 : Array ℕ:=#[0,5706,7226,2410,3700,5602,2634,6780,0,5664,4044,6846,3870,2844,5552,2510,5648,3062,2674]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x130 : Array ℕ:=#[1414,1568,1072,1204,5508,0,1328,5494,982,7228,6728,5514,714,1522,5500,5178,0,1280,5520]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x131 : Array ℕ:=#[516,0,4456,6116,6180,7232,6076,6158,3196,4742,6154,6132,0,4400,6094,4962,1848,6062,4998]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x132 : Array ℕ:=#[0,5982,7236,5968,5954,1022,3342,7240,0,3280,5938,7244,6002,3480,3558,1472,7176,1364,1154]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x133 : Array ℕ:=#[2408,2672,0,4042,2632,7224,3060,2842,5662,5600,5704,5646,3868,0,3698,7250,2508,6844,6778]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x134 : Array ℕ:=#[4420,1690,3216,4982,4284,0,4312,4354,228,536,7254,4932,4476,4762,1868,7258,0,5018,7262]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x135 : Array ℕ:=#[2002,2066,2110,748,5060,2022,0,2130,1930,1970,2042,7266,2150,1950,0,7268,2090,7276,7284]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x136 : Array ℕ:=#[5078,4062,3994,0,6966,3948,7062,5770,7052,3788,3888,3754,3718,7152,0,3606,7290,2428,2762]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x137 : Array ℕ:=#[1160,3286,3394,5944,5988,0,670,6008,5974,3486,5960,3564,1028,1478,3348,7182,0,1370,7296]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x138 : Array ℕ:=#[2936,2998,7300,3112,2438,3160,2608,2742,2894,0,2964,3010,2784,3128,5740,2560,2724,0,7078]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x139 : Array ℕ:=#[6510,0,7302,5470,904,7308,4112,176,4158,4220,786,452,0,6308,6628,6530,6620,4254,26]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x140 : Array ℕ:=#[592,896,140,658,6300,334,0,5462,4094,4204,7310,7312,6,284,4182,4140,422,0,4244]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x141 : Array ℕ:=#[7314,4098,5384,7316,438,3228,4144,5124,4632,3426,0,772,12,162,5110,4886,5138,5156,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x142 : Array ℕ:=#[3258,4798,4858,4718,0,4688,4838,4680,1130,4662,3318,4916,3456,4880,7318,0,4828,7320,1448]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x143 : Array ℕ:=#[5410,1060,5434,0,7082,6888,5398,7322,1510,1556,970,5166,1192,5422,0,6282,702,1402,6894]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x144 : Array ℕ:=#[3658,6746,2820,6754,2390,3036,3820,0,6758,5610,6740,7324,5672,2474,4026,5560,6762,6750,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x145 : Array ℕ:=#[3344,5984,1474,5940,1024,0,3560,3282,5956,1156,3482,7292,5970,1366,6004,7326,0,7178,7328]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x146 : Array ℕ:=#[390,1652,1892,4500,1784,252,4336,4308,0,4444,7330,1750,4514,4450,560,4378,0,4504,1714]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x147 : Array ℕ:=#[0,7234,3556,7238,7332,6000,1020,1362,5936,5966,1470,0,5980,3478,3340,1152,7242,5952,7174]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x148 : Array ℕ:=#[6536,32,0,7334,4164,458,7336,4260,600,910,182,792,6314,0,6516,5476,4118,4226,6942]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x149 : Array ℕ:=#[6444,6394,0,7088,2908,4578,7340,2866,4518,6434,2696,2580,2532,0,6404,6414,6424,3084,6992]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x150 : Array ℕ:=#[0,1642,1774,4298,7342,7094,6550,380,4490,4326,4434,0,4368,1704,1882,242,6190,1740,550]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x151 : Array ℕ:=#[0,6174,6070,3190,6148,6824,6088,1842,0,6810,6110,6818,7344,4736,6126,4394,4956,6056,510]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x152 : Array ℕ:=#[7346,4822,4656,4852,7192,4674,3252,3450,0,7198,7348,4712,7186,1124,4792,4874,0,1442,4910]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x153 : Array ℕ:=#[4636,4148,442,5388,0,5160,4890,166,776,3430,5128,3232,0,4102,4210,5142,5114,16,5104]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x154 : Array ℕ:=#[2024,1952,2112,2044,0,2132,7350,5062,2152,2068,1972,7352,0,1984,750,7354,2004,1932,2092]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x155 : Array ℕ:=#[2810,3026,4616,3740,3910,3928,4612,0,4016,7356,2464,3628,3648,3776,3810,0,3970,3980,4084]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x156 : Array ℕ:=#[374,4990,4362,4940,1734,4428,4292,236,4484,0,1698,7358,544,4770,5026,3224,4320,0,1876]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x157 : Array ℕ:=#[5348,5376,4804,5370,5342,5364,5336,0,7360,4694,3432,7362,4892,4774,5390,3234,4638,5354,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x158 : Array ℕ:=#[5366,4776,4806,3434,0,5360,3236,5344,4894,5378,4696,5356,5338,5392,5372,0,5350,7364,4640]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x159 : Array ℕ:=#[5852,2572,3844,5576,6032,3076,5902,0,2524,7368,6020,2858,2648,2688,3674,0,4570,5820,6458]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x160 : Array ℕ:=#[1812,7370,570,6498,5542,1760,1600,0,1630,1914,7372,262,1794,1610,1902,1662,400,1724,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x161 : Array ℕ:=#[7376,2396,6768,6834,2480,7026,3664,0,3826,5616,5678,5566,7042,2826,3042,0,7110,4032,7034]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x162 : Array ℕ:=#[6484,354,202,7126,0,52,7380,6474,812,620,478,306,0,100,74,930,852,7132,638]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x163 : Array ℕ:=#[6338,1872,4480,7384,232,4316,4288,3220,4424,5022,0,4766,4936,540,4358,6344,4986,1694,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x164 : Array ℕ:=#[4546,6864,2542,6870,2766,2980,4588,4528,2590,0,3094,7388,2918,2876,2706,3142,6858,0,2946]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x165 : Array ℕ:=#[1684,4414,0,5012,6388,6358,1862,4756,4470,4926,0,530,222,4348,7390,6374,4278,4976,3210]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x166 : Array ℕ:=#[0,7366,3842,3672,7392,5850,2646,3074,5818,6018,5574,0,2522,2570,2686,5900,6456,2856,6030]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x167 : Array ℕ:=#[2254,2242,2230,0,272,884,2218,2206,4620,2194,2182,0,4624,580,4628,7394,128,2164,410]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x168 : Array ℕ:=#[5042,5038,1754,5030,0,256,7396,1656,1718,1806,564,5034,0,1624,5046,1788,1896,394,5050]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x169 : Array ℕ:=#[6918,0,6926,7400,3204,4408,5006,6352,4750,0,524,4342,6368,4970,1678,6930,6382,1856,4464]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x170 : Array ℕ:=#[6986,6706,4724,6044,6982,0,6098,7402,498,3178,1830,6714,4382,0,6136,6690,6698,4944,6162]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x171 : Array ℕ:=#[534,3214,1866,4352,4418,4474,0,5016,7252,4980,7256,226,1688,4760,0,7260,4930,4282,7404]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x172 : Array ℕ:=#[3406,3576,3298,6272,1172,3498,0,6850,1382,6260,7406,682,6208,6246,3360,6230,1490,0,1040]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x173 : Array ℕ:=#[3140,7386,4526,6868,2944,2704,3092,4586,2540,0,2874,7408,2978,6862,6856,2916,2588,0,4544]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x174 : Array ℕ:=#[6366,4748,3202,6916,0,4340,6350,7398,4462,1676,522,5004,6924,1854,4968,0,4406,7410,6380]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x175 : Array ℕ:=#[3452,4658,4834,4714,3254,4824,4876,0,4676,7412,4794,7200,7194,4912,1126,0,4854,1444,7188]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x176 : Array ℕ:=#[0,7148,7414,3714,3990,3750,4058,3884,0,3784,2758,7048,2424,5766,7286,7058,3602,3944,7416]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x177 : Array ℕ:=#[78,6464,482,816,0,6468,206,6488,7418,934,104,310,624,6478,56,0,358,642,856]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x178 : Array ℕ:=#[304,6472,7124,0,72,476,7378,200,7130,98,618,50,352,850,0,810,7420,6482,928]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x179 : Array ℕ:=#[4664,4844,1450,4882,1132,4720,0,3458,4682,4860,4830,4918,4840,4800,0,3320,4690,3260,7422]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x180 : Array ℕ:=#[1432,1000,1238,6732,1540,1090,1258,6736,0,5196,7424,732,1586,1112,1298,1346,0,1222,1310]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x181 : Array ℕ:=#[4114,6630,5472,454,6512,4160,6622,0,6310,7426,788,28,178,6532,906,0,596,4222,4256]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x182 : Array ℕ:=#[2120,2076,2012,148,0,2100,2058,1992,1960,2160,2080,2052,1980,1940,2140,0,2032,7428,758]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x183 : Array ℕ:=#[0,6518,7430,794,6538,602,4120,460,0,288,184,6944,4262,5478,4166,6316,34,912,4228]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x184 : Array ℕ:=#[0,5614,6766,3040,7432,7374,7040,7024,4030,5676,6832,0,3824,2394,2824,3662,7032,5564,2478]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x185 : Array ℕ:=#[1998,1966,7280,1926,7272,2126,2086,7436,0,2018,7440,5056,1946,744,2146,2106,0,2062,2038]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x186 : Array ℕ:=#[3270,5318,5260,5306,5248,0,6492,5296,3468,7442,3546,1010,1460,3330,5330,5284,0,5272,1142]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x187 : Array ℕ:=#[5204,3120,3152,2716,2886,2928,0,3104,7444,2600,5216,5210,2990,2776,0,2552,2734,6278,2956]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x188 : Array ℕ:=#[2654,5874,5686,5826,5908,3680,5582,0,5858,7446,5890,5918,5798,3850,6026,0,2490,5628,6038]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x189 : Array ℕ:=#[4052,3070,5760,3878,3838,0,5846,6452,5814,7448,3708,3596,2682,2642,2852,6014,0,2518,2418]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x190 : Array ℕ:=#[872,486,82,646,5994,6560,314,938,6910,0,820,7450,860,362,60,628,108,0,210]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x191 : Array ℕ:=#[7270,0,2016,7278,2144,7434,1996,1944,2124,0,7438,1924,2104,7452,1964,742,2084,2036,5054]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x192 : Array ℕ:=#[0,3172,3528,1504,964,1186,3518,696,3512,1054,6936,0,3420,7454,3386,3590,3374,1396,3312]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x193 : Array ℕ:=#[0,5072,2096,2136,7458,1936,144,1976,2008,2048,2072,0,2116,2156,754,1956,5066,1988,2028]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x194 : Array ℕ:=#[4080,4012,0,5100,3966,4608,7460,3924,3806,3906,3772,3736,3644,0,3624,3022,2460,2806,5096]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x195 : Array ℕ:=#[4154,6506,448,5466,0,4108,4250,4216,7462,7464,900,6526,172,22,782,0,6304,7304,6616]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x196 : Array ℕ:=#[1954,7466,1974,2134,2026,752,2070,0,2094,1986,2154,2046,1934,5070,5064,2114,2006,7456,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x197 : Array ℕ:=#[1968,2108,0,2128,2000,2148,2020,7274,2040,746,0,1928,2064,1948,7468,7282,7264,5058,2088]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x198 : Array ℕ:=#[1262,1544,1242,1436,1226,1350,1116,736,5200,0,1094,7470,1004,1314,950,1302,1590,0,1550]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x199 : Array ℕ:=#[4984,5020,4478,4356,3218,0,4934,4314,1692,7472,7382,6342,4422,1870,538,4286,0,4764,230]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x200 : Array ℕ:=#[7474,18,5120,168,444,5116,5148,0,4150,5144,5130,5162,5134,4212,5152,0,5106,4104,778]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x201 : Array ℕ:=#[6288,0,5440,7476,1516,5172,1274,1408,1066,0,1322,976,5428,708,5416,5450,5404,1562,1198]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x202 : Array ℕ:=#[4948,6694,6686,6718,3182,0,6080,6048,6710,6166,6702,6140,4386,1834,502,6102,0,4728,7478]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x203 : Array ℕ:=#[2450,4070,6972,5778,3896,0,7480,5086,6960,7482,3796,3726,3614,2796,4002,3956,0,3762,5750]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x204 : Array ℕ:=#[1778,4330,6194,0,4508,554,6554,1708,1646,4494,246,4302,4438,1744,0,4372,7484,384,1886]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x205 : Array ℕ:=#[7486,3306,6788,958,3368,1048,0,3380,690,7116,3414,1180,1390,6796,1498,3584,3506,0,6804]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x206 : Array ℕ:=#[0,6114,4996,6092,6152,6074,4454,6060,4398,4740,7230,0,1846,7488,3194,6178,514,4960,6130]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x207 : Array ℕ:=#[1084,0,1580,1252,1426,1106,5720,994,1292,0,1232,1340,5190,7490,6906,5732,1534,1216,726]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x208 : Array ℕ:=#[5572,6774,0,6840,2832,2486,3048,7246,7220,3670,0,7492,4038,3832,7494,5622,2616,5684,2402]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x209 : Array ℕ:=#[5464,4142,6302,8,898,4206,0,6504,4184,660,7496,594,4096,424,336,286,142,0,4246]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x210 : Array ℕ:=#[5126,4888,440,14,4100,3428,5158,4146,5112,0,774,7498,4634,5140,3230,164,5386,0,4208]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x211 : Array ℕ:=#[3786,3992,7500,5768,5076,3716,3946,2426,3886,0,3604,7050,4060,7150,7060,2760,3752,0,7288]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x212 : Array ℕ:=#[3484,3392,3346,6006,1158,1026,0,1368,5958,5942,7180,5972,3284,1476,0,7294,3562,5986,7502]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x213 : Array ℕ:=#[7504,7298,5738,2740,2934,2782,3158,0,2962,3110,2558,2892,2996,3126,2606,0,3008,2436,2722]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x214 : Array ℕ:=#[2862,5824,6036,6024,4574,5580,0,5626,3848,2528,3678,2576,2488,2692,5856,5906,2652,0,3080]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x215 : Array ℕ:=#[264,1602,0,1664,7506,1762,1814,1904,1916,5544,0,1612,1632,6500,1726,1796,1822,572,402]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x216 : Array ℕ:=#[6454,6016,3840,2684,3072,0,2520,5848,2854,3880,3598,4054,5816,0,2568,2644,5762,3710,2420]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x217 : Array ℕ:=#[4218,0,6626,174,6508,7508,7306,4252,784,5468,6528,4156,0,6306,4110,24,450,902,6618]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x218 : Array ℕ:=#[5088,3958,3898,3616,4072,0,3764,7510,4004,5780,3728,2452,6962,0,3636,2798,6974,3798,5752]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x219 : Array ℕ:=#[7248,5644,2840,4040,6776,3696,5702,3058,0,6842,7512,5598,7222,2670,2506,3866,0,2630,2406]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def row5x220 : Array ℕ:=#[7514,6432,4576,6392,6422,2530,0,2906,6442,6412,2578,2864,7086,6990,6402,2694,7338,0,3082]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
def rank5 (x : ℕ) : ℕ:=
  let r:=x%17017
  let k:=x/17017
  (if r<8136 then (if r<4156 then (if r<2580 then (if r<1556 then (if r<821 then (if r<642 then (if r<248 then (if r=180 then row5x0.getD k 0 else 0) else (if r<353 then (if r=248 then row5x1.getD k 0 else 0) else (if r=353 then row5x2.getD k 0 else 0))) else (if r<674 then (if r=642 then row5x3.getD k 0 else 0) else (if r<738 then (if r=674 then row5x4.getD k 0 else 0) else (if r=738 then row5x5.getD k 0 else 0)))) else (if r<983 then (if r<829 then (if r=821 then row5x6.getD k 0 else 0) else (if r<982 then (if r=829 then row5x7.getD k 0 else 0) else (if r=982 then row5x8.getD k 0 else 0))) else (if r<1160 then (if r<1017 then (if r=983 then row5x9.getD k 0 else 0) else (if r=1017 then row5x10.getD k 0 else 0)) else (if r<1186 then (if r=1160 then row5x11.getD k 0 else 0) else (if r=1186 then row5x12.getD k 0 else 0))))) else (if r<1956 then (if r<1822 then (if r<1601 then (if r=1556 then row5x13.getD k 0 else 0) else (if r<1739 then (if r=1601 then row5x14.getD k 0 else 0) else (if r=1739 then row5x15.getD k 0 else 0))) else (if r<1893 then (if r<1829 then (if r=1822 then row5x16.getD k 0 else 0) else (if r=1829 then row5x17.getD k 0 else 0)) else (if r<1909 then (if r=1893 then row5x18.getD k 0 else 0) else (if r=1909 then row5x19.getD k 0 else 0)))) else (if r<2250 then (if r<1983 then (if r=1956 then row5x20.getD k 0 else 0) else (if r<2154 then (if r=1983 then row5x21.getD k 0 else 0) else (if r=2154 then row5x22.getD k 0 else 0))) else (if r<2355 then (if r<2291 then (if r=2250 then row5x23.getD k 0 else 0) else (if r=2291 then row5x24.getD k 0 else 0)) else (if r<2558 then (if r=2355 then row5x25.getD k 0 else 0) else (if r=2558 then row5x26.getD k 0 else 0)))))) else (if r<3362 then (if r<3048 then (if r<2823 then (if r<2811 then (if r=2580 then row5x27.getD k 0 else 0) else (if r<2817 then (if r=2811 then row5x28.getD k 0 else 0) else (if r=2817 then row5x29.getD k 0 else 0))) else (if r<2910 then (if r<2831 then (if r=2823 then row5x30.getD k 0 else 0) else (if r=2831 then row5x31.getD k 0 else 0)) else (if r<2985 then (if r=2910 then row5x32.getD k 0 else 0) else (if r=2985 then row5x33.getD k 0 else 0)))) else (if r<3218 then (if r<3064 then (if r=3048 then row5x34.getD k 0 else 0) else (if r<3131 then (if r=3064 then row5x35.getD k 0 else 0) else (if r=3131 then row5x36.getD k 0 else 0))) else (if r<3307 then (if r<3251 then (if r=3218 then row5x37.getD k 0 else 0) else (if r=3251 then row5x38.getD k 0 else 0)) else (if r<3356 then (if r=3307 then row5x39.getD k 0 else 0) else (if r=3356 then row5x40.getD k 0 else 0))))) else (if r<3701 then (if r<3446 then (if r<3370 then (if r=3362 then row5x41.getD k 0 else 0) else (if r<3439 then (if r=3370 then row5x42.getD k 0 else 0) else (if r=3439 then row5x43.getD k 0 else 0))) else (if r<3622 then (if r<3463 then (if r=3446 then row5x44.getD k 0 else 0) else (if r=3463 then row5x45.getD k 0 else 0)) else (if r<3628 then (if r=3622 then row5x46.getD k 0 else 0) else (if r=3628 then row5x47.getD k 0 else 0)))) else (if r<3818 then (if r<3713 then (if r=3701 then row5x48.getD k 0 else 0) else (if r<3778 then (if r=3713 then row5x49.getD k 0 else 0) else (if r=3778 then row5x50.getD k 0 else 0))) else (if r<3958 then (if r<3855 then (if r=3818 then row5x51.getD k 0 else 0) else (if r=3855 then row5x52.getD k 0 else 0)) else (if r<3986 then (if r=3958 then row5x53.getD k 0 else 0) else (if r=3986 then row5x54.getD k 0 else 0))))))) else (if r<6262 then (if r<5560 then (if r<5127 then (if r<4910 then (if r<4440 then (if r=4156 then row5x55.getD k 0 else 0) else (if r<4483 then (if r=4440 then row5x56.getD k 0 else 0) else (if r=4483 then row5x57.getD k 0 else 0))) else (if r<4924 then (if r=4910 then row5x58.getD k 0 else 0) else (if r<5050 then (if r=4924 then row5x59.getD k 0 else 0) else (if r=5050 then row5x60.getD k 0 else 0)))) else (if r<5393 then (if r<5162 then (if r=5127 then row5x61.getD k 0 else 0) else (if r<5190 then (if r=5162 then row5x62.getD k 0 else 0) else (if r=5190 then row5x63.getD k 0 else 0))) else (if r<5465 then (if r<5441 then (if r=5393 then row5x64.getD k 0 else 0) else (if r=5441 then row5x65.getD k 0 else 0)) else (if r<5470 then (if r=5465 then row5x66.getD k 0 else 0) else (if r=5470 then row5x67.getD k 0 else 0))))) else (if r<5934 then (if r<5647 then (if r<5619 then (if r=5560 then row5x68.getD k 0 else 0) else (if r<5630 then (if r=5619 then row5x69.getD k 0 else 0) else (if r=5630 then row5x70.getD k 0 else 0))) else (if r<5903 then (if r<5703 then (if r=5647 then row5x71.getD k 0 else 0) else (if r=5703 then row5x72.getD k 0 else 0)) else (if r<5925 then (if r=5903 then row5x73.getD k 0 else 0) else (if r=5925 then row5x74.getD k 0 else 0)))) else (if r<6128 then (if r<6022 then (if r=5934 then row5x75.getD k 0 else 0) else (if r<6081 then (if r=6022 then row5x76.getD k 0 else 0) else (if r=6081 then row5x77.getD k 0 else 0))) else (if r<6163 then (if r<6158 then (if r=6128 then row5x78.getD k 0 else 0) else (if r=6158 then row5x79.getD k 0 else 0)) else (if r<6176 then (if r=6163 then row5x80.getD k 0 else 0) else (if r=6176 then row5x81.getD k 0 else 0)))))) else (if r<7192 then (if r<6801 then (if r<6576 then (if r<6365 then (if r=6262 then row5x82.getD k 0 else 0) else (if r<6484 then (if r=6365 then row5x83.getD k 0 else 0) else (if r=6484 then row5x84.getD k 0 else 0))) else (if r<6704 then (if r<6631 then (if r=6576 then row5x85.getD k 0 else 0) else (if r=6631 then row5x86.getD k 0 else 0)) else (if r<6758 then (if r=6704 then row5x87.getD k 0 else 0) else (if r=6758 then row5x88.getD k 0 else 0)))) else (if r<6939 then (if r<6835 then (if r=6801 then row5x89.getD k 0 else 0) else (if r<6912 then (if r=6835 then row5x90.getD k 0 else 0) else (if r=6912 then row5x91.getD k 0 else 0))) else (if r<7107 then (if r<7016 then (if r=6939 then row5x92.getD k 0 else 0) else (if r=7016 then row5x93.getD k 0 else 0)) else (if r<7177 then (if r=7107 then row5x94.getD k 0 else 0) else (if r=7177 then row5x95.getD k 0 else 0))))) else (if r<7705 then (if r<7472 then (if r<7366 then (if r=7192 then row5x96.getD k 0 else 0) else (if r<7374 then (if r=7366 then row5x97.getD k 0 else 0) else (if r=7374 then row5x98.getD k 0 else 0))) else (if r<7494 then (if r<7485 then (if r=7472 then row5x99.getD k 0 else 0) else (if r=7485 then row5x100.getD k 0 else 0)) else (if r<7626 then (if r=7494 then row5x101.getD k 0 else 0) else (if r=7626 then row5x102.getD k 0 else 0)))) else (if r<7816 then (if r<7745 then (if r=7705 then row5x103.getD k 0 else 0) else (if r<7794 then (if r=7745 then row5x104.getD k 0 else 0) else (if r=7794 then row5x105.getD k 0 else 0))) else (if r<7936 then (if r<7913 then (if r=7816 then row5x106.getD k 0 else 0) else (if r=7913 then row5x107.getD k 0 else 0)) else (if r<8101 then (if r=7936 then row5x108.getD k 0 else 0) else (if r=8101 then row5x109.getD k 0 else 0)))))))) else (if r<12686 then (if r<10580 then (if r<9279 then (if r<8803 then (if r<8724 then (if r<8473 then (if r=8136 then row5x110.getD k 0 else 0) else (if r<8682 then (if r=8473 then row5x111.getD k 0 else 0) else (if r=8682 then row5x112.getD k 0 else 0))) else (if r<8726 then (if r=8724 then row5x113.getD k 0 else 0) else (if r<8795 then (if r=8726 then row5x114.getD k 0 else 0) else (if r=8795 then row5x115.getD k 0 else 0)))) else (if r<8915 then (if r<8860 then (if r=8803 then row5x116.getD k 0 else 0) else (if r<8900 then (if r=8860 then row5x117.getD k 0 else 0) else (if r=8900 then row5x118.getD k 0 else 0))) else (if r<9014 then (if r<8990 then (if r=8915 then row5x119.getD k 0 else 0) else (if r=8990 then row5x120.getD k 0 else 0)) else (if r<9109 then (if r=9014 then row5x121.getD k 0 else 0) else (if r=9109 then row5x122.getD k 0 else 0))))) else (if r<9725 then (if r<9487 then (if r<9368 then (if r=9279 then row5x123.getD k 0 else 0) else (if r<9376 then (if r=9368 then row5x124.getD k 0 else 0) else (if r=9376 then row5x125.getD k 0 else 0))) else (if r<9623 then (if r<9609 then (if r=9487 then row5x126.getD k 0 else 0) else (if r=9609 then row5x127.getD k 0 else 0)) else (if r<9651 then (if r=9623 then row5x128.getD k 0 else 0) else (if r=9651 then row5x129.getD k 0 else 0)))) else (if r<10103 then (if r<9830 then (if r=9725 then row5x130.getD k 0 else 0) else (if r<9917 then (if r=9830 then row5x131.getD k 0 else 0) else (if r=9917 then row5x132.getD k 0 else 0))) else (if r<10434 then (if r<10162 then (if r=10103 then row5x133.getD k 0 else 0) else (if r=10162 then row5x134.getD k 0 else 0)) else (if r<10566 then (if r=10434 then row5x135.getD k 0 else 0) else (if r=10566 then row5x136.getD k 0 else 0)))))) else (if r<11589 then (if r<10917 then (if r<10720 then (if r<10588 then (if r=10580 then row5x137.getD k 0 else 0) else (if r<10609 then (if r=10588 then row5x138.getD k 0 else 0) else (if r=10609 then row5x139.getD k 0 else 0))) else (if r<10839 then (if r<10728 then (if r=10720 then row5x140.getD k 0 else 0) else (if r=10728 then row5x141.getD k 0 else 0)) else (if r<10908 then (if r=10839 then row5x142.getD k 0 else 0) else (if r=10908 then row5x143.getD k 0 else 0)))) else (if r<11267 then (if r<10979 then (if r=10917 then row5x144.getD k 0 else 0) else (if r<11056 then (if r=10979 then row5x145.getD k 0 else 0) else (if r=11056 then row5x146.getD k 0 else 0))) else (if r<11300 then (if r<11281 then (if r=11267 then row5x147.getD k 0 else 0) else (if r=11281 then row5x148.getD k 0 else 0)) else (if r<11476 then (if r=11300 then row5x149.getD k 0 else 0) else (if r=11476 then row5x150.getD k 0 else 0))))) else (if r<12150 then (if r<11940 then (if r<11721 then (if r=11589 then row5x151.getD k 0 else 0) else (if r<11826 then (if r=11721 then row5x152.getD k 0 else 0) else (if r=11826 then row5x153.getD k 0 else 0))) else (if r<11994 then (if r<11980 then (if r=11940 then row5x154.getD k 0 else 0) else (if r=11980 then row5x155.getD k 0 else 0)) else (if r<12114 then (if r=11994 then row5x156.getD k 0 else 0) else (if r=12114 then row5x157.getD k 0 else 0)))) else (if r<12436 then (if r<12227 then (if r=12150 then row5x158.getD k 0 else 0) else (if r<12266 then (if r=12227 then row5x159.getD k 0 else 0) else (if r=12266 then row5x160.getD k 0 else 0))) else (if r<12590 then (if r<12472 then (if r=12436 then row5x161.getD k 0 else 0) else (if r=12472 then row5x162.getD k 0 else 0)) else (if r<12602 then (if r=12590 then row5x163.getD k 0 else 0) else (if r=12602 then row5x164.getD k 0 else 0))))))) else (if r<15143 then (if r<13911 then (if r<13437 then (if r<12890 then (if r<12730 then (if r=12686 then row5x165.getD k 0 else 0) else (if r<12807 then (if r=12730 then row5x166.getD k 0 else 0) else (if r=12807 then row5x167.getD k 0 else 0))) else (if r<13163 then (if r<13135 then (if r=12890 then row5x168.getD k 0 else 0) else (if r=13135 then row5x169.getD k 0 else 0)) else (if r<13227 then (if r=13163 then row5x170.getD k 0 else 0) else (if r=13227 then row5x171.getD k 0 else 0)))) else (if r<13652 then (if r<13457 then (if r=13437 then row5x172.getD k 0 else 0) else (if r<13613 then (if r=13457 then row5x173.getD k 0 else 0) else (if r=13613 then row5x174.getD k 0 else 0))) else (if r<13822 then (if r<13660 then (if r=13652 then row5x175.getD k 0 else 0) else (if r=13660 then row5x176.getD k 0 else 0)) else (if r<13834 then (if r=13822 then row5x177.getD k 0 else 0) else (if r=13834 then row5x178.getD k 0 else 0))))) else (if r<14646 then (if r<14107 then (if r<13982 then (if r=13911 then row5x179.getD k 0 else 0) else (if r<14089 then (if r=13982 then row5x180.getD k 0 else 0) else (if r=14089 then row5x181.getD k 0 else 0))) else (if r<14402 then (if r<14173 then (if r=14107 then row5x182.getD k 0 else 0) else (if r=14173 then row5x183.getD k 0 else 0)) else (if r<14628 then (if r=14402 then row5x184.getD k 0 else 0) else (if r=14628 then row5x185.getD k 0 else 0)))) else (if r<14912 then (if r<14766 then (if r=14646 then row5x186.getD k 0 else 0) else (if r<14887 then (if r=14766 then row5x187.getD k 0 else 0) else (if r=14887 then row5x188.getD k 0 else 0))) else (if r<14921 then (if r<14920 then (if r=14912 then row5x189.getD k 0 else 0) else (if r=14920 then row5x190.getD k 0 else 0)) else (if r<14934 then (if r=14921 then row5x191.getD k 0 else 0) else (if r=14934 then row5x192.getD k 0 else 0)))))) else (if r<16061 then (if r<15647 then (if r<15382 then (if r<15271 then (if r=15143 then row5x193.getD k 0 else 0) else (if r<15304 then (if r=15271 then row5x194.getD k 0 else 0) else (if r=15304 then row5x195.getD k 0 else 0))) else (if r<15585 then (if r<15403 then (if r=15382 then row5x196.getD k 0 else 0) else (if r=15403 then row5x197.getD k 0 else 0)) else (if r<15634 then (if r=15585 then row5x198.getD k 0 else 0) else (if r=15634 then row5x199.getD k 0 else 0)))) else (if r<15824 then (if r<15662 then (if r=15647 then row5x200.getD k 0 else 0) else (if r<15767 then (if r=15662 then row5x201.getD k 0 else 0) else (if r=15767 then row5x202.getD k 0 else 0))) else (if r<15907 then (if r<15867 then (if r=15824 then row5x203.getD k 0 else 0) else (if r=15867 then row5x204.getD k 0 else 0)) else (if r<15998 then (if r=15907 then row5x205.getD k 0 else 0) else (if r=15998 then row5x206.getD k 0 else 0))))) else (if r<16648 then (if r<16231 then (if r<16144 then (if r=16061 then row5x207.getD k 0 else 0) else (if r<16230 then (if r=16144 then row5x208.getD k 0 else 0) else (if r=16230 then row5x209.getD k 0 else 0))) else (if r<16571 then (if r<16459 then (if r=16231 then row5x210.getD k 0 else 0) else (if r=16459 then row5x211.getD k 0 else 0)) else (if r<16635 then (if r=16571 then row5x212.getD k 0 else 0) else (if r=16635 then row5x213.getD k 0 else 0)))) else (if r<16803 then (if r<16714 then (if r=16648 then row5x214.getD k 0 else 0) else (if r<16754 then (if r=16714 then row5x215.getD k 0 else 0) else (if r=16754 then row5x216.getD k 0 else 0))) else (if r<16908 then (if r<16868 then (if r=16803 then row5x217.getD k 0 else 0) else (if r=16868 then row5x218.getD k 0 else 0)) else (if r<16971 then (if r=16908 then row5x219.getD k 0 else 0) else (if r=16971 then row5x220.getD k 0 else 0)))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private def flag5 := digitRow 323323 rank5 keep5
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x0 : (liftDomain 17017 19 [180]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x1 : (liftDomain 17017 19 [248]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x2 : (liftDomain 17017 19 [353]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x3 : (liftDomain 17017 19 [642]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x4 : (liftDomain 17017 19 [674]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x5 : (liftDomain 17017 19 [738]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x6 : (liftDomain 17017 19 [821]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x7 : (liftDomain 17017 19 [829]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x8 : (liftDomain 17017 19 [982]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x9 : (liftDomain 17017 19 [983]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x10 : (liftDomain 17017 19 [1017]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x11 : (liftDomain 17017 19 [1160]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x12 : (liftDomain 17017 19 [1186]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x13 : (liftDomain 17017 19 [1556]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x14 : (liftDomain 17017 19 [1601]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x15 : (liftDomain 17017 19 [1739]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x16 : (liftDomain 17017 19 [1822]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x17 : (liftDomain 17017 19 [1829]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x18 : (liftDomain 17017 19 [1893]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x19 : (liftDomain 17017 19 [1909]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x20 : (liftDomain 17017 19 [1956]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x21 : (liftDomain 17017 19 [1983]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x22 : (liftDomain 17017 19 [2154]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x23 : (liftDomain 17017 19 [2250]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x24 : (liftDomain 17017 19 [2291]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x25 : (liftDomain 17017 19 [2355]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x26 : (liftDomain 17017 19 [2558]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x27 : (liftDomain 17017 19 [2580]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x28 : (liftDomain 17017 19 [2811]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x29 : (liftDomain 17017 19 [2817]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x30 : (liftDomain 17017 19 [2823]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x31 : (liftDomain 17017 19 [2831]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x32 : (liftDomain 17017 19 [2910]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x33 : (liftDomain 17017 19 [2985]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x34 : (liftDomain 17017 19 [3048]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x35 : (liftDomain 17017 19 [3064]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x36 : (liftDomain 17017 19 [3131]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x37 : (liftDomain 17017 19 [3218]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x38 : (liftDomain 17017 19 [3251]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x39 : (liftDomain 17017 19 [3307]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x40 : (liftDomain 17017 19 [3356]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x41 : (liftDomain 17017 19 [3362]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x42 : (liftDomain 17017 19 [3370]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x43 : (liftDomain 17017 19 [3439]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x44 : (liftDomain 17017 19 [3446]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x45 : (liftDomain 17017 19 [3463]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x46 : (liftDomain 17017 19 [3622]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x47 : (liftDomain 17017 19 [3628]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x48 : (liftDomain 17017 19 [3701]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x49 : (liftDomain 17017 19 [3713]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x50 : (liftDomain 17017 19 [3778]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x51 : (liftDomain 17017 19 [3818]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x52 : (liftDomain 17017 19 [3855]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x53 : (liftDomain 17017 19 [3958]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x54 : (liftDomain 17017 19 [3986]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x55 : (liftDomain 17017 19 [4156]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x56 : (liftDomain 17017 19 [4440]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x57 : (liftDomain 17017 19 [4483]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x58 : (liftDomain 17017 19 [4910]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x59 : (liftDomain 17017 19 [4924]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x60 : (liftDomain 17017 19 [5050]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x61 : (liftDomain 17017 19 [5127]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x62 : (liftDomain 17017 19 [5162]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x63 : (liftDomain 17017 19 [5190]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x64 : (liftDomain 17017 19 [5393]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x65 : (liftDomain 17017 19 [5441]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x66 : (liftDomain 17017 19 [5465]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x67 : (liftDomain 17017 19 [5470]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x68 : (liftDomain 17017 19 [5560]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x69 : (liftDomain 17017 19 [5619]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x70 : (liftDomain 17017 19 [5630]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x71 : (liftDomain 17017 19 [5647]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x72 : (liftDomain 17017 19 [5703]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x73 : (liftDomain 17017 19 [5903]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x74 : (liftDomain 17017 19 [5925]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x75 : (liftDomain 17017 19 [5934]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x76 : (liftDomain 17017 19 [6022]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x77 : (liftDomain 17017 19 [6081]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x78 : (liftDomain 17017 19 [6128]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x79 : (liftDomain 17017 19 [6158]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x80 : (liftDomain 17017 19 [6163]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x81 : (liftDomain 17017 19 [6176]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x82 : (liftDomain 17017 19 [6262]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x83 : (liftDomain 17017 19 [6365]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x84 : (liftDomain 17017 19 [6484]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x85 : (liftDomain 17017 19 [6576]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x86 : (liftDomain 17017 19 [6631]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x87 : (liftDomain 17017 19 [6704]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x88 : (liftDomain 17017 19 [6758]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x89 : (liftDomain 17017 19 [6801]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x90 : (liftDomain 17017 19 [6835]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x91 : (liftDomain 17017 19 [6912]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x92 : (liftDomain 17017 19 [6939]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x93 : (liftDomain 17017 19 [7016]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x94 : (liftDomain 17017 19 [7107]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x95 : (liftDomain 17017 19 [7177]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x96 : (liftDomain 17017 19 [7192]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x97 : (liftDomain 17017 19 [7366]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x98 : (liftDomain 17017 19 [7374]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x99 : (liftDomain 17017 19 [7472]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x100 : (liftDomain 17017 19 [7485]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x101 : (liftDomain 17017 19 [7494]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x102 : (liftDomain 17017 19 [7626]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x103 : (liftDomain 17017 19 [7705]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x104 : (liftDomain 17017 19 [7745]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x105 : (liftDomain 17017 19 [7794]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x106 : (liftDomain 17017 19 [7816]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x107 : (liftDomain 17017 19 [7913]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x108 : (liftDomain 17017 19 [7936]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x109 : (liftDomain 17017 19 [8101]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x110 : (liftDomain 17017 19 [8136]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x111 : (liftDomain 17017 19 [8473]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x112 : (liftDomain 17017 19 [8682]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x113 : (liftDomain 17017 19 [8724]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x114 : (liftDomain 17017 19 [8726]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x115 : (liftDomain 17017 19 [8795]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x116 : (liftDomain 17017 19 [8803]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x117 : (liftDomain 17017 19 [8860]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x118 : (liftDomain 17017 19 [8900]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x119 : (liftDomain 17017 19 [8915]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x120 : (liftDomain 17017 19 [8990]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x121 : (liftDomain 17017 19 [9014]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x122 : (liftDomain 17017 19 [9109]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x123 : (liftDomain 17017 19 [9279]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x124 : (liftDomain 17017 19 [9368]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x125 : (liftDomain 17017 19 [9376]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x126 : (liftDomain 17017 19 [9487]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x127 : (liftDomain 17017 19 [9609]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x128 : (liftDomain 17017 19 [9623]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x129 : (liftDomain 17017 19 [9651]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x130 : (liftDomain 17017 19 [9725]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x131 : (liftDomain 17017 19 [9830]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x132 : (liftDomain 17017 19 [9917]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x133 : (liftDomain 17017 19 [10103]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x134 : (liftDomain 17017 19 [10162]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x135 : (liftDomain 17017 19 [10434]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x136 : (liftDomain 17017 19 [10566]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x137 : (liftDomain 17017 19 [10580]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x138 : (liftDomain 17017 19 [10588]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x139 : (liftDomain 17017 19 [10609]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x140 : (liftDomain 17017 19 [10720]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x141 : (liftDomain 17017 19 [10728]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x142 : (liftDomain 17017 19 [10839]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x143 : (liftDomain 17017 19 [10908]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x144 : (liftDomain 17017 19 [10917]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x145 : (liftDomain 17017 19 [10979]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x146 : (liftDomain 17017 19 [11056]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x147 : (liftDomain 17017 19 [11267]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x148 : (liftDomain 17017 19 [11281]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x149 : (liftDomain 17017 19 [11300]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x150 : (liftDomain 17017 19 [11476]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x151 : (liftDomain 17017 19 [11589]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x152 : (liftDomain 17017 19 [11721]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x153 : (liftDomain 17017 19 [11826]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x154 : (liftDomain 17017 19 [11940]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x155 : (liftDomain 17017 19 [11980]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x156 : (liftDomain 17017 19 [11994]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x157 : (liftDomain 17017 19 [12114]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x158 : (liftDomain 17017 19 [12150]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x159 : (liftDomain 17017 19 [12227]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x160 : (liftDomain 17017 19 [12266]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x161 : (liftDomain 17017 19 [12436]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x162 : (liftDomain 17017 19 [12472]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x163 : (liftDomain 17017 19 [12590]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x164 : (liftDomain 17017 19 [12602]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x165 : (liftDomain 17017 19 [12686]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x166 : (liftDomain 17017 19 [12730]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x167 : (liftDomain 17017 19 [12807]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x168 : (liftDomain 17017 19 [12890]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x169 : (liftDomain 17017 19 [13135]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x170 : (liftDomain 17017 19 [13163]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x171 : (liftDomain 17017 19 [13227]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x172 : (liftDomain 17017 19 [13437]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x173 : (liftDomain 17017 19 [13457]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x174 : (liftDomain 17017 19 [13613]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x175 : (liftDomain 17017 19 [13652]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x176 : (liftDomain 17017 19 [13660]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x177 : (liftDomain 17017 19 [13822]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x178 : (liftDomain 17017 19 [13834]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x179 : (liftDomain 17017 19 [13911]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x180 : (liftDomain 17017 19 [13982]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x181 : (liftDomain 17017 19 [14089]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x182 : (liftDomain 17017 19 [14107]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x183 : (liftDomain 17017 19 [14173]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x184 : (liftDomain 17017 19 [14402]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x185 : (liftDomain 17017 19 [14628]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x186 : (liftDomain 17017 19 [14646]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x187 : (liftDomain 17017 19 [14766]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x188 : (liftDomain 17017 19 [14887]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x189 : (liftDomain 17017 19 [14912]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x190 : (liftDomain 17017 19 [14920]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x191 : (liftDomain 17017 19 [14921]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x192 : (liftDomain 17017 19 [14934]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x193 : (liftDomain 17017 19 [15143]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x194 : (liftDomain 17017 19 [15271]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x195 : (liftDomain 17017 19 [15304]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x196 : (liftDomain 17017 19 [15382]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x197 : (liftDomain 17017 19 [15403]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x198 : (liftDomain 17017 19 [15585]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x199 : (liftDomain 17017 19 [15634]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x200 : (liftDomain 17017 19 [15647]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x201 : (liftDomain 17017 19 [15662]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x202 : (liftDomain 17017 19 [15767]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x203 : (liftDomain 17017 19 [15824]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x204 : (liftDomain 17017 19 [15867]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x205 : (liftDomain 17017 19 [15907]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x206 : (liftDomain 17017 19 [15998]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x207 : (liftDomain 17017 19 [16061]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x208 : (liftDomain 17017 19 [16144]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x209 : (liftDomain 17017 19 [16230]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x210 : (liftDomain 17017 19 [16231]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x211 : (liftDomain 17017 19 [16459]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x212 : (liftDomain 17017 19 [16571]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x213 : (liftDomain 17017 19 [16635]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x214 : (liftDomain 17017 19 [16648]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x215 : (liftDomain 17017 19 [16714]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x216 : (liftDomain 17017 19 [16754]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x217 : (liftDomain 17017 19 [16803]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x218 : (liftDomain 17017 19 [16868]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x219 : (liftDomain 17017 19 [16908]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem ok5x220 : (liftDomain 17017 19 [16971]).all flag5=true:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem valid5 : (liftDomain 17017 19 keep4).all (digitRow 323323 rank5 keep5)=true:=by
  exact (rank_blocks_cons ok5x0 (rank_blocks_cons ok5x1 (rank_blocks_cons ok5x2 (rank_blocks_cons ok5x3 (rank_blocks_cons ok5x4 (rank_blocks_cons ok5x5 (rank_blocks_cons ok5x6 (rank_blocks_cons ok5x7 (rank_blocks_cons ok5x8 (rank_blocks_cons ok5x9 (rank_blocks_cons ok5x10 (rank_blocks_cons ok5x11 (rank_blocks_cons ok5x12 (rank_blocks_cons ok5x13 (rank_blocks_cons ok5x14 (rank_blocks_cons ok5x15 (rank_blocks_cons ok5x16 (rank_blocks_cons ok5x17 (rank_blocks_cons ok5x18 (rank_blocks_cons ok5x19 (rank_blocks_cons ok5x20 (rank_blocks_cons ok5x21 (rank_blocks_cons ok5x22 (rank_blocks_cons ok5x23 (rank_blocks_cons ok5x24 (rank_blocks_cons ok5x25 (rank_blocks_cons ok5x26 (rank_blocks_cons ok5x27 (rank_blocks_cons ok5x28 (rank_blocks_cons ok5x29 (rank_blocks_cons ok5x30 (rank_blocks_cons ok5x31 (rank_blocks_cons ok5x32 (rank_blocks_cons ok5x33 (rank_blocks_cons ok5x34 (rank_blocks_cons ok5x35 (rank_blocks_cons ok5x36 (rank_blocks_cons ok5x37 (rank_blocks_cons ok5x38 (rank_blocks_cons ok5x39 (rank_blocks_cons ok5x40 (rank_blocks_cons ok5x41 (rank_blocks_cons ok5x42 (rank_blocks_cons ok5x43 (rank_blocks_cons ok5x44 (rank_blocks_cons ok5x45 (rank_blocks_cons ok5x46 (rank_blocks_cons ok5x47 (rank_blocks_cons ok5x48 (rank_blocks_cons ok5x49 (rank_blocks_cons ok5x50 (rank_blocks_cons ok5x51 (rank_blocks_cons ok5x52 (rank_blocks_cons ok5x53 (rank_blocks_cons ok5x54 (rank_blocks_cons ok5x55 (rank_blocks_cons ok5x56 (rank_blocks_cons ok5x57 (rank_blocks_cons ok5x58 (rank_blocks_cons ok5x59 (rank_blocks_cons ok5x60 (rank_blocks_cons ok5x61 (rank_blocks_cons ok5x62 (rank_blocks_cons ok5x63 (rank_blocks_cons ok5x64 (rank_blocks_cons ok5x65 (rank_blocks_cons ok5x66 (rank_blocks_cons ok5x67 (rank_blocks_cons ok5x68 (rank_blocks_cons ok5x69 (rank_blocks_cons ok5x70 (rank_blocks_cons ok5x71 (rank_blocks_cons ok5x72 (rank_blocks_cons ok5x73 (rank_blocks_cons ok5x74 (rank_blocks_cons ok5x75 (rank_blocks_cons ok5x76 (rank_blocks_cons ok5x77 (rank_blocks_cons ok5x78 (rank_blocks_cons ok5x79 (rank_blocks_cons ok5x80 (rank_blocks_cons ok5x81 (rank_blocks_cons ok5x82 (rank_blocks_cons ok5x83 (rank_blocks_cons ok5x84 (rank_blocks_cons ok5x85 (rank_blocks_cons ok5x86 (rank_blocks_cons ok5x87 (rank_blocks_cons ok5x88 (rank_blocks_cons ok5x89 (rank_blocks_cons ok5x90 (rank_blocks_cons ok5x91 (rank_blocks_cons ok5x92 (rank_blocks_cons ok5x93 (rank_blocks_cons ok5x94 (rank_blocks_cons ok5x95 (rank_blocks_cons ok5x96 (rank_blocks_cons ok5x97 (rank_blocks_cons ok5x98 (rank_blocks_cons ok5x99 (rank_blocks_cons ok5x100 (rank_blocks_cons ok5x101 (rank_blocks_cons ok5x102 (rank_blocks_cons ok5x103 (rank_blocks_cons ok5x104 (rank_blocks_cons ok5x105 (rank_blocks_cons ok5x106 (rank_blocks_cons ok5x107 (rank_blocks_cons ok5x108 (rank_blocks_cons ok5x109 (rank_blocks_cons ok5x110 (rank_blocks_cons ok5x111 (rank_blocks_cons ok5x112 (rank_blocks_cons ok5x113 (rank_blocks_cons ok5x114 (rank_blocks_cons ok5x115 (rank_blocks_cons ok5x116 (rank_blocks_cons ok5x117 (rank_blocks_cons ok5x118 (rank_blocks_cons ok5x119 (rank_blocks_cons ok5x120 (rank_blocks_cons ok5x121 (rank_blocks_cons ok5x122 (rank_blocks_cons ok5x123 (rank_blocks_cons ok5x124 (rank_blocks_cons ok5x125 (rank_blocks_cons ok5x126 (rank_blocks_cons ok5x127 (rank_blocks_cons ok5x128 (rank_blocks_cons ok5x129 (rank_blocks_cons ok5x130 (rank_blocks_cons ok5x131 (rank_blocks_cons ok5x132 (rank_blocks_cons ok5x133 (rank_blocks_cons ok5x134 (rank_blocks_cons ok5x135 (rank_blocks_cons ok5x136 (rank_blocks_cons ok5x137 (rank_blocks_cons ok5x138 (rank_blocks_cons ok5x139 (rank_blocks_cons ok5x140 (rank_blocks_cons ok5x141 (rank_blocks_cons ok5x142 (rank_blocks_cons ok5x143 (rank_blocks_cons ok5x144 (rank_blocks_cons ok5x145 (rank_blocks_cons ok5x146 (rank_blocks_cons ok5x147 (rank_blocks_cons ok5x148 (rank_blocks_cons ok5x149 (rank_blocks_cons ok5x150 (rank_blocks_cons ok5x151 (rank_blocks_cons ok5x152 (rank_blocks_cons ok5x153 (rank_blocks_cons ok5x154 (rank_blocks_cons ok5x155 (rank_blocks_cons ok5x156 (rank_blocks_cons ok5x157 (rank_blocks_cons ok5x158 (rank_blocks_cons ok5x159 (rank_blocks_cons ok5x160 (rank_blocks_cons ok5x161 (rank_blocks_cons ok5x162 (rank_blocks_cons ok5x163 (rank_blocks_cons ok5x164 (rank_blocks_cons ok5x165 (rank_blocks_cons ok5x166 (rank_blocks_cons ok5x167 (rank_blocks_cons ok5x168 (rank_blocks_cons ok5x169 (rank_blocks_cons ok5x170 (rank_blocks_cons ok5x171 (rank_blocks_cons ok5x172 (rank_blocks_cons ok5x173 (rank_blocks_cons ok5x174 (rank_blocks_cons ok5x175 (rank_blocks_cons ok5x176 (rank_blocks_cons ok5x177 (rank_blocks_cons ok5x178 (rank_blocks_cons ok5x179 (rank_blocks_cons ok5x180 (rank_blocks_cons ok5x181 (rank_blocks_cons ok5x182 (rank_blocks_cons ok5x183 (rank_blocks_cons ok5x184 (rank_blocks_cons ok5x185 (rank_blocks_cons ok5x186 (rank_blocks_cons ok5x187 (rank_blocks_cons ok5x188 (rank_blocks_cons ok5x189 (rank_blocks_cons ok5x190 (rank_blocks_cons ok5x191 (rank_blocks_cons ok5x192 (rank_blocks_cons ok5x193 (rank_blocks_cons ok5x194 (rank_blocks_cons ok5x195 (rank_blocks_cons ok5x196 (rank_blocks_cons ok5x197 (rank_blocks_cons ok5x198 (rank_blocks_cons ok5x199 (rank_blocks_cons ok5x200 (rank_blocks_cons ok5x201 (rank_blocks_cons ok5x202 (rank_blocks_cons ok5x203 (rank_blocks_cons ok5x204 (rank_blocks_cons ok5x205 (rank_blocks_cons ok5x206 (rank_blocks_cons ok5x207 (rank_blocks_cons ok5x208 (rank_blocks_cons ok5x209 (rank_blocks_cons ok5x210 (rank_blocks_cons ok5x211 (rank_blocks_cons ok5x212 (rank_blocks_cons ok5x213 (rank_blocks_cons ok5x214 (rank_blocks_cons ok5x215 (rank_blocks_cons ok5x216 (rank_blocks_cons ok5x217 (rank_blocks_cons ok5x218 (rank_blocks_cons ok5x219 (rank_blocks_cons ok5x220 (by rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end OMA.Weight257Frontier.ThreeSeven

/- A uniformly prime dyadic ray cannot eventually use just the exponents 3 and 7. -/
namespace OMA.Weight257Frontier

set_option maxHeartbeats 1700000 in
private theorem avoid_on_ray {v t : ℕ→ℕ} {L l : ℕ} (prime : ∀i,(v i).Prime)
    (big : ∀i,L≤v i) (lp : l.Prime) (small : l<L) (odd : l≠2)
    (edge : ∀i,v (i+1)+1=2^(t i)*v i) : ∀i≥1,v i%l≠0 ∧ (v i+1)%l≠0:=by
  have noD (n : ℕ) : ¬l∣v n:=fun d=>by
    have eq:=(Nat.prime_dvd_prime_iff_eq lp (prime n)).mp d
    have floor:=big n
    omega
  intro i hi
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  refine ⟨fun h=>noD _ (Nat.dvd_iff_mod_eq_zero.mpr h),fun h=>?_⟩
  have d : l∣v (k+1)+1:=Nat.dvd_iff_mod_eq_zero.mpr h
  rw [edge] at d
  obtain a|b:=lp.dvd_mul.mp d
  · exact odd ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp (lp.dvd_of_dvd_pow a))
  · exact noD k b

/- This obstruction is independent of the 991 source. -/
set_option maxHeartbeats 1700000 in
theorem no_three_seven {v t : ℕ→ℕ} (high : ∀i,19<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (edge : ∀i,v (i+1)+1=2^(t i)*v i) :
    ¬∃N,∀i≥N,t i=3 ∨ t i=7:=by
  intro ds
  have aper:=prime_ray_aperiodic (fun i=>by have h:=high i;omega) prime asc edge
  have avoid (l : ℕ) (p : l.Prime) (bound : l<20) (n2 : l≠2) :=
    avoid_on_ray prime (fun i=>high i) p bound n2 edge
  have start : ∃N,∀i≥N,v i%1∈([0] : List ℕ):=⟨0,by intro i _;simp [Nat.mod_one]⟩
  have s1:=sieve_step ThreeSeven.rank1 (by decide) (by decide) ThreeSeven.valid1 aper edge start ds
    (avoid 7 (by decide) (by decide) (by decide))
  have s2:=sieve_step ThreeSeven.rank2 (by decide) (by decide) ThreeSeven.valid2 aper edge s1 ds
    (avoid 11 (by decide) (by decide) (by decide))
  have s3:=sieve_step ThreeSeven.rank3 (by decide) (by decide) ThreeSeven.valid3 aper edge s2 ds
    (avoid 13 (by decide) (by decide) (by decide))
  have s4:=sieve_step ThreeSeven.rank4 (by decide) (by decide) ThreeSeven.valid4 aper edge s3 ds
    (avoid 17 (by decide) (by decide) (by decide))
  obtain ⟨N,s5⟩:=sieve_step ThreeSeven.rank5 (by decide) (by decide) ThreeSeven.valid5 aper edge s4 ds
    (avoid 19 (by decide) (by decide) (by decide))
  have bad : v N%323323∈([]:List ℕ):=s5 N le_rfl
  exact List.not_mem_nil bad

/- Every admissible pure ray in its stable residue class 3 mod 5 has infinitely
many parents whose successor is divisible by 2048. -/
set_option maxHeartbeats 1700000 in
theorem deep_three_phase {V : Finset ℕ} {v t : ℕ→ℕ} (pr : ∀i,v i∈admissible991 V)
    (asc : StrictMono v) (edge : ∀i,v (i+1)+1=2^(t i)*v i)
    (stable : ∃N,∀i≥N,v i%5=3 ∧ t i%4=3) :
    {i | v i%5=3 ∧ t i%4=3 ∧ 11≤t i}.Infinite:=by
  intro fin
  obtain ⟨M,cap⟩:=fin.bddAbove
  obtain ⟨N,per⟩:=stable
  apply no_three_seven (v:=v) (t:=t) (fun i=>by have lo:=(pr i).2.1;omega)
    (fun i=>(pr i).2.2.1) asc edge
  refine ⟨max (M+1) N,fun i hi=>?_⟩
  have upper : M+1 ≤ i :=(le_max_left _ _).trans hi
  have ps:=per i ((le_max_right _ _).trans hi)
  have small : t i < 11 :=by
    by_contra! no
    have clash:=cap (show i∈{i | v i%5=3 ∧ t i%4=3 ∧ 11≤t i} from ⟨ps.1,ps.2,no⟩)
    omega
  omega

end OMA.Weight257Frontier

/- Controlled first non-unit dyadic step after a congruence-one vertex. -/
namespace OMA.Weight257Frontier

/- If the starting prime is one modulo m and every allowed small non-unit
exponent t has a nontrivial divisor of 2^t-1 in m, the first non-unit step
occurs within p steps and its exponent exceeds the prescribed bound. -/
set_option maxHeartbeats 1300000 in
theorem residue_one_jump {v t : ℕ→ℕ} (big : ∀i,2<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (edge : ∀i,v (i+1)+1=2^(t i)*v i) (N m B : ℕ)
    (start : v N ≡ 1 [MOD m])
    (cover : ∀d<v N,t (N+d)≠1 → t (N+d)≤B → ∃l,1<l ∧ l∣m ∧ l∣2^(t (N+d))-1) :
    ∃d<v N,(∀k<d,t (N+k)=1) ∧ v (N+d) ≡ 1 [MOD m] ∧ B<t (N+d):=by
  classical
  obtain ⟨b,bn,i,ik,diff⟩:=ray_varies big prime asc edge N 1 (by decide)
  have ii : i=0:=by omega
  subst i
  simp only [mul_one,Nat.add_zero] at diff
  have existsD : ∃d, d<v N ∧ t (N+d)≠1 := by
    by_cases yes:t N=1
    · exact ⟨b,bn,fun e=>diff (by rw [e,yes])⟩
    · exact ⟨0,by have h:=big N;omega,by simpa only [Nat.add_zero] using yes⟩
  let d:=Nat.find existsD
  obtain ⟨db,notOne⟩:=Nat.find_spec existsD
  have first (k : ℕ) (kd : k<d) : t (N+k)=1:=by
    by_contra! bad
    exact Nat.find_min existsD kd ⟨kd.trans db,bad⟩
  have congruent (k : ℕ) (kd : k≤d) : v (N+k) ≡ 1 [MOD m]:=by
    induction k with
    | zero=>simpa only [Nat.add_zero] using start
    | succ k ih=>
      have eqn:=edge (N+k)
      rw [first k (by omega),pow_one] at eqn
      apply Nat.ModEq.add_right_cancel' 1
      change v (N+k+1)+1 ≡ 1+1 [MOD m]
      rw [eqn]
      simpa only [mul_one] using (Nat.ModEq.refl 2).mul (ih (by omega))
  have node:=congruent d le_rfl
  refine ⟨d,db,first,node,?_⟩
  by_contra! small
  obtain ⟨l,lo,dvd,div⟩:=cover d db notOne small
  have tpos : 0<t (N+d):=by
    apply Nat.pos_of_ne_zero
    intro z
    have nxt : v (N+d+1)+1=v (N+d):=by simpa only [z,pow_zero,one_mul] using edge (N+d)
    have inc : v (N+d)<v (N+d+1):=asc (by omega)
    omega
  have base : 1<2^(t (N+d)):=one_lt_pow₀ (by decide : 1<(2:ℕ)) tpos.ne'
  have powOne : 2^(t (N+d)) ≡ 1 [MOD l]:=((Nat.modEq_iff_dvd' base.le).mpr div).symm
  have vOne : v (N+d) ≡ 1 [MOD l]:=node.of_dvd dvd
  have prod : v (N+d+1)+1 ≡ 0+1 [MOD l]:=by
    rw [edge]
    simpa only [one_mul,Nat.zero_add] using powOne.mul vOne
  have ld : l∣v (N+d+1):=Nat.dvd_iff_mod_eq_zero.mpr (by
    rw [←Nat.zero_mod l]
    exact Nat.ModEq.add_right_cancel' 1 prod)
  have val:=(Nat.dvd_prime (prime (N+d+1))).mp ld
  have smaller:=Nat.le_of_dvd (by omega : 0<2^t (N+d)-1) div
  have head:=big (N+d)
  have next:=edge (N+d)
  have mulge : 2^t (N+d)*2≤2^t (N+d)*v (N+d):=Nat.mul_le_mul_left _ (by omega)
  omega

/- A prime ray in the stable first phase needs a jump of at least nine after
any vertex that is one modulo 31. Divisibility of p-1 by 217 forces at
least thirteen, using in addition the factor 7 of 2^9-1. -/
set_option maxHeartbeats 1300000 in
theorem first_phase_jumps {v t : ℕ→ℕ} (big : ∀i,2<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (edge : ∀i,v (i+1)+1=2^(t i)*v i) (N : ℕ)
    (digits : ∀d,t (N+d)%4=1) :
    (v N ≡ 1 [MOD 31] → ∃d<v N,(∀k<d,t (N+k)=1) ∧ v (N+d) ≡ 1 [MOD 31] ∧ 9≤t (N+d)) ∧
    (v N ≡ 1 [MOD 217] → ∃d<v N,(∀k<d,t (N+k)=1) ∧ v (N+d) ≡ 1 [MOD 217] ∧ 13≤t (N+d)):=by
  constructor
  · intro base
    apply residue_one_jump big prime asc edge N 31 8 base
    intro d _ nonone small
    have digit:=digits d
    have eq : t (N+d)=5:=by omega
    exact ⟨31,by decide,dvd_refl _,by rw [eq];decide⟩
  · intro base
    apply residue_one_jump big prime asc edge N 217 12 base
    intro d _ nonone small
    have digit:=digits d
    have eq : t (N+d)=5 ∨ t (N+d)=9:=by omega
    rcases eq with eq|eq
    · exact ⟨31,by decide,by decide,by rw [eq];decide⟩
    · exact ⟨7,by decide,by decide,by rw [eq];decide⟩

end OMA.Weight257Frontier

/- Two distinct residue and valuation classes suffice for the 991 branch. -/
namespace OMA.Weight257Frontier
open Finset

/- A high Mersenne vertex, or a pure edge in one of the two stable phases. -/
set_option maxHeartbeats 2200000 in
def phaseUnary (H : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (high32Unary H U).filter (fun p=>dyadicChild p=1 ∨
    (p%5=1 ∧ dyadicChild p%5=1 ∧ (p+1).factorization 2%4=1) ∨
    (p%5=3 ∧ dyadicChild p%5=3 ∧ (p+1).factorization 2%4=3 ∧ 11≤(p+1).factorization 2))

set_option maxHeartbeats 2200000 in
private theorem phase_steps {V : Finset ℕ} {v t : ℕ→ℕ} (pr : ∀i,v i∈admissible991 V)
    (asc : StrictMono v) (ot : ∀i,Odd (t i)) (edge : ∀i,v (i+1)+1=2^(t i)*v i) :
    {i | (v i%5=1 ∧ v (i+1)%5=1 ∧ t i%4=1 ∧ 5≤t i) ∨
      (v i%5=3 ∧ v (i+1)%5=3 ∧ t i%4=3 ∧ 11≤t i)}.Infinite:=by
  rcases five_phases pr ot edge with first|⟨N,last⟩
  · obtain ⟨c,_,inf⟩:=many_five_steps pr asc ot edge
    exact inf.mono (by
      rintro i ⟨same,_,big⟩
      have a:=first i
      exact Or.inl ⟨a.1,(first (i+1)).1,a.2,by omega⟩)
  · have inf:=deep_three_phase pr asc edge ⟨N,last⟩
    apply (inf.sdiff (Set.finite_le_nat N)).mono
    rintro i ⟨⟨cla,et,big⟩,late⟩
    have ng : ¬i≤N:=late
    exact Or.inr ⟨cla,(last (i+1) (by omega)).1,et,big⟩

set_option maxHeartbeats 2200000 in
private theorem phase_edge_value {p q t : ℕ} (qp : 0<q) (odd : ¬2∣q) (edge : p+1=2^t*q) :
    (p+1).factorization 2=t ∧ dyadicChild p=q:=by
  have v : (p+1).factorization 2=t:=by
    rw [edge,Nat.factorization_mul (by positivity) qp.ne',Nat.prime_two.factorization_pow,
      Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd odd,add_zero]
  exact ⟨v,by rw [dyadicChild,v,edge,Nat.mul_div_cancel_left _ (by positivity)]⟩

set_option maxHeartbeats 2200000 in
private theorem phase_mersenne {p H : ℕ} {U V : Finset ℕ} (mp : p∈U) (high : H<p)
    (good : p∈admissible991 V) (mer : 2^(Nat.log 2 (p+1))=p+1) : p∈high32Unary H U:=by
  let t:=Nat.log 2 (p+1)
  have card : 5≤t:=by
    have min:=good.2.1
    by_contra! small
    have q : 2^t≤16:=Nat.pow_le_pow_right (by decide) (show t≤4 by omega)
    change 2^t=p+1 at mer
    omega
  have eq : p+1=2^t*1:=by simpa only [mul_one] using mer.symm
  have val:=phase_edge_value (by decide : 0<1) (by decide) eq
  have modP : p%3=1:=by
    have low:=good.2.1
    have np : ¬3∣p:=fun h=>by have e:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three good.2.2.1).mp h;omega
    have ns:=good.2.2.2.2.2.2.1
    omega
  have oddT : Odd t:=by
    rcases Nat.even_or_odd t with ⟨d,still⟩|yes
    · have td : t=2*d:=by omega
      have two : (2:ℕ)^t ≡ 1 [MOD 3]:=by
        rw [td,pow_mul]
        simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow d
      have z : (2^t)%3=1:=two
      change 2^t=p+1 at mer
      omega
    · exact yes
  exact mem_filter.mpr ⟨mp,high,val.1.symm ▸ card,val.1.symm ▸ oddT,Or.inl val.2⟩

/- Uniform bound for sources with at most C vertices in these specified classes. -/
set_option maxHeartbeats 2200000 in
theorem bound_of_phase_unary (V : Finset ℕ) (H C : ℕ) :
    ∃A:ℕ,∀a U,Source991 V a U → (phaseUnary H U).card ≤ C → a≤A:=by
  classical
  by_contra! unbound
  have un : ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ (phaseUnary H U).card ≤ C:=by
    intro N
    obtain ⟨a,U,src,num,big⟩:=unbound N
    exact ⟨a,U,big.le,src,num⟩
  rcases registered_two_disjoint_rays_for V (fun _ U=>(phaseUnary H U).card≤C) un with
    ⟨K,inf,shape,recur⟩|⟨v,w,_,vr,_,recur⟩
  · obtain ⟨W,sub,size⟩:=(inf.sdiff (Set.finite_le_nat H)).exists_subset_card_eq (C+1)
    obtain ⟨a,U,_,_,cap,mem⟩:=recur W (fun p hp=>(sub hp).1) 0
    have wanted : W⊆phaseUnary H U:=by
      intro p hp
      have k:=sub hp
      obtain ⟨prime,mer⟩:=shape _ k.1
      have yes:=phase_mersenne (H:=H) (mem hp) (by have h:¬p≤H:=k.2;omega) prime mer
      have pure : p+1=2^(Nat.log 2 (p+1))*1:=by simpa only [mul_one] using mer.symm
      exact mem_filter.mpr ⟨yes,Or.inl (phase_edge_value (by decide : 0<1) (by decide) pure).2⟩
    have large:=(card_le_card wanted).trans cap
    omega
  · have asc:=strictMono_nat_of_lt_succ (fun i=>(vr i).2.1)
    choose t odd edges using fun i=>(vr i).2.2
    have inf:=phase_steps (fun i=>(vr i).1) asc odd edges
    obtain ⟨W,sub,size⟩:=(inf.sdiff (Set.finite_le_nat H)).exists_subset_card_eq (C+1)
    let f (i : ℕ):=v (i+1)
    have inj : Function.Injective f:=by
      intro i j h
      have same:=asc.injective h
      omega
    obtain ⟨a,U,_,_,cap,mem⟩:=recur (W.sup id+1) 0
    have wanted : W.image f⊆phaseUnary H U:=by
      intro p hp
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
      have bounds : i≤W.sup id:=le_sup (f:=id) hi
      have height : H < f i:=by
        have idx : ¬i≤H:=(sub hi).2
        have z : i+1≤v (i+1):=asc.id_le _
        dsimp only [f];omega
      have good:=(vr i).1
      have low:=good.2.1
      have po:=good.2.2.1
      have nd : ¬2∣v i:=fun dvd=>by have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_two po).mp dvd;omega
      have val:=phase_edge_value po.pos nd (edges i)
      have phase:=(sub hi).1
      change (v i%5=1 ∧ v (i+1)%5=1 ∧ t i%4=1 ∧ 5≤t i) ∨
        (v i%5=3 ∧ v (i+1)%5=3 ∧ t i%4=3 ∧ 11≤t i) at phase
      have big : 5≤t i:=by rcases phase with ⟨_,_,_,b⟩|⟨_,_,_,b⟩ <;> omega
      have node : f i∈high32Unary H U:=mem_filter.mpr ⟨(mem (i+1) (by omega)).1,height,
        val.1.symm ▸ big,val.1.symm ▸ odd i,Or.inr (val.2.symm ▸ (mem i (by omega)).1)⟩
      apply mem_filter.mpr
      refine ⟨node,?_⟩
      dsimp only [f]
      rw [val.1,val.2]
      rcases phase with ⟨s,n,d,_⟩|⟨s,n,d,b⟩
      · exact Or.inr (Or.inl ⟨n,s,d⟩)
      · exact Or.inr (Or.inr ⟨n,s,d,b⟩)
    have many:=(card_le_card wanted).trans cap
    rw [card_image_of_injective _ inj,size] at many
    omega

/- Under the literal 991 hypotheses it suffices to bound the count of the
specified Mersenne and same-residue pure vertices, above any fixed cutoff H. -/
set_option maxHeartbeats 2200000 in
theorem phase_unary_iff (V : Finset ℕ) (H : ℕ) :
    (∃A:ℕ,∀a U,Source991 V a U → a≤A) ↔
      ∃C:ℕ,∀a U,Source991 V a U → (phaseUnary H U).card ≤ C:=by
  constructor
  · intro yes
    obtain ⟨C,cap⟩:=(high32_iff V H).mp yes
    exact ⟨C,fun a U src=>(card_le_card (filter_subset _ _)).trans (cap a U src)⟩
  · rintro ⟨C,cap⟩
    obtain ⟨A,bound⟩:=bound_of_phase_unary V H C
    exact ⟨A,fun a U src=>bound a U src (cap a U src)⟩

end OMA.Weight257Frontier

end

section
/- In a finite source a pure chain in the upper mod-five phase cannot end at
a binary seed. It must enter a larger parent with a second ordinary child or
a factor from the fixed ledger. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large

/- An upward dyadic edge with precisely one odd prime as its odd part. -/
set_option maxHeartbeats 2000000 in
def simpleUp (U : Finset ℕ) (p q : ℕ) : Prop := q∈U ∧ ∃t,1≤t ∧ q+1=2^t*p

set_option maxHeartbeats 2000000 in
private theorem no_even_seed {p a : ℕ} (pr : p.Prime) (three : 4∣p+1)
    (ae : Even a) : ¬p∣2^a+1:=by
  rintro div
  let : Fact p.Prime:=⟨pr⟩
  obtain ⟨b,eq⟩:=ae
  have sum : (2:ZMod p)^a+1=0:=by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr div
  have sq : ((2:ZMod p)^b)^2 = -1:=by
    rw [←pow_mul,show b*2=a by omega]
    exact eq_neg_of_add_eq_zero_left sum
  have ban:=ZMod.mod_four_ne_three_of_sq_eq_neg_one sq
  omega

set_option maxHeartbeats 2000000 in
private theorem mod_inputs {V : Finset ℕ} {p : ℕ} (hp : p∈admissible991 V) :
    p%3=1 ∧ 1≤p%5 ∧ p%5≤3:=by
  have high:=hp.2.1
  have pr:=hp.2.2.1
  have no3 : ¬3∣p:=fun d=>by
    have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d;omega
  have no5 : ¬5∣p:=fun d=>by
    have eq:=(Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).mp d;omega
  have three:=hp.2.2.2.2.2.2.1
  have five:=hp.2.2.2.2.2.2.2.1
  omega

set_option maxHeartbeats 2000000 in
private theorem next_three {V : Finset ℕ} {p q k : ℕ} (pp : p∈admissible991 V)
    (qq : q∈admissible991 V) (cls : p%5=3) (edge : q+1=2^k*p) :
    q%5=3 ∧ k%4=3 ∧ 4∣q+1:=by
  have mp:=mod_inputs pp
  have mq:=mod_inputs qq
  have odd : Odd k:=by
    rcases Nat.even_or_odd k with ⟨e,eq⟩|yes
    · have powOne : 2^k ≡ 1 [MOD 3]:=by
        rw [show k=2*e by omega,pow_mul]
        simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow e
      have rhs : 2^k*p ≡ 1 [MOD 3]:=by
        simpa only [one_mul] using powOne.mul (show p ≡ 1 [MOD 3] from mp.1)
      have left : (q+1)%3=1:=by rw [edge];exact rhs
      omega
    · exact yes
  have tr:=five_transition mp.2.1 mp.2.2 mq.2.1 mq.2.2 odd edge
  have nq : q%5=3:=by omega
  have eq:=tr.2 (by omega)
  have et : k%4=3:=by omega
  have dvd : 2^2∣(2:ℕ)^k:=pow_dvd_pow 2 (by omega)
  exact ⟨nq,et,edge ▸ dvd.trans (dvd_mul_right _ _)⟩

set_option maxHeartbeats 2000000 in
private theorem binary_data {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) :
    Even a ∧ ∃b i:ℕ,((2^a+1)*2^b)*M U=2^i*ledger991 V*P U:=by
  obtain ⟨big,phase,da,_,_,_,je,_,_,_,_,_,_,pr,wr,_,_,one,two,_⟩:=src
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  let w:ℕ×ℕ:=(26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
  obtain ⟨raw,_⟩:=recover (by omega) da je rfl
    (fun r hr=>(pr _ (mem_union_left _ hr)).2.1.pos) (fun r hr=>(pr _ (mem_union_right _ hr)).2.1.pos) wr one two
  exact ⟨⟨a/2,by omega⟩,w.1,a-(257^j).log2,by simpa only [ledger991,Nat.mul_assoc] using raw.1⟩

/- Every high-valuation vertex in phase 3 reaches, through actual increasing
pure edges of the given finite source, a fork or a ledger-paying parent. -/
set_option maxHeartbeats 2000000 in
theorem actual_three_exit {V U : Finset ℕ} {a r : ℕ} (src : Source991 V a U)
    (hr : r∈U) (rr : r%5=3) (deep : 4∣r+1) :
    ∃p∈U,∃q∈U,r≤p ∧ p<q ∧ Relation.ReflTransGen (simpleUp U) r p ∧
      p%5=3 ∧ 4∣p+1 ∧ p∣q+1 ∧ (¬(ledger991 V).Coprime (q+1) ∨ 2≤(children U q).card):=by
  classical
  obtain ⟨pr,_,gp,cop,_,_⟩:=source_fields src
  obtain ⟨ae,b,i,bal⟩:=binary_data src
  have primes (p : ℕ) (hp : p∈U) : p.Prime ∧ p≠2:=
    ⟨(pr p hp).2.2.1,by have high:=(pr p hp).2.1;omega⟩
  let S:=U.filter (fun p=>r≤p ∧ p%5=3 ∧ 4∣p+1 ∧ Relation.ReflTransGen (simpleUp U) r p)
  have start : r∈S:=mem_filter.mpr ⟨hr,le_rfl,rr,deep,.refl⟩
  let p:=S.max' ⟨r,start⟩
  obtain ⟨hp,le,rem,four,path⟩:=mem_filter.mp (show p∈S from S.max'_mem _)
  have prime:=primes p hp
  have noG:=prime.1.coprime_iff_not_dvd.mp (cop p hp).symm
  have valued:=forest_valuation gp (fun q h=>(primes q h).1) bal prime.1 prime.2 noG
  rw [if_pos hp] at valued
  have free : ¬p∣(2^a+1)*2^b:=fun h=>by
    obtain seed|two:=prime.1.dvd_mul.mp h
    · exact no_even_seed prime.1 four ae seed
    · exact prime.2 ((Nat.prime_dvd_prime_iff_eq prime.1 Nat.prime_two).mp (prime.1.dvd_of_dvd_pow two))
  have parent : ∃q∈U,p∣q+1:=by
    by_contra! nil
    have zero : ∑q∈U,(q+1).factorization p=0:=sum_eq_zero (fun q h=>Nat.factorization_eq_zero_of_not_dvd (nil q h))
    rw [Nat.factorization_eq_zero_of_not_dvd free,zero] at valued
    omega
  obtain ⟨q,hq,child⟩:=parent
  have pq : p<q:=by
    have qpos:=(pr q hq).2.1
    have leq:=Nat.le_of_dvd (Nat.succ_pos q) child
    have maxp : 607≤p:=(pr p hp).2.1
    have oddp:=Nat.odd_iff.mp (prime.1.odd_of_ne_two prime.2)
    have prq:=primes q hq
    have oddq:=Nat.odd_iff.mp (prq.1.odd_of_ne_two prq.2)
    by_contra! no
    have eq : p=q:=by omega
    rw [←eq] at child
    have one : p∣1:=(Nat.dvd_add_iff_right (dvd_refl p)).mpr child
    exact prime.1.not_dvd_one one
  refine ⟨p,hp,q,hq,le,pq,path,rem,four,child,?_⟩
  by_cases cost : (ledger991 V).Coprime (q+1)
  · right
    by_contra! thin
    have pc : p∈children U q:=mem_filter.mpr ⟨hp,child⟩
    obtain ⟨c,hc⟩:=card_eq_one.mp (show (children U q).card=1 from by have z:=card_pos.mpr ⟨p,pc⟩;omega)
    have cp : p=c:=by rw [hc] at pc;exact mem_singleton.mp pc
    obtain ⟨k,kp,edge⟩:=(odd_children gp cop primes bal hq cost).2 p (cp ▸ hc)
    have more:=next_three (pr p hp) (pr q hq) rem edge
    have qs : q∈S:=mem_filter.mpr ⟨hq,le.trans pq.le,more.1,more.2.2,path.tail ⟨hq,k,kp,edge⟩⟩
    have impossible : q≤p:=le_max' S q qs
    omega
  · exact Or.inl cost

end OMA.Weight257Frontier

end

namespace OMA.Weight257PhaseSubmission
open Finset OMA.Weight257Frontier

private theorem counted (U : Finset ℕ) (H : ℕ) :
    (U.filter fun p => H<p ∧ 5≤(p+1).factorization 2 ∧ Odd ((p+1).factorization 2) ∧
      ((p+1)/2^((p+1).factorization 2)=1 ∨ (p+1)/2^((p+1).factorization 2)∈U) ∧
      ((p+1)/2^((p+1).factorization 2)=1 ∨
       (p%5=1 ∧ (p+1)/2^((p+1).factorization 2)%5=1 ∧ (p+1).factorization 2%4=1) ∨
       (p%5=3 ∧ (p+1)/2^((p+1).factorization 2)%5=3 ∧ (p+1).factorization 2%4=3 ∧
          11≤(p+1).factorization 2)))=phaseUnary H U:=by
  ext p
  constructor
  · intro h
    obtain ⟨base,lt,five,odd,child,phase⟩:=mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨base,lt,five,odd,child⟩,phase⟩
  · intro h
    obtain ⟨node,phase⟩:=mem_filter.mp h
    obtain ⟨base,lt,five,odd,child⟩:=mem_filter.mp node
    exact mem_filter.mpr ⟨base,lt,five,odd,child,phase⟩

end OMA.Weight257PhaseSubmission

open OMA.Weight257Frontier Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1_H4_R1.H1 := by
  classical
  intro V H c
  obtain ⟨A,cap⟩ := bound_of_phase_unary V H c
  refine ⟨A,?_⟩
  intro a U
  dsimp only
  intro j0 phase exp size ep em je dis n607 n991 n1783 h4111 other primes row floor special bin odd ledger
  have src : Source991 V a U := ⟨j0,phase,exp,size,ep,em,je,dis,n607,n991,n1783,h4111,
    other,primes,row,floor,special,bin,odd,ledger⟩
  rw [OMA.Weight257PhaseSubmission.counted U H]
  have sub : phaseUnary H U⊆high32Unary H U := filter_subset _ _
  exact ⟨(Nat.mul_le_mul_left 5 (card_le_card sub)).trans (high32_budget src),
    fun r hr cls deep=>actual_three_exit src hr cls deep,cap a U src⟩
