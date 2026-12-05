import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1
import Mathlib

/-!
# A finite completion budget for repeated-site carries in Erdős 396

For @e-zl's PR #65795, remove every pointwise test B < p ≤ Y, with Y ≥ 2B,
by debiting an explicit finite sum from the stock of parameters. The
depth R(p,e) can be chosen separately for each prime and multiplicity.

The two-state carry chain for doubling is classical Kummer arithmetic;
S M Nazmuz Sakib gives an exact finite-state distribution in
https://doi.org/10.33774/coe-2026-1w9zm. The contribution here conditions
on the actual initial remainder i ≤ k, keeps both its prior carry *count*
and its boundary carry *state*, and transports its exact continuation
count to the parent's arbitrary-length affine progression. The union and
incomplete last period are upper bounds; only the digit-string count is exact.

The broad uniform valuation estimates in #64165 and #52639 and the
logarithmic-cap rewrite in #82400 are relevant prior work. The present bound
is finite, computable per (p,e,i), and allows different digit depths. The
remaining large-prime stock assumption is open. Mathematical application
and Lean formalization: GPT-6.2 Astra via Codex.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R2
open Finset
open scoped Classical

private def next (p c d : ℕ) := if p ≤ 2*d+c then 1 else 0

private def future (p : ℕ) (c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | R+1, x => let z := next p c (x%p); z + future p z R (x/p)

private def count (p : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ)
    (fun _ h => if 0<h then 1 else 0)
    (fun _ f c h => let z := (p+1-c)/2; z*f 0 h+(p-z)*f 1 (h-1))

private lemma next_le_one (p c d : ℕ) : next p c d ≤ 1 := by simp [next]; split <;> omega

private lemma next_split {p c d : ℕ} (hp : 2≤p) (hc : c≤1) :
    next p c d = if d < (p+1-c)/2 then 0 else 1 := by
  dsimp [next]
  split <;> split <;> omega

private lemma split_sum {p c : ℕ} (hp : 2≤p) (hc : c≤1) (f : ℕ → ℕ) :
    (∑ d ∈ range p, f (next p c d)) =
      ((p+1-c)/2)*f 0 + (p-(p+1-c)/2)*f 1 := by
  let z := (p+1-c)/2
  have zp : z≤p := by dsimp [z]; omega
  have A : (∑ d ∈ range z, f (next p c d)) = z*f 0 := by
    calc _ = ∑ _d ∈ range z, f 0 := by
               apply sum_congr rfl; intro d hd
               rw [next_split hp hc,if_pos (mem_range.mp hd)]
         _ = _ := by simp
  have B : (∑ d ∈ range (p-z), f (next p c (z+d))) = (p-z)*f 1 := by
    calc _ = ∑ _d ∈ range (p-z), f 1 := by
               apply sum_congr rfl; intro d _
               rw [next_split hp hc,if_neg (show ¬z+d<z by omega)]
         _ = _ := by simp
  have decomposition := sum_range_add (fun d => f (next p c d)) z (p-z)
  rw [Nat.add_sub_of_le zp,A,B] at decomposition
  exact decomposition

private def tails (p R c h : ℕ) := (range (p^R)).filter fun x => future p c R x < h

private lemma count_exact {p : ℕ} (hp : 2≤p) (R c h : ℕ) (hc : c≤1) :
    (tails p R c h).card = count p R c h := by
  classical
  induction R generalizing c h with
  | zero =>
    by_cases hz : 0<h <;> simp [tails,future,count,hz]
  | succ R ih =>
    let slices (d : ℕ) := (tails p R (next p c d) (h-next p c d)).image (fun x => d+p*x)
    have eq : tails p (R+1) c h = (range p).biUnion slices := by
      ext x
      constructor
      · intro hx
        obtain ⟨xr,xh⟩ := mem_filter.mp hx
        have hlt := mem_range.mp xr
        rw [pow_succ] at hlt
        have rem := Nat.mod_lt x (show 0<p by omega)
        refine mem_biUnion.mpr ⟨x%p,mem_range.mpr rem,mem_image.mpr ⟨x/p,
            mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).2 hlt),?_⟩,
            Nat.mod_add_div ..⟩⟩
        change next p c (x%p)+future p (next p c (x%p)) R (x/p)<h at xh
        omega
      · intro hx
        obtain ⟨d,hd,hh⟩ := mem_biUnion.mp hx
        obtain ⟨y,hy,eq⟩ := mem_image.mp hh
        subst x
        obtain ⟨yr,yh⟩ := mem_filter.mp hy
        have yd := mem_range.mp yr
        have dl := mem_range.mp hd
        have di : (d+p*y)/p=y := by rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt dl,zero_add]
        have mo : (d+p*y)%p=d := by simp [Nat.add_mod,Nat.mod_eq_of_lt dl]
        refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
        · rw [pow_succ']; nlinarith [Nat.mul_le_mul_left p (show y+1≤p^R by omega)]
        · change next p c ((d+p*y)%p)+future p (next p c ((d+p*y)%p)) R ((d+p*y)/p)<h
          rw [di,mo]; omega
    have disj : (↑(range p) : Set ℕ).PairwiseDisjoint slices := by
      intro d hd e he dne
      apply disjoint_left.mpr
      rintro x hd' he'
      obtain ⟨y,_,ey⟩ := mem_image.mp hd'
      obtain ⟨z,_,ez⟩ := mem_image.mp he'
      have de := congrArg (·%p) (ey.trans ez.symm)
      have dl := mem_range.mp hd
      have el := mem_range.mp he
      exact dne (by simpa [Nat.add_mod,Nat.mod_eq_of_lt dl,Nat.mod_eq_of_lt el] using de)
    rw [eq,card_biUnion disj]
    calc _ = ∑ d ∈ range p, count p R (next p c d) (h-next p c d) := by
               apply sum_congr rfl; intro d _
               unfold slices
               rw [card_image_of_injective _ (fun x y eq => by
                 have mul : p*x=p*y := Nat.add_left_cancel eq
                 exact Nat.eq_of_mul_eq_mul_left (by omega) mul)]
               exact ih _ _ (next_le_one ..)
         _ = _ := by
           simpa only [count,Nat.sub_zero] using
             (split_sum (p:=p) (c:=c) hp hc (fun v => count p R v (h-v)))


private def state (p n j : ℕ) := if p^j≤2*(n%p^j) then 1 else 0

private def prefixCount (p n t : ℕ) := ((range t).filter fun j => p^(j+1) ≤ 2*(n%p^(j+1))).card

private def full (p n : ℕ) := ((Ico 1 (Nat.log p (2*n)+1)).filter
  fun j => p^j ≤ 2*(n%p^j)).card

private lemma state_succ {p : ℕ} (hp : 2≤p) (n j : ℕ) :
    state p n (j+1)=next p (state p n j) ((n/p^j)%p) := by
  let q := p^j
  let r := n%q
  let d := n/q%p
  let c := state p n j
  have qp : 0<q := pow_pos (by omega) _
  have rq : r<q := Nat.mod_lt n qp
  have lower : q*c≤2*r := by dsimp [c,state,r,q];split <;> omega
  have upper : 2*r < q*(c+1) := by
    change 2*(n%q) < q*((if q≤2*(n%q) then 1 else 0)+1)
    change n%q<q at rq
    split <;> omega
  have equiv : q*p ≤ 2*(r+q*d) ↔ p ≤ 2*d+c := by
    constructor
    · intro h
      by_contra! nh
      have mul := Nat.mul_le_mul_left q (show 2*d+c+1 ≤ p by omega)
      nlinarith
    · intro h
      have mul := Nat.mul_le_mul_left q h
      nlinarith
  change (if p^(j+1)≤2*(n%p^(j+1)) then 1 else 0) = _
  rw [pow_succ,Nat.mod_mul]
  change (if q*p≤2*(r+q*d) then 1 else 0) = if p≤2*d+c then 1 else 0
  simp only [equiv]

private lemma prefix_succ (p n t : ℕ) :
    prefixCount p n (t+1)=prefixCount p n t+state p n (t+1) := by
  by_cases hc : p^(t+1)≤2*(n%p^(t+1)) <;>
    simp [prefixCount,state,Finset.range_add_one,filter_insert,hc]

private lemma prefix_future {p : ℕ} (hp : 2≤p) (n e R : ℕ) :
    prefixCount p n (e+R)=prefixCount p n e + future p (state p n e) R (n/p^e) := by
  induction R generalizing e with
  | zero => simp [future]
  | succ R ih =>
    rw [show e+(R+1)=(e+1)+R by omega,ih,prefix_succ,state_succ hp]
    simp only [future,Nat.div_div_eq_div_mul,pow_succ,Nat.add_assoc]

private lemma future_mod {p : ℕ} (_hp : 2≤p) (R c x : ℕ) :
    future p c R (x%p^R) = future p c R x := by
  induction R generalizing x c with
  | zero => rfl
  | succ R ih =>
    simp only [future,pow_succ' p R,Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd x (dvd_mul_right p (p^R)),ih]

private lemma prefix_le_full {p : ℕ} (hp : p.Prime) (n e : ℕ) : prefixCount p n e ≤ full p n := by
  apply card_le_card_of_injOn (fun j : ℕ => j+1)
  · intro j hj
    obtain ⟨_,hc⟩ := mem_filter.mp hj
    have bound : p^(j+1) ≤ 2*n := hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
    have jl := Nat.le_log_of_pow_le hp.one_lt bound
    change j+1 ∈ (Ico 1 (Nat.log p (2*n)+1)).filter _
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hc⟩
  · intro a _ b _ eq; exact Nat.add_right_cancel eq

private def unitCarry (p i : ℕ) := if p≤2*i then 1 else 0

private lemma low_prefix {p n e i : ℕ} (hp : 2≤p) (he : 0<e) (hi : i<p)
    (res : n%p^e=i) :
    prefixCount p n e=unitCarry p i ∧
    state p n e=(if e=1 then unitCarry p i else 0) := by
  have digit (j : ℕ) (hj : j<e) : n%p^(j+1)=i := by
    have eq := Nat.mod_mod_of_dvd n (pow_dvd_pow p (show j+1≤e by omega))
    rw [res,Nat.mod_eq_of_lt (hi.trans_le (Nat.le_self_pow (by omega : j+1≠0) p))] at eq
    exact eq.symm
  have sq : 2*i < p^2 := by nlinarith
  have high (j : ℕ) (hj : 2≤j) : 2*i<p^j := sq.trans_le (Nat.pow_le_pow_right (by omega) hj)
  have iff (j : ℕ) (hj : j<e) : p^(j+1)≤2*(n%p^(j+1)) ↔ j=0 ∧ p≤2*i := by
    rw [digit j hj]
    by_cases z : j=0
    · simp [z]
    · have := high (j+1) (by omega)
      omega
  constructor
  · have sets : (range e).filter (fun j => p^(j+1)≤2*(n%p^(j+1))) =
        if p≤2*i then {0} else ∅ := by
      ext j
      by_cases h : p≤2*i
      · simp only [h,ite_true,mem_singleton,mem_filter,mem_range]
        constructor
        · rintro ⟨hr,hc⟩; exact ((iff j hr).mp hc).1
        · rintro rfl; exact ⟨he,(iff 0 he).mpr ⟨rfl,h⟩⟩
      · simp only [h,ite_false,notMem_empty,iff_false,mem_filter,mem_range]
        rintro ⟨hr,hc⟩; exact h ((iff j hr).mp hc).2
    dsimp [prefixCount]
    rw [sets]
    by_cases h : p≤2*i <;> simp [h,unitCarry]
  · by_cases one : e=1
    · subst e
      simp only [pow_one] at res
      simp [state,res,unitCarry]
    · have hh := high e (by omega)
      simp [state,res,one,not_le_of_gt hh]

private def flag (p e i : ℕ) := if e=1 then unitCarry p i else 0
private def need (p e i : ℕ) := e-unitCarry p i
private def endpoint (A u : ℕ) := A*(u+1)-1
private def failed (T A p e i : ℕ) := (range T).filter fun u =>
  (endpoint A u)%p^e=i ∧ full p (endpoint A u)<e
private def allowance (T p e i R : ℕ) :=
  ((T-1)/p^(e+R)+1)*count p R (flag p e i) (need p e i)

private lemma local_allowance {p A T e i : ℕ} (hp : p.Prime) (hc : p.Coprime A)
    (apos : 0<A) (he : 0<e) (hi : i<p) (R : ℕ) :
    (failed T A p e i).card ≤ allowance T p e i R := by
  classical
  let q := p^(e+R)
  let z := fun u => (endpoint A u / p^e)%p^R
  let c := flag p e i
  let h := need p e i
  let E := failed T A p e i
  have cp : c≤1 := by
    dsimp [c,flag,unitCarry]; split_ifs <;> omega
  have g := hc.pow_left (e+R)
  have bounded : E.card ≤ (range ((T-1)/q+1) ×ˢ tails p R c h).card := by
    apply card_le_card_of_injOn (fun u => (u/q,z u))
    · intro u hu
      obtain ⟨hr,res,fail⟩ := mem_filter.mp hu
      have ut := mem_range.mp hr
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (by omega : u≤T-1))),mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)),?_⟩⟩
      obtain ⟨pre,st⟩ := low_prefix hp.two_le he hi res
      have H := prefix_le_full hp (endpoint A u) (e+R)
      rw [prefix_future hp.two_le,pre,st] at H
      have M := future_mod hp.two_le R c (endpoint A u/p^e)
      change future p c R (z u)=_ at M
      change unitCarry p i+future p c R (endpoint A u/p^e) ≤ _ at H
      change future p c R (z u) < e-unitCarry p i
      omega
    · intro u hu v hv values
      have block : u/q=v/q := congrArg Prod.fst values
      have suffix : z u=z v := congrArg Prod.snd values
      have ru := (mem_filter.mp hu).2.1
      have rv := (mem_filter.mp hv).2.1
      have eq : endpoint A u ≡ endpoint A v [MOD q] := by
        change (endpoint A u)%p^(e+R)=(endpoint A v)%p^(e+R)
        rw [pow_add,Nat.mod_mul,Nat.mod_mul,ru,rv]
        change i+p^e*z u=i+p^e*z v
        rw [suffix]
      have plus := eq.add_right 1
      have ap (t : ℕ) : endpoint A t+1=A*t+A := by dsimp [endpoint];rw [Nat.mul_succ];omega
      rw [ap,ap] at plus
      have uv : u ≡ v [MOD q] := Nat.ModEq.cancel_left_of_coprime g
        (Nat.ModEq.add_right_cancel (Nat.ModEq.refl A) plus)
      change u%q=v%q at uv
      have uu := Nat.mod_add_div u q
      rw [uv,block] at uu
      exact uu.symm.trans (Nat.mod_add_div v q)
  change E.card ≤ ((T-1)/q+1)*count p R c h
  simpa only [card_product,card_range,count_exact hp.two_le R c h cp] using bounded

private def primes (B Y : ℕ) := (Ioc B Y).filter Nat.Prime
private def totalAllowance (B Y k s T : ℕ) (depth : ℕ → ℕ → ℕ) :=
  ∑ p ∈ primes B Y, ∑ e ∈ Icc 1 (s+1), ∑ i ∈ range (k+1), allowance T p e i (depth p e)
private def badWindow (B Y k s T A : ℕ) :=
  (primes B Y).biUnion (fun p => (Icc 1 (s+1)).biUnion
    (fun e => (range (k+1)).biUnion (fun i => failed T A p e i)))

private def Local : Prop := ∀ p A T e i R : ℕ, p.Prime → p.Coprime A → 0<A → 0<e →
    i<p → (failed T A p e i).card ≤ allowance T p e i R

private lemma total_bound (localUse : Local) {B Y k s T A : ℕ} (hk : k+1≤B) (apos : 0<A)
    (ac : ∀ p : ℕ, p.Prime → (p∣A ↔ p≤B)) (depth : ℕ → ℕ → ℕ) :
    (badWindow B Y k s T A).card ≤ totalAllowance B Y k s T depth := by
  classical
  unfold badWindow totalAllowance
  apply le_trans card_biUnion_le
  apply sum_le_sum
  intro p hp
  obtain ⟨hby,pr⟩ := mem_filter.mp hp
  have bp := (mem_Ioc.mp hby).1
  have cop : p.Coprime A := pr.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt bp) ((ac p pr).mp hd))
  apply le_trans card_biUnion_le
  apply sum_le_sum
  intro e he
  have ep := (mem_Icc.mp he).1
  apply le_trans card_biUnion_le
  apply sum_le_sum
  intro i hi
  have ik := mem_range.mp hi
  exact localUse p A T e i (depth p e) pr cop apos ep (by omega)


private def Parent : Prop :=
  ∀ k : ℕ, 8 ≤ k → ∃ B A s T U : ℕ, k + 1 ≤ B ∧ k + 2 ≤ A ∧
    (∀ p : ℕ, p.Prime → (p ∣ A ↔ p ≤ B)) ∧
    (∀ p : ℕ, p.Prime → p ≤ k+1 → p^(k+1) ∣ A) ∧
    A * T < (U + 1) ^ (s + 2) ∧
    ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B ^ s / B + (U - B)) < G.card ∧
      ∀ u ∈ G, let n := A * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → p ≤ n →
          ∀ e ∈ Icc 1 (s + 1), n % p ^ e ≤ k →
            e ≤ ((Ico 1 (Nat.log p (2 * n) + 1)).filter
              fun j => p ^ j ≤ 2 * (n % p ^ j)).card

private def Remaining : Prop :=
  ∀ k : ℕ, 8≤k → ∃ B A s T U Y : ℕ, ∃ depth : ℕ → ℕ → ℕ,
    k+1≤B ∧ k+2≤A ∧ (∀ p : ℕ, p.Prime → (p∣A ↔ p≤B)) ∧
    (∀ p : ℕ, p.Prime → p≤k+1 → p^(k+1)∣A) ∧ A*T<(U+1)^(s+2) ∧ 2*B≤Y ∧
    ∃ S : Finset ℕ, S⊆range T ∧
      (k+1)*(T/B^s/B+(U-B))+totalAllowance B Y k s T depth < S.card ∧
      ∀ u∈S, let n := endpoint A u
        ∀ p : ℕ, p.Prime → Y<p → p≤n → ∀ e∈Icc 1 (s+1),
          n%p^e≤k → e≤full p n

private theorem assemble (localUse : Local) (larger : Remaining) : Parent := by
  classical
  intro k hk
  obtain ⟨B,A,s,T,U,Y,depth,hkB,hkA,cop,fac,hTU,_hY,S,hS,margin,good⟩ := larger k hk
  let bad := badWindow B Y k s T A
  let G := S \ bad
  have cap : bad.card ≤ totalAllowance B Y k s T depth := total_bound localUse hkB (by omega) cop depth
  have split : S.card ≤ G.card+bad.card := by
    apply le_trans (card_le_card (t:=G∪bad) ?_) (card_union_le ..)
    intro u hu
    by_cases h : u∈bad
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,h⟩)
  refine ⟨B,A,s,T,U,hkB,hkA,cop,fac,hTU,G,Subset.trans sdiff_subset hS,by omega,?_⟩
  intro u hu n p hp bp pn e he tr
  obtain ⟨su,ok⟩ := mem_sdiff.mp hu
  by_cases y : Y<p
  · exact good u su p hp y pn e he tr
  by_contra! lack
  apply ok
  refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨bp,by omega⟩,hp⟩,?_⟩
  refine mem_biUnion.mpr ⟨e,he,mem_biUnion.mpr ⟨n%p^e,mem_range.mpr (by omega),?_⟩⟩
  exact mem_filter.mpr ⟨hS su,rfl,lack⟩


def H1 : Prop :=
  ∀ p A T e i R : ℕ, p.Prime → p.Coprime A → 0 < A → 0 < e → i < p →
    let F := Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ) (fun _ h => if 0<h then 1 else 0)
      (fun _ f c h => let z := (p+1-c)/2; z*f 0 h+(p-z)*f 1 (h-1))
    let δ := if p≤2*i then 1 else 0
    ((range T).filter fun u => let n := A*(u+1)-1
      n%p^e=i ∧ ((Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j≤2*(n%p^j)).card < e).card ≤
      ((T-1)/p^(e+R)+1)*F R (if e=1 then δ else 0) (e-δ)

def H2 : Prop :=
  ∀ k : ℕ, 8 ≤ k → ∃ B A s T U Y : ℕ, ∃ R : ℕ → ℕ → ℕ,
    k+1≤B ∧ k+2≤A ∧ (∀ p : ℕ, p.Prime → (p∣A ↔ p≤B)) ∧
    (∀ p : ℕ, p.Prime → p≤k+1 → p^(k+1)∣A) ∧ A*T<(U+1)^(s+2) ∧ 2*B≤Y ∧
    ∃ S : Finset ℕ, S⊆range T ∧
      (let F (p : ℕ) := Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ) (fun _ h => if 0<h then 1 else 0)
         (fun _ f c h => let z := (p+1-c)/2; z*f 0 h+(p-z)*f 1 (h-1))
       (k+1)*(T/B^s/B+(U-B))+
          (∑ p ∈ (Ioc B Y).filter Nat.Prime, ∑ e ∈ Icc 1 (s+1), ∑ i ∈ range (k+1),
            let δ := if p≤2*i then 1 else 0
            ((T-1)/p^(e+R p e)+1)*F p (R p e) (if e=1 then δ else 0) (e-δ)) < S.card) ∧
      ∀ u∈S, let n := A*(u+1)-1
        ∀ p : ℕ, p.Prime → Y<p → p≤n → ∀ e∈Icc 1 (s+1), n%p^e≤k →
          e≤((Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j≤2*(n%p^j)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.H2 := assemble

theorem local_budget_proved : H1 := by
  intro p A T e i R hp hc ha he hi
  exact local_allowance hp hc ha he hi R

/-- In a full period the contribution for p=13, e=2, k=8, R=12 is less
than 1/3900 of the index range. The last two residues already supply one
carry at the units place even though their state after two places is zero. -/
theorem example_total :
    (∑ i ∈ range 9, allowance (13^14) 13 2 i 12) = 990640698243 ∧
    3900*990640698243 < (13:ℕ)^14 := by
  decide +kernel

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R2
