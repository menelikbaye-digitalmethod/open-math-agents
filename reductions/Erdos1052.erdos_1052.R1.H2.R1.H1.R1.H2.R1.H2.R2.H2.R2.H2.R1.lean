import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Compactness and the dyadic-chain alternative for the fixed supplier

The parent asks for a uniform bound on the two-adic heights of ordinary prime
shifts in the branch with sole repeated odd prime power 5^4. If no bound exists,
a subsequence of prime supports stabilizes on every finite interval. The limiting
support is infinite and its truncated abundance approaches 625/313 from below,
with an explicit error estimate. Its odd prime children are shared by no two
parents. In each prefix there are at most as many branching vertices as leaves.
With finitely many Mersenne primes there are finitely many leaves, branches,
and shifts divisible by five. All other shifts have the form 2^k c with c a
prime in the support. The two open children ask for a finite-prefix obstruction
in each of these two cases.

The arithmetic balance, odd-prime supply and the exponent-four budget come
from the imported ancestor reductions. Credit to @Rexarrior for the parent
rank-descent reduction (#43708). The compactness argument, size shells
and forest count are detailed in desk notes #259131 and #259428.
-/
-- uses note #259131
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R2_H2_R1
open Finset Filter
open scoped Classical Topology
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_of_no_odd_prime two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK54 budget5)

/-- A finite prime prefix bounds candidate heights when the limiting support contains infinitely many Mersenne primes. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → 3 ∣ q+1 →
  ∀ U : Set ℕ, U.Infinite → q ∈ U → (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) →
    (∀ T : ℕ,
      let S := (range (2^T+1)).filter (·∈U)
      let gap : ℚ := 1-(∏ p ∈ S,(1+1/(p:ℚ)))/(625/313)
      0 < gap ∧ gap ≤ (2*(T:ℚ)+11)/2^T) →
    ({p | p ∈ U ∧ ∃ k : ℕ, p+1=2^k} : Set ℕ).Infinite →
    ∃ B V : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) ∧ n.factorization 5=4 ∧
  Even (padicValNat 2 n) ∧ 128≤padicValNat 2 n ∧
  (∀r∈({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32}:Finset ℕ),
    padicValNat 2 n % 2^(r+1) ≠ 2^r) ∧ q∣n) →
      (∀ p ≤ B, p ∈ (n.primeFactors.erase 2).filter (fun p => ¬p∈({5}:Finset ℕ)) ↔ p ∈ U) →
      ∀ p ∈ n.primeFactors, p%4=3 → (p+1).factorization 2 ≤ V

/-- A finite prime prefix bounds heights when, outside a finite set, each shift is a power of two times a support prime. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → 3 ∣ q+1 →
  ∀ U : Set ℕ, U.Infinite → q ∈ U → (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) →
    (∀ T : ℕ,
      let S := (range (2^T+1)).filter (·∈U)
      let gap : ℚ := 1-(∏ p ∈ S,(1+1/(p:ℚ)))/(625/313)
      0 < gap ∧ gap ≤ (2*(T:ℚ)+11)/2^T) →
    (∃ E : Finset ℕ, ∀ p ∈ U, p ∉ E → ∃ c ∈ U, ∃ k : ℕ, 0<k ∧ p+1=2^k*c) →
    ∃ B V : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) ∧ n.factorization 5=4 ∧
  Even (padicValNat 2 n) ∧ 128≤padicValNat 2 n ∧
  (∀r∈({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32}:Finset ℕ),
    padicValNat 2 n % 2^(r+1) ≠ 2^r) ∧ q∣n) →
      (∀ p ≤ B, p ∈ (n.primeFactors.erase 2).filter (fun p => ¬p∈({5}:Finset ℕ)) ↔ p ∈ U) →
      ∀ p ∈ n.primeFactors, p%4=3 → (p+1).factorization 2 ≤ V

section Proof

private theorem diagonal (P : ℕ → Finset ℕ) :
    ∃ (U : Set ℕ) (f : ℕ → ℕ), StrictMono f ∧
      ∀ B : ℕ, ∀ᶠ i in atTop, ∀p≤B, (p∈P (f i) ↔ p∈U) := by
  classical
  let chars : ℕ → (ℕ → Bool) := fun i p => decide (p∈P i)
  obtain ⟨v,f,mono,lim⟩ := SeqCompactSpace.tendsto_subseq chars
  let U : Set ℕ := {p | v p=true}
  refine ⟨U,f,mono,?_⟩
  have point (p : ℕ) : ∀ᶠ i in atTop, (p∈P (f i) ↔ p∈U) := by
    have coord := tendsto_pi_nhds.mp lim p
    have eq : ∀ᶠ i in atTop, (chars (f i) p) ∈ ({v p}:Set Bool) := coord ((isOpen_discrete ({v p}:Set Bool)).mem_nhds (by simp))
    filter_upwards [eq] with i h
    change decide (p∈P (f i))=v p at h
    change p∈P (f i) ↔ v p=true
    rw [←h]; simp
  intro B
  have h := (eventually_all_finset (range (B+1))).mpr (fun p _ => point p)
  filter_upwards [h] with i hi p hp
  exact hi p (mem_range.mpr (by omega))


/-- Uniform relative error in the partial product through size 2^T. -/
private theorem window {P : Finset ℕ} {a T : ℕ} (hP:∀p∈P,p.Prime ∧ p≠2) (h5:5∉P)
    (bal:(2^a+1)*(1+5^4)*(∏t∈P,(t+1))=2^(a+1)*5^4*(∏t∈P,t)) (large:T≤a) :
    let A:ℚ := ∏p∈P.filter (·≤2^T),(1+1/(p:ℚ))
    0<1-A/(625/313) ∧ 1-A/(625/313)≤(2*(T:ℚ)+11)/2^T := by
  classical
  let Balance (a : ℕ) (P : Finset ℕ) :=
    (2^a+1)*(1+5^4)*(∏ t∈P,(t+1)) = 2^(a+1)*5^4*(∏ t∈P,t)
  let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))
  have full_abundance {a : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2) (bal : Balance a P) :
      ((2:ℚ)^a+1)*313*abundance P=(2:ℚ)^a*625 := by
    have pos : 0<∏p∈P,(p:ℚ) := prod_pos (fun p m => by exact_mod_cast (hP p m).1.pos)
    have h := congrArg (Nat.cast : ℕ → ℚ) bal
    change (↑((2^a+1)*626*(∏p∈P,(p+1))) : ℚ) = ↑(2^(a+1)*625*(∏p∈P,p)) at h
    push_cast at h
    have e : abundance P = (∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
      rw [←prod_div_distrib]
      apply prod_congr rfl; intro p m
      have pn : (p:ℚ)≠0 := by exact_mod_cast (hP p m).1.ne_zero
      field_simp
    rw [e]; field_simp
    rw [pow_succ] at h
    linarith
  let shell (P : Finset ℕ) (t : ℕ) := P.filter fun p => 2^t<p ∧ p≤2^(t+1)

  have shell_count {a : ℕ} {P : Finset ℕ} (hP:∀p∈P,p.Prime ∧ p≠2) (h5:5∉P)
      (bal:Balance a P) (t : ℕ) :
      (shell P t).card ≤ t+4 := by
    classical
    let S:=P.filter fun p => p≤2^(t+1)
    let A:=P.filter fun p => p≤2^t
    let L:=S.filter fun p => ¬∃c∈P,c∣p+1
    let C:=L.filter fun p => 5∣p+1
    -- Each nonleaf injects into the preceding prefix through a smaller prime child.
    let M:=L\C
    let I:=S\L
    have sP:S⊆P:=filter_subset _ _
    have lS:L⊆S:=filter_subset _ _
    have cL:C⊆L:=filter_subset _ _
    have mL:M⊆L:=sdiff_subset
    have iS:I⊆S:=sdiff_subset
    have aS:A⊆S := by
      intro p m; obtain ⟨h,b⟩:=mem_filter.mp m
      exact mem_filter.mpr ⟨h,b.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ t))⟩
    have f:=facts (m:=a) (K':=626) hP hK54 bal
    have sel (p : ℕ) (m:p∈I) : ∃c∈P,c∣p+1 := by
      by_contra ne; exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨iS m,ne⟩)
    choose child mem hit using sel
    let g:=fun p => if m:p∈I then child p m else 0
    have prop {p} (m:p∈I) : g p∈P ∧ g p∣p+1 := by simpa [g,m] using And.intro (mem p m) (hit p m)
    have parents:I.card≤A.card := by
      apply card_le_card_of_injOn g
      · intro p m
        have pr:=hP p (sP (iS m))
        have ch:=prop m
        have cp:=hP _ ch.1
        have le:=two_mul_le cp.1 cp.2 pr.1 pr.2 ch.2
        have top := (mem_filter.mp (iS m)).2
        rw [pow_succ] at top
        exact mem_filter.mpr ⟨ch.1,by omega⟩
      · intro p pm r rm eq
        have ch:=prop pm
        have cp:=hP _ ch.1
        exact f.2.2.1 _ cp.1 cp.2 (fun h => h5 ((mem_singleton.mp h) ▸ ch.1))
          _ (sP (iS pm)) _ (sP (iS rm)) ch.2 (eq ▸ (prop rm).2)
    have b5:=budget5 hP h5 bal (cL.trans (lS.trans sP))
    have powd : 5^C.card ∣ ∏p∈C,(p+1) := by
      simpa using (prod_dvd_prod_of_dvd (s:=C) (f:=fun _ => (5:ℕ)) (g:=fun p => p+1)
        (fun p m => (mem_filter.mp m).2))
    have c4:C.card≤4 := by
      by_contra! large
      exact b5 ((pow_dvd_pow 5 large).trans powd)
    have pure (p:ℕ) (m:p∈M) : ∃k:ℕ,p+1=2^k := two_pow_of_no_odd_prime (by
      intro c pc c2 d
      have lm:=mL m
      have c5 : c∉({5}:Finset ℕ) := by
        intro s; have hd : 5∣p+1 := (mem_singleton.mp s) ▸ d
        exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨lm,hd⟩)
      have cm:=f.1 c pc c2 c5 p (sP (lS lm)) d
      exact (mem_filter.mp lm).2 ⟨c,cm,d⟩)
    choose expo powers using pure
    let k:=fun p => if m:p∈M then expo p m else 0
    have eq {p} (m:p∈M):p+1=2^(k p) := by simpa [k,m] using powers p m
    have mcard:M.card≤t := by
      have card:M.card≤(Icc 2 (t+1)).card := by
        apply card_le_card_of_injOn k
        · intro p m
          have pm:=sP (lS (mL m))
          have top:=(mem_filter.mp (lS (mL m))).2
          have p2:=(hP p pm).1.two_le
          have e:=eq m
          have lb:2≤k p := by by_contra! low; interval_cases h:k p <;> simp at e <;> omega
          have a : 1<2^(t+1) := Nat.one_lt_pow (by omega) (by decide)
          have ub:k p≤t+1 := by
            by_contra! bad
            have hi := Nat.pow_le_pow_right (by decide : 0<2) (show (t+1)+1≤k p by omega)
            rw [pow_succ (2:ℕ) (t+1),←e] at hi; omega
          exact mem_Icc.mpr ⟨lb,ub⟩
        · intro p pm r rm e; have v:=eq pm; rw [e,←eq rm] at v; omega
      simpa using card
    have a1 := card_sdiff_add_card_eq_card aS
    have a2 := card_sdiff_add_card_eq_card lS
    have a3 := card_sdiff_add_card_eq_card cL
    have sh:S\A=shell P t := by ext p; simp [S,A,shell]; tauto
    rw [sh] at a1
    change I.card+L.card=S.card at a2
    change M.card+C.card=L.card at a3
    omega
  let sizePot (t : ℕ) : ℚ := (2*(t:ℚ)+10)/2^t

  have first_shell (P : Finset ℕ) (t : ℕ) (bound : (shell P t).card≤t+4) :
      (∑p∈shell P t,1/(p:ℚ)) ≤ ((t:ℚ)+4)/2^t := calc
    _ ≤ ∑_p∈shell P t,1/(2:ℚ)^t := by
      apply sum_le_sum; intro p m
      have le : 2^t≤p := (mem_filter.mp m).2.1.le
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]; rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (by positivity)

  have size_tail (P : Finset ℕ) (T : ℕ) (bound : ∀t,(shell P t).card≤t+4) :
      (∑p∈P.filter (fun p => 2^T<p),1/(p:ℚ)) ≤ (2*(T:ℚ)+10)/2^T := by
    have aux (N t : ℕ) : (∀p∈P,p≤2^(t+N)) →
        (∑p∈P.filter (fun p => 2^t<p),1/(p:ℚ)) ≤ sizePot t := by
      induction N generalizing t with
      | zero =>
        intro h
        have e : P.filter (fun p => 2^t<p)=∅ := eq_empty_iff_forall_notMem.mpr (by
          intro p m; obtain ⟨pm,hi⟩:=mem_filter.mp m; have:=h p pm; simp at this; omega)
        rw [e,sum_empty]; unfold sizePot; positivity
      | succ N ih =>
        intro h
        have next:=ih (t+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)
        have subset : P.filter (fun p => 2^(t+1)<p) ⊆ P.filter (fun p => 2^t<p) := by
          intro p m; obtain ⟨pm,lt⟩:=mem_filter.mp m
          exact mem_filter.mpr ⟨pm,(Nat.pow_le_pow_right (by decide) (Nat.le_succ t)).trans_lt lt⟩
        have diff : P.filter (fun p => 2^t<p) \ P.filter (fun p => 2^(t+1)<p) = shell P t := by
          ext p; simp [shell]; tauto
        have e:=sum_sdiff (f:=fun p:ℕ => 1/(p:ℚ)) subset
        rw [diff] at e
        have s:=first_shell P t (bound t)
        have iden : sizePot t=((t:ℚ)+4)/2^t+sizePot (t+1) := by unfold sizePot; push_cast; rw [pow_succ]; ring
        rw [iden]; linarith
    apply aux (P.sup id) T
    intro p m
    have le : p≤P.sup id := le_sup (f:=id) m
    exact le.trans ((by omega : P.sup id≤T+P.sup id).trans (Nat.le_of_lt (Nat.lt_two_pow_self)))
  have lost (H : Finset ℕ) :
      abundance H*(1-(∑p∈H,1/(p:ℚ))) ≤ 1 := by
    classical
    induction H using Finset.induction_on with
    | empty => simp [abundance]
    | @insert p H m ih =>
      rw [sum_insert m]
      have prod : abundance (insert p H)=(1+1/(p:ℚ))*abundance H := prod_insert m
      rw [prod]
      have x : 0≤1/(p:ℚ) := by positivity
      have y : 0≤∑p∈H,1/(p:ℚ) := sum_nonneg fun _ _ => by positivity
      have h : 0≤abundance H := prod_nonneg fun _ _ => by positivity
      nlinarith [mul_nonneg h (mul_nonneg x (add_nonneg x y))]
  let L:=P.filter (·≤2^T)
  let H:=P.filter (fun p => 2^T<p)
  let s:=∑p∈H,1/(p:ℚ)
  have diff : P\L=H := by ext p; simp [L,H]; tauto
  have split : abundance H*abundance L=abundance P := by rw [←diff]; exact prod_sdiff (filter_subset _ _)
  have hs:=lost H
  change abundance H*(1-s)≤1 at hs
  have one (U:Finset ℕ):1≤abundance U := Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity : 0≤1/(p:ℚ)))
  have a1:=one P
  have a2:=one L
  have a3:=one H
  have pp:0<(2:ℚ)^a := by positivity
  have eq:=full_abundance hP bal
  have total:abundance P<625/313 := by
    by_contra! hc
    nlinarith [mul_nonneg pp.le (show 0≤313*abundance P-625 by linarith)]
  have lower:abundance L≤abundance P := by rw [←split]; nlinarith [mul_nonneg (sub_nonneg.mpr a3) (show 0≤abundance L by linarith)]
  have err:abundance P*(1-s)≤abundance L := by
    have z:=mul_le_mul_of_nonneg_right hs (show 0≤abundance L by linarith)
    nlinarith [show abundance P*s=abundance H*abundance L*s by rw [split]]
  have exactR : 1-abundance P/(625/313)=1/((2:ℚ)^a+1) := by
    apply (eq_div_iff (by positivity : (2:ℚ)^a+1≠0)).mpr; linarith
  have budget := size_tail P T (fun t => shell_count hP h5 bal t)
  change s≤_ at budget
  have b : 1/((2:ℚ)^a+1)≤1/(2:ℚ)^T := one_div_le_one_div_of_le (by positivity)
    (by linarith [pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) large])
  have sn:0 ≤ s := sum_nonneg (fun _ _ => by positivity)
  change 0<1-abundance L/(625/313) ∧ _
  refine ⟨by linarith,?_⟩
  change 1-abundance L/(625/313)≤_
  have sum:(2*(T:ℚ)+11)/2^T=(2*(T:ℚ)+10)/2^T+1/2^T := by ring
  rw [sum]
  linarith [mul_nonneg (sub_nonneg.mpr total.le) sn]

private theorem decays (gap:ℚ) (pos:0<gap) (B:ℕ) :
    ∃ T:ℕ, B≤2^T ∧ (2*(T:ℚ)+11)/2^T<gap := by
  obtain ⟨n,hn⟩:=exists_nat_gt (1/gap)
  let T:=max 10 (max n B)
  have t10:10≤T:=le_max_left _ _
  have nt:n≤T:=(le_max_left _ _).trans (le_max_right _ _)
  have bt:B≤T:=(le_max_right _ _).trans (le_max_right _ _)
  have bound (t:ℕ) (ht:10≤t) : (2*t+11)*(t+1)≤2^t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; nlinarith
  refine ⟨T,bt.trans (Nat.lt_two_pow_self.le),?_⟩
  have tpos : (0:ℚ)<(T:ℚ)+1 := by positivity
  have bp : (2*(T:ℚ)+11)*((T:ℚ)+1)≤2^T := by exact_mod_cast bound T t10
  have aux : (2*(T:ℚ)+11)/2^T≤1/((T:ℚ)+1) := (div_le_div_iff₀ (by positivity) tpos).mpr (by linarith)
  apply aux.trans_lt
  have nreal:(n:ℚ)≤T:=by exact_mod_cast nt
  rw [div_lt_iff₀ pos] at hn
  exact (div_lt_iff₀ tpos).mpr (by nlinarith [mul_nonneg pos.le (sub_nonneg.mpr nreal)])


/-- Isolated odd primes and branching can occur only finitely often when Mersenne leaves are finite. -/
private theorem forest {U:Set ℕ} (pr:∀p∈U,p.Prime ∧ p≠2 ∧ p≠5)
    (f5:({p | p∈U ∧ 5∣p+1}:Set ℕ).Finite)
    (cl:∀{p c:ℕ},p∈U → c.Prime → c≠2 → c≠5 → c∣p+1 → c∈U ∧ ¬c*c∣p+1)
    (un:∀{c p r:ℕ},c∈U → p∈U → r∈U → c∣p+1 → c∣r+1 → p=r)
    (fm:({p | p∈U ∧ ∃k:ℕ,p+1=2^k}:Set ℕ).Finite) :
    ∃ E:Finset ℕ,∀p∈U,p∉E → ∃c∈U,∃k:ℕ,0<k ∧ p+1=2^k*c := by
  classical
  let cut (A:Set ℕ) (B:ℕ) := (range (B+1)).filter (·∈A)
  let mersenne (U:Set ℕ) : Set ℕ := {p | p∈U ∧ ∃ k:ℕ,p+1=2^k}
  let leaves (U:Set ℕ) : Set ℕ := {p | p∈U ∧ ¬∃c∈U,c∣p+1}
  let branches (U:Set ℕ) : Set ℕ := {p | p∈U ∧ ∃c∈U,∃d∈U,c≠d ∧ c∣p+1 ∧ d∣p+1}
  let charged (U:Set ℕ) : Set ℕ := {p | p∈U ∧ 5∣p+1}
  have finite_leaves (hm:(mersenne U).Finite) : (leaves U).Finite := by
    apply (hm.union (f5)).subset
    rintro p ⟨pm,empty⟩
    by_cases d:5∣p+1
    · exact Or.inr ⟨pm,d⟩
    apply Or.inl
    refine ⟨pm,two_pow_of_no_odd_prime ?_⟩
    intro c pc c2 hit
    have c5:c≠5:=fun e => d (e ▸ hit)
    exact empty ⟨c,(cl pm pc c2 c5 hit).1,hit⟩

  have cut_mem {U:Set ℕ} {p B:ℕ} : p∈cut U B ↔ p∈U ∧ p≤B := by
    classical
    simp only [cut,mem_filter,mem_range,Nat.lt_succ_iff]; tauto

  -- One child for every nonleaf and an extra child for every branch fit in the prefix.
  have branch_budget (B:ℕ) :
      (cut (branches U) B).card ≤ (cut (leaves U) B).card := by
    classical
    let S:=cut U B
    let L:=cut (leaves U) B
    let I:=S\L
    let J:=cut (branches U) B
    have ls:L⊆S :=fun p m => cut_mem.mpr ⟨(cut_mem.mp m).1.1,(cut_mem.mp m).2⟩
    have get (p:ℕ) (pm:p∈I) : ∃c∈U,c∣p+1 := by
      obtain ⟨s,l⟩:=mem_sdiff.mp pm
      obtain ⟨u,b⟩:=cut_mem.mp s
      by_contra no; exact l (cut_mem.mpr ⟨⟨u,no⟩,b⟩)
    choose child valid divides using get
    let g:=fun p => if h:p∈I then child p h else 0
    have gh {p:ℕ} (m:p∈I) : g p∈U ∧ g p∣p+1 := by simpa [g,m] using And.intro (valid p m) (divides p m)
    have ji:J⊆I := by
      intro p m
      obtain ⟨⟨pm,c,cm,d,dm,_,dvd,_⟩,b⟩:=cut_mem.mp m
      exact mem_sdiff.mpr ⟨cut_mem.mpr ⟨pm,b⟩,fun l => (cut_mem.mp l).1.2 ⟨c,cm,dvd⟩⟩
    have other (p:ℕ) (m:p∈J) : ∃d∈U,d∣p+1 ∧ d≠g p := by
      obtain ⟨⟨_,c,cm,d,dm,ne,h,k⟩,_⟩:=cut_mem.mp m
      by_cases eq:c=g p
      · exact ⟨d,dm,k,fun ed => ne (eq.trans ed.symm)⟩
      · exact ⟨c,cm,h,eq⟩
    choose extra val oth using other
    let h:=fun p => if m:p∈J then extra p m else 0
    have hh {p:ℕ} (m:p∈J) : h p∈U ∧ h p∣p+1 ∧ h p≠g p := by simpa [h,m] using And.intro (val p m) (oth p m)
    have into {p c:ℕ} (m:p∈I) (u:c∈U) (d:c∣p+1) : c∈S := by
      obtain ⟨pm,b⟩:=cut_mem.mp (mem_sdiff.mp m).1
      have cp:=pr c u
      have pp:=pr p pm
      have a:=two_mul_le cp.1 cp.2.1 pp.1 pp.2.1 d
      exact cut_mem.mpr ⟨u,by omega⟩
    have A:I.image g⊆S := by
      intro c m; obtain ⟨p,pm,rfl⟩:=mem_image.mp m
      exact into pm (gh pm).1 (gh pm).2
    have E:J.image h⊆S := by
      intro c m; obtain ⟨p,pm,rfl⟩:=mem_image.mp m
      exact into (ji pm) (hh pm).1 (hh pm).2.1
    have ps {p:ℕ} (m:p∈I):p∈U:=(cut_mem.mp (mem_sdiff.mp m).1).1
    have gi:Set.InjOn g (I:Set ℕ):=by
      intro p pm r rm eq
      exact un (gh pm).1 (ps pm) (ps rm) (gh pm).2 (eq ▸ (gh rm).2)
    have hi:Set.InjOn h (J:Set ℕ):=by
      intro p pm r rm eq
      exact un (hh pm).1 (ps (ji pm)) (ps (ji rm)) (hh pm).2.1 (eq ▸ (hh rm).2.1)
    have dis:Disjoint (I.image g) (J.image h):=by
      apply disjoint_left.mpr
      intro c a b
      obtain ⟨p,pm,rfl⟩:=mem_image.mp a
      obtain ⟨r,rm,eq⟩:=mem_image.mp b
      have pr:=un (gh pm).1 (ps pm) (ps (ji rm)) (gh pm).2 (eq ▸ (hh rm).2.1)
      subst r; exact (hh rm).2.2 eq
    have count := card_le_card (union_subset A E)
    rw [card_union_of_disjoint dis,card_image_of_injOn gi,card_image_of_injOn hi] at count
    have sum:=card_sdiff_add_card_eq_card ls
    change I.card+L.card=S.card at sum
    change J.card≤L.card
    omega

  have finite_branches (fl:(leaves U).Finite) : (branches U).Finite := by
    classical
    by_contra inf
    obtain ⟨S,sub,sz⟩:=Set.Infinite.exists_subset_card_eq inf (fl.toFinset.card+1)
    let B:=S.sup id
    have a:S⊆cut (branches U) B:=fun p m => cut_mem.mpr ⟨sub m,le_sup (f:=id) m⟩
    have b:cut (leaves U) B⊆fl.toFinset:=fun p m => fl.mem_toFinset.mpr (cut_mem.mp m).1
    have bad:=(card_le_card a).trans ((branch_budget B).trans (card_le_card b))
    omega
  have fl:=finite_leaves fm
  have fe:=(fl.union (finite_branches fl)).union (f5)
  refine ⟨fe.toFinset,?_⟩
  intro p pm exc
  have outside := fun h => exc (fe.mem_toFinset.mpr h)
  have noLeaf:p∉leaves U:=fun h => outside (Or.inl (Or.inl h))
  have noBranch:p∉branches U:=fun h => outside (Or.inl (Or.inr h))
  have noFive:¬5∣p+1:=fun h => outside (Or.inr ⟨pm,h⟩)
  have has : ∃c∈U,c∣p+1:=by by_contra no; exact noLeaf ⟨pm,no⟩
  obtain ⟨c,cm,hit⟩:=has
  obtain ⟨pc,c2,c5⟩:=pr c cm
  obtain ⟨v,hv⟩:=hit
  obtain ⟨k,ek⟩ : ∃ k:ℕ,v=2^k := two_pow_of_no_odd_prime (by
    intro d pd d2 hd
    have dh:d∣p+1:=hv ▸ dvd_mul_of_dvd_right hd c
    have d5:d≠5:=fun e => noFive (e ▸ dh)
    by_cases eq:d=c
    · subst d
      exact (cl pm pc c2 c5 (hv ▸ dvd_mul_right c v)).2 (hv ▸ mul_dvd_mul_left c hd)
    · exact noBranch ⟨pm,d,(cl pm pd d2 d5 dh).1,c,cm,eq,dh,hv ▸ dvd_mul_right c v⟩)
  have eq:p+1=2^k*c:=by rw [hv,ek,mul_comm]
  refine ⟨c,cm,k,?_,eq⟩
  by_contra! zero
  have z:k=0:=by omega
  rw [z,pow_zero,one_mul] at eq
  have pp:=pr p pm
  have le:=two_mul_le pc c2 pp.1 pp.2.1 (hv ▸ dvd_mul_right c v)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R2.H2 := by
  classical
  let Balance (a : ℕ) (P : Finset ℕ) :=
    (2^a+1)*(1+5^4)*(∏ t∈P,(t+1)) = 2^(a+1)*5^4*(∏ t∈P,t)
  let Good (n q : ℕ) := Erdos1052.IsUnitaryPerfect n ∧
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) ∧ n.factorization 5=4 ∧
    Even (padicValNat 2 n) ∧ 128≤padicValNat 2 n ∧
    (∀r∈({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32}:Finset ℕ),
      padicValNat 2 n % 2^(r+1) ≠ 2^r) ∧ q∣n
  let support (n:ℕ) := (n.primeFactors.erase 2).filter (fun p => ¬p∈({5}:Finset ℕ))
  let highAt (n K:ℕ) := ∃p∈n.primeFactors,p%4=3 ∧ K<(p+1).factorization 2
  let abundance (S:Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))
  let cut (U:Set ℕ) (B:ℕ) := (range (B+1)).filter (·∈U)
  have cut_eq {U:Set ℕ} {P:Finset ℕ} {B:ℕ} (e:∀p≤B,(p∈P ↔ p∈U)) :
      cut U B=P.filter (·≤B) := by
    classical
    ext p; simp only [cut,mem_filter,mem_range]
    by_cases h:p≤B
    · simp [h,show p<B+1 by omega,e p h]
    · simp [h,show ¬p<B+1 by omega]

  have cut_eq_self (S:Finset ℕ) {B:ℕ} (top : ∀p∈S,p≤B) :
      cut (S:Set ℕ) B=S := by
    rw [cut_eq (P:=S) (fun _ _ => Iff.rfl),filter_eq_self.mpr top]
  have get_balance {n q} (g:Good n q) :
      (∀p∈support n,p.Prime ∧ p≠2) ∧ 5∉support n ∧ Balance (padicValNat 2 n) (support n) := by
    obtain ⟨pr,h5,b⟩:=setup g.1 g.2.1
    rw [g.2.2.1] at b
    exact ⟨pr,h5,b⟩

  have exponent_large {n q K} (g:Good n q) (high:highAt n K) : K≤padicValNat 2 n+1 := by
    obtain ⟨p,m,r,h⟩:=high
    have p2:p≠2 := by omega
    have p5:p≠5 := by omega
    have pm:p∈support n:=mem_filter.mpr ⟨mem_erase.mpr ⟨p2,m⟩,by simpa using p5⟩
    obtain ⟨pr,_,balance⟩:=get_balance g
    let P:=support n
    let a:=padicValNat 2 n
    have sd:p+1∣∏s∈P,(s+1) := dvd_prod_of_mem (fun s=>s+1) pm
    have d:(p+1)∣2^(a+1)*(5^4*(∏s∈P,s)) := by
      rw [←mul_assoc,←balance]; exact dvd_mul_of_dvd_right sd _
    have pow:2^((p+1).factorization 2)∣2^(a+1)*(5^4*(∏s∈P,s)) := (Nat.ordProj_dvd _ _).trans d
    have odd : ¬2∣(5^4*(∏s∈P,s)) := by
      intro hit
      rcases Nat.prime_two.dvd_mul.mp hit with d|d
      · norm_num at d
      · obtain ⟨s,sm,hh⟩:=(Prime.dvd_finsetProd_iff Nat.prime_two.prime id).mp d
        exact (pr s sm).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr s sm).1).mp hh).symm
    have co := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).pow_left ((p+1).factorization 2)
    have only := co.dvd_of_dvd_mul_right pow
    have le := Nat.le_of_dvd (by positivity : 0<2^(a+1)) only
    exact h.le.trans ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le)
  intro h1 h2 q qp q2 q5 q3
  by_contra! failure
  have fail : ∀K,∃n,Good n q ∧ highAt n K := by
    intro K
    obtain ⟨n,g,p,pm,h,k⟩:=failure K
    exact ⟨n,g,p,pm,h,k⟩
  -- Diagonalize the high candidates, preserving membership on each finite prefix.
  choose n good high using fail
  obtain ⟨U,f,mono,stab⟩:=diagonal (fun i => support (n i))
  have loc (B K : ℕ) : ∃m,Good m q ∧ highAt m K ∧ ∀p≤B,(p∈support m ↔ p∈U) := by
    obtain ⟨i,hi⟩:=eventually_atTop.1 (stab B)
    let j:=max i K
    have le:K≤f j := (le_max_right _ _).trans (mono.id_le j)
    obtain ⟨p,pm,pr,pk⟩:=high (f j)
    exact ⟨n (f j),good _,⟨p,pm,pr,le.trans_lt pk⟩,hi j (le_max_left _ _)⟩
  have pr (p:ℕ) (m:p∈U):p.Prime ∧ p≠2 ∧ p≠5 := by
    obtain ⟨n,g,_,e⟩:=loc p 0
    have pm:=(e p le_rfl).mpr m
    exact ⟨((get_balance g).1 p pm).1,((get_balance g).1 p pm).2,by simpa using (mem_filter.mp pm).2⟩
  have su:q∈U := by
    obtain ⟨n,g,_,e⟩:=loc q 0
    apply (e _ le_rfl).mp
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨q2,Nat.mem_primeFactors.mpr ⟨qp,g.2.2.2.2.2.2,g.1.2.ne'⟩⟩,by simpa using q5⟩
  have acc (T:ℕ) : 0<1-abundance (cut U (2^T))/(625/313) ∧
      1-abundance (cut U (2^T))/(625/313)≤(2*(T:ℚ)+11)/2^T := by
    obtain ⟨n,g,h,e⟩:=loc (2^T) (T+1)
    obtain ⟨p,n5,bal⟩:=get_balance g
    have le:=exponent_large g h
    rw [cut_eq e]
    exact window (T:=T) p n5 bal (by omega)
  -- A finite support would have a fixed positive product gap at every large cutoff.
  have infinite:U.Infinite := by
    intro finite
    let S:=finite.toFinset
    have co : (S:Set ℕ)=U := finite.coe_toFinset
    have bound (T:ℕ) (h:S.sup id≤2^T) : cut U (2^T)=S := by
      rw [←co]; apply cut_eq_self
      intro p m; exact (le_sup (f:=id) m).trans h
    obtain ⟨T,hT,_⟩:=decays 1 (by decide) (S.sup id)
    have pos:= (acc T).1
    rw [bound T hT] at pos
    obtain ⟨t,ht,small⟩:=decays _ pos (S.sup id)
    have fail:= (acc t).2
    rw [bound t ht] at fail
    exact (not_lt_of_ge fail) small
  let charged (W:Set ℕ) : Set ℕ := {p | p∈W ∧ 5∣p+1}
  have finite_charge : (charged U).Finite := by
    classical
    by_contra inf
    obtain ⟨S,sub,sz⟩:=Set.Infinite.exists_subset_card_eq inf 5
    obtain ⟨n,g,_,same⟩:=loc (S.sup id) 0
    obtain ⟨pr,h5,bal⟩:=get_balance g
    have inc:S⊆support n:=fun p m => (same p (le_sup (f:=id) m)).mpr (sub m).1
    have powd : 5^S.card ∣ ∏p∈S,(p+1) := by
      simpa using (prod_dvd_prod_of_dvd (s:=S) (f:=fun _ => (5:ℕ)) (g:=fun p => p+1)
        (fun _ m => (sub m).2))
    rw [sz] at powd
    exact budget5 pr h5 bal inc powd

  have closed_shift {p c:ℕ} (pm:p∈U) (pc:c.Prime) (c2:c≠2)
      (c5:c≠5) (d:c∣p+1) : c∈U ∧ ¬c*c∣p+1 := by
    obtain ⟨n,g,_,e⟩:=loc (max p c) 0
    obtain ⟨prN,_,bal⟩:=get_balance g
    have f:=facts (m:=padicValNat 2 n) (K':=626) prN hK54 bal
    have hp:=(e p (le_max_left _ _)).mpr pm
    have h5:c∉({5}:Finset ℕ):=by simpa using c5
    exact ⟨(e _ (le_max_right _ _)).mp (f.1 c pc c2 h5 p hp d),f.2.2.2.2.2.1 c pc c2 h5 p hp⟩

  have one_parent {c p r:ℕ} (cm:c∈U) (pm:p∈U) (rm:r∈U)
      (d:c∣p+1) (h:c∣r+1) : p=r := by
    obtain ⟨n,g,_,e⟩:=loc (max p r) 0
    obtain ⟨prN,_,bal⟩:=get_balance g
    obtain ⟨pc,c2,c5⟩:=pr c cm
    have f:=facts (m:=padicValNat 2 n) (K':=626) prN hK54 bal
    exact f.2.2.1 c pc c2 (by simpa using c5) p ((e _ (le_max_left _ _)).mpr pm)
      r ((e _ (le_max_right _ _)).mpr rm) d h
  have contradiction (b:∃ B V:ℕ,∀ n:ℕ,Good n q →
      (∀p≤B,p∈support n ↔ p∈U) → ∀p∈n.primeFactors,p%4=3 → (p+1).factorization 2≤V) : False := by
    obtain ⟨B,V,bnd⟩:=b
    obtain ⟨m,g,⟨p,pm,res,hi⟩,agree⟩:=loc B V
    exact (not_lt_of_ge (bnd m g agree p pm res)) hi
  by_cases fm:({p | p∈U ∧ ∃k:ℕ,p+1=2^k}:Set ℕ).Finite
  · exact contradiction (h2 q qp q2 q5 q3 U infinite su pr acc (forest pr finite_charge (@closed_shift) (@one_parent) fm))
  · exact contradiction (h1 q qp q2 q5 q3 U infinite su pr acc fm)

end Proof

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R2_H2_R1
