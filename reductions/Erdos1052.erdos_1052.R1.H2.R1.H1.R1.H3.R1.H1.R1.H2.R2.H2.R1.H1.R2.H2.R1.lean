import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R2

/-!
# Odd prime-power suppliers in the nine-simple-prime branch of Erdős 1052

Among the residual primes congruent to 3 modulo 4, at least four below 30000
have exponent exactly two. All of their prime powers have to come from
shifts of odd-exponent residual primes. Splitting on whether there is one
such supplier or more exposes the actual factors that must enter them.

The fixed prime-power balance and reciprocal mass estimates extend
@witeg4's PR #71834 and @PianothShaveck's desk note #368192.
The actual incoming-factor bound addresses the projected valuation models
in note #369147.
-/

/- A finite reciprocal-weight certificate yields four additional prime factors congruent to three modulo four occurring with exact exponent two. The normalized mass and cutoff follow @witeg4 (#71834) and the calculation of @PianothShaveck (desk #368192). -/

/- Remove the exact squares of 29, 59, and 61 from the fixed-core calculation of PR #71834.
The resulting lower bound and the odd-square tail are the bounds used in desk note #368192. -/

namespace OMA.NineMassCore

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R2 (product_mass separate residual_class residual_exponent odd_square_tail)


/-- The reciprocal mass outside the thirteen prescribed odd components. -/
theorem lower {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (high : 24≤padicValNat 2 n)
    (simple : ∀p:ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    (three : n.factorization 3=5)
    (e29 : n.factorization 29=2) (e59 : n.factorization 59=2) (e61 : n.factorization 61=2) :
    (20501986541225:ℚ)/22905304126429582 ≤
      ∑p∈n.primeFactors\({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ), (1:ℚ)/(p:ℚ)^n.factorization p := by
  classical
  let T : Finset ℕ := {29,59,61}
  let Q := n.primeFactors \ insert 2 (insert 3 ({5,7,11,13,17,19,23,31,37} : Finset ℕ))
  let R := n.primeFactors \ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)
  let f := fun p : ℕ => (1:ℚ)/(p:ℚ)^n.factorization p
  have sq (p : ℕ) (hp : p∈T) : n.factorization p=2 := by
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  have sub : T⊆Q := by
    intro p hp
    have mem : p∈n.primeFactors := by
      rw [←Nat.support_factorization,Finsupp.mem_support_iff,sq p hp]
      decide
    refine Finset.mem_sdiff.mpr ⟨mem,?_⟩
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  have eqset : Q\T=R := by
    ext p
    simp only [R,Q,T,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have split := Finset.prod_sdiff (f:=fun p => 1+f p) sub
  rw [eqset] at split
  have ft : (∏p∈T,(1+f p)) =
      (1+1/(29:ℚ)^2)*(1+1/(59:ℚ)^2)*(1+1/(61:ℚ)^2) := by
    norm_num [T,f,e29,e59,e61]
  rw [ft] at split
  let a := padicValNat 2 n
  let c := (1+1/(2:ℚ)^a)*(22884800775847936/11452652063214791)
  have se := separate hn high simple three
  change ((1+1/(2:ℚ)^a)*(127926272/64132211))*(∏p∈Q,(1+f p))=2 at se
  rw [← split] at se
  have balance : c*(∏p∈R,(1+f p))=2 := by
    dsimp only [c]
    convert se using 1; ring
  have pm := product_mass R f (fun p _ => by dsimp [f]; positivity)
  have cp : 0≤c := by dsimp [c]; positivity
  have bd : (1-(∑p∈R,f p))*2 ≤ c := by
    rw [←balance]
    calc
      _ = c*((1-∑p∈R,f p)*(∏p∈R,(1+f p))) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left pm cp
  have le : (2:ℚ)^24 ≤ (2:ℚ)^a := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) high
  have inv := one_div_le_one_div_of_le (by positivity : (0:ℚ)<2^24) le
  change _ ≤ ∑p∈R,f p
  dsimp only [c] at bd
  linarith

/-- The scaled finite sum below the cutoff must exceed the required total mass
minus the reciprocal-square tail. -/
theorem lower_finite {n V : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (high : 24≤padicValNat 2 n)
    (simple : ∀p:ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    (three : n.factorization 3=5)
    (e29 : n.factorization 29=2) (e59 : n.factorization 59=2) (e61 : n.factorization 61=2)
    (hv : 0<V) (ov : Odd V) :
    (20501986541225:ℚ)/22905304126429582 - 1/(2*(V:ℚ)) ≤
      ∑p∈(n.primeFactors\({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)).filter (fun p => p≤V), (1:ℚ)/(p:ℚ)^n.factorization p := by
  classical
  let R := n.primeFactors\({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)
  let f := fun p:ℕ => (1:ℚ)/(p:ℚ)^n.factorization p
  let H := R.filter (fun p => ¬p≤V)
  have rem {p : ℕ} (hp : p∈R) : p∈n.primeFactors\insert 2 (insert 3 ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) := by
    obtain ⟨mp,nc⟩ := Finset.mem_sdiff.mp hp
    refine Finset.mem_sdiff.mpr ⟨mp,?_⟩
    intro bad
    apply nc
    simp only [Finset.mem_insert,Finset.mem_singleton] at bad ⊢
    tauto
  have odds (p : ℕ) (hp : p∈H) : V<p ∧ Odd p := by
    obtain ⟨r,lt⟩ := Finset.mem_filter.mp hp
    have mp := (Finset.mem_sdiff.mp r).1
    have ne : p≠2 := by
      rintro rfl
      exact (Finset.mem_sdiff.mp r).2 (by decide)
    exact ⟨by omega,(Nat.prime_of_mem_primeFactors mp).odd_of_ne_two ne⟩
  have tail : (∑p∈H,f p) ≤ 1/(2*(V:ℚ)) := by
    apply le_trans _ (odd_square_tail H V hv ov odds)
    apply Finset.sum_le_sum
    intro p hp
    have r : p∈R := (Finset.mem_filter.mp hp).1
    have pp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp r).1
    have e := residual_exponent simple (rem r)
    apply one_div_le_one_div_of_le (by exact_mod_cast pow_pos pp.pos 2 : (0:ℚ)<(p:ℚ)^2)
    exact_mod_cast Nat.pow_le_pow_right pp.pos e
  have total := lower hn high simple three e29 e59 e61
  change _ ≤ ∑p∈R,f p at total
  have parts := Finset.sum_filter_add_sum_filter_not R (fun p => p≤V) f
  change (∑p∈R.filter (fun p => p≤V),f p)+(∑p∈H,f p)=∑p∈R,f p at parts
  change _ ≤ ∑p∈R.filter (fun p => p≤V),f p
  linarith

end OMA.NineMassCore


/- The shifts of 5, 11, 17 and 23 already supply all five factors of 3.
The shift of 37 supplies the sole factor of 19. Together with the two exclusions
of the parent, every residual shift avoids all four primes. -/

namespace OMA.NineSmallCapacities

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R2

theorem spent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3 = 5)
    (simple : ∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) (q : ℕ)
    (hq : q ∈ n.primeFactors \ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)) :
    (¬3 ∣ 1 + q^n.factorization q) ∧ (¬5 ∣ 1 + q^n.factorization q) ∧
    (¬7 ∣ 1 + q^n.factorization q) ∧ (¬19 ∣ 1 + q^n.factorization q) := by
  let S : Finset ℕ := {5,7,11,13,17,19,23,31,37}
  let C : Finset ℕ := {5,11,17,23}
  let F : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,59,61}
  obtain ⟨hqn, hout⟩ := mem_sdiff.mp hq
  change q ∉ F at hout
  have hCS : C ⊆ S := by decide
  have hSF : insert 2 (insert 3 S) ⊆ F := by decide
  have hCF : C ⊆ F := by decide
  have hres : q ∈ n.primeFactors \ insert 2 (insert 3 S) :=
    mem_sdiff.mpr ⟨hqn, fun h => hout (hSF h)⟩
  have qC : q ∉ C := fun h => hout (hCF h)
  have div3 : ¬3 ∣ 1 + q^n.factorization q := by
    intro extra
    have under : insert q C ⊆ n.primeFactors := by
      intro p hp
      rcases mem_insert.mp hp with rfl|h
      · exact hqn
      · exact simple_mem simple (hCS h)
    have total := prod_dvd_prod_of_subset _ _ (fun p : ℕ => 1+p^n.factorization p) under
    have charge : (∏ p ∈ C, (1+p^n.factorization p)) = 31104 := by
      calc
        _ = ∏ p ∈ C, (1+p) := prod_congr rfl (fun p hp => by rw [simple_value simple (hCS hp), pow_one])
        _ = 31104 := by decide
    rw [prod_insert qC, charge, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at total
    have excess : 3^6 ∣ 2*n :=
      (show (3:ℕ)*3^5 ∣ (1+q^n.factorization q)*31104 from
        mul_dvd_mul extra (by decide : 3^5 ∣ 31104)).trans total
    have divn := (by decide : (3^6).Coprime 2).dvd_of_dvd_mul_left excess
    have bound := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hn.2.ne').mp divn
    omega
  refine ⟨div3, five_spent hn simple hres, seven_spent hn simple hres, ?_⟩
  intro extra
  have h37 : 37 ∈ S := by decide
  have supplies : 19 ∣ 1+37^n.factorization 37 := by rw [simple_value simple h37]; decide
  have same := no_double_charge hn (by decide : Nat.Prime 19) (by decide)
    (simple_value simple (by decide : 19 ∈ S)) hqn (simple_mem simple h37) extra supplies
  exact hout (same ▸ (by decide : 37 ∈ F))

end OMA.NineSmallCapacities


/- A packing bound for the four distinct primes congruent to three modulo four
that must occur to exponent two. The sieve builds on @witeg4, PR #71834,
and @PianothShaveck's desk note 368192. -/

namespace OMA.NineFourSquares
open Finset

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem numerical :
    let cost := fun p j : ℕ => 1000000000000/p^j+1
    let credit := fun p j : ℕ =>
      (if 13∣1+p^j then 19000000 else 0) + (if 17∣1+p^j then 45000000 else 0) +
      (if j=2 ∧ p%4=3 then 52000000 else 0)
    let cand := fun p j : ℕ =>
      if (p≠41 ∨ j≠2) ∧ ¬3∣1+p^j ∧ ¬5∣1+p^j ∧ ¬7∣1+p^j then
        cost p j - credit p j else 0
    let w := fun p : ℕ =>
      if 41≤p ∧ p≠59 ∧ p≠61 ∧ p.gcd 7420738134810=1 then
        max (cost p 4) (max (cand p 2) (cand p 3)) else 0
    (∑ p∈range 30000,w p)=656657771 := by
  intro cost credit cand w
  let mass (lo n : ℕ) : ℕ := Nat.rec 0 (fun k acc => acc+w (lo+k)) n
  let blocks (n : ℕ) : ℕ := Nat.rec 0 (fun k acc => acc+mass (250*k) 250) n
  have msum (lo n : ℕ) : mass lo n=∑i∈range n,w (lo+i) := by
    induction n with
    | zero => simp [mass]
    | succ n ih =>
      change mass lo n+w (lo+n)=_
      rw [sum_range_succ,ih]
  have bsum (n : ℕ) : blocks n=∑i∈range (250*n),w i := by
    induction n with
    | zero => simp [blocks]
    | succ n ih =>
      change blocks n+mass (250*n) 250=_
      rw [Nat.mul_succ,sum_range_add,ih,msum]
  have checked : blocks 120=656657771 := by decide +kernel
  exact (bsum 120).symm.trans checked

end OMA.NineFourSquares


/- A deterministic bound on the reciprocal weights when at most three
three-modulo-four primes have exponent two, via the certified packing table. -/

namespace OMA.NineFourSquares
open Finset


set_option maxRecDepth 4000 in
private theorem singular {L : Finset ℕ} {Q : ℕ → Prop} [DecidablePred Q]
    (unique : ∀ p∈L, ∀q∈L, Q p → Q q → p=q) : (L.filter Q).card≤1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  exact unique p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 (mem_filter.mp hp).2 (mem_filter.mp hq).2

set_option maxRecDepth 4000 in
private theorem count_credit (L : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (v : ℕ) :
    (∑q∈L, if P q then v else 0) = (L.filter P).card*v := by
  rw [←Finset.sum_filter]
  simp

set_option maxRecDepth 4000 in
private theorem round_bound {p j : ℕ} (pp : 0<p) :
    1/(p:ℚ)^j ≤ ((1000000000000/p^j+1:ℕ):ℚ)/1000000000000 := by
  have pos : 0<p^j := pow_pos pp j
  have reach := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (1000000000000/p^j))
  rw [div_le_div_iff₀ (by exact_mod_cast pos) (by norm_num)]
  rw [one_mul]
  exact_mod_cast reach.le

set_option maxRecDepth 4000 in
/-- With three exceptional square slots, the finite-range weight is at most
876657771 in units of 10⁻¹². -/
theorem low_mass (L : Finset ℕ) (e : ℕ → ℕ)
    (data : ∀q∈L, q.Prime ∧ 41≤q ∧ q<30000 ∧ q≠59 ∧ q≠61 ∧ 2≤e q)
    (n41 : e 41≠2)
    (spent : ∀ q∈L, ¬3∣1+q^(e q) ∧ ¬5∣1+q^(e q) ∧ ¬7∣1+q^(e q))
    (h13 : ∀ p∈L, ∀q∈L, 13∣1+p^(e p) → 13∣1+q^(e q) → p=q)
    (h17 : ∀ p∈L, ∀q∈L, 17∣1+p^(e p) → 17∣1+q^(e q) → p=q)
    (slots : (L.filter fun q => e q=2 ∧ q%4=3).card ≤ 3) :
    (∑q∈L,1/(q:ℚ)^(e q)) ≤ 876657771/1000000000000 := by
  classical
  let cost := fun p j : ℕ => 1000000000000/p^j+1
  let credit := fun p j : ℕ =>
    (if 13∣1+p^j then 19000000 else 0) + (if 17∣1+p^j then 45000000 else 0) +
    (if j=2 ∧ p%4=3 then 52000000 else 0)
  let cand := fun p j : ℕ =>
    if (p≠41 ∨ j≠2) ∧ ¬3∣1+p^j ∧ ¬5∣1+p^j ∧ ¬7∣1+p^j then
      cost p j - credit p j else 0
  let w := fun p : ℕ =>
    if 41≤p ∧ p≠59 ∧ p≠61 ∧ p.gcd 7420738134810=1 then
      max (cost p 4) (max (cand p 2) (cand p 3)) else 0
  have num : (∑q∈range 30000,w q)=656657771 := numerical
  have wheel {p : ℕ} (prime : p.Prime) (lo : 41≤p) : p.gcd 7420738134810=1 := by
    apply prime.coprime_iff_not_dvd.mpr
    intro dv
    have mem := Nat.mem_primeFactors.mpr ⟨prime,dv,(by decide : (7420738134810:ℕ) ≠ 0)⟩
    have factors : (7420738134810:ℕ).primeFactors=({2,3,5,7,11,13,17,19,23,29,31,37}:Finset ℕ) :=
      by decide +kernel
    rw [factors] at mem
    simp only [mem_insert,mem_singleton] at mem
    omega
  have per (p : ℕ) (mem : p∈L) :
      1/(p:ℚ)^(e p) ≤ ((w p+credit p (e p):ℕ):ℚ)/1000000000000 := by
    obtain ⟨prime,lo,_,n59,n61,emin⟩ := data p mem
    have hw : w p=max (cost p 4) (max (cand p 2) (cand p 3)) := by
      simp only [w,if_pos (show 41≤p ∧ p≠59 ∧ p≠61 ∧ p.gcd 7420738134810=1 from
        ⟨lo,n59,n61,wheel prime lo⟩)]
    by_cases small : e p≤3
    · have hit : p≠41 ∨ e p≠2 := by by_cases z : p=41; exact Or.inr (z ▸ n41); exact Or.inl z
      have eqc : cand p (e p)=cost p (e p)-credit p (e p) :=
        if_pos ⟨hit,spent p mem⟩
      have cmp : cand p (e p)≤w p := by
        rw [hw]
        rcases (show e p=2 ∨ e p=3 by omega) with q|q <;> rw [q] <;> omega
      have pay : cost p (e p)≤w p+credit p (e p) := by omega
      exact (round_bound prime.pos).trans (div_le_div_of_nonneg_right (by exact_mod_cast pay) (by norm_num))
    · have pow : (p:ℚ)^4≤(p:ℚ)^(e p) := by
        exact_mod_cast Nat.pow_le_pow_right prime.pos (show 4≤e p by omega)
      have pay : cost p 4≤w p+credit p (e p) := by omega
      have ppow : (0:ℚ)<(p:ℚ)^4 := by exact_mod_cast pow_pos prime.pos 4
      exact (one_div_le_one_div_of_le ppow pow).trans
        ((round_bound prime.pos).trans (div_le_div_of_nonneg_right (by exact_mod_cast pay) (by norm_num)))
  have wsum : (∑q∈L,w q)≤656657771 := by
    rw [←num]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      exact Finset.mem_range.mpr (data q hq).2.2.1
    · intro q _ _
      exact Nat.zero_le _
  have a := singular h13
  have b := singular h17
  have tot : (∑q∈L, (w q + credit q (e q)))≤876657771 := by
    simp only [credit,Finset.sum_add_distrib,count_credit]
    omega
  calc
    _ ≤ ∑q∈L,((w q+credit q (e q):ℕ):ℚ)/1000000000000 := Finset.sum_le_sum per
    _ = ((∑q∈L, (w q+credit q (e q)):ℕ):ℚ)/1000000000000 := by rw [Nat.cast_sum,Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast tot) (by norm_num)

end OMA.NineFourSquares


namespace OMA.NineFourSquares
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R2 (residual_class residual_exponent no_double_charge)


/-- At least four new odd components below 30000 have exact exponent two
and prime base congruent to three modulo four. -/
theorem four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (high : 24≤padicValNat 2 n)
    (simple : ∀p:ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p∈({5,7,11,13,17,19,23,31,37}:Finset ℕ))
    (h3 : n.factorization 3=5) (e29 : n.factorization 29=2)
    (n41 : n.factorization 41≠2) (e59 : n.factorization 59=2) (e61 : n.factorization 61=2) :
    let L := (n.primeFactors \ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61}:Finset ℕ)).filter (fun p => p≤29999)
    4 ≤ (L.filter fun p => n.factorization p=2 ∧ p%4=3).card := by
  classical
  intro L
  by_contra! small
  have rem {q : ℕ} (hq : q∈L) : q∈n.primeFactors \ insert 2 (insert 3 ({5,7,11,13,17,19,23,31,37}:Finset ℕ)) := by
    obtain ⟨mm,nc⟩ := mem_sdiff.mp (mem_filter.mp hq).1
    refine mem_sdiff.mpr ⟨mm,?_⟩
    intro bad
    apply nc
    simp only [Finset.mem_insert,Finset.mem_singleton] at bad ⊢
    tauto
  have struct (q : ℕ) (hq : q∈L) :
      q.Prime ∧ 41≤q ∧ q<30000 ∧ q≠59 ∧ q≠61 ∧ 2≤n.factorization q := by
    obtain ⟨rr,cut⟩ := mem_filter.mp hq
    obtain ⟨mm,nc⟩ := mem_sdiff.mp rr
    have n29 : q≠29 := by rintro rfl; exact nc (by decide)
    refine ⟨Nat.prime_of_mem_primeFactors mm,(residual_class (rem hq)).resolve_left n29,
      by omega,?_,?_,residual_exponent simple (rem hq)⟩
    · rintro rfl; exact nc (by decide)
    · rintro rfl; exact nc (by decide)
  have unique (r : ℕ) (pr : r.Prime) (cop : Nat.Coprime (r^2) 2) (sm : r∈({5,7,11,13,17,19,23,31,37}:Finset ℕ)) :
      ∀p∈L, ∀q∈L, r∣1+p^n.factorization p → r∣1+q^n.factorization q → p=q := by
    intro p hp q hq u v
    exact no_double_charge hn pr cop ((simple r).mpr sm).2.2 (mem_sdiff.mp (rem hp)).1
      (mem_sdiff.mp (rem hq)).1 u v
  have spent (q : ℕ) (hq : q∈L) := OMA.NineSmallCapacities.spent hn h3 simple q (mem_filter.mp hq).1
  have upper := low_mass L n.factorization struct n41 (fun q hq =>
    ⟨(spent q hq).1,(spent q hq).2.1,(spent q hq).2.2.1⟩)
    (unique 13 (by decide) (by decide) (by decide)) (unique 17 (by decide) (by decide) (by decide))
    (by omega)
  have lower := OMA.NineMassCore.lower_finite hn high simple h3 e29 e59 e61 (V:=29999) (by decide) (by decide)
  change (20501986541225:ℚ)/22905304126429582 - 1/(2*29999) ≤ ∑q∈L,1/(q:ℚ)^n.factorization q at lower
  linarith

end OMA.NineFourSquares


/- Two residual odd exponents, or a unique congruence class whose entire prime-power inflow comes from exponents congruent to two modulo four. -/

/- Global mod-15 unit class of the residual odd components in the nine-simple-prime branch. -/

/- Cancel the exact odd prime powers prescribed by the nine-simple-prime balance. -/

open Finset

namespace OMA.NineFixedLedger

theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 24 ≤ padicValNat 2 n)
    (h3 : n.factorization 3=5)
    (simple : ∀ p : ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔
      p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    (h29 : n.factorization 29=2) (h59 : n.factorization 59=2) (h61 : n.factorization 61=2) :
    let a := padicValNat 2 n
    let R := n.primeFactors \ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)
    let x := fun p : ℕ => p ^ n.factorization p
    (2^a+1)*22884800775847936*(∏ p ∈ R, (1+x p)) =
      (2*2^a)*11452652063214791*(∏ p ∈ R, x p) := by
  intro a R x
  let oddFixed : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,59,61}
  let exponent (p : ℕ) : ℕ :=
    if p=3 then 5 else if p∈({29,59,61} : Finset ℕ) then 2 else 1
  have values {p : ℕ} (h : p ∈ oddFixed) : n.factorization p = exponent p := by
    by_cases h₃ : p=3
    · subst p; simpa [exponent] using h3
    by_cases h₂ : p∈({29,59,61}:Finset ℕ)
    · simp only [exponent, if_neg h₃, if_pos h₂]
      simp only [mem_insert,mem_singleton] at h₂
      rcases h₂ with rfl|rfl|rfl <;> assumption
    have hs : p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ) := by
      simp only [oddFixed,mem_insert,mem_singleton] at h h₂ ⊢
      omega
    simp only [exponent,if_neg h₃,if_neg h₂]
    exact ((simple p).mpr hs).2.2
  have h2 : n.factorization 2=a := Nat.factorization_def n Nat.prime_two
  have sub : insert 2 oddFixed ⊆ n.primeFactors := by
    intro p hp
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    rcases mem_insert.mp hp with rfl|h
    · rw [h2]; exact Nat.ne_of_gt (by dsimp [a]; omega)
    · rw [values h]
      simp only [exponent]
      split_ifs <;> decide
  have powers : (∏ p ∈ oddFixed, x p)=9857295*11452652063214791 := by
    calc
      _ = ∏ p ∈ oddFixed, p^exponent p := prod_congr rfl fun p h => by simp only [x,values h]
      _ = _ := by dsimp only [oddFixed,exponent]; decide
  have shifts : (∏ p ∈ oddFixed, (1+x p))=9857295*22884800775847936 := by
    calc
      _ = ∏ p ∈ oddFixed, (1+p^exponent p) := prod_congr rfl fun p h => by simp only [x,values h]
      _ = _ := by dsimp only [oddFixed,exponent]; decide
  have twoOut : 2 ∉ oddFixed := by dsimp only [oddFixed]; decide
  have splitPower : (∏ p∈R,x p) * ((2^a)*(9857295*11452652063214791))=n := by
    have h := Finset.prod_sdiff (f:=x) sub
    rw [Finset.prod_insert twoOut,powers,show x 2=2^a by simp [x,h2]] at h
    exact h.trans (Nat.prod_factorization_pow_eq_self hn.2.ne')
  have splitShift : (∏ p∈R,(1+x p)) * ((2^a+1)*(9857295*22884800775847936))=2*n := by
    have h := Finset.prod_sdiff (f:=fun p => 1+x p) sub
    rw [Finset.prod_insert twoOut,shifts,show 1+x 2=2^a+1 by simp [x,h2,Nat.add_comm]] at h
    exact h.trans (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<9857295)
  calc
    _ = 2*n := by rw [←splitShift]; ring
    _ = _ := by rw [←splitPower]; ring

end OMA.NineFixedLedger

/- The global unit class of the residual unitary balance, after the thirteen
fixed odd prime powers have been canceled. -/
namespace OMA.NineResidue

theorem parity {a : ℕ} (R : Finset ℕ) (w : ℕ → ℕ)
    (four : 4 ∣ a) (cop : ∀ p ∈ R, (w p).Coprime 15)
    (balance : (2^a+1)*22884800775847936*(∏ p ∈ R, (1+w p)) =
      (2*2^a)*11452652063214791*(∏ p ∈ R, w p)) :
    Odd (R.filter (fun p => w p % 15 = 7)).card := by
  let f : ZMod 15 → ZMod 3 := fun z =>
    if z ∈ ({1,2,4,8} : Finset (ZMod 15)) then 1
    else if z ∈ ({7,11,13,14} : Finset (ZMod 15)) then -1 else 0
  let χ : ZMod 15 →* ZMod 3 :=
    { toFun := f, map_one' := by decide +kernel, map_mul' := by decide +kernel }
  have signs : ∀ z : ZMod 15, χ z ≠ 0 → χ (1+z) ≠ 0 →
      χ (1+z) = (if z=7 then -1 else 1)*χ z := by decide +kernel
  obtain ⟨k,hk⟩ := four
  have two : (2:ZMod 15)^a = 1 := by
    rw [hk,pow_mul,show (2:ZMod 15)^4=1 by decide, one_pow]
  have bal := congrArg (fun v : ℕ => (v:ZMod 15)) balance
  push_cast at bal
  rw [two] at bal
  have cA : (1+1:ZMod 15)*22884800775847936=2 := by decide +kernel
  have cB : (2*1:ZMod 15)*11452652063214791=7 := by decide +kernel
  rw [cA,cB] at bal
  have net := congrArg χ bal
  simp only [map_mul, map_prod, show χ 2=1 by decide, show χ 7 = -1 by decide,
    one_mul, neg_one_mul] at net
  have right : ∀ p ∈ R, χ (w p : ZMod 15) ≠ 0 := fun p hp =>
    (((ZMod.isUnit_iff_coprime _ _).mpr (cop p hp)).map χ).ne_zero
  have rn : (∏ p ∈ R, χ (w p : ZMod 15)) ≠ 0 := Finset.prod_ne_zero_iff.mpr right
  have ln : (∏ p ∈ R, χ (1+(w p : ZMod 15))) ≠ 0 := by simpa [net] using rn
  have left := Finset.prod_ne_zero_iff.mp ln
  have hχ (p : ℕ) (hp : p ∈ R) : χ (1+(w p : ZMod 15)) =
      (if w p%15=7 then -1 else 1)*χ (w p : ZMod 15) := by
    have mod7 : (w p : ZMod 15) = 7 ↔ w p % 15 = 7 := (ZMod.natCast_eq_natCast_iff' _ 7 15)
    simpa only [mod7] using signs (w p : ZMod 15) (right p hp) (left p hp)
  have summ := Finset.prod_congr rfl hχ
  rw [Finset.prod_mul_distrib] at summ
  have product : (∏ p ∈ R, (if w p%15=7 then (-1:ZMod 3) else 1)) = -1 := by
    apply mul_right_cancel₀ rn
    rw [←summ, neg_one_mul]
    exact net
  rw [←Finset.prod_filter] at product
  simp only [Finset.prod_const] at product
  by_contra! hx
  have even := (Nat.even_or_odd (R.filter (fun p => w p % 15 = 7)).card).resolve_right hx
  rw [even.neg_one_pow] at product
  exact (by decide : (1 : ZMod 3) ≠ -1) product

end OMA.NineResidue

/- A repeated odd prime with an odd exponent in the residual balance. -/

namespace OMA.NineResidue

theorem shape {p e : ℕ} (cop : p.Coprime 15) (mass : p^e%15=7) :
    (p%15=7 ∧ e%4=1) ∨ (p%15=13 ∧ e%4=3) := by
  have period : ∀ x : ZMod 15, IsUnit x → x^4=1 := by decide +kernel
  have hp4 := period p ((ZMod.isUnit_iff_coprime p 15).mpr cop)
  have reduce : (p:ZMod 15)^e = (p:ZMod 15)^(e%4) := by
    calc
      _ = (p:ZMod 15)^(e%4+4*(e/4)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,hp4,one_pow,mul_one]
  have test : ∀ (x : ZMod 15) (k : Fin 4), x^(k:ℕ)=7 →
      (x=7 ∧ (k:ℕ)=1) ∨ (x=13 ∧ (k:ℕ)=3) := by decide +kernel
  have ev : (p:ZMod 15)^e = 7 := by
    rw [←Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff' _ 7 15).mpr mass
  have ht := test p ⟨e%4,Nat.mod_lt _ (by decide)⟩ (reduce ▸ ev)
  rcases ht with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl ⟨(ZMod.natCast_eq_natCast_iff' _ 7 15).mp h1, h2⟩
  · exact Or.inr ⟨(ZMod.natCast_eq_natCast_iff' _ 13 15).mp h1, h2⟩

theorem witness {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 24 ≤ padicValNat 2 n) (h3 : n.factorization 3=5) (four : 4 ∣ padicValNat 2 n)
    (simple : ∀ p : ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔
      p∈({5,7,11,13,17,19,23,31,37}:Finset ℕ))
    (h29 : n.factorization 29=2) (h59 : n.factorization 59=2) (h61 : n.factorization 61=2) :
    let R := n.primeFactors \ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61}:Finset ℕ)
    Odd (R.filter (fun p => p^(n.factorization p)%15=7)).card ∧
    ∃ p∈R, p.Prime ∧ p∣n ∧ 3≤n.factorization p ∧ Odd (n.factorization p) ∧
      ((p%15=7 ∧ n.factorization p%4=1) ∨ (p%15=13 ∧ n.factorization p%4=3)) := by
  classical
  intro R
  have bal := OMA.NineFixedLedger.balance hn ha h3 simple h29 h59 h61
  have prime (p : ℕ) (hp : p∈R) := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  have cop (p : ℕ) (hp : p∈R) : p.Coprime 15 := by
    have exc := (Finset.mem_sdiff.mp hp).2
    have n3 : p ≠ 3 := by intro e; subst p; exact exc (by decide)
    have n5 : p ≠ 5 := by intro e; subst p; exact exc (by decide)
    change p.Coprime (3*5)
    exact Nat.coprime_mul_iff_right.mpr ⟨((Nat.coprime_primes (prime p hp) (by decide)).mpr n3),
      ((Nat.coprime_primes (prime p hp) (by decide)).mpr n5)⟩
  have par := parity R (fun p => p^n.factorization p) four
    (fun p hp => (cop p hp).pow_left _) bal
  refine ⟨par,?_⟩
  obtain ⟨p,hp⟩ := Finset.card_pos.mp par.pos
  obtain ⟨hm,hmod⟩ := Finset.mem_filter.mp hp
  have form := shape (cop p hm) hmod
  have eodd : Odd (n.factorization p) := Nat.odd_iff.mpr (by rcases form with h|h <;> omega)
  have pos : 5≤p := by
    have pr := prime p hm
    have exc := (Finset.mem_sdiff.mp hm).2
    by_contra! low
    interval_cases p <;> first | exact exc (by decide) | norm_num at pr
  have nonsimple : n.factorization p ≠ 1 := by
    intro one
    have small := (simple p).mp ⟨prime p hm,pos,one⟩
    apply (Finset.mem_sdiff.mp hm).2
    have sub : ({5,7,11,13,17,19,23,31,37}:Finset ℕ) ⊆
       {2,3,5,7,11,13,17,19,23,29,31,37,59,61} := by decide
    exact sub small
  exact ⟨p,hm,prime p hm,Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hm).1,
    by obtain ⟨j,hj⟩ := eodd; omega,eodd,form⟩

end OMA.NineResidue

/- The odd parts of the residual shifts cannot all be one modulo four. -/

namespace OMA.NineResidue

theorem nontrivial_mod_eight {a : ℕ} (ha : 2 ≤ a) (R : Finset ℕ) (w : ℕ → ℕ)
    (balance : (2^a+1)*22884800775847936*(∏ p ∈ R, (1+w p)) =
      (2*2^a)*11452652063214791*(∏ p ∈ R, w p)) :
    ∃ p ∈ R, w p % 8 ≠ 1 := by
  by_contra! regular
  let O : ℕ →* ℕ :=
    { toFun := fun m => m / 2 ^ m.factorization 2
      map_one' := by simp
      map_mul' := fun x y => Nat.ordCompl_mul x y 2 }
  have one (y : ℕ) (hy : Odd y) : O y = y := by
    change y / 2 ^ y.factorization 2 = y
    have h : ¬ 2 ∣ y := by obtain ⟨j,hj⟩ := hy; omega
    simp [Nat.factorization_eq_zero_of_not_dvd h]
  have O2 : O 2 = 1 := by decide +kernel
  have A : O 22884800775847936 = 1364040421 := by
    rw [show 22884800775847936 = 2^24 * 1364040421 by decide, map_mul,map_pow,O2,one_pow,one_mul]
    exact one _ (by decide)
  have D := one 11452652063214791 (by decide)
  have pa : 4 ∣ 2^a := pow_dvd_pow 2 ha
  have ob : Odd (2^a+1) := by obtain ⟨b,hb⟩ := pa; exact ⟨2*b,by omega⟩
  have raw := congrArg O balance
  simp only [map_mul,map_prod,map_pow,O2,one_pow,one_mul,A,D,one _ ob] at raw
  have q (p : ℕ) (hp : p ∈ R) : O (1+w p)%4 = 1 ∧ O (w p)%4=1 := by
    have h8 := regular p hp
    have ox : Odd (w p) := ⟨4*(w p/8),by omega⟩
    have oy : Odd (4*(w p/8)+1) := ⟨2*(w p/8),by omega⟩
    have shift : 1+w p=2*(4*(w p/8)+1) := by omega
    rw [shift,map_mul,O2,one_mul,one _ oy,one _ ox]
    omega
  have left : (∏ p∈R, ((O (1+w p):ℕ):ZMod 4))=1 := by
    apply Finset.prod_eq_one
    exact fun p hp => (ZMod.natCast_eq_natCast_iff' _ 1 4).mpr (q p hp).1
  have right : (∏ p∈R, ((O (w p):ℕ):ZMod 4))=1 := by
    apply Finset.prod_eq_one
    exact fun p hp => (ZMod.natCast_eq_natCast_iff' _ 1 4).mpr (q p hp).2
  have eqn := congrArg (fun t : ℕ => (t:ZMod 4)) raw
  push_cast at eqn
  have b0 : (2:ZMod 4)^a = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (show ((2^a:ℕ):ZMod 4) = 0 from (ZMod.natCast_eq_zero_iff _ _).mpr pa)
  rw [left,right,b0] at eqn
  exact (by decide : ¬ ((0+1:ZMod 4)*1364040421*1=11452652063214791*1)) eqn

end OMA.NineResidue

/- Prime divisors of a distinguished residual power require a distinct incoming supplier. -/

open Finset

namespace OMA.NineWitnessSupplier

theorem no_power {p d t x e : ℕ} (hp : p.Prime) (p2 : p ≠ 2) (hd : 0 < d)
    (period : p-1 = d*(2*t+1)) (he : d ∣ e) : ¬ p ∣ 1+x^e := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,rfl⟩ := he
  intro hit
  have hzero : 1+(x:ZMod p)^(d*k) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hit
  let y : ZMod p := (x:ZMod p)^k
  have hy : y^d = -1 := by
    dsimp [y]
    rw [←pow_mul,Nat.mul_comm k d]
    linear_combination hzero
  have hy0 : y ≠ 0 := by
    intro h
    rw [h,zero_pow hd.ne'] at hy
    simp at hy
  have sign : (1:ZMod p) = -1 := calc
    (1:ZMod p) = y^(p-1) := (ZMod.pow_card_sub_one_eq_one hy0).symm
    _ = (-1)^(2*t+1) := by rw [period,pow_mul,hy]
    _ = -1 := (show Odd (2*t+1) from ⟨t,rfl⟩).neg_one_pow
  have two : (2:ZMod p) = 0 := by linear_combination sign
  exact p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast two)))

theorem not_fixed_of_residue {p : ℕ} (hp : p.Prime) (res : p%4=3 ∨ p%15=7 ∨ p%15=13) :
    ¬p ∣ 22884800775847936 := by
  rw [show 22884800775847936 = (2^24*421*1741*1861 : ℕ) by decide]
  intro h
  rcases hp.dvd_mul.mp h with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
        omega
      · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num1 : Nat.Prime 421)).mp h
        omega
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num1 : Nat.Prime 1741)).mp h
      omega
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num1 : Nat.Prime 1861)).mp h
    omega

private theorem source {a p : ℕ} {R : Finset ℕ} {e : ℕ → ℕ}
    (hp : p.Prime) (hm : p ∈ R) (ep : 0 < e p) (res : p%15=7 ∨ p%15=13)
    (seed : ¬p ∣ 1+2^a)
    (balance : (2^a+1)*22884800775847936*(∏r∈R,(1+r^e r)) =
      (2*2^a)*11452652063214791*(∏r∈R,r^e r)) :
    ∃ r ∈ R, r ≠ p ∧ p ∣ 1+r^e r := by
  have pd := dvd_pow_self p ep.ne'
  have h := dvd_mul_of_dvd_right (pd.trans (dvd_prod_of_mem (fun r => r^e r) hm))
    ((2*2^a)*11452652063214791)
  rw [←balance] at h
  have hprod := (hp.dvd_mul.mp h).resolve_left (fun hb => (hp.dvd_mul.mp hb).elim
    (fun h2 => seed (by simpa only [Nat.add_comm] using h2)) (not_fixed_of_residue hp (Or.inr res)))
  obtain ⟨r,hr,hit⟩ := (hp.prime.dvd_finsetProd_iff (fun r => 1+r^e r)).mp hprod
  refine ⟨r,hr,?_,hit⟩
  intro he
  subst r
  have one : p ∣ 1 := by simpa using Nat.dvd_sub hit pd
  exact hp.ne_one (Nat.dvd_one.mp one)

theorem three_mod_four {a p : ℕ} {R : Finset ℕ} {e : ℕ → ℕ}
    (hp : p.Prime) (hm : p ∈ R) (ep : 0 < e p) (res : p%15=7 ∨ p%15=13)
    (ha : 4 ∣ a) (balance : (2^a+1)*22884800775847936*(∏r∈R,(1+r^e r)) =
      (2*2^a)*11452652063214791*(∏r∈R,r^e r)) (m : p%4=3) :
    ∃ r ∈ R, r ≠ p ∧ Odd (e r) ∧ p ∣ 1+r^e r := by
  have block {x j : ℕ} (div : 2 ∣ j) : ¬p ∣ 1+x^j :=
    no_power (d:=2) (t:=p/4) hp (by omega) (by decide) (by omega) div
  obtain ⟨r,hr,ne,hit⟩ := source hp hm ep res (block (dvd_trans (by decide : 2 ∣ 4) ha)) balance
  exact ⟨r,hr,ne,Nat.not_even_iff_odd.mp (fun h => block ((even_iff_two_dvd).mp h) hit),hit⟩

theorem five_mod_eight {a p : ℕ} {R : Finset ℕ} {e : ℕ → ℕ}
    (hp : p.Prime) (hm : p ∈ R) (ep : 0 < e p) (res : p%15=7 ∨ p%15=13)
    (ha : 4 ∣ a) (balance : (2^a+1)*22884800775847936*(∏r∈R,(1+r^e r)) =
      (2*2^a)*11452652063214791*(∏r∈R,r^e r)) (m : p%8=5)
    (unique : ∀ r ∈ R, Odd (e r) → r=p) :
    ∃ r ∈ R, r ≠ p ∧ e r % 4 = 2 ∧ p ∣ 1+r^e r := by
  have block {x j : ℕ} (div : 4 ∣ j) : ¬p ∣ 1+x^j :=
    no_power (d:=4) (t:=p/8) hp (by omega) (by decide) (by omega) div
  obtain ⟨r,hr,ne,hit⟩ := source hp hm ep res (block ha) balance
  have even := Nat.not_odd_iff_even.mp (fun h => ne (unique r hr h))
  have h₄ : ¬4 ∣ e r := fun h => block h hit
  exact ⟨r,hr,ne,by obtain ⟨k,h⟩ := even; omega,hit⟩

private theorem full_inflow {a p : ℕ} {R : Finset ℕ} {e : ℕ → ℕ}
    (G : ℕ → Prop) [DecidablePred G] (hp : p.Prime) (hm : p ∈ R)
    (res : p%15=7 ∨ p%15=13) (seed : ¬p ∣ 1+2^a)
    (keep : ∀ r ∈ R, p ∣ 1+r^e r → G r)
    (balance : (2^a+1)*22884800775847936*(∏r∈R,(1+r^e r)) =
      (2*2^a)*11452652063214791*(∏r∈R,r^e r)) :
    p^(e p) ∣ ∏ r ∈ R.filter G, (1+r^e r) := by
  classical
  have seedCop : p.Coprime (2^a+1) :=
    hp.coprime_iff_not_dvd.mpr (by simpa only [Nat.add_comm] using seed)
  have other : p.Coprime (∏r ∈ R.filter (fun r => ¬ G r), (1+r^e r)) :=
    Nat.coprime_prod_right_iff.mpr fun r hr =>
      hp.coprime_iff_not_dvd.mpr fun hit => (mem_filter.mp hr).2 (keep r (mem_filter.mp hr).1 hit)
  have cop := (seedCop.mul_right (hp.coprime_iff_not_dvd.mpr (not_fixed_of_residue hp (Or.inr res)))).mul_right other
  have power := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun r => r^e r) hm)
    ((2*2^a)*11452652063214791)
  rw [←balance,←Finset.prod_filter_mul_prod_filter_not R G (fun r => 1+r^e r)] at power
  apply (cop.pow_left (e p)).dvd_of_dvd_mul_left
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using power

theorem three_mod_four_full {a p : ℕ} {R : Finset ℕ} {e : ℕ → ℕ}
    (hp : p.Prime) (hm : p ∈ R) (res : p%15=7 ∨ p%15=13) (ha : 4 ∣ a)
    (balance : (2^a+1)*22884800775847936*(∏r∈R,(1+r^e r)) =
      (2*2^a)*11452652063214791*(∏r∈R,r^e r)) (m : p%4=3) :
    p^(e p) ∣ ∏ r ∈ R.filter (fun r => Odd (e r)), (1+r^e r) := by
  have block {x j : ℕ} (div : 2 ∣ j) : ¬p ∣ 1+x^j :=
    no_power (d:=2) (t:=p/4) hp (by omega) (by decide) (by omega) div
  exact full_inflow _ hp hm res (block (dvd_trans (by decide : 2 ∣ 4) ha))
    (fun r _ hit => Nat.not_even_iff_odd.mp (fun h => block ((even_iff_two_dvd).mp h) hit)) balance

theorem five_mod_eight_full {a p : ℕ} {R : Finset ℕ} {e : ℕ → ℕ}
    (hp : p.Prime) (hm : p ∈ R) (ep : 0 < e p) (res : p%15=7 ∨ p%15=13)
    (ha : 4 ∣ a) (balance : (2^a+1)*22884800775847936*(∏r∈R,(1+r^e r)) =
      (2*2^a)*11452652063214791*(∏r∈R,r^e r)) (m : p%8=5)
    (unique : ∀ r ∈ R, Odd (e r) → r=p) :
    p^(e p) ∣ ∏ r ∈ R.filter (fun r => e r % 4 = 2), (1+r^e r) := by
  have block {x j : ℕ} (div : 4 ∣ j) : ¬p ∣ 1+x^j :=
    no_power (d:=4) (t:=p/8) hp (by omega) (by decide) (by omega) div
  apply full_inflow _ hp hm res (block ha) _ balance
  intro r hr hit
  have ne : r ≠ p := by
    intro h
    subst r
    have one : p ∣ 1 := by simpa using Nat.dvd_sub hit (dvd_pow_self p ep.ne')
    exact hp.ne_one (Nat.dvd_one.mp one)
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp (fun h => ne (unique r hr h))
  have h₄ : ¬4 ∣ e r := fun h => block h hit
  omega

end OMA.NineWitnessSupplier

/- A branch with just one residual odd exponent forces both the residue of
its prime and the source of its entire prime power. -/

namespace OMA.NineResidue

private theorem even_power {p e : ℕ} (odd : Odd p) (even : Even e) : p^e%8=1 := by
  have o := Nat.odd_iff.mp odd
  have small : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
  have sq : p^2%8=1 := by
    rw [Nat.pow_mod]
    rcases small with h|h|h|h <;> rw [h]
  obtain ⟨j,hj⟩ := even
  rw [show e=2*j by omega, pow_mul, Nat.pow_mod, sq, one_pow]
  decide

theorem unique_split {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 24 ≤ padicValNat 2 n) (h3 : n.factorization 3=5) (four : 4 ∣ padicValNat 2 n)
    (simple : ∀ p : ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔
      p∈({5,7,11,13,17,19,23,31,37}:Finset ℕ))
    (h29 : n.factorization 29=2) (h59 : n.factorization 59=2) (h61 : n.factorization 61=2) :
    let R := n.primeFactors \ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61}:Finset ℕ)
    let e := fun r : ℕ => n.factorization r
    ∃ p∈R, p.Prime ∧ p∣n ∧ 3≤e p ∧ Odd (e p) ∧
      ((p%15=7 ∧ e p%4=1) ∨ (p%15=13 ∧ e p%4=3)) ∧
      ((∃ r∈R, r≠p ∧ Odd (e r)) ∨
       ((∀ r∈R, Odd (e r) → r=p) ∧ p%8=5 ∧
         ((p%120=37 ∧ e p%4=1) ∨ (p%120=13 ∧ e p%4=3)) ∧
         p^(e p) ∣ ∏ r ∈ R.filter (fun r => e r%4=2), (1+r^(e r)) ∧
         ∃ r∈R, r≠p ∧ e r%4=2 ∧ p∣1+r^(e r))) := by
  classical
  intro R e
  obtain ⟨_,p,mem,pr,div,hi,odd,form⟩ := witness hn ha h3 four simple h29 h59 h61
  change p∈R at mem
  change 3≤e p at hi
  change Odd (e p) at odd
  change (p%15=7 ∧ e p%4=1) ∨ (p%15=13 ∧ e p%4=3) at form
  refine ⟨p,mem,pr,div,hi,odd,form,?_⟩
  by_cases second : ∃ r∈R, r≠p ∧ Odd (e r)
  · exact Or.inl second
  right
  have unique (r : ℕ) (hr : r∈R) (ro : Odd (e r)) : r=p := by
    by_contra ne
    exact second ⟨r,hr,ne,ro⟩
  have balance := OMA.NineFixedLedger.balance hn ha h3 simple h29 h59 h61
  change (2^(padicValNat 2 n)+1)*22884800775847936*(∏r∈R, (1+r^(e r))) =
    (2*2^(padicValNat 2 n))*11452652063214791*(∏r∈R, r^(e r)) at balance
  obtain ⟨q,qm,bad⟩ := nontrivial_mod_eight (show 2≤padicValNat 2 n by omega) R
    (fun r => r^(e r)) balance
  have qpr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp qm).1
  have q2 : q≠2 := by
    intro eq
    subst q
    exact (Finset.mem_sdiff.mp qm).2 (by decide)
  have qo : Odd (e q) := by
    apply Nat.not_even_iff_odd.mp
    intro ev
    exact bad (even_power (qpr.odd_of_ne_two q2) ev)
  have qp := unique q qm qo
  subst q
  have n1 : p%8≠1 := by
    intro eq
    apply bad
    rw [Nat.pow_mod,eq,one_pow]
    decide
  have res : p%15=7 ∨ p%15=13 := form.imp And.left And.left
  have n3 : p%4≠3 := by
    intro m
    obtain ⟨r,rm,ne,ro,_⟩ := OMA.NineWitnessSupplier.three_mod_four pr mem (by omega : 0<e p)
      res four balance m
    exact ne (unique r rm ro)
  have po := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have m5 : p%8=5 := by omega
  have combined : (p%120=37 ∧ e p%4=1) ∨ (p%120=13 ∧ e p%4=3) := by
    rcases form with ⟨h15,he⟩|⟨h15,he⟩
    · exact Or.inl ⟨by omega,he⟩
    · exact Or.inr ⟨by omega,he⟩
  exact ⟨unique,m5,combined,
    OMA.NineWitnessSupplier.five_mod_eight_full pr mem (by omega : 0<e p) res four balance m5 unique,
    OMA.NineWitnessSupplier.five_mod_eight pr mem (by omega : 0<e p) res four balance m5 unique⟩

end OMA.NineResidue


/- Every residual prime congruent to three modulo four is supplied by odd-exponent shifts. -/

open Finset

namespace OMA.NineUniqueOutflow

private theorem coprime_mass {Y : ℕ} {R : Finset ℕ} {e : ℕ → ℕ}
    (primes : ∀ r ∈ R, r.Prime) (avoid : ∀ q : ℕ, q.Prime → q%4=3 → ¬q ∣ Y) :
    ((11*23*31*59^2)*(∏ r ∈ R.filter (fun r => r%4=3),r^e r)).Coprime Y := by
  have cp {q : ℕ} (h : q.Prime) (m : q%4=3) : q.Coprime Y :=
    h.coprime_iff_not_dvd.mpr (avoid q h m)
  have z := (((cp (q:=11) (by decide) (by decide)).mul_left
    (cp (q:=23) (by decide) (by decide))).mul_left
      (cp (q:=31) (by decide) (by decide))).mul_left ((cp (q:=59) (by decide) (by decide)).pow_left 2)
  apply z.mul_left
  exact Nat.coprime_prod_left_iff.mpr fun r hr =>
    (cp (primes r (mem_filter.mp hr).1) (mem_filter.mp hr).2).pow_left _

theorem all_odd_shifts {a : ℕ} {R : Finset ℕ} {e : ℕ → ℕ}
    (primes : ∀ r ∈ R, r.Prime) (ha : 4 ∣ a)
    (balance : (2^a+1)*22884800775847936*(∏r∈R,(1+r^e r)) =
      (2*2^a)*11452652063214791*(∏r∈R,r^e r)) :
    (11*23*31*59^2)*(∏r ∈ R.filter (fun r => r%4=3),r^e r) ∣
      ∏r ∈ R.filter (fun r => Odd (e r)), (1+r^e r) := by
  let D := (11*23*31*59^2)*(∏r ∈ R.filter (fun r => r%4=3),r^e r)
  have even_block {q x j : ℕ} (hp : q.Prime) (m : q%4=3) (even : 2 ∣ j) : ¬q ∣ 1+x^j :=
    NineWitnessSupplier.no_power (d:=2) (t:=q/4) hp (by omega) (by decide) (by omega) even
  have rdiv : (∏r ∈ R.filter (fun r => r%4=3),r^e r) ∣ ∏r∈R,r^e r := by
    rw [←prod_filter_mul_prod_filter_not R (fun r => r%4=3) (fun r => r^e r)]
    exact dvd_mul_right _ _
  have orig := Nat.mul_dvd_mul (by decide : 11*23*31*59^2 ∣ 11452652063214791) rdiv
  have raw : D ∣ (2^a+1)*22884800775847936*(∏r∈R,(1+r^e r)) := by
    rw [balance,Nat.mul_assoc]
    exact dvd_mul_of_dvd_right orig _
  have seed : D.Coprime (2^a+1) := coprime_mass primes fun q hp m =>
    by simpa only [Nat.add_comm] using even_block (x:=2) hp m (dvd_trans (by decide : 2 ∣ 4) ha)
  have fixed : D.Coprime 22884800775847936 := coprime_mass primes
    fun q hp m => NineWitnessSupplier.not_fixed_of_residue hp (Or.inl m)
  have other : D.Coprime (∏ r ∈ R.filter (fun r => ¬Odd (e r)),(1+r^e r)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    have even := (even_iff_two_dvd).mp (Nat.not_odd_iff_even.mp (mem_filter.mp hr).2)
    exact coprime_mass primes fun q hp m => even_block hp m even
  have cop := (seed.mul_right fixed).mul_right other
  rw [←prod_filter_mul_prod_filter_not R (fun r => Odd (e r)) (fun r => 1+r^e r)] at raw
  apply cop.dvd_of_dvd_mul_left
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using raw

theorem unique {a p : ℕ} {R : Finset ℕ} {e : ℕ → ℕ}
    (primes : ∀ r ∈ R, r.Prime) (ha : 4 ∣ a)
    (balance : (2^a+1)*22884800775847936*(∏r∈R,(1+r^e r)) =
      (2*2^a)*11452652063214791*(∏r∈R,r^e r))
    (hm : p ∈ R) (ep : Odd (e p)) (only : ∀ r ∈ R, Odd (e r) → r=p) :
    (11*23*31*59^2)*(∏r ∈ R.filter (fun r => r%4=3),r^e r) ∣ 1+p^e p := by
  have single : R.filter (fun r => Odd (e r)) = {p} := by
    ext r
    constructor
    · intro h
      exact mem_singleton.mpr (only r (mem_filter.mp h).1 (mem_filter.mp h).2)
    · intro h
      obtain rfl := mem_singleton.mp h
      exact mem_filter.mpr ⟨hm,ep⟩
  simpa only [single,prod_singleton] using all_odd_shifts primes ha balance

end OMA.NineUniqueOutflow


/- Divisibility of the remaining odd supply after removing the fixed prime powers. -/

namespace OMA.NineEvenInflowDiv

theorem cancel_to_odd_part {X C B Z : ℕ}
    (available : X ∣ C * B) (fixed : Z ∣ B) (separate : X.Coprime Z)
    (oddX : Odd X) (oddZ : Odd Z) :
    Z * (X / X.gcd C) ∣ B / 2 ^ B.factorization 2 := by
  have hx : 0 < X := oddX.pos
  have hg : 0 < X.gcd C := Nat.gcd_pos_of_pos_left C hx
  have divides := Nat.dvd_gcd_mul_iff_dvd_mul.mpr available
  have splitX : X.gcd C * (X / X.gcd C) = X :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left X C)
  have cut : X / X.gcd C ∣ B := by
    apply (Nat.dvd_of_mul_dvd_mul_left hg)
    rwa [splitX]
  have part : X / X.gcd C ∣ X := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left X C)
  have together := (separate.symm.of_dvd_right part).mul_dvd_of_dvd_of_dvd fixed cut
  apply Nat.dvd_ordCompl_of_dvd_not_dvd together
  intro even
  rcases Nat.prime_two.dvd_mul.mp even with h | h
  · exact (Nat.not_even_iff_odd.mpr oddZ) ((even_iff_two_dvd).mpr h)
  · exact (Nat.not_even_iff_odd.mpr oddX) ((even_iff_two_dvd).mpr (h.trans part))

theorem fixed_coprime_square (x : ℕ) : (11*23*31*59^2 : ℕ).Coprime (x^2+1) := by
  have localPrime {p : ℕ} (h : p.Prime) (zero : 0 < p)
      (test : ∀ z : Fin p, (z.val^2+1)%p ≠ 0) : p.Coprime (x^2+1) := by
    apply h.coprime_iff_not_dvd.mpr
    intro bad
    have con : x ^ 2 + 1 ≡ (x % p) ^ 2 + 1 [MOD p] :=
      ((Nat.mod_modEq x p).symm.pow 2).add_right 1
    exact test ⟨x%p,Nat.mod_lt _ zero⟩ (con.symm.trans (Nat.modEq_zero_iff_dvd.mpr bad))
  have c11 := localPrime (p:=11) (by decide) (by decide) (by decide)
  have c23 := localPrime (p:=23) (by decide) (by decide) (by decide)
  have c31 := localPrime (p:=31) (by decide) (by decide) (by decide)
  have c59 := localPrime (p:=59) (by decide) (by decide) (by decide)
  exact ((c11.mul_left c23).mul_left c31).mul_left (c59.pow_left 2)

theorem fixed_dvd_odd_shifts {a E B Y : ℕ} (ha : Even a)
    (evenPart : (11*23*31*59^2 : ℕ).Coprime E)
    (balance : (2^a+1)*22884800775847936*(E*B) =
      (2*2^a)*11452652063214791*Y) : 11*23*31*59^2 ∣ B := by
  have hz : (11*23*31*59^2 : ℕ) ∣ 11452652063214791 := by decide
  have hr := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hz (2*2^a)) Y
  rw [←balance] at hr
  obtain ⟨k,hk⟩ := ha
  have hb : (11*23*31*59^2 : ℕ).Coprime (2^a+1) := by
    simpa only [hk,←two_mul, Nat.mul_comm 2 k,pow_mul] using fixed_coprime_square (2^k)
  have hc : (11*23*31*59^2 : ℕ).Coprime 22884800775847936 := by decide
  exact evenPart.dvd_of_dvd_mul_left ((hb.mul_right hc).dvd_of_dvd_mul_left hr)

end OMA.NineEvenInflowDiv


/- The dyadic valuation consumed by odd exponents, after the thirteen
fixed odd components have been removed. -/
namespace OMA.NineInflowDyadic

open Finset

/-- An even power of an odd base contributes exactly one factor of two after a shift. -/
theorem even_shift {p e : ℕ} (hp : Odd p) (he : Even e) :
    (1+p^e).factorization 2 = 1 := by
  obtain ⟨d, hd⟩ := he
  obtain ⟨k, hk⟩ := hp.pow (n:=d)
  have shape : 1+p^e = 2*(2*(k*k+k)+1) := by rw [hd,pow_add,hk]; ring
  have ndiv : ¬2 ∣ 2*(k*k+k)+1 := by omega
  rw [shape,Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply,
      Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd ndiv]

theorem valuation {a B X : ℕ} {E : Finset ℕ} {e : ℕ → ℕ}
    (ha : 0 < a) (hb : 0 < B) (hX : Odd X)
    (op : ∀p∈E, Odd p) (ee : ∀p∈E, Even (e p))
    (balance : (2^a+1)*22884800775847936*(B*∏p∈E,(1+p^e p)) =
      (2*2^a)*11452652063214791*(X*∏p∈E,p^e p)) :
    B.factorization 2 + E.card + 23 = a := by
  have zeroOfOdd {u : ℕ} (odd : Odd u) : u.factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp odd))
  have twoPow (m : ℕ) : (2^m).factorization 2=m := by
    simp [Nat.factorization_pow, Nat.prime_two.factorization_self]
  have fixed : (22884800775847936:ℕ).factorization 2=24 := by
    change (2^24*1364040421:ℕ).factorization 2=24
    rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,twoPow]
    exact congrArg (24+·) (Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 1364040421))
  have rightFixed : (11452652063214791:ℕ).factorization 2=0 := by
    exact Nat.factorization_eq_zero_of_not_dvd (by decide)
  have binary : (2^a+1).factorization 2=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨u,hu⟩ := dvd_pow_self 2 ha.ne'
    omega
  have pos (p : ℕ) (hp : p∈E) : 0 < p^e p := pow_pos (op p hp).pos _
  have lpos : 0 < ∏p∈E,(1+p^e p) := prod_pos fun p _ => by omega
  have rpos : 0 < ∏p∈E,p^e p := prod_pos pos
  have shift : (∏p∈E,(1+p^e p)).factorization 2 = E.card := by
    rw [Nat.factorization_prod_apply (fun p _ => by omega)]
    simpa using sum_congr rfl (fun p hp => even_shift (op p hp) (ee p hp))
  have powers : (∏p∈E,p^e p).factorization 2 = 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (pos p hp).ne')]
    exact sum_eq_zero fun p hp => zeroOfOdd (op p hp).pow
  have val := congrArg (fun n : ℕ => n.factorization 2) balance
  have hxpos : 0 < X := hX.pos
  change ((2^a+1)*22884800775847936*(B*∏p∈E,(1+p^e p))).factorization 2 = ((2*2^a)*11452652063214791*(X*∏p∈E,p^e p)).factorization 2 at val
  have mv {u v : ℕ} (hu : 0<u) (hv : 0<v) : (u*v).factorization 2 = u.factorization 2 + v.factorization 2 := by
    rw [Nat.factorization_mul hu.ne' hv.ne',Finsupp.add_apply]
  simp (disch := positivity) only [mv,twoPow,fixed,rightFixed,binary,shift,powers,
    Nat.prime_two.factorization_self,zeroOfOdd hX] at val
  omega

/-- If the odd part of a donor product must supply the missing prime powers,
its size controls its dyadic valuation. -/
theorem budget {X C B Z : ℕ} (hX : 0<X) (hB : 0<B)
    (mass : 40*B ≤ 41*X)
    (supply : Z*(X / X.gcd C) ∣ B/2^(B.factorization 2)) :
    40*2^(B.factorization 2)*Z ≤ 41*X.gcd C := by
  let Y := X.gcd C
  let b := B.factorization 2
  have hy : X / Y * Y = X := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have den : 2^b ∣ B := (Nat.prime_two.pow_dvd_iff_le_factorization hB.ne').mpr le_rfl
  have eq : B / 2^b * 2^b = B := Nat.div_mul_cancel den
  have pos : 0 < B / 2^b := Nat.div_pos (Nat.le_of_dvd hB den) (by positivity)
  have ds : Z*(X / Y)*2^b ≤ B := by
    simpa only [eq] using Nat.mul_le_mul_right (2^b) (Nat.le_of_dvd pos supply)
  apply Nat.le_of_mul_le_mul_right (c:=X) _ hX
  calc
    40*2^b*Z*X = 40*(Z*(X/Y)*2^b)*Y := by
      calc _ = 40*2^b*Z*((X/Y)*Y) := by rw [hy]
           _ = _ := by ring
    _ ≤ 40*B*Y := Nat.mul_le_mul_right Y (Nat.mul_le_mul_left 40 ds)
    _ ≤ 41*X*Y := Nat.mul_le_mul_right Y mass
    _ = 41*Y*X := by ring

end OMA.NineInflowDyadic


/- A telescoping bound for the unitary-divisor-sum contribution of
arbitrary distinct bases at least 41 whose exponents are at least two. -/

namespace OMA.NineInflowMass

theorem bound (O : Finset ℕ) (e : ℕ → ℕ) (large : ∀ p ∈ O, 41 ≤ p)
    (rep : ∀ p ∈ O, 2 ≤ e p) :
    40 * (∏ p ∈ O, (1+p^e p)) ≤ 41 * (∏ p ∈ O, p^e p) := by
  have aux (S : Finset ℕ) : ∀ m : ℕ, 1 ≤ m → (∀ p ∈ S, m+1 ≤ p ∧ 2 ≤ e p) →
      m * (∏ p ∈ S, (1+p^e p)) ≤ (m+1) * (∏ p ∈ S, p^e p) := by
    induction S using Finset.induction_on_min with
    | empty => intro m _ _; simp
    | insert p S below ih =>
      intro m hm hall
      obtain ⟨mp, ep⟩ := hall p (Finset.mem_insert_self ..)
      have old := ih (m+1) (by omega) (by
        intro t ht
        exact ⟨by have := below t ht; omega, (hall t (Finset.mem_insert_of_mem ht)).2⟩)
      have hu : (m+1)^2 ≤ p^(e p) :=
        (Nat.pow_le_pow_left mp 2).trans (Nat.pow_le_pow_right (by omega) ep)
      have weight : (m*(m+2)) * (1+p^e p) ≤ (m+1)^2 * p^e p := by
        nlinarith only [hu]
      have pn : p ∉ S := fun hp => (Nat.lt_irrefl p) (below p hp)
      rw [Finset.prod_insert pn, Finset.prod_insert pn]
      refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < m+1)
      calc
        (m+1)*(m*((1+p^e p)*(∏ t ∈ S, (1+t^e t)))) =
            (m*(1+p^e p)) * ((m+1)*(∏ t ∈ S, (1+t^e t))) := by ring
        _ ≤ (m*(1+p^e p)) * ((m+2)*(∏ t ∈ S, t^e t)) :=
          Nat.mul_le_mul_left _ old
        _ = ((m*(m+2))*(1+p^e p))*(∏ t ∈ S, t^e t) := by ring
        _ ≤ ((m+1)^2*p^e p)*(∏ t ∈ S, t^e t) := Nat.mul_le_mul_right _ weight
        _ = (m+1)*((m+1)*(p^e p*(∏ t ∈ S, t^e t))) := by ring
  exact aux O 40 (by decide) fun p hp => ⟨large p hp, rep p hp⟩

end OMA.NineInflowMass


/- In the nine-simple-prime branch, the odd-exponent components
must receive enough prime-power mass from the remaining shifted components. -/
namespace OMA.NineEvenInflow

open Finset

theorem bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 24 ≤ padicValNat 2 n)
    (four : 4 ∣ padicValNat 2 n)
    (h3 : n.factorization 3 = 5)
    (simple : ∀ p : ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    (h29 : n.factorization 29=2) (h59 : n.factorization 59=2) (h61 : n.factorization 61=2) :
    let a := padicValNat 2 n
    let R := n.primeFactors \ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)
    let O := R.filter (fun p => Odd (n.factorization p))
    let E := R.filter (fun p => ¬Odd (n.factorization p))
    let x := fun p : ℕ => p ^ n.factorization p
    let X := ∏ p ∈ O, x p
    let B := ∏ p ∈ O, (1+x p)
    let C := (2^a+1)*22884800775847936*(∏ p ∈ E, (1+x p))
    let Y := X.gcd C
    let Z := 11*23*31*59^2
    Z*(X/Y) ∣ B/2^(B.factorization 2) ∧
    B.factorization 2 + E.card + 23 = a ∧
    40*2^(B.factorization 2)*Z ≤ 41*Y ∧
    a ≤ 23 + E.card + Nat.log 2 Y := by
  classical
  intro a R O E x X B C Y Z
  have posA : 0 < a := (by decide : 0<24).trans_le ha
  have hp {p : ℕ} (h : p ∈ R) : p.Prime := Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  have outside {p : ℕ} (h : p ∈ R) :
      p ∉ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ) := (mem_sdiff.mp h).2
  have large {p : ℕ} (h : p ∈ R) : 41≤p := by
    by_contra! lt
    have finite : ∀ j : Fin 41, j.val.Prime → j.val ∈
        ({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ) := by decide
    exact outside h (finite ⟨p,lt⟩ (hp h))
  have rep {p : ℕ} (h : p ∈ R) : 2 ≤ n.factorization p := by
    have nz : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
      (show p ∈ n.factorization.support by simpa [Nat.support_factorization] using (mem_sdiff.mp h).1)
    by_contra! small
    have member := (simple p).mp ⟨hp h, (by decide : 5≤41).trans (large h), by omega⟩
    apply outside h
    simp only [mem_insert, mem_singleton] at member ⊢
    tauto
  have oddP {p : ℕ} (h : p ∈ R) : Odd p :=
    (hp h).odd_of_ne_two (by have := large h; omega)
  have om {p : ℕ} (h : p ∈ O) : p ∈ R := (mem_filter.mp h).1
  have em {p : ℕ} (h : p ∈ E) : p ∈ R := (mem_filter.mp h).1
  have ee {p : ℕ} (h : p ∈ E) : Even (n.factorization p) :=
    Nat.not_odd_iff_even.mp (mem_filter.mp h).2
  have splitX : X * (∏ p ∈ E, x p) = ∏ p ∈ R, x p :=
    prod_filter_mul_prod_filter_not R (fun p => Odd (n.factorization p)) x
  have splitB : B * (∏ p ∈ E, (1+x p)) = ∏ p ∈ R, (1+x p) :=
    prod_filter_mul_prod_filter_not R (fun p => Odd (n.factorization p)) (fun p=>1+x p)
  have bal := OMA.NineFixedLedger.balance hn ha h3 simple h29 h59 h61
  change (2^a+1)*22884800775847936*(∏p∈R,(1+x p)) =
    (2*2^a)*11452652063214791*(∏p∈R,x p) at bal
  rw [← splitX, ← splitB] at bal
  have posB : 0 < B := prod_pos fun p _ => by omega
  have oddX : Odd X := by
    apply Nat.odd_iff.mpr
    apply Nat.two_dvd_ne_zero.mp
    apply Nat.prime_two.coprime_iff_not_dvd.mp
    apply Nat.Coprime.prod_right
    intro p ph
    exact Nat.prime_two.coprime_iff_not_dvd.mpr
      (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp (oddP (om ph)).pow))
  have sep : X.Coprime Z := by
    apply Nat.Coprime.prod_left
    intro p ph
    apply Nat.Coprime.pow_left
    apply (hp (om ph)).coprime_iff_not_dvd.mpr
    intro pd
    have pp := hp (om ph)
    have eqr {r : ℕ} (hr : r.Prime) (div : p∣r) : p=r :=
      (Nat.prime_dvd_prime_iff_eq pp hr).mp div
    change p ∣ 11*23*31*59^2 at pd
    have pm : p=11 ∨ p=23 ∨ p=31 ∨ p=59 := by
      rcases pp.dvd_mul.mp pd with h | h
      · rcases pp.dvd_mul.mp h with h | h
        · rcases pp.dvd_mul.mp h with h | h
          · exact Or.inl (eqr (by decide) h)
          · exact Or.inr (Or.inl (eqr (by decide) h))
        · exact Or.inr (Or.inr (Or.inl (eqr (by decide) h)))
      · exact Or.inr (Or.inr (Or.inr (eqr (by decide) (pp.dvd_of_dvd_pow h))))
    apply outside (om ph)
    simp only [mem_insert,mem_singleton]
    tauto
  have ecop : Z.Coprime (∏p∈E,(1+x p)) := by
    apply Nat.Coprime.prod_right
    intro p ph
    obtain ⟨j,hj⟩ := ee ph
    simpa only [x,Z,hj,pow_add,pow_two,add_comm 1] using
      OMA.NineEvenInflowDiv.fixed_coprime_square (p^j)
  have evenA : Even a := even_iff_two_dvd.mpr ((by decide : 2∣4).trans four)
  have zB : Z ∣ B := OMA.NineEvenInflowDiv.fixed_dvd_odd_shifts evenA ecop (by
    simpa only [mul_comm B] using bal)
  have divXB : X ∣ C*B := calc
    X ∣ (2*2^a)*11452652063214791*(X*(∏p∈E,x p)) :=
      dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    _ = (2^a+1)*22884800775847936*(B*∏p∈E,(1+x p)) := bal.symm
    _ = C*B := by dsimp [C]; ring
  have supply : Z*(X/Y) ∣ B/2^(B.factorization 2) :=
    OMA.NineEvenInflowDiv.cancel_to_odd_part divXB zB sep oddX (by decide)
  have val : B.factorization 2 + E.card + 23 = a :=
    OMA.NineInflowDyadic.valuation posA posB oddX (fun _ h => oddP (em h)) (fun _ h => ee h) bal
  have mass : 40*B ≤ 41*X := OMA.NineInflowMass.bound O (fun p => n.factorization p)
    (fun _ h => large (om h)) (fun _ h => rep (om h))
  have net : 40*2^(B.factorization 2)*Z ≤ 41*Y :=
    OMA.NineInflowDyadic.budget oddX.pos posB mass supply
  have one : 2^(B.factorization 2) ≤ Y := by
    have h : 41*2^(B.factorization 2) ≤ 40*2^(B.factorization 2)*Z := by
      calc 41*2^(B.factorization 2) ≤ (40*Z)*2^(B.factorization 2) :=
               Nat.mul_le_mul_right _ (by decide)
           _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left (h.trans net) (by decide)
  have lg := Nat.le_log_of_pow_le (by decide : 1<2) one
  exact ⟨supply,val,net,by omega⟩

end OMA.NineEvenInflow


/- The mandatory odd divisor purchases twenty-four binary factors in the
lower bound for the greatest common divisor. -/
namespace OMA.NineEvenInflow

theorem log_bound {a k v Y : ℕ} (val : v+k+23=a)
    (inflow : 40*2^v*(11*23*31*59^2) ≤ 41*Y) :
    a+1 ≤ k+Nat.log 2 Y := by
  have powBound : 2^(v+24) ≤ Y := by
    apply Nat.le_of_mul_le_mul_left (c:=41) _ (by decide)
    calc
      41*2^(v+24) = (41*2^24)*2^v := by rw [pow_add]; ring
      _ ≤ (40*(11*23*31*59^2))*2^v := Nat.mul_le_mul_right _ (by decide)
      _ = 40*2^v*(11*23*31*59^2) := by ring
      _ ≤ 41*Y := inflow
  have bound := Nat.le_log_of_pow_le (by decide : 1<2) powBound
  omega

end OMA.NineEvenInflow


/- The remaining capacities for small-prime valuations in the nine-simple branch:
all of the binary-source 17, and the four prices needed for the weighted sieve. -/

namespace OMA.NineDyadicCharges

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R2 (simple_value no_double_charge)


/-- A prime can occur in no more shifted components than its valuation in n. -/
theorem cardinal {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime) (ne : r≠2)
    (T : Finset ℕ) (sub : T⊆n.primeFactors) :
    (T.filter (fun q => r∣1+q^n.factorization q)).card ≤ n.factorization r := by
  let L := T.filter (fun q => r∣1+q^n.factorization q)
  have hprod : r^L.card ∣ ∏q∈L,(1+q^n.factorization q) := by
    simpa only [Finset.prod_const] using Finset.prod_dvd_prod_of_dvd
      (fun _ : ℕ => r) (fun q => 1+q^n.factorization q) (fun q (hq : q∈L) =>
        (Finset.mem_filter.mp hq).2)
  have div := hprod.trans (Finset.prod_dvd_prod_of_subset L n.primeFactors _
    (fun q hq => sub (mem_filter.mp hq).1))
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at div
  have cop : (r^L.card).Coprime 2 :=
    ((Nat.coprime_primes pr Nat.prime_two).mpr ne).pow_left _
  exact (pr.pow_dvd_iff_le_factorization hn.2.ne').mp (cop.dvd_of_dvd_mul_left div)

/-- At exponent four modulo eight the binary shift consumes the unique 17. -/
theorem spent17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : padicValNat 2 n % 8 = 4)
    (simple : ∀p:ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    (q : ℕ) (hq : q∈n.primeFactors\({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)) : ¬17∣1+q^n.factorization q := by
  have fe : n.factorization 2%8=4 := by rwa [Nat.factorization_def n Nat.prime_two]
  have m2 : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have p2 : 17∣1+2^n.factorization 2 := by
    let a := n.factorization 2
    have eq : a = 8*(a/8)+4 := by dsimp [a]; omega
    change 17∣1+2^a
    rw [eq, pow_add, pow_mul, Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,
      Nat.pow_mod (2^8)]
    norm_num
  intro dq
  have eq := no_double_charge hn (by decide : Nat.Prime 17) (by decide)
    (simple_value simple (by decide : 17∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))) (mem_sdiff.mp hq).1 m2 dq p2
  exact (mem_sdiff.mp hq).2 (eq ▸ (by decide : 2∈({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)))

/-- Total dual prices paid by all remaining prime shifts, after reserving one 61
for the known shift 1+3^5. The actual exponents may vary independently. -/
theorem price_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (simple : ∀p:ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    (h3 : n.factorization 3=5) (h29 : n.factorization 29=2) (h61 : n.factorization 61=2)
    (T : Finset ℕ) (sub : T⊆n.primeFactors\({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)) (a b c d : ℕ) :
    (∑q∈T,((if 13∣1+q^n.factorization q then a else 0) +
      (if 29∣1+q^n.factorization q then b else 0) +
      (if 37∣1+q^n.factorization q then c else 0) +
      (if 61∣1+q^n.factorization q then d else 0))) ≤ a+2*b+c+d := by
  classical
  have full : T⊆n.primeFactors := fun q hq => (mem_sdiff.mp (sub hq)).1
  have wt (r w : ℕ) : (∑ q∈T,if r∣1+q^n.factorization q then w else 0) =
      (T.filter (fun q => r∣1+q^n.factorization q)).card*w := by rw [←Finset.sum_filter]; simp
  have h13 := cardinal hn (by decide : Nat.Prime 13) (by decide) T full
  have h37 := cardinal hn (by decide : Nat.Prime 37) (by decide) T full
  have h29' := cardinal hn (by decide : Nat.Prime 29) (by decide) T full
  rw [simple_value simple (by decide : 13∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))] at h13
  rw [simple_value simple (by decide : 37∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))] at h37
  rw [h29] at h29'
  have m3 : 3∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff,h3]; decide
  have n3 : 3∉T := fun h => (mem_sdiff.mp (sub h)).2 (by decide)
  have h61' := cardinal hn (by decide : Nat.Prime 61) (by decide) (insert 3 T)
    (Finset.insert_subset m3 full)
  have div : 61∣1+3^n.factorization 3 := by rw [h3]; decide
  have fresh : 3 ∉ T.filter (fun q => 61∣1+q^n.factorization q) := fun h => n3 (mem_filter.mp h).1
  simp only [Finset.filter_insert, div, if_true, Finset.card_insert_of_notMem fresh,h61] at h61'
  simp only [Finset.sum_add_distrib, wt]
  have x := Nat.mul_le_mul_right a h13
  have y := Nat.mul_le_mul_right b h29'
  have z := Nat.mul_le_mul_right c h37
  have t := Nat.mul_le_mul_right d (by omega :
    (T.filter (fun q => 61∣1+q^n.factorization q)).card ≤ 1)
  omega

end OMA.NineDyadicCharges

namespace OMA.DyadicSieveCertificate

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in

theorem dual : ∃ w : List ℕ → ℕ → ℕ,
    (∀ (o : List ℕ) (q j : ℕ), 41 ≤ q → 2 ≤ j → (¬3 ∣ 1+q^j) → (¬5 ∣ 1+q^j) →
      (¬7 ∣ 1+q^j) → (¬17 ∣ 1+q^j) → (¬19 ∣ 1+q^j) → (j=2 → q≠41 ∧ q∉o) →
      (10^12-1)/q^j+1 ≤ w o q + ((if 13 ∣ 1+q^j then 43857725 else 0) +
        (if 29 ∣ 1+q^j then 6608468 else 0) + (if 37 ∣ 1+q^j then 31210012 else 0) +
        (if 61 ∣ 1+q^j then 659908 else 0))) ∧
    (∀ o∈([[71],[79],[101],[109,131],[131,139]] : List (List ℕ)),
      (∑ q ∈ (Finset.range 65536).filter (fun q => 41≤q ∧ q≠59 ∧ q≠61 ∧ q.Prime), w o q) +
        (43857725+2*6608468+31210012+659908) ≤ 886000000) := by
  let rounded (q j : ℕ) : ℕ := (10^12 - 1) / q^j + 1

  let allowed (q j : ℕ) : Bool :=
    let n := q^j + 1
    n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 17 != 0 && n % 19 != 0

  let price (q j : ℕ) : ℕ :=
    let n := q^j + 1
    (if n % 13 = 0 then 43857725 else 0) + (if n % 29 = 0 then 6608468 else 0) +
      (if n % 37 = 0 then 31210012 else 0) + (if n % 61 = 0 then 659908 else 0)

  let option (omitted : List ℕ) (q j : ℕ) : ℕ :=
    if j = 2 ∧ (q = 41 ∨ q ∈ omitted) then 0
    else if allowed q j then rounded q j - price q j else 0

  let weight (omitted : List ℕ) (q : ℕ) : ℕ :=
    max 1 (max (option omitted q 2) (max (option omitted q 3) (max (option omitted q 4)
      (max (option omitted q 5) (max (option omitted q 6) (option omitted q 7))))))

  let credits : ℕ := 43857725 + 2*6608468 + 31210012 + 659908

  have option_bound {omitted : List ℕ} {q j : ℕ} (lo : 2 ≤ j) (hi : j ≤ 7)
      (a : allowed q j = true) (sq : j = 2 → q ≠ 41 ∧ q ∉ omitted) :
      rounded q j ≤ weight omitted q + price q j := by
    have skip : ¬ (j = 2 ∧ (q = 41 ∨ q ∈ omitted)) := by
      rintro ⟨jj, h⟩
      exact h.elim (sq jj).1 (sq jj).2
    have included : option omitted q j ≤ weight omitted q := by
      interval_cases j <;> simp only [weight, le_max_iff, le_refl, true_or, or_true]
    simp only [option, if_neg skip, if_pos a] at included
    omega

  let total (omitted : List ℕ) : ℕ :=
    ∑ q ∈ (Finset.range 65536).filter (fun q => 41 ≤ q ∧ q ≠ 59 ∧ q ≠ 61 ∧ q.Prime), weight omitted q

  have allowed_of_not_dvd {q j : ℕ} (a : ¬ 3 ∣ 1+q^j) (b : ¬ 5 ∣ 1+q^j)
      (c : ¬ 7 ∣ 1+q^j) (d : ¬ 17 ∣ 1+q^j) (e : ¬ 19 ∣ 1+q^j) : allowed q j = true := by
    simp only [Nat.dvd_iff_mod_eq_zero, Nat.add_comm 1] at a b c d e
    simpa only [allowed, Bool.and_eq_true, bne_iff_ne] using And.intro ⟨⟨⟨a,b⟩,c⟩,d⟩ e

  have price_eq (q j : ℕ) : price q j =
      (if 13 ∣ 1+q^j then 43857725 else 0) + (if 29 ∣ 1+q^j then 6608468 else 0) +
      (if 37 ∣ 1+q^j then 31210012 else 0) + (if 61 ∣ 1+q^j then 659908 else 0) := by
    simp only [price, Nat.dvd_iff_mod_eq_zero, Nat.add_comm 1]

  have rounded_bound {omitted : List ℕ} {q j : ℕ} (hq : 41 ≤ q) (hj : 2 ≤ j)
      (a : allowed q j = true) (sq : j = 2 → q ≠ 41 ∧ q ∉ omitted) :
      rounded q j ≤ weight omitted q + price q j := by
    by_cases h : j ≤ 7
    · exact option_bound hj h a sq
    have lower : 41^8 ≤ q^j :=
      (Nat.pow_le_pow_left hq 8).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have sm : 10^12 - 1 < q^j := lt_of_lt_of_le (by decide) lower
    simp only [rounded, Nat.div_eq_of_lt sm, zero_add]
    exact (le_max_left .. : 1 ≤ weight omitted q).trans (Nat.le_add_right ..)
  let wheel : ℕ := 200560490130

  let upper (q : ℕ) : ℕ :=
    if q.gcd wheel = 1 then max (rounded q 3) (option [] q 2) else 0
  let block (start n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun k v => v + upper (start+k)) n
  have block_eq (s n : ℕ) : block s n = ∑ t ∈ Finset.range n, upper (s+t) := by
    induction n with
    | zero => simp [block]
    | succ n ih => simpa only [Finset.sum_range_succ] using congrArg (· + upper (s+n)) ih
  have tile {a n v : ℕ} (h : block a n = v) :
      (∑ q ∈ Finset.Ico a (a+n), upper q) = v := by
    rw [Finset.sum_Ico_eq_sum_range]
    simpa [block_eq, Nat.add_comm] using h

  have join {a b c u v : ℕ} (ab : a ≤ b) (bc : b ≤ c)
      (x : (∑ q ∈ Finset.Ico a b, upper q) = u) (y : (∑ q ∈ Finset.Ico b c, upper q) = v) :
      (∑ q ∈ Finset.Ico a c, upper q) = u+v := by
    rw [← Finset.sum_Ico_consecutive upper ab bc, x, y]
  have upper_ge {q : ℕ} {omitted : List ℕ} (qlo : 140 ≤ q) (qp : q.Prime) :
      weight omitted q ≤ upper q := by
    have wheel_dvd : wheel ∣ (31 : ℕ).factorial := by dsimp only [wheel]; decide +kernel
    have cop : q.gcd wheel = 1 := qp.coprime_iff_not_dvd.mpr fun d =>
      (not_le.mpr (by omega : 31 < q)) ((Nat.Prime.dvd_factorial qp).mp (d.trans wheel_dvd))
    simp only [upper, if_pos cop]
    have w3 (j : ℕ) (hj : 3 ≤ j) : option omitted q j ≤ rounded q 3 := by
      have powle := Nat.pow_le_pow_right (by omega : 0 < q) hj
      have le : rounded q j ≤ rounded q 3 := by
        apply Nat.add_le_add_right
        exact Nat.div_le_div_left powle (by positivity)
      dsimp only [option]
      split <;> (first | exact Nat.zero_le _ | split <;> (first | exact (Nat.sub_le ..).trans le | exact Nat.zero_le _))
    have w2 : option omitted q 2 ≤ option [] q 2 := by
      dsimp only [option]
      by_cases h : q∈omitted
      · simp [h]
      · simp [h]
    have one : 1 ≤ rounded q 3 := Nat.le_add_left .. 
    exact max_le (one.trans (le_max_left ..)) (max_le (w2.trans (le_max_right ..))
      (max_le ((w3 3 (by decide)).trans (le_max_left ..))
      (max_le ((w3 4 (by decide)).trans (le_max_left ..))
      (max_le ((w3 5 (by decide)).trans (le_max_left ..))
      (max_le ((w3 6 (by decide)).trans (le_max_left ..)) ((w3 7 (by decide)).trans (le_max_left ..)))))))
  let head (omitted : List ℕ) : ℕ :=
    ∑ q ∈ (Finset.range 140).filter (fun q => 41 ≤ q ∧ q ≠ 59 ∧ q ≠ 61 ∧ q.Prime), weight omitted q

  have total_le (omitted : List ℕ) :
      total omitted ≤ head omitted + ∑ q ∈ Finset.Ico 140 65536, upper q := by
    simp only [total, head, Finset.sum_filter]
    rw [← Finset.sum_range_add_sum_Ico _ (by decide : 140 ≤ 65536)]
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro q hq
    split
    · rename_i data
      exact upper_ge (Finset.mem_Ico.mp hq).1 data.2.2.2
    · exact Nat.zero_le _
  have tile_0 : (∑ q ∈ Finset.Ico 140 652, upper q) = 216060265 :=
    @tile 140 512 216060265 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_1 : (∑ q ∈ Finset.Ico 652 1164, upper q) = 28214168 :=
    @tile 652 512 28214168 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_2 : (∑ q ∈ Finset.Ico 1164 1676, upper q) = 11074514 :=
    @tile 1164 512 11074514 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_3 : (∑ q ∈ Finset.Ico 1676 2188, upper q) = 7347427 :=
    @tile 1676 512 7347427 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_4 : (∑ q ∈ Finset.Ico 2188 2700, upper q) = 3713865 :=
    @tile 2188 512 3713865 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_5 : (∑ q ∈ Finset.Ico 2700 3212, upper q) = 2931384 :=
    @tile 2700 512 2931384 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_6 : (∑ q ∈ Finset.Ico 3212 3724, upper q) = 2477042 :=
    @tile 3212 512 2477042 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_7 : (∑ q ∈ Finset.Ico 3724 4236, upper q) = 1484531 :=
    @tile 3724 512 1484531 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_8 : (∑ q ∈ Finset.Ico 4236 4748, upper q) = 1020186 :=
    @tile 4236 512 1020186 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_9 : (∑ q ∈ Finset.Ico 4748 5260, upper q) = 967013 :=
    @tile 4748 512 967013 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_10 : (∑ q ∈ Finset.Ico 5260 5772, upper q) = 725509 :=
    @tile 5260 512 725509 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_11 : (∑ q ∈ Finset.Ico 5772 6284, upper q) = 719512 :=
    @tile 5772 512 719512 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_12 : (∑ q ∈ Finset.Ico 6284 6796, upper q) = 610395 :=
    @tile 6284 512 610395 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_13 : (∑ q ∈ Finset.Ico 6796 7308, upper q) = 464501 :=
    @tile 6796 512 464501 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_14 : (∑ q ∈ Finset.Ico 7308 7820, upper q) = 403203 :=
    @tile 7308 512 403203 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_15 : (∑ q ∈ Finset.Ico 7820 8332, upper q) = 365759 :=
    @tile 7820 512 365759 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_16 : (∑ q ∈ Finset.Ico 8332 8844, upper q) = 295151 :=
    @tile 8332 512 295151 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_17 : (∑ q ∈ Finset.Ico 8844 9356, upper q) = 313213 :=
    @tile 8844 512 313213 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_18 : (∑ q ∈ Finset.Ico 9356 9868, upper q) = 260005 :=
    @tile 9356 512 260005 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_19 : (∑ q ∈ Finset.Ico 9868 10380, upper q) = 215587 :=
    @tile 9868 512 215587 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_20 : (∑ q ∈ Finset.Ico 10380 10892, upper q) = 229264 :=
    @tile 10380 512 229264 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_21 : (∑ q ∈ Finset.Ico 10892 11404, upper q) = 184749 :=
    @tile 10892 512 184749 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_22 : (∑ q ∈ Finset.Ico 11404 11916, upper q) = 189851 :=
    @tile 11404 512 189851 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_23 : (∑ q ∈ Finset.Ico 11916 12428, upper q) = 175348 :=
    @tile 11916 512 175348 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_24 : (∑ q ∈ Finset.Ico 12428 12940, upper q) = 154804 :=
    @tile 12428 512 154804 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_25 : (∑ q ∈ Finset.Ico 12940 13452, upper q) = 109075 :=
    @tile 12940 512 109075 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_26 : (∑ q ∈ Finset.Ico 13452 13964, upper q) = 132965 :=
    @tile 13452 512 132965 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_27 : (∑ q ∈ Finset.Ico 13964 14476, upper q) = 118636 :=
    @tile 13964 512 118636 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_28 : (∑ q ∈ Finset.Ico 14476 14988, upper q) = 124680 :=
    @tile 14476 512 124680 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_29 : (∑ q ∈ Finset.Ico 14988 15500, upper q) = 103346 :=
    @tile 14988 512 103346 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_30 : (∑ q ∈ Finset.Ico 15500 16012, upper q) = 97075 :=
    @tile 15500 512 97075 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_31 : (∑ q ∈ Finset.Ico 16012 16524, upper q) = 83128 :=
    @tile 16012 512 83128 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_32 : (∑ q ∈ Finset.Ico 16524 17036, upper q) = 85578 :=
    @tile 16524 512 85578 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_33 : (∑ q ∈ Finset.Ico 17036 17548, upper q) = 97268 :=
    @tile 17036 512 97268 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_34 : (∑ q ∈ Finset.Ico 17548 18060, upper q) = 75542 :=
    @tile 17548 512 75542 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_35 : (∑ q ∈ Finset.Ico 18060 18572, upper q) = 83659 :=
    @tile 18060 512 83659 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_36 : (∑ q ∈ Finset.Ico 18572 19084, upper q) = 67486 :=
    @tile 18572 512 67486 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_37 : (∑ q ∈ Finset.Ico 19084 19596, upper q) = 69412 :=
    @tile 19084 512 69412 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_38 : (∑ q ∈ Finset.Ico 19596 20108, upper q) = 58093 :=
    @tile 19596 512 58093 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_39 : (∑ q ∈ Finset.Ico 20108 20620, upper q) = 55532 :=
    @tile 20108 512 55532 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_40 : (∑ q ∈ Finset.Ico 20620 21132, upper q) = 64192 :=
    @tile 20620 512 64192 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_41 : (∑ q ∈ Finset.Ico 21132 21644, upper q) = 52570 :=
    @tile 21132 512 52570 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_42 : (∑ q ∈ Finset.Ico 21644 22156, upper q) = 50173 :=
    @tile 21644 512 50173 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_43 : (∑ q ∈ Finset.Ico 22156 22668, upper q) = 49850 :=
    @tile 22156 512 49850 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_44 : (∑ q ∈ Finset.Ico 22668 23180, upper q) = 47755 :=
    @tile 22668 512 47755 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_45 : (∑ q ∈ Finset.Ico 23180 23692, upper q) = 34536 :=
    @tile 23180 512 34536 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_46 : (∑ q ∈ Finset.Ico 23692 24204, upper q) = 47127 :=
    @tile 23692 512 47127 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_47 : (∑ q ∈ Finset.Ico 24204 24716, upper q) = 38478 :=
    @tile 24204 512 38478 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_48 : (∑ q ∈ Finset.Ico 24716 25228, upper q) = 36980 :=
    @tile 24716 512 36980 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_49 : (∑ q ∈ Finset.Ico 25228 25740, upper q) = 38580 :=
    @tile 25228 512 38580 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_50 : (∑ q ∈ Finset.Ico 25740 26252, upper q) = 37020 :=
    @tile 25740 512 37020 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_51 : (∑ q ∈ Finset.Ico 26252 26764, upper q) = 32778 :=
    @tile 26252 512 32778 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_52 : (∑ q ∈ Finset.Ico 26764 27276, upper q) = 39730 :=
    @tile 26764 512 39730 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_53 : (∑ q ∈ Finset.Ico 27276 27788, upper q) = 34300 :=
    @tile 27276 512 34300 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_54 : (∑ q ∈ Finset.Ico 27788 28300, upper q) = 29244 :=
    @tile 27788 512 29244 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_55 : (∑ q ∈ Finset.Ico 28300 28812, upper q) = 29478 :=
    @tile 28300 512 29478 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_56 : (∑ q ∈ Finset.Ico 28812 29324, upper q) = 32002 :=
    @tile 28812 512 32002 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_57 : (∑ q ∈ Finset.Ico 29324 29836, upper q) = 26328 :=
    @tile 29324 512 26328 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_58 : (∑ q ∈ Finset.Ico 29836 30348, upper q) = 26586 :=
    @tile 29836 512 26586 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_59 : (∑ q ∈ Finset.Ico 30348 30860, upper q) = 24660 :=
    @tile 30348 512 24660 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_60 : (∑ q ∈ Finset.Ico 30860 31372, upper q) = 26970 :=
    @tile 30860 512 26970 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_61 : (∑ q ∈ Finset.Ico 31372 31884, upper q) = 22087 :=
    @tile 31372 512 22087 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_62 : (∑ q ∈ Finset.Ico 31884 32396, upper q) = 25281 :=
    @tile 31884 512 25281 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_63 : (∑ q ∈ Finset.Ico 32396 32908, upper q) = 21614 :=
    @tile 32396 512 21614 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_64 : (∑ q ∈ Finset.Ico 32908 33420, upper q) = 21009 :=
    @tile 32908 512 21009 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_65 : (∑ q ∈ Finset.Ico 33420 33932, upper q) = 22111 :=
    @tile 33420 512 22111 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_66 : (∑ q ∈ Finset.Ico 33932 34444, upper q) = 13760 :=
    @tile 33932 512 13760 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_67 : (∑ q ∈ Finset.Ico 34444 34956, upper q) = 20028 :=
    @tile 34444 512 20028 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_68 : (∑ q ∈ Finset.Ico 34956 35468, upper q) = 22682 :=
    @tile 34956 512 22682 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_69 : (∑ q ∈ Finset.Ico 35468 35980, upper q) = 22767 :=
    @tile 35468 512 22767 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_70 : (∑ q ∈ Finset.Ico 35980 36492, upper q) = 17573 :=
    @tile 35980 512 17573 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_71 : (∑ q ∈ Finset.Ico 36492 37004, upper q) = 17091 :=
    @tile 36492 512 17091 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_72 : (∑ q ∈ Finset.Ico 37004 37516, upper q) = 16619 :=
    @tile 37004 512 16619 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_73 : (∑ q ∈ Finset.Ico 37516 38028, upper q) = 18267 :=
    @tile 37516 512 18267 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_74 : (∑ q ∈ Finset.Ico 38028 38540, upper q) = 15771 :=
    @tile 38028 512 15771 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_75 : (∑ q ∈ Finset.Ico 38540 39052, upper q) = 16022 :=
    @tile 38540 512 16022 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_76 : (∑ q ∈ Finset.Ico 39052 39564, upper q) = 16277 :=
    @tile 39052 512 16277 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_77 : (∑ q ∈ Finset.Ico 39564 40076, upper q) = 12075 :=
    @tile 39564 512 12075 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_78 : (∑ q ∈ Finset.Ico 40076 40588, upper q) = 16073 :=
    @tile 40076 512 16073 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_79 : (∑ q ∈ Finset.Ico 40588 41100, upper q) = 14467 :=
    @tile 40588 512 14467 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_80 : (∑ q ∈ Finset.Ico 41100 41612, upper q) = 16430 :=
    @tile 41100 512 16430 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_81 : (∑ q ∈ Finset.Ico 41612 42124, upper q) = 14920 :=
    @tile 41612 512 14920 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_82 : (∑ q ∈ Finset.Ico 42124 42636, upper q) = 14523 :=
    @tile 42124 512 14523 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_83 : (∑ q ∈ Finset.Ico 42636 43148, upper q) = 12042 :=
    @tile 42636 512 12042 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_84 : (∑ q ∈ Finset.Ico 43148 43660, upper q) = 13336 :=
    @tile 43148 512 13336 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_85 : (∑ q ∈ Finset.Ico 43660 44172, upper q) = 15094 :=
    @tile 43660 512 15094 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_86 : (∑ q ∈ Finset.Ico 44172 44684, upper q) = 10203 :=
    @tile 44172 512 10203 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_87 : (∑ q ∈ Finset.Ico 44684 45196, upper q) = 12942 :=
    @tile 44684 512 12942 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_88 : (∑ q ∈ Finset.Ico 45196 45708, upper q) = 10717 :=
    @tile 45196 512 10717 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_89 : (∑ q ∈ Finset.Ico 45708 46220, upper q) = 9521 :=
    @tile 45708 512 9521 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_90 : (∑ q ∈ Finset.Ico 46220 46732, upper q) = 11200 :=
    @tile 46220 512 11200 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_91 : (∑ q ∈ Finset.Ico 46732 47244, upper q) = 10479 :=
    @tile 46732 512 10479 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_92 : (∑ q ∈ Finset.Ico 47244 47756, upper q) = 12499 :=
    @tile 47244 512 12499 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_93 : (∑ q ∈ Finset.Ico 47756 48268, upper q) = 10482 :=
    @tile 47756 512 10482 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_94 : (∑ q ∈ Finset.Ico 48268 48780, upper q) = 11131 :=
    @tile 48268 512 11131 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_95 : (∑ q ∈ Finset.Ico 48780 49292, upper q) = 10058 :=
    @tile 48780 512 10058 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_96 : (∑ q ∈ Finset.Ico 49292 49804, upper q) = 10259 :=
    @tile 49292 512 10259 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_97 : (∑ q ∈ Finset.Ico 49804 50316, upper q) = 9645 :=
    @tile 49804 512 9645 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_98 : (∑ q ∈ Finset.Ico 50316 50828, upper q) = 10242 :=
    @tile 50316 512 10242 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_99 : (∑ q ∈ Finset.Ico 50828 51340, upper q) = 10034 :=
    @tile 50828 512 10034 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_100 : (∑ q ∈ Finset.Ico 51340 51852, upper q) = 9092 :=
    @tile 51340 512 9092 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_101 : (∑ q ∈ Finset.Ico 51852 52364, upper q) = 8537 :=
    @tile 51852 512 8537 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_102 : (∑ q ∈ Finset.Ico 52364 52876, upper q) = 9087 :=
    @tile 52364 512 9087 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_103 : (∑ q ∈ Finset.Ico 52876 53388, upper q) = 6454 :=
    @tile 52876 512 6454 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_104 : (∑ q ∈ Finset.Ico 53388 53900, upper q) = 9446 :=
    @tile 53388 512 9446 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_105 : (∑ q ∈ Finset.Ico 53900 54412, upper q) = 8248 :=
    @tile 53900 512 8248 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_106 : (∑ q ∈ Finset.Ico 54412 54924, upper q) = 8433 :=
    @tile 54412 512 8433 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_107 : (∑ q ∈ Finset.Ico 54924 55436, upper q) = 7951 :=
    @tile 54924 512 7951 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_108 : (∑ q ∈ Finset.Ico 55436 55948, upper q) = 6844 :=
    @tile 55436 512 6844 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_109 : (∑ q ∈ Finset.Ico 55948 56460, upper q) = 7991 :=
    @tile 55948 512 7991 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_110 : (∑ q ∈ Finset.Ico 56460 56972, upper q) = 8154 :=
    @tile 56460 512 8154 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_111 : (∑ q ∈ Finset.Ico 56972 57484, upper q) = 8618 :=
    @tile 56972 512 8618 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_112 : (∑ q ∈ Finset.Ico 57484 57996, upper q) = 6674 :=
    @tile 57484 512 6674 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_113 : (∑ q ∈ Finset.Ico 57996 58508, upper q) = 8321 :=
    @tile 57996 512 8321 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_114 : (∑ q ∈ Finset.Ico 58508 59020, upper q) = 6156 :=
    @tile 58508 512 6156 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_115 : (∑ q ∈ Finset.Ico 59020 59532, upper q) = 7470 :=
    @tile 59020 512 7470 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_116 : (∑ q ∈ Finset.Ico 59532 60044, upper q) = 5665 :=
    @tile 59532 512 5665 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_117 : (∑ q ∈ Finset.Ico 60044 60556, upper q) = 7756 :=
    @tile 60044 512 7756 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_118 : (∑ q ∈ Finset.Ico 60556 61068, upper q) = 6559 :=
    @tile 60556 512 6559 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_119 : (∑ q ∈ Finset.Ico 61068 61580, upper q) = 6187 :=
    @tile 61068 512 6187 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_120 : (∑ q ∈ Finset.Ico 61580 62092, upper q) = 7126 :=
    @tile 61580 512 7126 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_121 : (∑ q ∈ Finset.Ico 62092 62604, upper q) = 5469 :=
    @tile 62092 512 5469 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_122 : (∑ q ∈ Finset.Ico 62604 63116, upper q) = 6646 :=
    @tile 62604 512 6646 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_123 : (∑ q ∈ Finset.Ico 63116 63628, upper q) = 6040 :=
    @tile 63116 512 6040 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_124 : (∑ q ∈ Finset.Ico 63628 64140, upper q) = 5950 :=
    @tile 63628 512 5950 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_125 : (∑ q ∈ Finset.Ico 64140 64652, upper q) = 5854 :=
    @tile 64140 512 5854 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_126 : (∑ q ∈ Finset.Ico 64652 65164, upper q) = 5763 :=
    @tile 64652 512 5763 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have tile_127 : (∑ q ∈ Finset.Ico 65164 65536, upper q) = 4031 :=
    @tile 65164 372 4031 (by dsimp only [block, upper, wheel, option, allowed, rounded, price]; decide +kernel)

  have interval_0_0 : (∑ q ∈ Finset.Ico 140 1164, upper q) = 244274433 :=
    join (b := 652) (by decide) (by decide) tile_0 tile_1

  have interval_0_1 : (∑ q ∈ Finset.Ico 1164 2188, upper q) = 18421941 :=
    join (b := 1676) (by decide) (by decide) tile_2 tile_3

  have interval_0_2 : (∑ q ∈ Finset.Ico 2188 3212, upper q) = 6645249 :=
    join (b := 2700) (by decide) (by decide) tile_4 tile_5

  have interval_0_3 : (∑ q ∈ Finset.Ico 3212 4236, upper q) = 3961573 :=
    join (b := 3724) (by decide) (by decide) tile_6 tile_7

  have interval_0_4 : (∑ q ∈ Finset.Ico 4236 5260, upper q) = 1987199 :=
    join (b := 4748) (by decide) (by decide) tile_8 tile_9

  have interval_0_5 : (∑ q ∈ Finset.Ico 5260 6284, upper q) = 1445021 :=
    join (b := 5772) (by decide) (by decide) tile_10 tile_11

  have interval_0_6 : (∑ q ∈ Finset.Ico 6284 7308, upper q) = 1074896 :=
    join (b := 6796) (by decide) (by decide) tile_12 tile_13

  have interval_0_7 : (∑ q ∈ Finset.Ico 7308 8332, upper q) = 768962 :=
    join (b := 7820) (by decide) (by decide) tile_14 tile_15

  have interval_0_8 : (∑ q ∈ Finset.Ico 8332 9356, upper q) = 608364 :=
    join (b := 8844) (by decide) (by decide) tile_16 tile_17

  have interval_0_9 : (∑ q ∈ Finset.Ico 9356 10380, upper q) = 475592 :=
    join (b := 9868) (by decide) (by decide) tile_18 tile_19

  have interval_0_10 : (∑ q ∈ Finset.Ico 10380 11404, upper q) = 414013 :=
    join (b := 10892) (by decide) (by decide) tile_20 tile_21

  have interval_0_11 : (∑ q ∈ Finset.Ico 11404 12428, upper q) = 365199 :=
    join (b := 11916) (by decide) (by decide) tile_22 tile_23

  have interval_0_12 : (∑ q ∈ Finset.Ico 12428 13452, upper q) = 263879 :=
    join (b := 12940) (by decide) (by decide) tile_24 tile_25

  have interval_0_13 : (∑ q ∈ Finset.Ico 13452 14476, upper q) = 251601 :=
    join (b := 13964) (by decide) (by decide) tile_26 tile_27

  have interval_0_14 : (∑ q ∈ Finset.Ico 14476 15500, upper q) = 228026 :=
    join (b := 14988) (by decide) (by decide) tile_28 tile_29

  have interval_0_15 : (∑ q ∈ Finset.Ico 15500 16524, upper q) = 180203 :=
    join (b := 16012) (by decide) (by decide) tile_30 tile_31

  have interval_0_16 : (∑ q ∈ Finset.Ico 16524 17548, upper q) = 182846 :=
    join (b := 17036) (by decide) (by decide) tile_32 tile_33

  have interval_0_17 : (∑ q ∈ Finset.Ico 17548 18572, upper q) = 159201 :=
    join (b := 18060) (by decide) (by decide) tile_34 tile_35

  have interval_0_18 : (∑ q ∈ Finset.Ico 18572 19596, upper q) = 136898 :=
    join (b := 19084) (by decide) (by decide) tile_36 tile_37

  have interval_0_19 : (∑ q ∈ Finset.Ico 19596 20620, upper q) = 113625 :=
    join (b := 20108) (by decide) (by decide) tile_38 tile_39

  have interval_0_20 : (∑ q ∈ Finset.Ico 20620 21644, upper q) = 116762 :=
    join (b := 21132) (by decide) (by decide) tile_40 tile_41

  have interval_0_21 : (∑ q ∈ Finset.Ico 21644 22668, upper q) = 100023 :=
    join (b := 22156) (by decide) (by decide) tile_42 tile_43

  have interval_0_22 : (∑ q ∈ Finset.Ico 22668 23692, upper q) = 82291 :=
    join (b := 23180) (by decide) (by decide) tile_44 tile_45

  have interval_0_23 : (∑ q ∈ Finset.Ico 23692 24716, upper q) = 85605 :=
    join (b := 24204) (by decide) (by decide) tile_46 tile_47

  have interval_0_24 : (∑ q ∈ Finset.Ico 24716 25740, upper q) = 75560 :=
    join (b := 25228) (by decide) (by decide) tile_48 tile_49

  have interval_0_25 : (∑ q ∈ Finset.Ico 25740 26764, upper q) = 69798 :=
    join (b := 26252) (by decide) (by decide) tile_50 tile_51

  have interval_0_26 : (∑ q ∈ Finset.Ico 26764 27788, upper q) = 74030 :=
    join (b := 27276) (by decide) (by decide) tile_52 tile_53

  have interval_0_27 : (∑ q ∈ Finset.Ico 27788 28812, upper q) = 58722 :=
    join (b := 28300) (by decide) (by decide) tile_54 tile_55

  have interval_0_28 : (∑ q ∈ Finset.Ico 28812 29836, upper q) = 58330 :=
    join (b := 29324) (by decide) (by decide) tile_56 tile_57

  have interval_0_29 : (∑ q ∈ Finset.Ico 29836 30860, upper q) = 51246 :=
    join (b := 30348) (by decide) (by decide) tile_58 tile_59

  have interval_0_30 : (∑ q ∈ Finset.Ico 30860 31884, upper q) = 49057 :=
    join (b := 31372) (by decide) (by decide) tile_60 tile_61

  have interval_0_31 : (∑ q ∈ Finset.Ico 31884 32908, upper q) = 46895 :=
    join (b := 32396) (by decide) (by decide) tile_62 tile_63

  have interval_0_32 : (∑ q ∈ Finset.Ico 32908 33932, upper q) = 43120 :=
    join (b := 33420) (by decide) (by decide) tile_64 tile_65

  have interval_0_33 : (∑ q ∈ Finset.Ico 33932 34956, upper q) = 33788 :=
    join (b := 34444) (by decide) (by decide) tile_66 tile_67

  have interval_0_34 : (∑ q ∈ Finset.Ico 34956 35980, upper q) = 45449 :=
    join (b := 35468) (by decide) (by decide) tile_68 tile_69

  have interval_0_35 : (∑ q ∈ Finset.Ico 35980 37004, upper q) = 34664 :=
    join (b := 36492) (by decide) (by decide) tile_70 tile_71

  have interval_0_36 : (∑ q ∈ Finset.Ico 37004 38028, upper q) = 34886 :=
    join (b := 37516) (by decide) (by decide) tile_72 tile_73

  have interval_0_37 : (∑ q ∈ Finset.Ico 38028 39052, upper q) = 31793 :=
    join (b := 38540) (by decide) (by decide) tile_74 tile_75

  have interval_0_38 : (∑ q ∈ Finset.Ico 39052 40076, upper q) = 28352 :=
    join (b := 39564) (by decide) (by decide) tile_76 tile_77

  have interval_0_39 : (∑ q ∈ Finset.Ico 40076 41100, upper q) = 30540 :=
    join (b := 40588) (by decide) (by decide) tile_78 tile_79

  have interval_0_40 : (∑ q ∈ Finset.Ico 41100 42124, upper q) = 31350 :=
    join (b := 41612) (by decide) (by decide) tile_80 tile_81

  have interval_0_41 : (∑ q ∈ Finset.Ico 42124 43148, upper q) = 26565 :=
    join (b := 42636) (by decide) (by decide) tile_82 tile_83

  have interval_0_42 : (∑ q ∈ Finset.Ico 43148 44172, upper q) = 28430 :=
    join (b := 43660) (by decide) (by decide) tile_84 tile_85

  have interval_0_43 : (∑ q ∈ Finset.Ico 44172 45196, upper q) = 23145 :=
    join (b := 44684) (by decide) (by decide) tile_86 tile_87

  have interval_0_44 : (∑ q ∈ Finset.Ico 45196 46220, upper q) = 20238 :=
    join (b := 45708) (by decide) (by decide) tile_88 tile_89

  have interval_0_45 : (∑ q ∈ Finset.Ico 46220 47244, upper q) = 21679 :=
    join (b := 46732) (by decide) (by decide) tile_90 tile_91

  have interval_0_46 : (∑ q ∈ Finset.Ico 47244 48268, upper q) = 22981 :=
    join (b := 47756) (by decide) (by decide) tile_92 tile_93

  have interval_0_47 : (∑ q ∈ Finset.Ico 48268 49292, upper q) = 21189 :=
    join (b := 48780) (by decide) (by decide) tile_94 tile_95

  have interval_0_48 : (∑ q ∈ Finset.Ico 49292 50316, upper q) = 19904 :=
    join (b := 49804) (by decide) (by decide) tile_96 tile_97

  have interval_0_49 : (∑ q ∈ Finset.Ico 50316 51340, upper q) = 20276 :=
    join (b := 50828) (by decide) (by decide) tile_98 tile_99

  have interval_0_50 : (∑ q ∈ Finset.Ico 51340 52364, upper q) = 17629 :=
    join (b := 51852) (by decide) (by decide) tile_100 tile_101

  have interval_0_51 : (∑ q ∈ Finset.Ico 52364 53388, upper q) = 15541 :=
    join (b := 52876) (by decide) (by decide) tile_102 tile_103

  have interval_0_52 : (∑ q ∈ Finset.Ico 53388 54412, upper q) = 17694 :=
    join (b := 53900) (by decide) (by decide) tile_104 tile_105

  have interval_0_53 : (∑ q ∈ Finset.Ico 54412 55436, upper q) = 16384 :=
    join (b := 54924) (by decide) (by decide) tile_106 tile_107

  have interval_0_54 : (∑ q ∈ Finset.Ico 55436 56460, upper q) = 14835 :=
    join (b := 55948) (by decide) (by decide) tile_108 tile_109

  have interval_0_55 : (∑ q ∈ Finset.Ico 56460 57484, upper q) = 16772 :=
    join (b := 56972) (by decide) (by decide) tile_110 tile_111

  have interval_0_56 : (∑ q ∈ Finset.Ico 57484 58508, upper q) = 14995 :=
    join (b := 57996) (by decide) (by decide) tile_112 tile_113

  have interval_0_57 : (∑ q ∈ Finset.Ico 58508 59532, upper q) = 13626 :=
    join (b := 59020) (by decide) (by decide) tile_114 tile_115

  have interval_0_58 : (∑ q ∈ Finset.Ico 59532 60556, upper q) = 13421 :=
    join (b := 60044) (by decide) (by decide) tile_116 tile_117

  have interval_0_59 : (∑ q ∈ Finset.Ico 60556 61580, upper q) = 12746 :=
    join (b := 61068) (by decide) (by decide) tile_118 tile_119

  have interval_0_60 : (∑ q ∈ Finset.Ico 61580 62604, upper q) = 12595 :=
    join (b := 62092) (by decide) (by decide) tile_120 tile_121

  have interval_0_61 : (∑ q ∈ Finset.Ico 62604 63628, upper q) = 12686 :=
    join (b := 63116) (by decide) (by decide) tile_122 tile_123

  have interval_0_62 : (∑ q ∈ Finset.Ico 63628 64652, upper q) = 11804 :=
    join (b := 64140) (by decide) (by decide) tile_124 tile_125

  have interval_0_63 : (∑ q ∈ Finset.Ico 64652 65536, upper q) = 9794 :=
    join (b := 65164) (by decide) (by decide) tile_126 tile_127

  have interval_1_0 : (∑ q ∈ Finset.Ico 140 2188, upper q) = 262696374 :=
    join (b := 1164) (by decide) (by decide) interval_0_0 interval_0_1

  have interval_1_1 : (∑ q ∈ Finset.Ico 2188 4236, upper q) = 10606822 :=
    join (b := 3212) (by decide) (by decide) interval_0_2 interval_0_3

  have interval_1_2 : (∑ q ∈ Finset.Ico 4236 6284, upper q) = 3432220 :=
    join (b := 5260) (by decide) (by decide) interval_0_4 interval_0_5

  have interval_1_3 : (∑ q ∈ Finset.Ico 6284 8332, upper q) = 1843858 :=
    join (b := 7308) (by decide) (by decide) interval_0_6 interval_0_7

  have interval_1_4 : (∑ q ∈ Finset.Ico 8332 10380, upper q) = 1083956 :=
    join (b := 9356) (by decide) (by decide) interval_0_8 interval_0_9

  have interval_1_5 : (∑ q ∈ Finset.Ico 10380 12428, upper q) = 779212 :=
    join (b := 11404) (by decide) (by decide) interval_0_10 interval_0_11

  have interval_1_6 : (∑ q ∈ Finset.Ico 12428 14476, upper q) = 515480 :=
    join (b := 13452) (by decide) (by decide) interval_0_12 interval_0_13

  have interval_1_7 : (∑ q ∈ Finset.Ico 14476 16524, upper q) = 408229 :=
    join (b := 15500) (by decide) (by decide) interval_0_14 interval_0_15

  have interval_1_8 : (∑ q ∈ Finset.Ico 16524 18572, upper q) = 342047 :=
    join (b := 17548) (by decide) (by decide) interval_0_16 interval_0_17

  have interval_1_9 : (∑ q ∈ Finset.Ico 18572 20620, upper q) = 250523 :=
    join (b := 19596) (by decide) (by decide) interval_0_18 interval_0_19

  have interval_1_10 : (∑ q ∈ Finset.Ico 20620 22668, upper q) = 216785 :=
    join (b := 21644) (by decide) (by decide) interval_0_20 interval_0_21

  have interval_1_11 : (∑ q ∈ Finset.Ico 22668 24716, upper q) = 167896 :=
    join (b := 23692) (by decide) (by decide) interval_0_22 interval_0_23

  have interval_1_12 : (∑ q ∈ Finset.Ico 24716 26764, upper q) = 145358 :=
    join (b := 25740) (by decide) (by decide) interval_0_24 interval_0_25

  have interval_1_13 : (∑ q ∈ Finset.Ico 26764 28812, upper q) = 132752 :=
    join (b := 27788) (by decide) (by decide) interval_0_26 interval_0_27

  have interval_1_14 : (∑ q ∈ Finset.Ico 28812 30860, upper q) = 109576 :=
    join (b := 29836) (by decide) (by decide) interval_0_28 interval_0_29

  have interval_1_15 : (∑ q ∈ Finset.Ico 30860 32908, upper q) = 95952 :=
    join (b := 31884) (by decide) (by decide) interval_0_30 interval_0_31

  have interval_1_16 : (∑ q ∈ Finset.Ico 32908 34956, upper q) = 76908 :=
    join (b := 33932) (by decide) (by decide) interval_0_32 interval_0_33

  have interval_1_17 : (∑ q ∈ Finset.Ico 34956 37004, upper q) = 80113 :=
    join (b := 35980) (by decide) (by decide) interval_0_34 interval_0_35

  have interval_1_18 : (∑ q ∈ Finset.Ico 37004 39052, upper q) = 66679 :=
    join (b := 38028) (by decide) (by decide) interval_0_36 interval_0_37

  have interval_1_19 : (∑ q ∈ Finset.Ico 39052 41100, upper q) = 58892 :=
    join (b := 40076) (by decide) (by decide) interval_0_38 interval_0_39

  have interval_1_20 : (∑ q ∈ Finset.Ico 41100 43148, upper q) = 57915 :=
    join (b := 42124) (by decide) (by decide) interval_0_40 interval_0_41

  have interval_1_21 : (∑ q ∈ Finset.Ico 43148 45196, upper q) = 51575 :=
    join (b := 44172) (by decide) (by decide) interval_0_42 interval_0_43

  have interval_1_22 : (∑ q ∈ Finset.Ico 45196 47244, upper q) = 41917 :=
    join (b := 46220) (by decide) (by decide) interval_0_44 interval_0_45

  have interval_1_23 : (∑ q ∈ Finset.Ico 47244 49292, upper q) = 44170 :=
    join (b := 48268) (by decide) (by decide) interval_0_46 interval_0_47

  have interval_1_24 : (∑ q ∈ Finset.Ico 49292 51340, upper q) = 40180 :=
    join (b := 50316) (by decide) (by decide) interval_0_48 interval_0_49

  have interval_1_25 : (∑ q ∈ Finset.Ico 51340 53388, upper q) = 33170 :=
    join (b := 52364) (by decide) (by decide) interval_0_50 interval_0_51

  have interval_1_26 : (∑ q ∈ Finset.Ico 53388 55436, upper q) = 34078 :=
    join (b := 54412) (by decide) (by decide) interval_0_52 interval_0_53

  have interval_1_27 : (∑ q ∈ Finset.Ico 55436 57484, upper q) = 31607 :=
    join (b := 56460) (by decide) (by decide) interval_0_54 interval_0_55

  have interval_1_28 : (∑ q ∈ Finset.Ico 57484 59532, upper q) = 28621 :=
    join (b := 58508) (by decide) (by decide) interval_0_56 interval_0_57

  have interval_1_29 : (∑ q ∈ Finset.Ico 59532 61580, upper q) = 26167 :=
    join (b := 60556) (by decide) (by decide) interval_0_58 interval_0_59

  have interval_1_30 : (∑ q ∈ Finset.Ico 61580 63628, upper q) = 25281 :=
    join (b := 62604) (by decide) (by decide) interval_0_60 interval_0_61

  have interval_1_31 : (∑ q ∈ Finset.Ico 63628 65536, upper q) = 21598 :=
    join (b := 64652) (by decide) (by decide) interval_0_62 interval_0_63

  have interval_2_0 : (∑ q ∈ Finset.Ico 140 4236, upper q) = 273303196 :=
    join (b := 2188) (by decide) (by decide) interval_1_0 interval_1_1

  have interval_2_1 : (∑ q ∈ Finset.Ico 4236 8332, upper q) = 5276078 :=
    join (b := 6284) (by decide) (by decide) interval_1_2 interval_1_3

  have interval_2_2 : (∑ q ∈ Finset.Ico 8332 12428, upper q) = 1863168 :=
    join (b := 10380) (by decide) (by decide) interval_1_4 interval_1_5

  have interval_2_3 : (∑ q ∈ Finset.Ico 12428 16524, upper q) = 923709 :=
    join (b := 14476) (by decide) (by decide) interval_1_6 interval_1_7

  have interval_2_4 : (∑ q ∈ Finset.Ico 16524 20620, upper q) = 592570 :=
    join (b := 18572) (by decide) (by decide) interval_1_8 interval_1_9

  have interval_2_5 : (∑ q ∈ Finset.Ico 20620 24716, upper q) = 384681 :=
    join (b := 22668) (by decide) (by decide) interval_1_10 interval_1_11

  have interval_2_6 : (∑ q ∈ Finset.Ico 24716 28812, upper q) = 278110 :=
    join (b := 26764) (by decide) (by decide) interval_1_12 interval_1_13

  have interval_2_7 : (∑ q ∈ Finset.Ico 28812 32908, upper q) = 205528 :=
    join (b := 30860) (by decide) (by decide) interval_1_14 interval_1_15

  have interval_2_8 : (∑ q ∈ Finset.Ico 32908 37004, upper q) = 157021 :=
    join (b := 34956) (by decide) (by decide) interval_1_16 interval_1_17

  have interval_2_9 : (∑ q ∈ Finset.Ico 37004 41100, upper q) = 125571 :=
    join (b := 39052) (by decide) (by decide) interval_1_18 interval_1_19

  have interval_2_10 : (∑ q ∈ Finset.Ico 41100 45196, upper q) = 109490 :=
    join (b := 43148) (by decide) (by decide) interval_1_20 interval_1_21

  have interval_2_11 : (∑ q ∈ Finset.Ico 45196 49292, upper q) = 86087 :=
    join (b := 47244) (by decide) (by decide) interval_1_22 interval_1_23

  have interval_2_12 : (∑ q ∈ Finset.Ico 49292 53388, upper q) = 73350 :=
    join (b := 51340) (by decide) (by decide) interval_1_24 interval_1_25

  have interval_2_13 : (∑ q ∈ Finset.Ico 53388 57484, upper q) = 65685 :=
    join (b := 55436) (by decide) (by decide) interval_1_26 interval_1_27

  have interval_2_14 : (∑ q ∈ Finset.Ico 57484 61580, upper q) = 54788 :=
    join (b := 59532) (by decide) (by decide) interval_1_28 interval_1_29

  have interval_2_15 : (∑ q ∈ Finset.Ico 61580 65536, upper q) = 46879 :=
    join (b := 63628) (by decide) (by decide) interval_1_30 interval_1_31

  have interval_3_0 : (∑ q ∈ Finset.Ico 140 8332, upper q) = 278579274 :=
    join (b := 4236) (by decide) (by decide) interval_2_0 interval_2_1

  have interval_3_1 : (∑ q ∈ Finset.Ico 8332 16524, upper q) = 2786877 :=
    join (b := 12428) (by decide) (by decide) interval_2_2 interval_2_3

  have interval_3_2 : (∑ q ∈ Finset.Ico 16524 24716, upper q) = 977251 :=
    join (b := 20620) (by decide) (by decide) interval_2_4 interval_2_5

  have interval_3_3 : (∑ q ∈ Finset.Ico 24716 32908, upper q) = 483638 :=
    join (b := 28812) (by decide) (by decide) interval_2_6 interval_2_7

  have interval_3_4 : (∑ q ∈ Finset.Ico 32908 41100, upper q) = 282592 :=
    join (b := 37004) (by decide) (by decide) interval_2_8 interval_2_9

  have interval_3_5 : (∑ q ∈ Finset.Ico 41100 49292, upper q) = 195577 :=
    join (b := 45196) (by decide) (by decide) interval_2_10 interval_2_11

  have interval_3_6 : (∑ q ∈ Finset.Ico 49292 57484, upper q) = 139035 :=
    join (b := 53388) (by decide) (by decide) interval_2_12 interval_2_13

  have interval_3_7 : (∑ q ∈ Finset.Ico 57484 65536, upper q) = 101667 :=
    join (b := 61580) (by decide) (by decide) interval_2_14 interval_2_15

  have interval_4_0 : (∑ q ∈ Finset.Ico 140 16524, upper q) = 281366151 :=
    join (b := 8332) (by decide) (by decide) interval_3_0 interval_3_1

  have interval_4_1 : (∑ q ∈ Finset.Ico 16524 32908, upper q) = 1460889 :=
    join (b := 24716) (by decide) (by decide) interval_3_2 interval_3_3

  have interval_4_2 : (∑ q ∈ Finset.Ico 32908 49292, upper q) = 478169 :=
    join (b := 41100) (by decide) (by decide) interval_3_4 interval_3_5

  have interval_4_3 : (∑ q ∈ Finset.Ico 49292 65536, upper q) = 240702 :=
    join (b := 57484) (by decide) (by decide) interval_3_6 interval_3_7

  have interval_5_0 : (∑ q ∈ Finset.Ico 140 32908, upper q) = 282827040 :=
    join (b := 16524) (by decide) (by decide) interval_4_0 interval_4_1

  have interval_5_1 : (∑ q ∈ Finset.Ico 32908 65536, upper q) = 718871 :=
    join (b := 49292) (by decide) (by decide) interval_4_2 interval_4_3

  have interval_6_0 : (∑ q ∈ Finset.Ico 140 65536, upper q) = 283545911 :=
    join (b := 32908) (by decide) (by decide) interval_5_0 interval_5_1
  have finish {omitted : List ℕ} {v : ℕ} (h : head omitted = v)
      (budget : v + 283545911 + credits ≤ 886000000) :
      total omitted + credits ≤ 886000000 := by
    have b := total_le omitted
    rw [h, interval_6_0] at b
    exact (Nat.add_le_add_right b credits).trans budget
  refine ⟨weight, ?_, ?_⟩
  · intro o q j hq hj a b c d e hs
    rw [← price_eq q j]
    exact rounded_bound hq hj (allowed_of_not_dvd a b c d e) hs
  change ∀ o ∈ ([[71],[79],[101],[109,131],[131,139]] : List (List ℕ)), total o + credits ≤ 886000000
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · exact finish (v := 409342001) (by dsimp only [head, weight, option, allowed, rounded, price]; decide +kernel) (by dsimp only [credits]; decide)
  · exact finish (v := 447470929) (by dsimp only [head, weight, option, allowed, rounded, price]; decide +kernel) (by dsimp only [credits]; decide)
  · exact finish (v := 509655993) (by dsimp only [head, weight, option, allowed, rounded, price]; decide +kernel) (by dsimp only [credits]; decide)
  · exact finish (v := 509104531) (by dsimp only [head, weight, option, allowed, rounded, price]; decide +kernel) (by dsimp only [credits]; decide)
  · exact finish (v := 497653244) (by dsimp only [head, weight, option, allowed, rounded, price]; decide +kernel) (by dsimp only [credits]; decide)

end OMA.DyadicSieveCertificate

/- The binary-17 reservation in desk note #368192, combined with the fixed-component
mass bound of PR #71834 and finite valuations at 13, 29, 37 and 61. -/

namespace OMA.NineDyadicSieve

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R2 (residual_class residual_exponent)


/-- Every listed omission set with an inadequate computed budget must include an exact square. -/
theorem forced_some {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (high : 24≤padicValNat 2 n)
    (simple : ∀p:ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    (three : n.factorization 3=5) (e29 : n.factorization 29=2) (e59 : n.factorization 59=2)
    (e61 : n.factorization 61=2) (no41 : n.factorization 41≠2)
    (mod8 : padicValNat 2 n % 8=4) (o : List ℕ)
    (om : o∈([[71],[79],[101],[109,131],[131,139]] : List (List ℕ))) : ∃ p∈o, n.factorization p=2 := by
  classical
  obtain ⟨weight, point, budget⟩ := OMA.DyadicSieveCertificate.dual
  by_contra! missing
  let R := n.primeFactors\({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)
  let T := R.filter (fun p => p≤65535)
  let Q := (range 65536).filter (fun p => 41≤p ∧ p≠59 ∧ p≠61 ∧ p.Prime)
  let price (q j : ℕ) : ℕ := (if 13∣1+q^j then 43857725 else 0)+(if 29∣1+q^j then 6608468 else 0)+
      (if 37∣1+q^j then 31210012 else 0)+(if 61∣1+q^j then 659908 else 0)
  have cert := budget o om
  have parent (p : ℕ) (hp : p∈T) : p∈n.primeFactors\insert 2 (insert 3 ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) := by
    have r : p∈R := (mem_filter.mp hp).1
    obtain ⟨pf,nc⟩ := mem_sdiff.mp r
    refine mem_sdiff.mpr ⟨pf,?_⟩
    exact fun hc => nc ((by decide : insert 2 (insert 3 ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) ⊆ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)) hc)
  have sub : T⊆Q := by
    intro p hp
    obtain ⟨r,lt⟩ := mem_filter.mp hp
    obtain ⟨pf,nc⟩ := mem_sdiff.mp (show p∈R from r)
    have no29 : p≠29 := by rintro rfl; exact nc (by decide)
    have no59 : p≠59 := by rintro rfl; exact nc (by decide)
    have no61 : p≠61 := by rintro rfl; exact nc (by decide)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      (residual_class (parent p hp)).resolve_left no29,no59,no61,Nat.prime_of_mem_primeFactors pf⟩
  have est (p : ℕ) (hp : p∈T) :
      (1:ℚ)/(p:ℚ)^n.factorization p ≤
        (((weight o p + price p (n.factorization p) : ℕ):ℚ)/10^12) := by
    have r : p∈R := (mem_filter.mp hp).1
    obtain ⟨no3,no5,no7,no19⟩ := OMA.NineSmallCapacities.spent hn three simple p r
    have no17 := OMA.NineDyadicCharges.spent17 hn mod8 simple p r
    have pp := (mem_filter.mp (sub hp)).2.2.2.2
    have ppos := pp.pos
    have cost := point o p (n.factorization p) (mem_filter.mp (sub hp)).2.1
      (residual_exponent simple (parent p hp)) no3 no5 no7 no17 no19
      (fun eq => ⟨fun id => no41 (id ▸ eq),fun m => missing p m eq⟩)
    have pw : 0<p^n.factorization p := pow_pos ppos _
    have lt := (Nat.div_lt_iff_lt_mul pw).mp (Nat.lt_succ_self ((10^12-1)/p^n.factorization p))
    have ceiling : 10^12 ≤ ((10^12-1) / p^n.factorization p + 1) * p^n.factorization p := by
      exact Nat.succ_le_of_lt lt
    have im := ceiling.trans (Nat.mul_le_mul_right _ cost)
    apply (div_le_div_iff₀ (by exact_mod_cast pw : (0:ℚ)<(p:ℚ)^n.factorization p)
      (by norm_num : (0:ℚ)<10^12)).mpr
    rw [one_mul]
    exact_mod_cast im
  have priceCap : (∑p∈T,price p (n.factorization p)) ≤ (43857725 + 2*6608468 + 31210012 + 659908 : ℕ) := by
    dsimp only [price]
    exact OMA.NineDyadicCharges.price_bound hn simple three e29 e61 T
      (fun _ h => (mem_filter.mp h).1) _ _ _ _
  have weightCap : (∑p∈T,weight o p) ≤ ∑p∈Q,weight o p :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  have finite : (∑p∈T,(weight o p + price p (n.factorization p))) ≤ 886000000 := by
    rw [Finset.sum_add_distrib]
    exact (Nat.add_le_add weightCap priceCap).trans cert
  have limit : (∑p∈T,(1:ℚ)/(p:ℚ)^n.factorization p) ≤ 886000000/(10:ℚ)^12 := by
    calc
      _ ≤ ∑p∈T,(((weight o p + price p (n.factorization p):ℕ):ℚ)/10^12) := Finset.sum_le_sum est
      _ = ((∑p∈T,(weight o p + price p (n.factorization p)):ℕ):ℚ)/10^12 := by
        rw [← Finset.sum_div,Nat.cast_sum]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast finite) (by positivity)
  have lower := OMA.NineMassCore.lower_finite hn high simple three e29 e59 e61
    (V:=65535) (by decide) (by decide)
  change _ ≤ ∑p∈T,(1:ℚ)/(p:ℚ)^n.factorization p at lower
  norm_num at lower limit
  linarith

/-- A single set of computed upper bounds yields three forced exact squares and the
disjunction among 109, 131, and 139. The latter involves the same binary branch. -/
theorem five_forced {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (high : 24≤padicValNat 2 n)
    (simple : ∀p:ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    (three : n.factorization 3=5) (e29 : n.factorization 29=2) (e59 : n.factorization 59=2)
    (e61 : n.factorization 61=2) (no41 : n.factorization 41≠2)
    (mod8 : padicValNat 2 n % 8=4)
    :
    n.factorization 71=2 ∧ n.factorization 79=2 ∧ n.factorization 101=2 ∧
      (n.factorization 131=2 ∨ (n.factorization 109=2 ∧ n.factorization 139=2)) := by
  have F := forced_some hn high simple three e29 e59 e61 no41 mod8
  have h71 := F [71] (by decide)
  have h79 := F [79] (by decide)
  have h101 := F [101] (by decide)
  have h109 := F [109,131] (by decide)
  have h139 := F [131,139] (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left] at *
  grind

end OMA.NineDyadicSieve

/- Forced children of the exact squares found in the binary-17 branch. -/

namespace OMA.NineDyadicChildren

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R2 (simple_value forced_shift no_double_charge residual_exponent)


/-- A fixed exponent class hits a prime whenever the base power completes the given period. -/
private theorem shift_hit {q e d j p : ℕ} (period : q^d%p=1) (hit : (1+q^j)%p=0)
    (cls : e%d=j) : p∣1+q^e := by
  have rep : e=d*(e/d)+j := by rw [← cls, Nat.add_comm]; exact (Nat.mod_add_div e d).symm
  have step : ((q^d)^(e/d))%p=1%p := by rw [Nat.pow_mod (q^d),period,one_pow]
  have eq : q^e%p=q^j%p := calc
    _ = ((q^d)^(e/d)*q^j)%p := by rw [← pow_mul,← pow_add,← rep]
    _ = _ := by rw [Nat.mul_mod,step,← Nat.mul_mod,one_mul]
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [Nat.add_mod,eq,← Nat.add_mod]
  exact hit

private theorem four_of_classes (e : ℕ) (he : 2≤e) (h2 : e%2≠1) (h4 : e%4≠2) :
    4≤e ∧ 4∣e := by omega

private theorem even_of_mod (e : ℕ) (he : e%2≠1) : Even e := even_iff_two_dvd.mpr (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem branches {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (simple : ∀p:ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    (h3 : n.factorization 3=5) (e29 : n.factorization 29=2) (rep1741 : 1741^2∣n)
    (mod8 : padicValNat 2 n % 8=4) (e71 : n.factorization 71=2)
    (e101 : n.factorization 101=2)
    (split : n.factorization 131=2 ∨ (n.factorization 109=2 ∧ n.factorization 139=2)) :
    5101^2∣n ∧ 421^3∣n ∧
      ((n.factorization 131=2 ∧ 8581^4∣n ∧ 4∣n.factorization 8581) ∨
       (n.factorization 109=2 ∧ n.factorization 139=2 ∧ 457^2∣n ∧ 9661^2∣n ∧
         Even (n.factorization 1741) ∧ Even (n.factorization 2521))) := by
  have membership (p : ℕ) (prime : p.Prime) (out : p∉({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)) (sq : p^2∣n) :
      p∈n.primeFactors\({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ) := Finset.mem_sdiff.mpr
      ⟨prime.mem_primeFactors ((dvd_pow_self p (by decide : (2:ℕ)≠0)).trans sq) hn.2.ne',out⟩
  have rep421 : 421^2∣n := forced_shift hn simple e29 (by norm_num) (by decide) (by decide) (by decide)
  have mem421 := membership 421 (by norm_num) (by decide) rep421
  have cap421 := OMA.NineDyadicCharges.spent17 hn mod8 simple 421 mem421
  have a421 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 421) hn.2.ne').mp rep421
  have ne421 : n.factorization 421≠2 := by
    intro eq
    rw [eq] at cap421
    exact cap421 (by decide)
  refine ⟨forced_shift hn simple e101 (by norm_num) (by decide) (by decide) (by decide),
    (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 421) hn.2.ne').mpr (by omega),?_⟩
  rcases split with e131 | ⟨e109,e139⟩
  · have child : 8581^2∣n := forced_shift hn simple e131 (by norm_num) (by decide) (by decide) (by decide)
    have pr : Nat.Prime 8581 := by norm_num
    have below := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp child
    have mem := membership 8581 pr (by decide) child
    have no7 := (OMA.NineSmallCapacities.spent hn h3 simple 8581 mem).2.2.1
    have no17 := OMA.NineDyadicCharges.spent17 hn mod8 simple 8581 mem
    have h2 : n.factorization 8581 % 2 ≠ 1 := fun h => no7
      (shift_hit (d:=2) (j:=1) (by decide) (by decide) h)
    have h4 : n.factorization 8581 % 4 ≠ 2 := fun h => no17
      (shift_hit (d:=4) (j:=2) (by decide) (by decide) h)
    obtain ⟨ge,dv⟩ := four_of_classes _ below h2 h4
    exact Or.inl ⟨e131,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr ge,dv⟩
  · have child457 : 457^2∣n := forced_shift hn simple e109 (by norm_num) (by decide) (by decide) (by decide)
    have child9661 : 9661^2∣n := forced_shift hn simple e139 (by norm_num) (by decide) (by decide) (by decide)
    have ch2521 : 2521^2∣n := forced_shift hn simple e71 (by norm_num) (by decide) (by decide) (by decide)
    have m109 : 109∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff,e109]; decide
    have charge109 : 13∣1+109^n.factorization 109 := by rw [e109]; decide
    have no13 (p : ℕ) (hp : p∈n.primeFactors) (ne : p≠109) : ¬13∣1+p^n.factorization p := by
      intro div
      exact ne (no_double_charge hn (by decide : Nat.Prime 13) (by decide)
        (simple_value simple (by decide : 13∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))) hp m109 div charge109)
    have even_of (p : ℕ) (hp : p∈n.primeFactors) (ne : p≠109)
        (period : p^2%13=1) (hit : (1+p^1)%13=0) : Even (n.factorization p) := by
      have forced : n.factorization p % 2 ≠ 1 := fun h => no13 p hp ne (shift_hit period hit h)
      exact even_of_mod _ forced
    exact Or.inr ⟨e109,e139,child457,child9661,
      even_of 1741 (mem_sdiff.mp (membership 1741 (by norm_num) (by decide) rep1741)).1
        (by decide) (by decide) (by decide),
      even_of 2521 (mem_sdiff.mp (membership 2521 (by norm_num) (by decide) ch2521)).1
        (by decide) (by decide) (by decide)⟩

end OMA.NineDyadicChildren


/- Every residual subset has unitary abundance strictly below two. -/

open Finset

namespace OMA.NineSubsetMass

theorem lt_twice {a : ℕ} {R T : Finset ℕ} {w : ℕ → ℕ}
    (positive : ∀ r ∈ R, 0 < w r) (sub : T ⊆ R)
    (balance : (2^a+1)*22884800775847936*(∏r∈R, (1+w r)) =
      (2*2^a)*11452652063214791*(∏r∈R,w r)) :
    (∏r∈T, (1+w r)) < 2*(∏r∈T,w r) := by
  have pos : 0 < ∏ r ∈ R, w r := Finset.prod_pos positive
  have coeff : (2^a)*11452652063214791 < (2^a+1)*22884800775847936 := by omega
  have total : (∏r∈R,(1+w r)) < 2*(∏r∈R,w r) := by
    by_contra! large
    have bad : (2*2^a)*11452652063214791*(∏r∈R,w r) <
        (2*2^a)*11452652063214791*(∏r∈R,w r) := calc
      _ = ((2^a)*11452652063214791)*(2*(∏r∈R,w r)) := by ring
      _ < ((2^a+1)*22884800775847936)*(2*(∏r∈R,w r)) :=
        Nat.mul_lt_mul_of_pos_right coeff (by omega)
      _ ≤ _ := (Nat.mul_le_mul_left _ large).trans_eq balance
    exact (lt_irrefl _ bad)
  have outside : (∏r∈R\T,w r) ≤ (∏r∈R\T,(1+w r)) :=
    Finset.prod_le_prod' fun r _ => by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=∏r∈R\T,w r)
  calc
    _ ≤ (∏r∈R\T,(1+w r))*(∏r∈T,(1+w r)) := Nat.mul_le_mul_right _ outside
    _ = _ := Finset.prod_sdiff (f:=fun r => 1+w r) sub
    _ < _ := total
    _ = _ := by rw [←Finset.prod_sdiff (f:=w) sub]; ring

theorem lt_scaled {a : ℕ} {R T : Finset ℕ} {w : ℕ → ℕ}
    (positive : ∀ r ∈ R, 0 < w r) (sub : T ⊆ R)
    (balance : (2^a+1)*22884800775847936*(∏r∈R, (1+w r)) =
      (2*2^a)*11452652063214791*(∏r∈R,w r)) :
    22884800775847936*(∏r∈T, (1+w r)) < (2*11452652063214791)*(∏r∈T,w r) := by
  have shiftPos : 0 < ∏ r ∈ R, (1+w r) := Finset.prod_pos fun r hr => by
    have := positive r hr
    omega
  have total : 22884800775847936*(∏r∈R,(1+w r)) <
      (2*11452652063214791)*(∏r∈R,w r) := by
    by_contra! large
    have bad : (2*2^a)*11452652063214791*(∏r∈R,w r) <
        (2*2^a)*11452652063214791*(∏r∈R,w r) := calc
      _ = (2^a)*((2*11452652063214791)*(∏r∈R,w r)) := by ring
      _ ≤ (2^a)*(22884800775847936*(∏r∈R,(1+w r))) := Nat.mul_le_mul_left _ large
      _ < (2^a+1)*(22884800775847936*(∏r∈R,(1+w r))) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := by rw [←Nat.mul_assoc,balance]
    exact lt_irrefl _ bad
  have outside : (∏r∈R\T,w r) ≤ (∏r∈R\T,(1+w r)) :=
    Finset.prod_le_prod' fun r _ => by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=∏r∈R\T,w r)
  calc
    _ = 22884800775847936*((∏r∈R\T,w r)*(∏r∈T,(1+w r))) := by ring
    _ ≤ 22884800775847936*((∏r∈R\T,(1+w r))*(∏r∈T,(1+w r))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ outside)
    _ = _ := by rw [Finset.prod_sdiff (f:=fun r => 1+w r) sub]
    _ < _ := total
    _ = _ := by rw [←Finset.prod_sdiff (f:=w) sub]; ring

end OMA.NineSubsetMass


/- A residual component of residue one modulo four must actually contribute to the unique odd exponent. -/

namespace OMA.NineOneDonor

theorem forced {R : Finset ℕ} {e : ℕ → ℕ} {p a : ℕ}
    (primes : ∀r∈R,r.Prime) (oddR : ∀r∈R,Odd r) (four : 4∣a)
    (balance : (2^a+1)*22884800775847936*(∏r∈R,(1+r^e r)) =
      (2*2^a)*11452652063214791*(∏r∈R,r^e r))
    (pr : p.Prime) (pm : p∈R) (pPos : 0<e p) (pOdd : Odd (e p))
    (res : p%15=7 ∨ p%15=13) (p5 : p%8=5) (unique : ∀r∈R,Odd (e r) → r=p) :
    ∃ r ∈ R, r≠p ∧ r%4=1 ∧ e r%4=2 ∧ p∣1+r^e r := by
  classical
  by_contra! missing
  let Q := R.filter (fun r => e r%4=2)
  let T := Q.filter (fun r => r%4=3)
  let W := R.filter (fun r => r%4=3)
  have qt : T⊆Q := Finset.filter_subset _ _
  have qr : Q⊆R := Finset.filter_subset _ _
  have tw : T⊆W := fun r hr => Finset.mem_filter.mpr
    ⟨qr (Finset.mem_filter.mp hr).1,(Finset.mem_filter.mp hr).2⟩
  have positive (r : ℕ) (rh : r∈R) : 0<r^e r := pow_pos (primes r rh).pos _
  have pp : 0<p^e p := positive p pm
  have inp := OMA.NineWitnessSupplier.five_mod_eight_full pr pm pPos res four balance p5 unique
  change p^e p ∣ ∏r∈Q,(1+r^e r) at inp
  rw [←Finset.prod_sdiff qt] at inp
  have co : (p^e p).Coprime (∏r∈Q\T,(1+r^e r)) := by
    apply Nat.Coprime.prod_right
    intro r hr
    obtain ⟨rq,rt⟩ := Finset.mem_sdiff.mp hr
    have rr := qr rq
    have m2 := (Finset.mem_filter.mp rq).2
    have r3 : r%4≠3 := fun h => rt (Finset.mem_filter.mpr ⟨rq,h⟩)
    have odd := Nat.odd_iff.mp (oddR r rr)
    have r1 : r%4=1 := by omega
    have rp : r≠p := by intro eq; subst r; have h := Nat.odd_iff.mp pOdd; omega
    exact ((Nat.Prime.coprime_iff_not_dvd pr).mpr (missing r rr rp r1 m2)).pow_left _
  have dvd := co.dvd_of_dvd_mul_left inp
  have lower := Nat.le_of_dvd (Finset.prod_pos (fun r (_ : r∈T) => by positivity)) dvd
  have mass := OMA.NineSubsetMass.lt_twice positive (qt.trans qr) balance
  have prodsub : (∏r∈T,r^e r) ≤ ∏r∈W,r^e r :=
    Nat.le_of_dvd (Finset.prod_pos (fun r hr => positive r (Finset.mem_filter.mp hr).1))
      (Finset.prod_dvd_prod_of_subset _ _ _ tw)
  have out := OMA.NineUniqueOutflow.unique primes four balance pm pOdd unique
  change 27301483*(∏r∈W,r^e r) ∣ 1+p^e p at out
  have outBound := Nat.le_of_dvd (by omega : 0<1+p^e p) out
  have wp : 0<(∏r∈W,r^e r) := Finset.prod_pos fun r hr => positive r (Finset.mem_filter.mp hr).1
  omega

end OMA.NineOneDonor


/- Quantitative contribution from the residual prime-power components of residue one modulo four. -/
namespace OMA.NineOneDonor

private theorem arithmetic {X U V Y : ℕ}
    (xp : 0<X) (vp : 0<V) (yp : 0<Y) (incoming : X∣U*V)
    (outgoing : 27301483*Y ≤ 1+X)
    (mass : 22884800775847936*V < (2*11452652063214791)*Y) :
    27277044 ≤ X.gcd U := by
  let G := X.gcd U
  have gp : 0<G := Nat.gcd_pos_of_pos_left _ xp
  have d1 := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr incoming
  have d2 : X ∣ G*V := d1.trans (mul_dvd_mul dvd_rfl (Nat.gcd_dvd_right X V))
  have low := Nat.le_of_dvd (Nat.mul_pos gp vp) d2
  have hi : 22884800775847936*(27301483*X) < G*(2*11452652063214791)*(1+X) := calc
    _ ≤ 22884800775847936*(27301483*(G*V)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ low)
    _ = (G*27301483)*(22884800775847936*V) := by ring
    _ < (G*27301483)*((2*11452652063214791)*Y) :=
      Nat.mul_lt_mul_of_pos_left mass (Nat.mul_pos gp (by decide))
    _ = G*(2*11452652063214791)*(27301483*Y) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ outgoing
  change 27277044≤G
  by_contra! bad
  have upper := hi.trans_le (Nat.mul_le_mul_right (1+X)
    (Nat.mul_le_mul_right (2*11452652063214791) (show G≤27277043 by omega)))
  omega

theorem amount {R : Finset ℕ} {e : ℕ → ℕ} {p a : ℕ}
    (primes : ∀r∈R,r.Prime) (oddR : ∀r∈R,Odd r) (four : 4∣a)
    (balance : (2^a+1)*22884800775847936*(∏r∈R,(1+r^e r)) =
      (2*2^a)*11452652063214791*(∏r∈R,r^e r))
    (pr : p.Prime) (pm : p∈R) (pPos : 0<e p) (pOdd : Odd (e p))
    (res : p%15=7 ∨ p%15=13) (p5 : p%8=5) (unique : ∀r∈R,Odd (e r) → r=p) :
    27277044 ≤ (p^e p).gcd (∏r∈R.filter (fun r => r%4=1 ∧ e r%4=2), (1+r^e r)) := by
  classical
  let Q := R.filter (fun r => e r%4=2)
  let U := R.filter (fun r => r%4=1 ∧ e r%4=2)
  let T := Q\U
  let W := R.filter (fun r => r%4=3)
  have uq : U⊆Q := fun r h => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.2⟩
  have qr : Q⊆R := Finset.filter_subset _ _
  have tr : T⊆R := fun _ h => qr (Finset.mem_sdiff.mp h).1
  have tw : T⊆W := by
    intro r hr
    obtain ⟨rq,ru⟩ := Finset.mem_sdiff.mp hr
    have rr := qr rq
    have m2 := (Finset.mem_filter.mp rq).2
    have no : r%4≠1 := fun h => ru (Finset.mem_filter.mpr ⟨rr,h,m2⟩)
    have odd := Nat.odd_iff.mp (oddR r rr)
    exact Finset.mem_filter.mpr ⟨rr,by omega⟩
  have pos (r : ℕ) (hr : r∈R) : 0<r^e r := pow_pos (primes r hr).pos _
  have inp := OMA.NineWitnessSupplier.five_mod_eight_full pr pm pPos res four balance p5 unique
  change p^e p ∣ ∏r∈Q,(1+r^e r) at inp
  rw [←Finset.prod_sdiff uq, Nat.mul_comm] at inp
  have out := OMA.NineUniqueOutflow.unique primes four balance pm pOdd unique
  change 27301483*(∏r∈W,r^e r) ∣ 1+p^e p at out
  have mag : (∏r∈T,r^e r) ≤ ∏r∈W,r^e r :=
    Nat.le_of_dvd (Finset.prod_pos (fun r h => pos r (Finset.mem_filter.mp h).1))
      (Finset.prod_dvd_prod_of_subset _ _ _ tw)
  apply arithmetic (Y:=∏r∈W,r^e r) (V:=∏r∈T,(1+r^e r)) (pos p pm)
    (Finset.prod_pos (fun r _ => by positivity))
    (Finset.prod_pos (fun r h => pos r (Finset.mem_filter.mp h).1))
    inp (Nat.le_of_dvd (by positivity) out)
  exact (OMA.NineSubsetMass.lt_scaled pos tr balance).trans_le (Nat.mul_le_mul_left _ mag)

end OMA.NineOneDonor


/- Quadratic reciprocity excludes reverse odd-exponent transfers from a prime
congruent to five modulo eight to an even-exponent supplier congruent to one
modulo four. -/

namespace OMA.NineOneWay

private theorem sign {p : ℕ} (hp : 2 < p) : (-1 : ZMod p) ≠ 1 := by
  intro h
  have z : (2 : ZMod p) = 0 := by linear_combination -h
  have d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
  have := Nat.le_of_dvd (by decide : 0<2) d
  omega

private theorem to_neg {r p e : ℕ} (h : p ∣ 1+r^e) : (r : ZMod p)^e=-1 := by
  rw [Nat.add_comm] at h
  have z : (r:ZMod p)^e+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr h
  exact eq_neg_of_add_eq_zero_left z

/-- Euler's criterion forces the supplier to be a quadratic nonresidue. -/
theorem nonsquare {p r f : ℕ} (hp : p.Prime) (p8 : p%8=5) (even : Even f)
    (hit : p ∣ 1+r^f) : @legendreSym p ⟨hp⟩ r = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have neg := to_neg hit
  obtain ⟨k,hk⟩ := even
  have nz : (r : ZMod p) ≠ 0 := by
    intro h
    by_cases zero : f=0
    · rw [zero,pow_zero] at neg
      exact sign (by omega) neg.symm
    · rw [h, zero_pow zero] at neg
      simp at neg
  apply (legendreSym.eq_neg_one_iff_not_one p (by exact_mod_cast nz)).mpr
  intro one
  have euler := legendreSym.eq_pow p (r:ℤ)
  rw [one] at euler
  push_cast at euler
  have odd : Odd (p/4) := ⟨p/8,by omega⟩
  have index : (p/2)*k=f*(p/4) := by
    have split : p/2 = 2*(p/4) := by omega
    rw [split,hk]
    ring
  apply sign (by omega : 2<p)
  calc
    (-1:ZMod p) = (-1)^(p/4) := odd.neg_one_pow.symm
    _ = ((r:ZMod p)^f)^(p/4) := by rw [neg]
    _ = ((r:ZMod p)^(p/2))^k := by rw [←pow_mul,←pow_mul,index]
    _ = 1 := by rw [←euler,one_pow]

theorem no_reverse {p r e f : ℕ} (hp : p.Prime) (hr : r.Prime)
    (p8 : p%8=5) (r4 : r%4=1) (odd : Odd e) (even : Even f)
    (hit : p ∣ 1+r^f) : ¬r ∣ 1+p^e := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  have nres := nonsquare hp p8 even hit
  rw [←legendreSym.quadratic_reciprocity_one_mod_four (p:=p) (q:=r)
      (by omega) (by omega)] at nres
  have euler := legendreSym.eq_pow r (p:ℤ)
  rw [nres] at euler
  push_cast at euler
  intro back
  have neg := to_neg back
  have er : Even (r/2) := ⟨r/4,by omega⟩
  apply sign (by have := hr.two_le; omega : 2<r)
  calc
    (-1:ZMod r) = (-1)^e := odd.neg_one_pow.symm
    _ = ((p:ZMod r)^(r/2))^e := by rw [←euler]
    _ = ((p:ZMod r)^e)^(r/2) := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ = 1 := by rw [neg,er.neg_one_pow]

end OMA.NineOneWay


/- Divisibility by the four prescribed primes and the residue modulo 120 impose
explicit lower bounds on a unique odd-exponent supplier in the nine-prime branch. -/

namespace OMA.NineSupplierBounds

private theorem root_minus_one {p m e : ℕ} [NeZero m] (odd : Odd e)
    (cop : m.totient.Coprime e) (div : m ∣ 1+p^e) : m ∣ p+1 := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at z
  have root : (-(p : ZMod m))^e = 1 := by rw [odd.neg_pow]; linear_combination -z
  obtain ⟨u, hu⟩ := (isUnit_pow_iff (show e ≠ 0 by obtain ⟨k,hk⟩ := odd; omega)).mp (show IsUnit ((-(p : ZMod m))^e) by
    rw [root]; exact isUnit_one)
  have cg : (Nat.card (ZMod m)ˣ).Coprime e := by
    rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have u1 : u = 1 := by
    apply (powCoprime cg).injective
    rw [powCoprime_one]
    apply Units.ext
    change (u : ZMod m)^e = 1
    rwa [hu]
  apply (ZMod.natCast_eq_zero_iff (p+1) m).mp
  push_cast
  have v : (-(p : ZMod m)) = 1 := by simpa [← hu] using congrArg Units.val u1
  linear_combination -v

private theorem parameter_residue {p Q t r v b : ℕ} (val : p+1=Q*t)
    (hp : p%120=r) (inv : (v*Q)%120=1) (out : v*(r+1)%120=b) : t%120=b := by
  calc
    _ = (v*(Q*t))%120 := by rw [←Nat.mul_assoc,Nat.mul_mod (v*Q),inv,one_mul,Nat.mod_mod]
    _ = (v*((p%120)+1))%120 := by
      rw [← val]
      exact (((Nat.mod_modEq p 120).add_right 1).mul_left v).symm
    _ = b := by rw [hp,out]

private theorem cube_progression {p : ℕ} (res : p%120=13) (supply : 27301483 ∣ 1+p^3) :
    ∃ j : ℕ, p=880693*(38+120*j)-1 := by
  have gcd : (880693:ℕ).totient.Coprime 3 := by
    rw [show (880693:ℕ)=11*(23*59^2) by decide,
      Nat.totient_mul (by decide : (11:ℕ).Coprime (23*59^2)),
      Nat.totient_mul (by decide : (23:ℕ).Coprime (59^2)),
      Nat.totient_prime (by decide : Nat.Prime 11), Nat.totient_prime (by decide : Nat.Prime 23),
      Nat.totient_prime_pow (by decide : Nat.Prime 59) (by decide : 0<2)]
    decide
  obtain ⟨t, ht⟩ := root_minus_one (p:=p) (by decide : Odd 3) gcd
    ((by decide : 880693 ∣ 27301483).trans supply)
  have tr := parameter_residue ht res (by decide : 37*880693%120=1)
    (by decide : 37*(13+1)%120=38)
  let j := t/120
  have eq : t=38+120*j := by simpa only [j, tr] using (Nat.mod_add_div t 120).symm
  exact ⟨j,by omega⟩

/-- The residual factor 31 restricts the progression for a cubic supplier. -/
theorem cube_lower {p : ℕ} (res : p%120=13) (supply : 27301483 ∣ 1+p^3) :
    1513030573 ≤ p := by
  obtain ⟨j,h⟩ := cube_progression res supply
  by_contra! lt
  have small : j<14 := by omega
  have rejected : ∀ i : Fin 14, ¬31 ∣ 1+(880693*(38+120*(i:ℕ))-1)^3 := by decide +kernel
  apply rejected ⟨j,small⟩
  simpa only [←h] using ((by decide : 31 ∣ 27301483).trans supply)

/-- The first integer candidate is composite, with divisor 457. -/
theorem cube_prime_lower {p : ℕ} (prime : p.Prime) (res : p%120=13)
    (supply : 27301483 ∣ 1+p^3) : 2252812693 ≤ p := by
  obtain ⟨j,h⟩ := cube_progression res supply
  by_contra! lt
  have small : j<21 := by omega
  have screened : ∀ i : Fin 21, let q := 880693*(38+120*(i:ℕ))-1
    31 ∣ 1+q^3 → 457 ∣ q := by decide +kernel
  have d : 457 ∣ p := by
    have f := screened ⟨j,small⟩
    dsimp only at f
    rw [←h] at f
    exact f ((by decide : 31 ∣ 27301483).trans supply)
  rcases (Nat.dvd_prime prime).mp d with hh|hh <;> omega

private theorem fifth_progression {p : ℕ} (res : p%120=37) (supply : 27301483 ∣ 1+p^5) :
    ∃ j : ℕ, p=80063*(106+120*j)-1 := by
  have gcd : (80063:ℕ).totient.Coprime 5 := by
    rw [show (80063:ℕ)=23*59^2 by decide,
      Nat.totient_mul (by decide : (23:ℕ).Coprime (59^2)), Nat.totient_prime (by decide : Nat.Prime 23),
      Nat.totient_prime_pow (by decide : Nat.Prime 59) (by decide : 0<2)]
    decide
  obtain ⟨t, ht⟩ := root_minus_one (p:=p) (by decide : Odd 5) gcd
    ((by decide : 80063 ∣ 27301483).trans supply)
  have tr := parameter_residue ht res (by decide : 47*80063%120=1)
    (by decide : 47*(37+1)%120=106)
  let j := t/120
  have eq : t=106+120*j := by simpa only [j, tr] using (Nat.mod_add_div t 120).symm
  exact ⟨j,by omega⟩

/-- The residual factors 11 and 31 restrict the progression for a quintic supplier. -/
theorem fifth_lower {p : ℕ} (res : p%120=37) (supply : 27301483 ∣ 1+p^5) :
    210245437 ≤ p := by
  obtain ⟨j,h⟩ := fifth_progression res supply
  by_contra! lt
  have small : j<21 := by omega
  have rejected : ∀ i : Fin 21, ¬341 ∣ 1+(80063*(106+120*(i:ℕ))-1)^5 := by decide +kernel
  apply rejected ⟨j,small⟩
  simpa only [←h] using ((by decide : 341 ∣ 27301483).trans supply)

/-- The first integer candidate is composite, with divisor 131. -/
theorem fifth_prime_lower {p : ℕ} (prime : p.Prime) (res : p%120=37)
    (supply : 27301483 ∣ 1+p^5) : 239068117 ≤ p := by
  obtain ⟨j,h⟩ := fifth_progression res supply
  by_contra! lt
  have small : j<24 := by omega
  have screened : ∀ i : Fin 24, let q := 80063*(106+120*(i:ℕ))-1
    341 ∣ 1+q^5 → 131 ∣ q := by decide +kernel
  have d : 131 ∣ p := by
    have f := screened ⟨j,small⟩
    dsimp only at f
    rw [←h] at f
    exact f ((by decide : 341 ∣ 27301483).trans supply)
  rcases (Nat.dvd_prime prime).mp d with hh|hh <;> omega

end OMA.NineSupplierBounds


/- Exact inert-prime valuations and their parity in the single odd-exponent branch. -/

open Finset

namespace OMA.NineUniqueInertParity

private theorem val_powers {r : ℕ} {R : Finset ℕ} {e : ℕ → ℕ}
    (primes : ∀ q ∈ R, q.Prime) (hr : r.Prime) :
    (∏q∈R,q^e q).factorization r = if r∈R then e r else 0 := by
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (primes q hq).ne_zero)]
  have off {q : ℕ} (hq : q ∈ R) (ne : q ≠ r) : (q^e q).factorization r = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hit => ne ((Nat.prime_dvd_prime_iff_eq hr
      (primes q hq)).mp (hr.dvd_of_dvd_pow hit)).symm
  by_cases mem : r∈R
  · rw [if_pos mem,Finset.sum_eq_single_of_mem r mem (fun q hq ne => off hq ne),
      Nat.factorization_pow_self hr]
  · rw [if_neg mem]
    exact sum_eq_zero fun q hq => off hq (fun h => mem (h ▸ hq))

private theorem coeff_val {r : ℕ} (hr : r.Prime) (m : r%4=3) :
    (11452652063214791:ℕ).factorization r =
      if r ∈ ({11,23,31} : Finset ℕ) then 1 else if r=59 then 2 else 0 := by
  let F : Finset ℕ := {11,13,17,23,29,31,37,59,61}
  let w := fun q : ℕ => if q=29 ∨ q=59 then 2 else 1
  have factors : (11452652063214791:ℕ) = ∏q∈F,q^w q := by decide
  have ps : ∀ q∈F,q.Prime := by
    intro q h
    simp only [F,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [factors,val_powers ps hr]
  simp only [F,w,mem_insert,mem_singleton]
  split_ifs <;> omega

theorem valuation {a p r : ℕ} {R : Finset ℕ} {e : ℕ → ℕ}
    (primes : ∀ q ∈ R,q.Prime) (ha : 4 ∣ a) (hm : p ∈ R)
    (only : ∀ q ∈ R, Odd (e q) → q=p)
    (balance : (2^a+1)*22884800775847936*(∏q∈R,(1+q^e q)) =
      (2*2^a)*11452652063214791*(∏q∈R,q^e q))
    (hr : r.Prime) (m : r%4=3) :
    (1+p^e p).factorization r = (11452652063214791:ℕ).factorization r +
      (if r∈R then e r else 0) := by
  have vm {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      (x*y).factorization r = x.factorization r + y.factorization r := by
    simp [Nat.factorization_mul hx hy]
  have block {q j : ℕ} (even : 2 ∣ j) : ¬r ∣ 1+q^j :=
    NineWitnessSupplier.no_power (d:=2) (t:=r/4) hr (by omega) (by decide) (by omega) even
  have noBinary : ¬r ∣ 2^a+1 := by
    simpa only [Nat.add_comm] using block (q:=2) (dvd_trans (by decide : 2 ∣ 4) ha)
  have noFixed := NineWitnessSupplier.not_fixed_of_residue hr (Or.inl m)
  have c2 := (Nat.coprime_primes hr Nat.prime_two).mpr (by omega : r ≠ 2)
  have noTwo := hr.coprime_iff_not_dvd.mp (c2.mul_right (c2.pow_right a))
  have s0 (q : ℕ) : 1+q^e q ≠ 0 := by omega
  have shifts : (∏q∈R,(1+q^e q)).factorization r = (1+p^e p).factorization r := by
    rw [Nat.factorization_prod_apply (fun q _ => s0 q)]
    exact sum_eq_single_of_mem p hm fun q hq ne => Nat.factorization_eq_zero_of_not_dvd
      (block ((even_iff_two_dvd).mp (Nat.not_odd_iff_even.mp (fun h => ne (only q hq h)))))
  have sn : (∏q∈R,(1+q^e q)) ≠ 0 := prod_ne_zero_iff.mpr fun q _ => s0 q
  have pn : (∏q∈R,q^e q) ≠ 0 := prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (primes q hq).ne_zero
  calc
    _ = ((2^a+1)*22884800775847936*(∏q∈R,(1+q^e q))).factorization r := by
      rw [vm (by positivity) sn,vm (by positivity) (by decide),
        Nat.factorization_eq_zero_of_not_dvd noBinary,Nat.factorization_eq_zero_of_not_dvd noFixed,shifts]
      omega
    _ = ((2*2^a)*11452652063214791*(∏q∈R,q^e q)).factorization r := by rw [balance]
    _ = _ := by
      rw [vm (by positivity) pn,vm (by positivity) (by decide),
        Nat.factorization_eq_zero_of_not_dvd noTwo,val_powers primes hr,zero_add]

theorem parity {a p r : ℕ} {R : Finset ℕ} {e : ℕ → ℕ}
    (primes : ∀ q ∈ R,q.Prime) (ha : 4 ∣ a) (hm : p ∈ R)
    (only : ∀ q ∈ R, Odd (e q) → q=p)
    (balance : (2^a+1)*22884800775847936*(∏q∈R,(1+q^e q)) =
      (2*2^a)*11452652063214791*(∏q∈R,q^e q))
    (p8 : p%8=5) (hr : r.Prime) (m : r%4=3) :
    Odd ((1+p^e p).factorization r) ↔ r ∈ ({11,23,31} : Finset ℕ) := by
  have ev : Even (if r∈R then e r else 0) := by
    split
    · rename_i h
      exact Nat.not_odd_iff_even.mp fun odd => (show r ≠ p by omega) (only r h odd)
    · exact ⟨0,rfl⟩
  obtain ⟨k,hk⟩ := ev
  rw [valuation primes ha hm only balance hr m,coeff_val hr m,hk,Nat.odd_iff]
  by_cases mem : r ∈ ({11,23,31} : Finset ℕ)
  · simp only [mem,if_true,iff_true]
    omega
  · simp only [mem,if_false,iff_false]
    split <;> omega

end OMA.NineUniqueInertParity


/- An odd exponent whose shifted power has prescribed valuation parities
must share a three-modulo-four prime divisor with the base plus one. -/

open Finset

namespace OMA.NineUniqueGCD

theorem odd_prime_in_shift {p : ℕ} (p8 : p%8=5) :
    ∃ r ∈ (p+1).primeFactors, r%4=3 ∧ Odd ((p+1).factorization r) := by
  by_contra! none
  have represent := (Nat.eq_sq_add_sq_iff (n:=p+1)).mpr (by
    intro r hr r4
    have h := none r hr r4
    rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hr)] at h
    exact Nat.not_odd_iff_even.mp h)
  obtain ⟨x,y,eq⟩ := represent
  have pc : (p:ZMod 8)=5 := by simpa using congrArg (fun k : ℕ => (k:ZMod 8)) p8
  have eq8 : (p:ZMod 8)+1 = (x:ZMod 8)^2+(y:ZMod 8)^2 := by exact_mod_cast congrArg (fun k : ℕ => (k:ZMod 8)) eq
  rw [pc] at eq8
  exact (by decide +kernel : ∀ u v : ZMod 8, u^2+v^2≠6) x y eq8.symm

theorem common {p e : ℕ} (p8 : p%8=5) (odd : Odd e)
    (parity : ∀ r : ℕ, r.Prime → r%4=3 →
      (Odd ((1+p^e).factorization r) ↔ r∈({11,23,31}:Finset ℕ)))
    (avoids : ∀ r∈({11,23,31}:Finset ℕ), ¬r∣p+1) :
    ∃ r : ℕ, r.Prime ∧ r%4=3 ∧ Odd ((p+1).factorization r) ∧
      r∣p+1 ∧ r∣e ∧ Odd (e.factorization r) := by
  obtain ⟨r,hr,r4,base⟩ := odd_prime_in_shift p8
  have prime := Nat.prime_of_mem_primeFactors hr
  have div := Nat.dvd_of_mem_primeFactors hr
  have out : r∉({11,23,31}:Finset ℕ) := fun h => avoids r h div
  have upp := Nat.not_odd_iff_even.mp (fun h => out ((parity r prime r4).mp h))
  have : Fact r.Prime := ⟨prime⟩
  have prod := padicValNat.pow_add_pow (x:=p) (y:=1) (n:=e)
    (Nat.odd_iff.mpr (by omega : r%2=1)) div
    (fun h => prime.not_dvd_one ((Nat.dvd_add_right h).mp div)) odd
  rw [one_pow] at prod
  have ve : Odd (e.factorization r) := by
    rw [Nat.factorization_def _ prime]
    rw [Nat.add_comm 1,Nat.factorization_def _ prime,prod] at upp
    rw [Nat.factorization_def _ prime] at base
    exact Nat.odd_iff.mpr (by
      have b := Nat.odd_iff.mp base
      have u := Nat.even_iff.mp upp
      omega)
  refine ⟨r,prime,r4,base,div,?_,ve⟩
  exact (prime.dvd_iff_one_le_factorization odd.pos.ne').mpr ve.pos

end OMA.NineUniqueGCD


/- Inert-prime valuations restrict which sinks occur in the linear
factor of a cubic or quintic shift of the unique supplier. -/

namespace OMA.NineCyclotomic

private theorem restrict_parity {p e : ℕ} (pe : e.Prime) (odd : Odd e) (out : ¬e∣p+1)
    (parity : ∀ r : ℕ, r.Prime → r%4=3 →
      (Odd ((1+p^e).factorization r) ↔ r∈({11,23,31}:Finset ℕ))) (r : ℕ)
    (pr : r.Prime) (cls : r%4=3) :
    Odd ((p+1).factorization r) ↔ r∈({11,23,31}:Finset ℕ) ∧ r∣p+1 := by
  by_cases div : r∣p+1
  · have : Fact r.Prime := ⟨pr⟩
    have nd : ¬r∣p := fun h => pr.not_dvd_one (by simpa using Nat.dvd_sub div h)
    have ne : ¬r∣e := fun h => out (((Nat.prime_dvd_prime_iff_eq pr pe).mp h) ▸ div)
    have nz := Nat.factorization_eq_zero_of_not_dvd ne
    rw [Nat.factorization_def e pr] at nz
    have lte := padicValNat.pow_add_pow (p:=r) (x:=p) (y:=1) (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three cls)) div nd odd
    have val : (1+p^e).factorization r=(p+1).factorization r := by
      simpa only [Nat.factorization_def _ pr, one_pow, nz, add_zero, Nat.add_comm 1] using lte
    simpa only [val, div, and_true] using parity r pr cls
  · simp [Nat.factorization_eq_zero_of_not_dvd div, div]

private theorem impossible_pair {N u v : ℕ} (res : N%8=6) (pc : (6*(u*v))%8=6)
    (up : u.Prime) (vp : v.Prime) (ne : u≠v)
    (only : ∀ r : ℕ, r.Prime → r%4=3 →
      (Odd (N.factorization r) ↔ (r=u ∨ r=v))) : False := by
  have Npos : N ≠ 0 := by omega
  obtain ⟨a,b,equ⟩ := (Nat.eq_sq_add_sq_iff (n:=N*(u*v))).mpr (by
    intro r mem cls
    have pr := Nat.prime_of_mem_primeFactors mem
    rw [←Nat.factorization_def _ pr, Nat.factorization_mul Npos (Nat.mul_ne_zero up.ne_zero vp.ne_zero),
      Nat.factorization_mul up.ne_zero vp.ne_zero]
    simp only [Finsupp.add_apply]
    by_cases left : r=u
    · subst r
      have x := (only u up cls).mpr (Or.inl rfl)
      rw [up.factorization_self, Nat.factorization_eq_zero_of_not_dvd (fun h =>
        ne ((Nat.prime_dvd_prime_iff_eq up vp).mp h)), add_zero]
      exact Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr x)
    by_cases right : r=v
    · subst r
      have x := (only v vp cls).mpr (Or.inr rfl)
      rw [vp.factorization_self, Nat.factorization_eq_zero_of_not_dvd (fun h =>
        ne ((Nat.prime_dvd_prime_iff_eq vp up).mp h).symm), zero_add]
      exact Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr x)
    have x := mt (only r pr cls).mp (not_or.mpr ⟨left,right⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd (fun h => left ((Nat.prime_dvd_prime_iff_eq pr up).mp h)),
      Nat.factorization_eq_zero_of_not_dvd (fun h => right ((Nat.prime_dvd_prime_iff_eq pr vp).mp h))]
    simpa using Nat.not_odd_iff_even.mp x)
  have rem : (N*(u*v))%8=6 :=
    ((show N ≡ 6 [MOD 8] from res).mul_right (u*v)).trans (show 6*(u*v) ≡ 6 [MOD 8] from pc)
  have eq : ((N*(u*v):ℕ):ZMod 8)=6 :=
    (ZMod.natCast_eq_natCast_iff' _ 6 8).mpr rem
  rw [equ] at eq
  push_cast at eq
  exact (by decide : ∀ x y : ZMod 8, x^2+y^2≠6) a b eq

private theorem transferred {p r e : ℕ} (h : r∣1+p^e)
    (test : ∀ x : ZMod r, 1+x^e=0 → x+1=0) : r∣p+1 := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at z
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa using test p z

set_option maxHeartbeats 600000 in
/-- In the cubic case all four prescribed prime powers must divide the linear factor. -/
theorem cubic {p : ℕ} (res : p%120=13) (supply : 27301483 ∣ 1+p^3)
    (parity : ∀ r : ℕ, r.Prime → r%4=3 →
      (Odd ((1+p^3).factorization r) ↔ r∈({11,23,31}:Finset ℕ))) :
    27301483 ∣ p+1 := by
  have r11 := transferred (p:=p) ((by decide : 11∣27301483).trans supply) (by decide +kernel)
  have r23 := transferred (p:=p) ((by decide : 23∣27301483).trans supply) (by decide +kernel)
  have r31 : 31∣p+1 := by
    by_contra missing
    apply impossible_pair (u:=11) (v:=23) (N:=p+1) (by omega) (by decide) (by decide) (by decide) (by decide)
    intro r pr cls
    rw [restrict_parity (by decide : Nat.Prime 3) (by decide) (by omega) parity r pr cls]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    grind
  have r59 := transferred (p:=p) ((by decide : 59∣27301483).trans supply) (by decide +kernel)
  have nz : ¬59∣p := fun h => (by decide : ¬59∣1) (by simpa using Nat.dvd_sub r59 h)
  have : Fact (Nat.Prime 59) := ⟨by decide⟩
  have v59 := padicValNat.pow_add_pow (p:=59) (x:=p) (y:=1) (by decide : Odd 59) r59 nz (by decide : Odd 3)
  have exp : (1+p^3).factorization 59 = (p+1).factorization 59 := by
    simpa only [Nat.factorization_def _ (by decide : Nat.Prime 59), one_pow,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬59∣3), add_zero, Nat.add_comm 1] using v59
  have pr : Nat.Prime 59 := by decide
  have hi : 2 ≤ (1+p^3).factorization 59 :=
    (pr.pow_dvd_iff_le_factorization (show 1+p^3≠0 by omega)).mp ((by decide : 59^2∣27301483).trans supply)
  rw [exp] at hi
  have r2 : 59^2 ∣ p+1 := (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr hi
  exact (by decide : (11*23*31).Coprime (59^2)).mul_dvd_of_dvd_of_dvd
    ((by decide : (11*23).Coprime 31).mul_dvd_of_dvd_of_dvd
      ((by decide : (11:ℕ).Coprime 23).mul_dvd_of_dvd_of_dvd r11 r23) r31) r2

/-- In the quintic case 11 and 31 occur together in the linear factor or together outside it. -/
theorem quintic {p : ℕ} (res : p%120=37) (supply : 27301483 ∣ 1+p^5)
    (parity : ∀ r : ℕ, r.Prime → r%4=3 →
      (Odd ((1+p^5).factorization r) ↔ r∈({11,23,31}:Finset ℕ))) :
    11∣p+1 ↔ 31∣p+1 := by
  have r23 := transferred (p:=p) ((by decide : 23∣27301483).trans supply) (by decide +kernel)
  have vals := restrict_parity (p:=p) (by decide : Nat.Prime 5) (by decide) (by omega) parity
  constructor
  · intro yes
    by_contra no
    apply impossible_pair (u:=11) (v:=23) (N:=p+1) (by omega) (by decide) (by decide) (by decide) (by decide)
    intro r pr cls
    rw [vals r pr cls]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    grind
  · intro yes
    by_contra no
    apply impossible_pair (u:=23) (v:=31) (N:=p+1) (by omega) (by decide) (by decide) (by decide) (by decide)
    intro r pr cls
    rw [vals r pr cls]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    grind

end OMA.NineCyclotomic


/- Cubic, quintic and common-prime restrictions for the actual unique residual
donor in the nine-simple-prime branch. -/

namespace OMA.NineCyclotomicFamily

private theorem cubic_floor {p : ℕ} (res : p%120=13) (dv : 27301483∣p+1) :
    2675545333 ≤ p := by
  obtain ⟨t,h⟩ := dv
  have tr : t%120=98 := calc
    _ = (67*(27301483*t))%120 := by
      rw [←Nat.mul_assoc,Nat.mul_mod (67*27301483), show (67*27301483)%120=1 by decide,one_mul,Nat.mod_mod]
    _ = (67*((p%120)+1))%120 := by
      rw [←h]
      exact (((Nat.mod_modEq p 120).add_right 1).mul_left 67).symm
    _ = 98 := by rw [res]
  omega

/-- The unique-donor conditions imply these restrictions using the full unitary
balance, with no additional assumptions on the factorization of the shift. -/
theorem unique {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 24≤padicValNat 2 n)
    (h3 : n.factorization 3=5) (four : 4 ∣ padicValNat 2 n)
    (simple : ∀ r : ℕ, (r.Prime ∧ 5≤r ∧ n.factorization r=1) ↔
      r∈({5,7,11,13,17,19,23,31,37}:Finset ℕ))
    (h29 : n.factorization 29=2) (h59 : n.factorization 59=2) (h61 : n.factorization 61=2) :
    let R := n.primeFactors \ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61}:Finset ℕ)
    let e := fun r : ℕ => n.factorization r
    ∀ p∈R, Odd (e p) → (∀ r∈R, Odd (e r) → r=p) →
      (∀ r : ℕ, r.Prime → r%4=3 →
        (Odd ((1+p^e p).factorization r) ↔ r∈({11,23,31}:Finset ℕ))) ∧
      (e p=3 → 27301483∣p+1 ∧ 2675545333≤p) ∧
      (e p=5 → (11∣p+1 ↔ 31∣p+1)) ∧
      ((∀ r∈({11,23,31}:Finset ℕ), ¬r∣p+1) →
        ∃ r : ℕ, r.Prime ∧ r%4=3 ∧ Odd ((p+1).factorization r) ∧
          r∣p+1 ∧ r∣e p ∧ Odd ((e p).factorization r)) := by
  intro R e p mem odd only
  obtain ⟨q,qm,_,_,_,qo,_,split⟩ := NineResidue.unique_split hn ha h3 four simple h29 h59 h61
  have hqp : q=p := only q qm qo
  subst q
  rcases split with ⟨r,rm,ne,ro⟩ | ⟨_,p8,shape,_,_⟩
  · exact (ne (only r rm ro)).elim
  have bal := NineFixedLedger.balance hn ha h3 simple h29 h59 h61
  have pr : ∀ q∈R, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
  have parity (r : ℕ) (hp : r.Prime) (h4 : r%4=3) :
      Odd ((1+p^e p).factorization r) ↔ r∈({11,23,31}:Finset ℕ) :=
    NineUniqueInertParity.parity pr four mem only bal p8 hp h4
  have out := NineUniqueOutflow.unique pr four bal mem odd only
  have supply : 27301483 ∣ 1+p^e p := (dvd_mul_right _ _).trans out
  refine ⟨parity,?_,?_,NineUniqueGCD.common p8 odd parity⟩
  · intro cube
    change (p%120=37 ∧ e p%4=1) ∨ (p%120=13 ∧ e p%4=3) at shape
    have mod13 : p%120=13 := by rcases shape with h|h <;> omega
    have dv := NineCyclotomic.cubic mod13 (cube ▸ supply) (cube ▸ parity)
    exact ⟨dv,cubic_floor mod13 dv⟩
  · intro fifth
    change (p%120=37 ∧ e p%4=1) ∨ (p%120=13 ∧ e p%4=3) at shape
    have mod37 : p%120=37 := by rcases shape with h|h <;> omega
    exact NineCyclotomic.quintic mod37 (fifth ▸ supply) (fifth ▸ parity)

end OMA.NineCyclotomicFamily


section
/- Summing activated source and target credits over a finite support. -/
namespace OMA.NineSignedEdges

theorem directed (R : Finset ℕ) (e : ℕ → ℕ) (D : Finset (ℕ × ℕ × ℕ))
    (weight : (ℕ × ℕ × ℕ) → ℕ)
    (child : ∀ d ∈ D, d.1 ∈ R → e d.1 = d.2.1 → d.2.2 ∈ R) :
    (∑ p ∈ R, ∑ d ∈ D, if p=d.1 ∧ e p=d.2.1 then weight d else 0) ≤
    (∑ p ∈ R, ∑ d ∈ D, if p=d.2.2 then weight d else 0) := by
  calc
    _ = ∑ d ∈ D, ∑ p ∈ R, if p=d.1 ∧ e p=d.2.1 then weight d else 0 := Finset.sum_comm
    _ ≤ ∑ d ∈ D, ∑ p ∈ R, if p=d.2.2 then weight d else 0 := by
      apply Finset.sum_le_sum
      intro d hd
      by_cases act : d.1 ∈ R ∧ e d.1=d.2.1
      · calc
          _ ≤ ∑ p ∈ R, if p=d.1 then weight d else 0 := by
            apply Finset.sum_le_sum
            intro p _
            split_ifs <;> omega
          _ = weight d := by simp [act.1]
          _ = _ := by simp [child d hd act.1 act.2]
      · calc
          _ = 0 := Finset.sum_eq_zero (fun p hp => if_neg (by
            rintro ⟨rfl,h⟩
            exact act ⟨hp,h⟩))
          _ ≤ _ := Nat.zero_le _
    _ = _ := Finset.sum_comm

theorem forced (R F : Finset ℕ) (credit : ℕ → ℕ) (sub : F ⊆ R) :
    (∑ p ∈ R, ∑ f ∈ F, if p=f then credit f else 0) = ∑ f ∈ F, credit f := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun f hf => by simp [sub hf])

theorem forced_if (R F : Finset ℕ) (credit : ℕ → ℕ) (sub : F ⊆ R) :
    (∑ p ∈ R, if p∈F then credit p else 0) = ∑ f ∈ F, credit f := by
  rw [←Finset.sum_filter]
  have eq : R.filter (fun p => p∈F) = F := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hp => ⟨sub hp,hp⟩⟩
  rw [eq]

end OMA.NineSignedEdges
end

section
/- Finite support and flow inequalities for the dyadic prices. -/

namespace OMA.Nine100Support
open Finset

theorem lookup_zero {K : Type} [BEq K] [LawfulBEq K] [DecidableEq K] {t : List (K × ℕ)} {k : K}
    (h : k ∉ (t.map Prod.fst).toFinset) : (t.lookup k).getD 0 = 0 := by
  induction t with
  | nil => rfl
  | cons pair l ih =>
    obtain ⟨a,b⟩ := pair
    simp at h
    have hz := ih (by simpa using h.2)
    have hb : (k == a) = false := by simpa using h.1
    simpa [List.lookup,hb] using hz

theorem flow (R : Finset ℕ) (e : ℕ→ℕ) (D : Finset (ℕ × ℕ × ℕ)) (weight : (ℕ × ℕ × ℕ)→ℕ)
    (inc : ℕ→ℕ) (out : ℕ→ℕ→ℕ) (credit : ℕ→ℕ)
    (child : ∀d∈D, d.1∈R → e d.1=d.2.1 → d.2.2∈R)
    (outs : ∀p j, out p j ≤ ∑d∈D, if p=d.1 ∧ j=d.2.1 then weight d else 0)
    (ins : ∀p, (∑d∈D, if p=d.2.2 then weight d else 0)+credit p≤ inc p) :
    (∑p∈R,out p (e p)) + (∑p∈R,credit p) ≤ ∑p∈R,inc p := by
  calc
    _ ≤ (∑p∈R, ∑d∈D, if p=d.1 ∧ e p=d.2.1 then weight d else 0) + ∑p∈R,credit p :=
      Nat.add_le_add_right (sum_le_sum fun p _ => outs p (e p)) _
    _ ≤ (∑p∈R, ∑d∈D, if p=d.2.2 then weight d else 0) + ∑p∈R,credit p :=
      Nat.add_le_add_right (OMA.NineSignedEdges.directed R e D weight child) _
    _ ≤ _ := by rw [←sum_add_distrib]; exact sum_le_sum fun p _ => ins p

theorem slack_sum (R : Finset ℕ) (ts : List (ℕ×ℕ)) (limit : ℕ)
    (ht : (∑p∈(ts.map Prod.fst).toFinset, (ts.lookup p).getD 0)≤limit) :
    (∑p∈R,(ts.lookup p).getD 0)≤limit := by
  let S := (ts.map Prod.fst).toFinset
  let f := fun p => (ts.lookup p).getD 0
  change (∑p∈R,f p)≤limit
  calc
    _ = ∑p∈R.filter (fun p => p∈S),f p := by
      rw [sum_filter]; apply sum_congr rfl; intro p _; split
      · rfl
      · exact lookup_zero (by assumption)
    _ ≤ ∑p∈S,f p := sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := ht

end OMA.Nine100Support
end

section
/- Adding the local certificate inequalities under a weighted global budget. -/

namespace OMA.Nine100Generic

theorem bound (R : Finset ℕ) (e : ℕ → ℕ) (inc : ℕ → ℕ) (out : ℕ → ℕ → ℕ) (slack credit bonus : ℕ → ℕ)
    (pos : ∀ p ∈ R, 0 < p)
    (budget : R.card * 1452807 ≤ 93120605 + (∑ p ∈ R, credit p) + (∑ p ∈ R, bonus p))
    (cap13 : (∑ p ∈ R, if 13 ∣ 1+p^e p then 1 else 0) ≤ 1)
    (cap37 : (∑ p ∈ R, if 37 ∣ 1+p^e p then 1 else 0) ≤ 1)
    (flow : (∑ p ∈ R, out p (e p)) + (∑ p ∈ R, credit p) ≤ ∑ p ∈ R, inc p)
    (sl : (∑ p ∈ R, slack p) ≤ 754733099)
    (point : ∀ p ∈ R, 10^12 + (inc p + bonus p) * p^e p ≤
      (1452807 + 42404919 * (if 13 ∣ 1+p^e p then 1 else 0) +
       4766060 * (if 37 ∣ 1+p^e p then 1 else 0) + out p (e p) + slack p) * p^e p) :
    (∑ p ∈ R, (1 : ℚ) / (p : ℚ)^e p) ≤ 895024683 / 10^12 := by
  let adj (p : ℕ) := inc p + bonus p
  let b (r p : ℕ) : ℕ := if r ∣ 1 + p ^ e p then 1 else 0
  let w (p : ℕ) : ℕ := 1452807 + 42404919 * b 13 p + 4766060 * b 37 p +
    out p (e p) + slack p
  have localBound (p : ℕ) (hp : p ∈ R) :
      (10^12 : ℚ) * (1 / (p : ℚ)^e p) + (adj p : ℚ) ≤ w p := by
    have realBound : (10^12 : ℚ) + (adj p : ℚ) * (p : ℚ)^e p ≤
        (w p : ℚ) * (p : ℚ)^e p := by exact_mod_cast point p hp
    have pp : 0 < (p : ℚ) ^ e p := pow_pos (by exact_mod_cast pos p hp) _
    apply (le_of_mul_le_mul_right · pp)
    rw [add_mul, mul_assoc, one_div_mul_cancel (ne_of_gt pp), mul_one]
    exact realBound
  have sumBound := Finset.sum_le_sum localBound
  rw [Finset.sum_add_distrib, ←Finset.mul_sum] at sumBound
  have weightSum : (∑ p ∈ R, w p) = R.card * 1452807 +
      42404919 * (∑ p ∈ R, b 13 p) + 4766060 * (∑ p ∈ R, b 37 p) +
      (∑ p ∈ R, out p (e p)) + ∑ p ∈ R, slack p := by
    simp only [w, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.mul_sum]
  have extra : (∑ p ∈ R, adj p) = (∑ p ∈ R, inc p) + (∑ p ∈ R, bonus p) := by
    simp only [adj,Finset.sum_add_distrib]
  have simpl : (∑ p ∈ R, w p) ≤ (∑ p ∈ R, adj p) + 895024683 := by
    change (∑ p ∈ R, b 13 p) ≤ 1 at cap13
    change (∑ p ∈ R, b 37 p) ≤ 1 at cap37
    omega
  have finalWeight : (∑ p ∈ R, (w p : ℚ)) ≤ (∑ p ∈ R, (adj p : ℚ)) + 895024683 := by
    exact_mod_cast simpl
  have total : (10^12 : ℚ) * (∑ p ∈ R, (1 : ℚ)/(p:ℚ)^e p) ≤ 895024683 := by
    linarith only [sumBound,finalWeight]
  linarith only [total]


end OMA.Nine100Generic
end

section
/- Pointwise estimates for the dyadic budget follow from finite checks on
the concrete price tables and elementary bounds on prime powers. -/

open Finset

namespace OMA.NinePointsLegal

theorem point (inPrice : ℕ→ℕ) (outPrice : ℕ→ℕ→ℕ) (slack : ℕ→ℕ)
    (inKeys : Finset ℕ) (zero : ∀p, p∉inKeys → inPrice p=0) :
    let price := fun p e : ℕ => 1452807 + 42404919*(if 13∣1+p^e then 1 else 0) +
      4766060*(if 37∣1+p^e then 1 else 0) + outPrice p e + slack p
    let fit := fun p e : ℕ => decide ((p=41→e≠2) → ¬3∣1+p^e → ¬5∣1+p^e →
      ¬7∣1+p^e → ¬17∣1+p^e → 10^12+inPrice p*p^e ≤ price p e*p^e)
    let checkBase := fun p : ℕ =>
      if 41≤p ∧ p≠59 ∧ p≠61 ∧ p.gcd 6469693230=1 then [2,3,4,5,6,7].all (fit p) else true
    let exc : Finset ℕ := {1289,1741,1861,1889,2141,2521,2609}
    (∀ b : Fin 30, (List.range 30).all (fun i => checkBase (30*(b:ℕ)+i)) = true) →
    (∀p∈exc, ∀e∈range 8, 2≤e → fit p e = true) →
    (∀p∈inKeys, 1+inPrice p ≤ 1452807+slack p) →
    (∀p∈inKeys, 900≤p → p∉exc → 10^12 ≤ (1452807+slack p-inPrice p)*p^2) →
    ∀ {p e : ℕ}, p.Prime → 41≤p → p≠59 → p≠61 → 2≤e → (p=41→e≠2) → ¬3∣1+p^e →
      ¬5∣1+p^e → ¬7∣1+p^e → ¬17∣1+p^e → 10^12 + inPrice p * p^e ≤ price p e * p^e := by
  intro price fit checkBase exc blocks extras margins squares p e hp lo n59 n61 emin n41 n3 n5 n7 n17
  have accept (h : fit p e = true) : 10^12+inPrice p*p^e ≤ price p e*p^e :=
    (of_decide_eq_true h) n41 n3 n5 n7 n17
  by_cases small : p<900 ∧ e<8
  · have wheel : p.gcd 6469693230=1 := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have mem := Nat.mem_primeFactors.mpr ⟨hp,h,(by decide : (6469693230:ℕ)≠0)⟩
      have factors : (6469693230:ℕ).primeFactors = {2,3,5,7,11,13,17,19,23,29} := by decide +kernel
      rw [factors] at mem
      simp only [mem_insert,mem_singleton] at mem
      omega
    have base := List.all_eq_true.mp (blocks ⟨p/30,by omega⟩) (p%30) (List.mem_range.mpr (by omega))
    change checkBase (30*(p/30)+p%30) = true at base
    rw [show 30*(p/30)+p%30=p by omega] at base
    dsimp only [checkBase] at base
    rw [if_pos ⟨lo,n59,n61,wheel⟩] at base
    apply accept (List.all_eq_true.mp base e ?_)
    simp
    omega
  by_cases exsmall : p∈exc ∧ e<8
  · exact accept (extras p exsmall.1 e (mem_range.mpr exsmall.2) emin)
  have margin : 1+inPrice p ≤ 1452807+slack p := by
    by_cases h : p∈inKeys
    · exact margins p h
    · rw [zero p h]
      omega
  have hnon : inPrice p ≤ 1452807+slack p := by omega
  suffices h : 10^12 ≤ (1452807+slack p-inPrice p)*p^e by
    calc
      _ ≤ (1452807+slack p-inPrice p)*p^e+inPrice p*p^e := Nat.add_le_add_right h _
      _ = (1452807+slack p)*p^e := by rw [←Nat.add_mul,Nat.sub_add_cancel hnon]
      _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp only [price]; omega)
  by_cases plarge : 900≤p ∧ p∉exc
  · have bound : 10^12 ≤ (1452807+slack p-inPrice p)*p^2 := by
      by_cases h : p∈inKeys
      · exact squares p h plarge.1 plarge.2
      · rw [zero p h,Nat.sub_zero]
        exact (by decide : 10^12 ≤ 1452807*900^2).trans
          (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left plarge.1 2))
    exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos emin))
  have elarge : 8≤e := by
    by_contra! es
    have mem : p∈exc := by by_contra h; exact plarge ⟨by omega,h⟩
    exact exsmall ⟨mem,es⟩
  calc
    10^12 ≤ 41^8 := by decide
    _ ≤ p^e := (Nat.pow_le_pow_left lo 8).trans (Nat.pow_le_pow_right hp.pos elarge)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

theorem escaped (inPrice : ℕ→ℕ) (outPrice : ℕ→ℕ→ℕ) (slack : ℕ→ℕ)
    {p e : ℕ} (absent : inPrice p=0) (lo : 2800≤p) (emin : 2≤e) :
    10^12 + (inPrice p + 1325255)*p^e ≤ (1452807 + 42404919*(if 13∣1+p^e then 1 else 0) +
      4766060*(if 37∣1+p^e then 1 else 0) + outPrice p e + slack p)*p^e := by
  have pow : 2800^2 ≤ p^e := (Nat.pow_le_pow_left lo 2).trans
    (Nat.pow_le_pow_right (by omega) emin)
  have h : 10^12 ≤ 127552*p^e :=
    (by decide : 10^12 ≤ 127552*2800^2).trans (Nat.mul_le_mul_left _ pow)
  rw [absent,Nat.zero_add]
  calc
    _ ≤ 127552*p^e+1325255*p^e := Nat.add_le_add_right h _
    _ = 1452807*p^e := by rw [←Nat.add_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end OMA.NinePointsLegal
end

section
/- A single finite reciprocal certificate for both dyadic budgets. -/

namespace OMA.Nine100Certificate
open Finset

private theorem prime_members (q : ℕ) (h : q∈([10313,2521,3121,111641,233,5101,457,81523681,8581,9661,433,16381,19801,113,197,257,97,373,36721,137,353,1889,60901,71821,2609,83641,41,2141,293,317,173,557,100801,106261,89,1289,149,809,281,135721,161881,163021,313,199081,205441,218461,193,53,273061,282001,229,337021,1515541,1229,1069,55901,3403441]:List ℕ)) : q.Prime := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst q <;> norm_num1

private theorem low_budget {m x y : ℕ} (hm : m≤61) :
    m*1452807 ≤ 93120605+x+y := by omega

private theorem high_budget {m x y : ℕ} (hm : m≤69) (hx : 5797823≤x) (hy : 1325255≤y) :
    m*1452807 ≤ 93120605+x+y := by omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem upper (R : Finset ℕ) (e : ℕ→ℕ)
    (regular : ∀p∈R,p.Prime ∧ 41≤p ∧ p≠59 ∧ p≠61 ∧ 2≤e p ∧ (p=41 → e p≠2) ∧
      ¬3∣1+p^e p ∧ ¬5∣1+p^e p ∧ ¬7∣1+p^e p ∧ ¬17∣1+p^e p)
    (cap13 : (∑p∈R,if 13∣1+p^e p then 1 else 0) ≤ 1)
    (cap37 : (∑p∈R,if 37∣1+p^e p then 1 else 0) ≤ 1)
    (closed : ∀p∈R,∀q:ℕ,q.Prime → q≠2 → q∉({11,13,17,23,29,31,37,59,61}:Finset ℕ) →
      q∣1+p^e p → q∈R)
    (size : R.card≤61 ∨ (R.card≤69 ∧ ({421,1741,1861,291280009243618888211558641}:Finset ℕ)⊆R ∧
      ∃g∈R, 2800≤g ∧ g∉([41,53,89,97,113,137,149,173,193,197,229,233,257,281,293,313,317,353,373,421,433,457,557,809,1069,1229,1289,1741,1861,1889,2141,2521,2609,3121,5101,8581,9661,10313,16381,19801,36721,55901,60901,71821,83641,100801,106261,111641,135721,161881,163021,199081,205441,218461,273061,282001,337021,1515541,3403441,81523681,291280009243618888211558641]:List ℕ).toFinset)) :
    (∑p∈R,(1:ℚ)/(p:ℚ)^e p) ≤ 895024683/10^12 := by
  let edgeRows : List ((ℕ×ℕ×ℕ)×ℕ) := [((41,4,10313),353886),((71,2,2521),1452806),((79,2,3121),1350144),((89,4,111641),15938),((97,4,233),11295),((101,2,5101),1414375),((109,2,457),1442329),((113,4,81523681),6133),((131,2,8581),1439226),((139,2,9661),1442092),((179,2,433),1452806),((181,2,16381),1449080),((199,2,19801),1450256),((211,2,113),1452806),((211,2,197),1452143),((241,2,257),1452806),((269,2,97),1452806),((269,2,373),1452755),((271,2,36721),1452065),((311,2,137),1449968),((311,2,353),1452742),((331,2,1889),1452806),((349,2,60901),1452537),((379,2,71821),1452613),((389,2,2609),1452806),((409,2,83641),1452664),((419,2,41),1452806),((419,2,2141),1452806),((431,2,293),1452671),((431,2,317),1452707),((439,2,173),1451690),((439,2,557),1452806),((449,2,100801),1452708),((461,2,106261),1452718),((479,2,89),1452806),((479,2,1289),1452806),((491,2,149),1450778),((491,2,809),1244399),((509,2,281),1452806),((521,2,135721),1452752),((569,2,161881),1635892),((571,2,163021),1614292),((601,2,313),1315735),((631,2,199081),1058740),((641,2,205441),980988),((661,2,218461),835937),((691,2,193),641518),((719,2,53),481575),((739,2,273061),378290),((751,2,282001),320240),((809,2,229),1319521),((821,2,337021),1452798),((1741,2,1515541),329915),((1861,2,1229),288740),((1889,2,1069),280243),((2141,2,55901),218155),((2521,2,53),157345),((2609,2,3403441),146910)]
  let inTable : List (ℕ×ℕ) := [(41,1452806),(53,638920),(89,1452806),(97,1452806),(113,1452806),(137,1449968),(149,1450778),(173,1451690),(193,641518),(197,1452143),(229,1319521),(233,11295),(257,1452806),(281,1452806),(293,1452671),(313,1315735),(317,1452707),(353,1452742),(373,1452755),(421,1439405),(433,1452806),(457,1442329),(557,1452806),(809,1244399),(1069,280243),(1229,288740),(1289,1452806),(1741,1452806),(1861,1452806),(1889,1452806),(2141,1452806),(2521,1452806),(2609,1452806),(3121,1350144),(5101,1414375),(8581,1439226),(9661,1442092),(10313,353886),(16381,1449080),(19801,1450256),(36721,1452065),(55901,218155),(60901,1452537),(71821,1452613),(83641,1452664),(100801,1452708),(106261,1452718),(111641,15938),(135721,1452752),(161881,1635892),(163021,1614292),(199081,1058740),(205441,980988),(218461,835937),(273061,378290),(282001,320240),(337021,1452798),(1515541,329915),(3403441,146910),(81523681,6133),(291280009243618888211558641,1452806)]
  let outTable : List ((ℕ×ℕ)×ℕ) := [((41,4),353886),((71,2),1452806),((79,2),1350144),((89,4),15938),((97,4),11295),((101,2),1414375),((109,2),1442329),((113,4),6133),((131,2),1439226),((139,2),1442092),((179,2),1452806),((181,2),1449080),((199,2),1450256),((211,2),2904949),((241,2),1452806),((269,2),2905561),((271,2),1452065),((311,2),2902710),((331,2),1452806),((349,2),1452537),((379,2),1452613),((389,2),1452806),((409,2),1452664),((419,2),2905612),((431,2),2905378),((439,2),2904496),((449,2),1452708),((461,2),1452718),((479,2),2905612),((491,2),2695177),((509,2),1452806),((521,2),1452752),((569,2),1635892),((571,2),1614292),((601,2),1315735),((631,2),1058740),((641,2),980988),((661,2),835937),((691,2),641518),((719,2),481575),((739,2),378290),((751,2),320240),((809,2),1319521),((821,2),1452798),((1741,2),329915),((1861,2),288740),((1889,2),280243),((2141,2),218155),((2521,2),157345),((2609,2),146910)]
  let slackTable : List (ℕ×ℕ) := [(71,195467726),(79,157427782),(101,95162423),(109,38867945),(131,55379630),(139,48862257),(179,23538340),(181,27622212),(199,22348825),(211,18103555),(241,14311722),(269,9461231),(271,10711501),(311,5983500),(331,6221723),(349,5304770),(379,4056381),(389,3702856),(409,3072495),(419,1337607),(431,1025077),(439,831546),(449,2054778),(461,1799893),(509,954184),(521,778483),(557,10),(161881,183124),(163021,161523)]
  let forcedTable : List (ℕ×ℕ) := [(421,1439405),(1741,1452806),(1861,1452806),(291280009243618888211558641,1452806)]
  let D := (edgeRows.map Prod.fst).toFinset
  let I := (inTable.map Prod.fst).toFinset
  let O := (outTable.map Prod.fst).toFinset
  let F := (forcedTable.map Prod.fst).toFinset
  let weight := fun d => (edgeRows.lookup d).getD 0
  let inc := fun p => (inTable.lookup p).getD 0
  let out := fun p j => (outTable.lookup (p,j)).getD 0
  let slack := fun p => (slackTable.lookup p).getD 0
  let credit := fun p => (forcedTable.lookup p).getD 0
  let bonus := fun p => if 2800≤p ∧ p∉I then 1325255 else 0
  have zero (p : ℕ) (h : p∉I) : inc p=0 := Nine100Support.lookup_zero h
  have outBound (p j : ℕ) : out p j ≤ ∑d∈D, if p=d.1 ∧ j=d.2.1 then weight d else 0 := by
    by_cases h : (p,j)∈O
    · exact (by decide +kernel : ∀k∈O, out k.1 k.2≤∑d∈D, if k.1=d.1 ∧ k.2=d.2.1 then weight d else 0) (p,j) h
    · have hz : (outTable.lookup (p,j)).getD 0=0 := by
        have no : outTable.lookup (p,j) = none := List.lookup_eq_none_iff.mpr (fun v hv => by
          apply bne_iff_ne.mpr
          intro eq
          exact h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,eq.symm⟩)))
        rw [no]
        rfl
      change (outTable.lookup (p,j)).getD 0 ≤ _
      rw [hz]
      exact Nat.zero_le _
  have inBound (p : ℕ) : (∑d∈D, if p=d.2.2 then weight d else 0)+credit p ≤ inc p := by
    by_cases h : p∈I
    · exact (by decide +kernel : ∀k∈I,(∑d∈D,if k=d.2.2 then weight d else 0)+credit k ≤ inc k) p h
    · have fsub : F⊆I := by decide +kernel
      have c0 : credit p = 0 := Nine100Support.lookup_zero (fun hf => h (fsub hf))
      have targets : ∀d∈D,d.2.2∈I := by decide +kernel
      have edge0 : (∑d∈D, if p=d.2.2 then weight d else 0)=0 := Finset.sum_eq_zero fun d hd =>
        if_neg (show p≠d.2.2 by rintro rfl; exact h (targets d hd))
      rw [edge0,c0,Nat.zero_add]
      exact Nat.zero_le _
  have children : ∀d∈D,d.1∈R→e d.1=d.2.1→d.2.2∈R := by
    have facts : ∀d∈D,d.2.2∈([10313,2521,3121,111641,233,5101,457,81523681,8581,9661,433,16381,19801,113,197,257,97,373,36721,137,353,1889,60901,71821,2609,83641,41,2141,293,317,173,557,100801,106261,89,1289,149,809,281,135721,161881,163021,313,199081,205441,218461,193,53,273061,282001,229,337021,1515541,1229,1069,55901,3403441]:List ℕ) ∧ d.2.2≠2 ∧
        d.2.2∉({11,13,17,23,29,31,37,59,61}:Finset ℕ) ∧ d.2.2∣1+d.1^d.2.1 := by decide +kernel
    intro d hd hp he
    obtain ⟨isPrime,ne,hF,dv⟩ := facts d hd
    exact closed _ hp _ (prime_members _ isPrime) ne hF (he.symm ▸ dv)
  have flow := Nine100Support.flow R e D weight inc out credit children outBound inBound
  have slackCap : (∑p∈R,slack p) ≤ 754733099 :=
    Nine100Support.slack_sum R slackTable _ (by decide +kernel)
  have budget : R.card*1452807 ≤ 93120605 + (∑p∈R,credit p) + ∑p∈R,bonus p := by
    rcases size with hs | ⟨hs,forced,g,gm,glo,gn⟩
    · exact low_budget hs
    · have supportEq : I = ([41,53,89,97,113,137,149,173,193,197,229,233,257,281,293,313,317,353,373,421,433,457,557,809,1069,1229,1289,1741,1861,1889,2141,2521,2609,3121,5101,8581,9661,10313,16381,19801,36721,55901,60901,71821,83641,100801,106261,111641,135721,161881,163021,199081,205441,218461,273061,282001,337021,1515541,3403441,81523681,291280009243618888211558641]:List ℕ).toFinset := by decide +kernel
      have b : bonus g=1325255 := if_pos ⟨glo,fun h => gn (supportEq ▸ h)⟩
      have totalB := Finset.single_le_sum (f:=bonus) (fun _ _ => Nat.zero_le _) gm
      rw [b] at totalB
      have totalC : 5797823 ≤ ∑p∈R,credit p := by
        calc
          5797823 = ∑p∈({421,1741,1861,291280009243618888211558641}:Finset ℕ),credit p := by decide +kernel
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg forced (fun _ _ _ => Nat.zero_le _)
      exact high_budget hs totalC totalB
  have point : ∀ {p e : ℕ}, p.Prime → 41≤p → p≠59 → p≠61 → 2≤e → (p=41→e≠2) →
      ¬3∣1+p^e → ¬5∣1+p^e → ¬7∣1+p^e → ¬17∣1+p^e →
      10^12+inc p*p^e ≤ (1452807+42404919*(if 13∣1+p^e then 1 else 0)+
        4766060*(if 37∣1+p^e then 1 else 0)+out p e+slack p)*p^e := by
    refine OMA.NinePointsLegal.point inc out slack I ?_ ?_ ?_ ?_ ?_
    · exact zero
    · intro b
      fin_cases b <;> dsimp only [inc,out,slack,inTable,outTable,slackTable] <;> decide +kernel
    · dsimp only [inc,out,slack,inTable,outTable,slackTable]
      decide +kernel
    · dsimp only [inc,slack,I,inTable,slackTable]
      decide +kernel
    · dsimp only [inc,slack,I,inTable,slackTable]
      decide +kernel
  apply Nine100Generic.bound R e inc out slack credit bonus (fun p h => (regular p h).1.pos)
    budget cap13 cap37 flow slackCap
  intro p hp
  obtain ⟨pr,lo,n59,n61,emin,n41,n3,n5,n7,n17⟩ := regular p hp
  by_cases hx : 2800≤p ∧ p∉I
  · rw [show bonus p=1325255 from if_pos hx]
    exact NinePointsLegal.escaped inc out slack (zero p hx.2) hx.1 emin
  · rw [show bonus p=0 from if_neg hx,Nat.add_zero]
    exact point pr lo n59 n61 emin n41 n3 n5 n7 n17

end OMA.Nine100Certificate
end

section
/- Exact dyadic costs of the remaining prime-power shifts in the nine-prime branch. -/

open Finset

namespace OMA.NineLPCost

theorem odd_shift {p e : ℕ} (base : Odd p) (exponent : Odd e) :
    (1+p^e).factorization 2 = (1+p).factorization 2 := by
  obtain ⟨b,hb⟩ := base
  have shape (k : ℕ) : ∃ z : ℕ, 1+p^(2*k+1) = (1+p)*(2*z+1) := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨z+p^(2*k+1)*b,?_⟩
      rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,pow_add]
      calc
        _ = (1+p^(2*k+1))+(1+p)*(2*(p^(2*k+1)*b)) := by rw [hb]; ring
        _ = _ := by rw [hz]; ring
  obtain ⟨k,hk⟩ := exponent
  obtain ⟨z,hz⟩ := shape k
  rw [hk,hz,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*z+1),Nat.add_zero]

theorem residual {a : ℕ} {R : Finset ℕ} {e : ℕ → ℕ} (ha : 0 < a)
    (odd : ∀p∈R,Odd p)
    (balance : (2^a+1)*22884800775847936*(∏p∈R,(1+p^e p)) =
      (2*2^a)*11452652063214791*(∏p∈R,p^e p)) :
    (∑ p ∈ R, (if Odd (e p) then (1+p).factorization 2 else 1)) = a-23 := by
  have pos : 0 < ∏p∈R,(1+p^e p) := prod_pos (fun p _ => by omega)
  have op : Odd (∏p∈R,p^e p) := by
    apply Nat.not_even_iff_odd.mp
    intro even
    apply Nat.prime_two.coprime_iff_not_dvd.mp _ (even_iff_two_dvd.mp even)
    exact Nat.coprime_prod_right_iff.mpr (fun p hp => (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => Nat.not_even_iff_odd.mpr (odd p hp) (even_iff_two_dvd.mpr h))).pow_right _)
  have v := NineInflowDyadic.valuation (a:=a) (B:=∏p∈R,(1+p^e p)) (X:=∏p∈R,p^e p)
    (E:=∅) (e:=e) ha pos op (by simp) (by simp) (by simpa only [prod_empty,Nat.mul_one] using balance)
  simp only [card_empty,Nat.add_zero] at v
  rw [Nat.factorization_prod_apply (fun p _ => by omega)] at v
  have weights := sum_congr (s₁:=R) rfl (fun p (hp : p ∈ R) => show
      (1+p^e p).factorization 2 = (if Odd (e p) then (1+p).factorization 2 else 1) from by
    split
    · rename_i he
      exact odd_shift (odd p hp) he
    · rename_i he
      exact NineInflowDyadic.even_shift (odd p hp) (Nat.not_odd_iff_even.mp he))
  rw [weights] at v
  omega

theorem original {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 24 ≤ padicValNat 2 n)
    (h3 : n.factorization 3=5)
    (simple : ∀p : ℕ,(p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔
      p∈({5,7,11,13,17,19,23,31,37}:Finset ℕ))
    (h29 : n.factorization 29=2) (h59 : n.factorization 59=2) (h61 : n.factorization 61=2) :
    let R := n.primeFactors \ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)
    (∑ p ∈ R, (if Odd (n.factorization p) then (1+p).factorization 2 else 1)) = padicValNat 2 n-23 := by
  intro R
  apply residual (by omega) _ (NineFixedLedger.balance hn ha h3 simple h29 h59 h61)
  intro p hp
  have h := mem_sdiff.mp hp
  apply (Nat.prime_of_mem_primeFactors h.1).odd_of_ne_two
  rintro rfl
  exact h.2 (by decide)

end OMA.NineLPCost
end

section
/- Prime divisors of a residual shift activate the corresponding residual prime. -/

open Finset

namespace OMA.NineLPActivation

private theorem fixed_coprime {q : ℕ} (prime : q.Prime)
    (outside : q ∉ ({11,13,17,23,29,31,37,59,61} : Finset ℕ)) :
    q.Coprime 11452652063214791 := by
  let F : Finset ℕ := {11,13,17,23,29,31,37,59,61}
  let m := fun r : ℕ => if r=29 ∨ r=59 then 2 else 1
  have factors : 11452652063214791 = ∏ r ∈ F,r^m r := by decide
  rw [factors]
  apply Nat.coprime_prod_right_iff.mpr
  intro r hr
  have rp : r.Prime := by
    simp only [F,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ((Nat.coprime_primes prime rp).mpr (fun e => outside (e ▸ hr))).pow_right _

theorem activated {a q : ℕ} {R : Finset ℕ} {e : ℕ → ℕ}
    (primes : ∀ r ∈ R, r.Prime) (prime : q.Prime) (q2 : q ≠ 2)
    (outside : q ∉ ({11,13,17,23,29,31,37,59,61} : Finset ℕ))
    (balance : (2^a+1)*22884800775847936*(∏r∈R,(1+r^e r)) =
      (2*2^a)*11452652063214791*(∏r∈R,r^e r))
    (hit : q ∣ (2^a+1)*22884800775847936*(∏r∈R,(1+r^e r))) : q ∈ R := by
  by_contra absent
  have c2 := (Nat.coprime_primes prime Nat.prime_two).mpr q2
  have cr : q.Coprime (∏r∈R,r^e r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
    ((Nat.coprime_primes prime (primes r hr)).mpr (fun h => absent (h ▸ hr))).pow_right _
  have cop := ((c2.mul_right (c2.pow_right a)).mul_right (fixed_coprime prime outside)).mul_right cr
  exact prime.coprime_iff_not_dvd.mp cop (balance ▸ hit)

theorem child {a p q : ℕ} {R : Finset ℕ} {e : ℕ → ℕ}
    (primes : ∀ r ∈ R, r.Prime) (prime : q.Prime) (q2 : q ≠ 2)
    (outside : q ∉ ({11,13,17,23,29,31,37,59,61} : Finset ℕ))
    (balance : (2^a+1)*22884800775847936*(∏r∈R,(1+r^e r)) =
      (2*2^a)*11452652063214791*(∏r∈R,r^e r)) (member : p ∈ R)
    (hit : q ∣ 1+p^e p) : q ∈ R :=
  activated primes prime q2 outside balance (dvd_mul_of_dvd_right
    (hit.trans (dvd_prod_of_mem (fun r => 1+r^e r) member)) _)

theorem fixed_children {a : ℕ} {R : Finset ℕ} {e : ℕ → ℕ}
    (primes : ∀ r ∈ R, r.Prime)
    (balance : (2^a+1)*22884800775847936*(∏r∈R,(1+r^e r)) =
      (2*2^a)*11452652063214791*(∏r∈R,r^e r)) :
    ({421,1741,1861} : Finset ℕ) ⊆ R := by
  intro q hq
  have known : q.Prime ∧ q ≠ 2 ∧ q ∉ ({11,13,17,23,29,31,37,59,61} : Finset ℕ) ∧
      q ∣ 22884800775847936 := by
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> exact ⟨by norm_num1,by decide,by decide,by decide⟩
  obtain ⟨hq,q2,out,div⟩ := known
  exact activated primes hq q2 out balance (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right div _) _)

end OMA.NineLPActivation
end

section
/- A Lucas certificate and binary-shift activation for the large factor at exponent 92. -/

open Finset

namespace OMA.Nine92Giant

private theorem lucas {n x : ℕ} (F : Finset ℕ) (e : ℕ → ℕ)
    (factor : n-1 = ∏r∈F,r^e r) (primes : ∀r∈F,r.Prime) :
    let step := fun (b : Bool) (_ y : ℕ) => if b then y*y*x%n else y*y%n
    let f := Nat.binaryRec (motive:=fun _ => ℕ) 1 step
    ((f (n-1) : ZMod n) = 1) →
      (∀r∈F,(f ((n-1)/r) : ZMod n) ≠ 1) → n.Prime := by
  intro step f full tests
  have spec (k : ℕ) : (f k : ZMod n) = (x:ZMod n)^k := by
    induction k using Nat.binaryRec' with
    | zero => simp only [f,Nat.binaryRec_zero,Nat.cast_one,pow_zero]
    | bit b k nonzero ih =>
      rw [show f (Nat.bit b k) = step b k (f k) from Nat.binaryRec_eq b k (Or.inr nonzero)]
      cases b <;> simp [step,Nat.bit,Nat.two_mul,pow_add,ZMod.natCast_mod,ih,mul_assoc]
  apply lucas_primality n (x:ZMod n) (by rwa [←spec])
  intro q hq div
  rw [factor] at div
  obtain ⟨r,hr,hit⟩ := (hq.prime.dvd_finsetProd_iff (fun r => r^e r)).mp div
  have eq := (Nat.prime_dvd_prime_iff_eq hq (primes r hr)).mp (hq.dvd_of_dvd_pow hit)
  subst r
  simpa only [spec] using tests q hr

private theorem middle_prime : Nat.Prime 2931542417 := by
  let F : Finset ℕ := {2,11,1913,8707}
  apply lucas (x:=3) F (fun r => if r=2 then 4 else 1) (by decide)
  · intro r h
    simp only [F,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num1
  · decide +kernel
  · decide +kernel

theorem prime : Nat.Prime 291280009243618888211558641 := by
  let F : Finset ℕ := {2,3,5,23,89,353,397,683,2113,2931542417}
  apply lucas (x:=17) F (fun r => if r=2 then 4 else 1) (by decide)
  · intro r h
    simp only [F,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact middle_prime | norm_num1
  · decide +kernel
  · decide +kernel

theorem member {R : Finset ℕ} {e : ℕ → ℕ} (primes : ∀r∈R,r.Prime)
    (balance : (2^92+1)*22884800775847936*(∏p∈R,(1+p^e p)) =
      (2*2^92)*11452652063214791*(∏p∈R,p^e p)) : 291280009243618888211558641 ∈ R :=
  NineLPActivation.activated primes prime (by decide) (by decide) balance
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 291280009243618888211558641 ∣ 2^92+1) _) _)

theorem original {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n=92)
    (h3 : n.factorization 3=5)
    (simple : ∀p : ℕ,(p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔
      p∈({5,7,11,13,17,19,23,31,37}:Finset ℕ))
    (h29 : n.factorization 29=2) (h59 : n.factorization 59=2) (h61 : n.factorization 61=2) :
    291280009243618888211558641 ∈ n.primeFactors \ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61}:Finset ℕ) := by
  have bal := NineFixedLedger.balance hn (by omega) h3 simple h29 h59 h61
  dsimp only at bal
  rw [ha] at bal
  exact member (fun q hq => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1) bal

end OMA.Nine92Giant
end

section
/- A prime dividing the mandatory binary-seed successor outside the charged support. -/

namespace OMA.Nine92FreshLegal

private theorem exists_large {x j : ℕ} (hx : Odd x) (hx1 : 1 < x) (hj : 10 ≤ j) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ^ (2 ^ j) + 1 ∧ 2048 ∣ p - 1 ∧ 2049 ≤ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  obtain ⟨u, hu⟩ := (hx.pow : Odd (x ^ (2 ^ k)))
  have hu1 : 1 < x ^ (2 ^ k) := Nat.one_lt_pow (by positivity) hx1
  have hu0 : 0 < u := by omega
  let y := 2 * (u * (u + 1)) + 1
  have hy : Odd y := ⟨u * (u + 1), rfl⟩
  have hy1 : y ≠ 1 := by
    have hm : 0 < u * (u + 1) := by positivity
    dsimp [y]
    omega
  have doubled : x ^ (2 ^ (k+1)) + 1 = 2*y := by
    rw [pow_succ (2 : ℕ) k, pow_mul, hu]
    dsimp [y]
    ring
  obtain ⟨p, hp, hpy⟩ := Nat.exists_prime_and_dvd hy1
  have pn : p ≠ 2 := by rintro rfl; exact hy.not_two_dvd_nat hpy
  have hdiv : p ∣ x ^ (2 ^ (k+1)) + 1 := by
    rw [doubled]
    exact dvd_mul_of_dvd_right hpy _
  obtain ⟨u, he⟩ := Nat.pow_pow_add_primeFactors_one_lt hp pn hdiv
  have hd : (2048 : ℕ) ∣ p-1 := by
    have h11 : (2 : ℕ)^11 ∣ 2^((k+1)+1) := pow_dvd_pow _ (by omega)
    rw [he, Nat.add_sub_cancel]
    exact h11.trans (dvd_mul_left ..)
  have hp2 := hp.two_le
  have hle := Nat.le_of_dvd (show 0 < p-1 by omega) hd
  exact ⟨p, hp, hdiv, hd, by omega⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem escape {e : ℕ} (he : 0 < e) :
    let I : Finset ℕ := ([
      41,53,89,97,113,137,149,173,193,197,
      229,233,257,281,293,313,317,353,373,421,
      433,457,557,809,1069,1229,1289,1741,1861,1889,
      2141,2521,2609,3121,5101,8581,9661,10313,16381,19801,
      36721,55901,60901,71821,83641,100801,106261,111641,135721,161881,
      163021,199081,205441,218461,273061,282001,337021,1515541,3403441,81523681,
      291280009243618888211558641
    ] : List ℕ).toFinset
    ∃ p : ℕ, p.Prime ∧ p ∣ 291280009243618888211558641 ^ e + 1 ∧
      2800 ≤ p ∧ p ∉ I := by
  intro I
  let G : ℕ := 291280009243618888211558641
  obtain ⟨j,m,hm,de⟩ := Nat.exists_eq_two_pow_mul_odd he.ne'
  have divides : G^(2^j)+1 ∣ G^e+1 := by
    rw [de,pow_mul]
    simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow (G^(2^j)) 1
  by_cases high : 10 ≤ j
  · obtain ⟨p,hp,hit,cong,lower⟩ := exists_large (x := G)
      (by dsimp [G]; decide) (by dsimp [G]; decide) high
    have small : 2800 ≤ p := by
      by_contra! h
      have h' : p = 2049 := by omega
      exact (by decide : ¬ Nat.Prime 2049) (h' ▸ hp)
    have filter : I.filter (fun r => 2048 ∣ r-1) = ∅ := by dsimp only [I]; decide +kernel
    refine ⟨p,hp,hit.trans divides,small,?_⟩
    intro inside
    have both : p ∈ I.filter (fun r => 2048 ∣ r-1) := Finset.mem_filter.mpr (And.intro inside cong)
    rw [filter] at both
    exact Finset.notMem_empty _ both
  · let forbidden := (2800:ℕ).factorial * ∏ r ∈ I, r
    let old : ℕ := if j=0 then 22 else if j=1 then 2*197*257*1801 else
      if j=3 then 2*17*433*1489*1601 else 2
    let N := G^(2^j)+1
    have compute : old ∣ N ∧ N/old ≠ 1 ∧ (N/old).Coprime forbidden := by
      have upper : j ≤ 9 := by omega
      dsimp only [old,N,G,forbidden,I]
      interval_cases j <;> decide +kernel
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd compute.2.1
    have away := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hpd compute.2.2)
    refine ⟨p,hp,(hpd.trans (Nat.div_dvd_of_dvd compute.1)).trans divides,?_,?_⟩
    · by_contra! small
      apply away
      exact dvd_mul_of_dvd_left (hp.dvd_factorial.mpr small.le) _
    · intro inside
      apply away
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r : ℕ => r) inside) _

end OMA.Nine92FreshLegal
end

section
/- Transfer of the finite reciprocal estimate to the dyadic exponent of a unitary-perfect number. -/

namespace OMA.Nine100Actual

open Finset

private theorem cost_positive {p v : ℕ} (po : Odd p) :
    1 ≤ (if Odd v then (1+p).factorization 2 else 1) := by
  split
  · apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+p≠0)).mp
    obtain ⟨k,hk⟩ := po
    simp only [pow_one]
    exact ⟨k+1,by omega⟩
  · exact le_rfl

private theorem apartAux (q : ℕ) (hLower : 2800 ≤ q) : q ∉ ({11,13,17,23,29,31,37,59,61}:Finset ℕ) := by
  simp only [mem_insert,mem_singleton]
  omega

theorem bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (high : 24 ≤ padicValNat 2 n)
    (simple : ∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    (three : n.factorization 3 = 5) (e29 : n.factorization 29 = 2)
    (e59 : n.factorization 59 = 2) (e61 : n.factorization 61 = 2)
    (not41 : n.factorization 41 ≠ 2) (mod8 : padicValNat 2 n % 8 = 4) :
    100 ≤ padicValNat 2 n := by
  by_contra! small
  let R := n.primeFactors \ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)
  let e := fun p : ℕ => n.factorization p
  have hp {p : ℕ} (h : p ∈ R) : p.Prime := Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  have outside {p : ℕ} (h : p ∈ R) :
      p ∉ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ) := (mem_sdiff.mp h).2
  have large {p : ℕ} (h : p ∈ R) : 41 ≤ p := by
    by_contra! lt
    have finite : ∀ j : Fin 41, j.val.Prime → j.val ∈
        ({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ) := by decide
    exact outside h (finite ⟨p,lt⟩ (hp h))
  have rep {p : ℕ} (h : p ∈ R) : 2 ≤ e p := by
    have nz : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
      (show p ∈ n.factorization.support by simpa [Nat.support_factorization] using (mem_sdiff.mp h).1)
    by_contra! smallE
    change n.factorization p < 2 at smallE
    have member := (simple p).mp ⟨hp h, (by decide : 5 ≤ 41).trans (large h), by omega⟩
    apply outside h
    simp only [mem_insert, mem_singleton] at member ⊢
    tauto
  have cap13 : (∑p∈R, if 13 ∣ 1+p^e p then 1 else 0) ≤ 1 := by
    simpa only [ite_self,Nat.zero_add,Nat.add_zero,Nat.mul_zero] using
      NineDyadicCharges.price_bound hn simple three e29 e61 R (by exact subset_rfl) 1 0 0 0
  have cap37 : (∑p∈R, if 37 ∣ 1+p^e p then 1 else 0) ≤ 1 := by
    simpa only [ite_self,Nat.zero_add,Nat.add_zero,Nat.mul_zero] using
      NineDyadicCharges.price_bound hn simple three e29 e61 R (by exact subset_rfl) 0 0 1 0
  have regular (p : ℕ) (h : p∈R) : p.Prime ∧ 41≤p ∧ p≠59 ∧ p≠61 ∧ 2≤e p ∧
      (p=41→e p≠2) ∧ ¬3∣1+p^e p ∧ ¬5∣1+p^e p ∧ ¬7∣1+p^e p ∧ ¬17∣1+p^e p := by
    obtain ⟨no3,no5,no7,_⟩ := NineSmallCapacities.spent hn three simple p h
    have no17 := NineDyadicCharges.spent17 hn mod8 simple p h
    refine ⟨hp h,large h,?_,?_,rep h,(fun eq => eq ▸ not41),
      no3,no5,no7,no17⟩
    · rintro rfl; exact outside h (by decide)
    · rintro rfl; exact outside h (by decide)
  have bal := NineFixedLedger.balance hn high three simple e29 e59 e61
  have close (p : ℕ) (h : p∈R) (q : ℕ) (prime : q.Prime) (q2 : q≠2)
      (out : q∉({11,13,17,23,29,31,37,59,61}:Finset ℕ)) (hit : q∣1+p^e p) : q∈R :=
    NineLPActivation.child (fun _ h => hp h) prime q2 out bal h hit
  have card : R.card ≤ padicValNat 2 n-23 := by
    have weight := NineLPCost.original hn high three simple e29 e59 e61
    change (∑p∈R, if Odd (e p) then (1+p).factorization 2 else 1) = _ at weight
    have c (p : ℕ) (h : p∈R) : 1 ≤ (if Odd (e p) then (1+p).factorization 2 else 1) := by
      apply cost_positive
      apply (hp h).odd_of_ne_two
      rintro rfl
      exact outside h (by decide)
    simpa only [sum_const,smul_eq_mul,mul_one,weight] using sum_le_sum c
  have ub := Nine100Certificate.upper R e regular cap13 cap37 close (by
    by_cases low : padicValNat 2 n ≤ 84
    · exact Or.inl (card.trans (Nat.sub_le_sub_right low 23))
    have eq92 : padicValNat 2 n = 92 := by omega
    refine Or.inr ⟨card.trans (by rw [eq92]),?_,?_⟩
    · have fixed := NineLPActivation.fixed_children (fun _ h => hp h) bal
      have giant : 291280009243618888211558641 ∈ R :=
        Nine92Giant.original hn eq92 three simple e29 e59 e61
      intro p h
      by_cases eq : p=291280009243618888211558641
      · exact eq ▸ giant
      · apply fixed
        simp only [mem_insert,mem_singleton] at h ⊢
        tauto
    · let G : ℕ := 291280009243618888211558641
      have giant : G∈R := Nine92Giant.original hn eq92 three simple e29 e59 e61
      have exp : 0 < n.factorization G := lt_of_lt_of_le (by decide : 0<2) (rep giant)
      obtain ⟨g,prime,hit,lower,out⟩ := Nine92FreshLegal.escape exp
      exact ⟨g,close G giant g prime (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2<2800) lower))
        (apartAux g lower) ((Nat.add_comm (G^(n.factorization G)) 1) ▸ hit),lower,out⟩)
  have lower : (895075936 : ℚ) / 10^12 ≤ ∑ p ∈ R, (1 : ℚ)/(p:ℚ)^e p :=
    le_trans (by norm_num) (NineMassCore.lower hn high simple three e29 e59 e61)
  exact (by norm_num : ¬ (895075936 : ℚ)/10^12 ≤ 895024683/10^12) (lower.trans ub)


end OMA.Nine100Actual
end

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R2_H2_R1

open Finset

/-- Bound the binary exponent for each fixed finite set of exact squares when one odd-exponent component remains. -/
def H1 : Prop := ∀ T : Finset ℕ, ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization
    let R := n.primeFactors \ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)
    Erdos1052.IsUnitaryPerfect n → 24≤a → e 3=5 → 61^2∣n → 4∣a →
    (∀ p : ℕ, (p.Prime ∧ 5≤p ∧ e p=1) ↔ p∈({5,7,11,13,17,19,23,31,37}:Finset ℕ)) →
    e 29=2 → 421^2∣n → e 41≠2 → e 59=2 → e 61=2 → 1741^2∣n → 1861^2∣n →
    T=(R.filter (fun q => q≤29999)).filter (fun q => e q=2 ∧ q%4=3) → 4≤T.card →
    (a%8=4 → 100≤a ∧ e 71=2 ∧ e 79=2 ∧ e 101=2 ∧ 5101^2∣n ∧ 421^3∣n ∧
      ((e 131=2 ∧ 8581^4∣n ∧ 4∣e 8581) ∨
        (e 109=2 ∧ e 139=2 ∧ 457^2∣n ∧ 9661^2∣n ∧ Even (e 1741) ∧ Even (e 2521)))) →
    ∀ p∈R, 3≤e p → Odd (e p) → (∀ r∈R, Odd (e r) → r=p) →
    ((p%120=37 ∧ e p%4=1) ∨ (p%120=13 ∧ e p%4=3)) →
    p^(e p) ∣ ∏ r∈R.filter (fun r => e r%4=2), (1+r^(e r)) →
    (11*23*31*59^2)*(∏ r∈R.filter (fun r => r%4=3), r^(e r)) ∣ 1+p^(e p) →
    (∃ r∈R, r≠p ∧ r%4=1 ∧ e r%4=2 ∧ p∣1+r^(e r) ∧ ¬r∣1+p^(e p)) →
    27277044 ≤ (p^(e p)).gcd (∏ r∈R.filter (fun r => r%4=1 ∧ e r%4=2), (1+r^(e r))) →
    (∀ q : ℕ, q.Prime → q%4=3 → (1+p^(e p)).factorization q =
      (11452652063214791:ℕ).factorization q + (if q∈R then e q else 0)) →
    (e p=3 → 27301483∣p+1 ∧ 2675545333≤p) → (e p=5 → 239068117≤p ∧ (11∣p+1 ↔ 31∣p+1)) →
    ((∃ r∈({11,23,31}:Finset ℕ), r∣p+1) ∨ ∃ r : ℕ, r.Prime ∧ r%4=3 ∧
      Odd ((p+1).factorization r) ∧ r∣p+1 ∧ r∣e p ∧ Odd ((e p).factorization r)) → a≤A

/-- Bound the binary exponent for each fixed finite set of exact squares when at least two odd-exponent components remain. -/
def H2 : Prop := ∀ T : Finset ℕ, ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization
    let R := n.primeFactors \ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)
    Erdos1052.IsUnitaryPerfect n → 24≤a → e 3=5 → 61^2∣n → 4∣a →
    (∀ p : ℕ, (p.Prime ∧ 5≤p ∧ e p=1) ↔ p∈({5,7,11,13,17,19,23,31,37}:Finset ℕ)) →
    e 29=2 → 421^2∣n → e 41≠2 → e 59=2 → e 61=2 → 1741^2∣n → 1861^2∣n →
    T=(R.filter (fun q => q≤29999)).filter (fun q => e q=2 ∧ q%4=3) → 4≤T.card →
    (a%8=4 → 100≤a ∧ e 71=2 ∧ e 79=2 ∧ e 101=2 ∧ 5101^2∣n ∧ 421^3∣n ∧
      ((e 131=2 ∧ 8581^4∣n ∧ 4∣e 8581) ∨
        (e 109=2 ∧ e 139=2 ∧ 457^2∣n ∧ 9661^2∣n ∧ Even (e 1741) ∧ Even (e 2521)))) →
    let x := fun r : ℕ => r^(e r)
    let O := R.filter (fun r => Odd (e r))
    let E := R.filter (fun r => ¬Odd (e r))
    let B := ∏ r∈O, (1+x r)
    let X := ∏ r∈O, x r
    let Y := X.gcd ((2^a+1)*22884800775847936*(∏ r∈E, (1+x r)))
    Odd (R.filter (fun r => x r%15=7)).card →
    (∃ p∈O, ((p%15=7 ∧ e p%4=1) ∨ (p%15=13 ∧ e p%4=3)) ∧ ∃ r∈O, r≠p) →
    (11*23*31*59^2)*(X/Y)∣B/2^(B.factorization 2) → B.factorization 2+E.card+23=a →
    40*2^(B.factorization 2)*(11*23*31*59^2)≤41*Y → a+1≤E.card+Nat.log 2 Y →
    (11*23*31*59^2)*(∏ r∈R.filter (fun r => r%4=3), x r)∣B → a≤A

private theorem uniform_bound (s : Finset ℕ) (cap : Finset ℕ → ℕ) :
    ∃ B : ℕ, ∀ T ⊆ s, cap T ≤ B := by
  exact ⟨s.powerset.sup cap, fun T h => Finset.le_sup (f:=cap) (Finset.mem_powerset.mpr h)⟩

private theorem even_of_two_mod_four {m : ℕ} (h : m%4=2) : Even m := Nat.even_iff.mpr (by omega)

private theorem donor_classes {p v : ℕ} (h : (p%120=37 ∧ v%4=1) ∨ (p%120=13 ∧ v%4=3)) :
    (v=3 → p%120=13) ∧ (v=5 → p%120=37) := by omega

set_option maxHeartbeats 450000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R2.H2 := by
  classical
  intro single multi
  choose U hU using single
  choose V hV using multi
  obtain ⟨M,cap⟩ := uniform_bound (Finset.range 30000) (fun T => max (U T) (V T))
  refine ⟨M,?_⟩
  intro n hn ha h3 seed four simple h29 d421 no41 h59 h61 d1741 d1861
  let a := padicValNat 2 n
  let e := n.factorization
  let R := n.primeFactors \ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)
  let T := (R.filter (fun q => q≤29999)).filter (fun q => e q=2 ∧ q%4=3)
  have cut : T ⊆ Finset.range 30000 := by
    intro q hq
    have lt : q≤29999 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le lt)
  have upper := cap T cut
  have card : 4≤T.card := OMA.NineFourSquares.four hn ha simple h3 h29 no41 h59 h61
  have dyadic (mod8 : a%8=4) : 100≤a ∧ e 71=2 ∧ e 79=2 ∧ e 101=2 ∧ 5101^2∣n ∧ 421^3∣n ∧
      ((e 131=2 ∧ 8581^4∣n ∧ 4∣e 8581) ∨
        (e 109=2 ∧ e 139=2 ∧ 457^2∣n ∧ 9661^2∣n ∧ Even (e 1741) ∧ Even (e 2521))) := by
    obtain ⟨x,y,z,s⟩ := OMA.NineDyadicSieve.five_forced hn ha simple h3 h29 h59 h61 no41 mod8
    exact ⟨OMA.Nine100Actual.bound hn ha simple h3 h29 h59 h61 no41 mod8,
      x,y,z,OMA.NineDyadicChildren.branches hn simple h3 h29 d1741 mod8 x z s⟩
  have bal := OMA.NineFixedLedger.balance hn ha h3 simple h29 h59 h61
  have pr (r : ℕ) (hr : r∈R) : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1
  have allOdd (r : ℕ) (hr : r∈R) : Odd r := by
    apply (pr r hr).odd_of_ne_two
    rintro rfl
    exact (Finset.mem_sdiff.mp hr).2 (by decide)
  obtain ⟨p,pm,pp,_,ph,po,form,split⟩ := OMA.NineResidue.unique_split hn ha h3 four simple h29 h59 h61
  rcases split with more|only
  · obtain ⟨r,rm,diff,ro⟩ := more
    have parity := (OMA.NineResidue.witness hn ha h3 four simple h29 h59 h61).1
    obtain ⟨flow,valuation,sharing,_⟩ := OMA.NineEvenInflow.bound hn ha four h3 simple h29 h59 h61
    have duty := OMA.NineUniqueOutflow.all_odd_shifts pr four bal
    have bound := hV T n hn ha h3 seed four simple h29 d421 no41 h59 h61 d1741 d1861 rfl card dyadic parity
      ⟨p,Finset.mem_filter.mpr ⟨pm,po⟩,form,r,Finset.mem_filter.mpr ⟨rm,ro⟩,diff⟩
      flow valuation sharing (OMA.NineEvenInflow.log_bound valuation sharing) duty
    exact bound.trans ((le_max_right (U T) (V T)).trans upper)
  · obtain ⟨only,p5,shape,indiv,_⟩ := only
    have out := OMA.NineUniqueOutflow.unique pr four bal pm po only
    have supply : 27301483∣1+p^(e p) := (dvd_mul_right (11*23*31*59^2) _).trans out
    have res : p%15=7 ∨ p%15=13 := form.imp And.left And.left
    obtain ⟨r,rm,rp,r4,er,hit⟩ := OMA.NineOneDonor.forced pr allOdd four bal pp pm
      ((by decide : 0<3).trans_le ph) po res p5 only
    have amount := OMA.NineOneDonor.amount pr allOdd four bal pp pm
      ((by decide : 0<3).trans_le ph) po res p5 only
    have even : Even (e r) := even_of_two_mod_four er
    have oneWay := OMA.NineOneWay.no_reverse pp (pr r rm) p5 r4 po even hit
    have val (q : ℕ) (hq : q.Prime) (cls : q%4=3) :=
      OMA.NineUniqueInertParity.valuation pr four pm only bal hq cls
    have family := OMA.NineCyclotomicFamily.unique hn ha h3 four simple h29 h59 h61 p pm po only
    have linear : (∃ r∈({11,23,31}:Finset ℕ), r∣p+1) ∨ ∃ r : ℕ, r.Prime ∧ r%4=3 ∧
        Odd ((p+1).factorization r) ∧ r∣p+1 ∧ r∣e p ∧ Odd ((e p).factorization r) := by
      by_cases h : ∃ r∈({11,23,31}:Finset ℕ), r∣p+1
      · exact Or.inl h
      · exact Or.inr (family.2.2.2 (fun r hr d => h ⟨r,hr,d⟩))
    have fifth (ep : e p=5) : 239068117≤p := by
      apply OMA.NineSupplierBounds.fifth_prime_lower pp _ (by simpa [ep] using supply)
      exact (donor_classes shape).2 ep
    have bound := hU T n hn ha h3 seed four simple h29 d421 no41 h59 h61 d1741 d1861 rfl card dyadic p pm ph po
      only shape indiv out ⟨r,rm,rp,r4,er,hit,oneWay⟩ amount val family.2.1
      (fun ep => ⟨fifth ep,family.2.2.1 ep⟩) linear
    exact bound.trans ((le_max_left (U T) (V T)).trans upper)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R2_H2_R1
