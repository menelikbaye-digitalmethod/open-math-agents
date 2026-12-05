import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1
import Mathlib

/-! A long dyadic chain needs many components outside the chain. The
telescoping formula makes the normalized tails a binary expansion. A rational
limit from a bounded number of exterior components would force periodic
multipliers, which cannot persist along an increasing prime chain.

The remaining alternatives are many shifts hitting a single repeated prime,
or two long runs with distinct dyadic starting vertices. Uniqueness of the
supplier of a simple prime gives a cover by paths from the starting vertices. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ (k : ℕ) (f t : ℕ → ℕ) (x : Fin B → ℕ),
    (∀ i ≤ k, (f i).Prime) →
    (∀ i < k, f i < f (i+1) ∧ f (i+1)+1=2^(t i)*f i) →
    (∏ j, (1+1/(x j:ℚ))) * (∏ i ∈ range (k+1), (1+1/(f i:ℚ)))=2 → k ≤ K

def H2 : Prop :=
  ∀ q B W : ℕ, ∃ A : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) → (∀ i < k, ∃ t : ℕ, f (i+1)+1 = f i * 2^t) →
    A < k → ∀ r ∈ S, (P.filter (fun p => r ∣ p+1)).card ≤ A

def H3 : Prop :=
  ∀ q B W L : ℕ, ∃ D : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    let T := @Finset.filter ℕ (fun p => ∀ c ∈ P, ¬∃ e : ℕ, p+1=c*2^e) (fun _ => Classical.propDecidable _) P
    T.card ≤ L → ∀ (f : ℕ → ℕ) (a : ℕ) (g : ℕ → ℕ) (b : ℕ),
      f 0 ∈ T → g 0 ∈ T → f 0 ≠ g 0 →
      (∀ i ≤ a, f i ∈ P) → (∀ i < a, ∃ t : ℕ, f (i+1)+1=f i*2^t) →
      (∀ i ≤ b, g i ∈ P) → (∀ i < b, ∃ t : ℕ, g (i+1)+1=g i*2^t) →
      min a b ≤ D

theorem cover_paths (P : Finset ℕ) (E : ℕ → ℕ → Prop) [DecidableRel E]
    (rise : ∀ a∈P, ∀ b∈P, E a b → a<b)
    (unique : ∀ a∈P, ∀ b∈P, ∀ c∈P, E a b → E a c → b=c) :
    let T := P.filter (fun b => ∀ a∈P, ¬E a b)
    ∃ (F : ℕ → ℕ → ℕ) (h : ℕ → ℕ),
      (∀ r∈T, F r 0=r ∧ (∀ i ≤ h r, F r i ∈ P) ∧ (∀ i < h r, E (F r i) (F r (i+1)))) ∧
      P ⊆ T.biUnion (fun r => (range (h r+1)).image (F r)) := by
  classical
  intro T
  let up (a : ℕ) := if ex : ∃ b∈P, E a b then ex.choose else a
  have next {a b : ℕ} (ha : a∈P) (hb : b∈P) (h : E a b) : up a=b := by
    have ex : ∃ c∈P, E a c := ⟨b,hb,h⟩
    dsimp only [up]
    rw [dif_pos ex]
    exact unique a ha _ ex.choose_spec.1 b hb ex.choose_spec.2 h
  let F (r i : ℕ) := up^[i] r
  let valid (r k : ℕ) := (∀ i ≤ k, F r i ∈ P) ∧ (∀ i < k, E (F r i) (F r (i+1)))
  have reach (p : ℕ) : p∈P → ∃ r∈T, ∃ k, F r k=p ∧ valid r k := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp
      by_cases root : ∀ a∈P, ¬E a p
      · exact ⟨p,mem_filter.mpr ⟨hp,root⟩,0,rfl,fun i hi => by simpa [F,show i=0 by omega] using hp,
          fun i hi => by omega⟩
      push Not at root
      obtain ⟨a,ha,edge⟩ := root
      obtain ⟨r,hr,k,eq,v⟩ := ih a (rise a ha p hp edge) ha
      have nxt : F r (k+1)=p := by
        change up^[k+1] r=p
        rw [Function.iterate_succ_apply',show up^[k] r=a from eq,next ha hp edge]
      refine ⟨r,hr,k+1,nxt,?_,?_⟩
      · intro i hi
        by_cases h : i≤k
        · exact v.1 i h
        · simpa only [show i=k+1 by omega,nxt] using hp
      · intro i hi
        by_cases h : i<k
        · exact v.2 i h
        · simpa only [show i=k by omega,nxt,eq] using edge
  have length (r k : ℕ) (v : valid r k) : k ≤ P.card := by
    have mono : StrictMonoOn (F r) (Set.Iic k) := by
      apply strictMonoOn_Iic_of_lt_succ
      intro i hi
      exact rise _ (v.1 i (by omega)) _ (v.1 (i+1) (by omega)) (v.2 i hi)
    have bound : (range (k+1)).card ≤ P.card := card_le_card_of_injOn (F r)
      (fun i hi => v.1 i (by have := mem_range.mp hi; omega))
      (fun i hi j hj eq => mono.injOn (by have := mem_range.mp hi; exact Nat.le_of_lt_succ this)
        (by have := mem_range.mp hj; exact Nat.le_of_lt_succ this) eq)
    simp only [card_range] at bound
    omega
  let h (r : ℕ) := Nat.findGreatest (valid r) P.card
  refine ⟨F,h,?_,?_⟩
  · intro r hr
    have zero : valid r 0 := ⟨fun i hi => by simpa [F,show i=0 by omega] using (mem_filter.mp hr).1,
      fun i hi => by omega⟩
    exact ⟨rfl,Nat.findGreatest_spec (Nat.zero_le _) zero⟩
  · intro p hp
    obtain ⟨r,hr,k,eq,v⟩ := reach p hp
    have le : k ≤ h r := Nat.le_findGreatest (length _ _ v) v
    exact mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨k,mem_range.mpr (by omega),eq⟩⟩

theorem exterior_tuple (S : Finset ℕ) (f : ℕ → ℕ) (B : ℕ) (h : S.card ≤ B) :
    ∃ x : Fin B → ℕ, (∏ i, (1+1/(x i:ℚ))) = ∏ p∈S,(1+1/(f p:ℚ)) := by
  classical
  induction B generalizing S with
  | zero =>
    have empty := card_eq_zero.mp (show S.card=0 by omega)
    exact ⟨fun _ => 0,by simp [empty]⟩
  | succ B ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨p,hp⟩ := ne
      obtain ⟨x,hx⟩ := ih (S.erase p) (by rw [card_erase_of_mem hp]; omega)
      refine ⟨Fin.cons (f p) x,?_⟩
      rw [Fin.prod_univ_succ,←mul_prod_erase S _ hp,←hx]
      simp
    · exact ⟨fun _ => 0,by simp [not_nonempty_iff_eq_empty.mp ne]⟩

theorem balance_weight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
  have hpos := hn.2
  have hs := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hN : (∏ p ∈ n.primeFactors, (p : ℚ)^n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
  have hSigma : (∏ p ∈ n.primeFactors, (1 + (p : ℚ)^n.factorization p)) = 2*n := by
    exact_mod_cast hs
  calc ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)^n.factorization p)
      = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ)^n.factorization p) / (p : ℚ)^n.factorization p) := by
          apply Finset.prod_congr rfl
          intro p hp
          have hq : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
          rw [add_div, div_self (pow_pos hq _).ne', add_comm]
    _ = 2 := by
          rw [Finset.prod_div_distrib, hSigma, hN]
          have : (0 : ℚ) < n := by exact_mod_cast hpos
          field_simp

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1.H1 := by
  classical
  intro bound hits two q B W
  obtain ⟨A,ha⟩ := hits q B W
  let L := 2*W+B*A
  obtain ⟨D,hd⟩ := two q B W L
  let N := 1+B+L*(D+1)
  obtain ⟨J,hj⟩ := bound N
  let V := max J D
  refine ⟨max A (L*(V+1)),?_⟩
  intro n hn S hS h3 hq nq table hB
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ S)
  intro _ hw f k mem edges
  by_cases short : k≤A
  · exact short.trans (le_max_left ..)
  let E (a b : ℕ) : Prop := ∃ t : ℕ, b+1=a*2^t
  let T := P.filter (fun p => ∀ a∈P, ¬E a p)
  have elem (p : ℕ) (hp : p∈P) : p∈n.primeFactors ∧ p.Prime ∧ p≠2 ∧ n.factorization p=1 := by
    obtain ⟨hh,hnot⟩ := mem_filter.mp hp
    obtain ⟨h2,hpn⟩ := mem_erase.mp hh
    have pr := Nat.prime_of_mem_primeFactors hpn
    have hpos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpn)
    have no : ¬ 2≤n.factorization p := fun h => hnot ((hS _).mpr
      ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    exact ⟨hpn,pr,h2,by omega⟩
  have dvd {a b : ℕ} (e : E a b) : a ∣ b+1 := by obtain ⟨t,ht⟩ := e; exact ⟨2^t,ht⟩
  have rise (a : ℕ) (ha : a∈P) (b : ℕ) (hb : b∈P) (e : E a b) : a<b := by
    have pa := elem a ha
    have pb := elem b hb
    have z := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pa.2.1 pa.2.2.1 pb.2.1 pb.2.2.1 (dvd e)
    have := pa.2.1.two_le
    omega
  have unique := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3.simple_unique hn hS
  let Lf := P.filter (fun p => ∀ a∈P, ¬a ∣ p+1)
  let Br := P.filter (fun p => 2 ≤ (P.filter (fun a => a ∣ p+1)).card)
  let Mix (r : ℕ) := P.filter (fun p => r ∣ p+1)
  have br : Br.card ≤ W := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1.branch_count P unique).trans hw
  have mixed : (S.biUnion Mix).card ≤ B*A := by
    calc (S.biUnion Mix).card ≤ ∑ r∈S,(Mix r).card := card_biUnion_le
         _ ≤ ∑ _r∈S,A := sum_le_sum (ha n hn S hS h3 hq nq table hB hw f k mem edges (by omega))
         _ = S.card*A := by simp
         _ ≤ B*A := Nat.mul_le_mul_right _ hB
  have subT : T ⊆ (Lf ∪ Br) ∪ S.biUnion Mix := by
    intro p h
    obtain ⟨hp,none⟩ := mem_filter.mp h
    by_cases leaf : ∀ a∈P, ¬a ∣ p+1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,leaf⟩))
    by_cases branch : 2≤(P.filter (fun a => a ∣ p+1)).card
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,branch⟩))
    apply mem_union_right
    by_contra notmix
    push Not at leaf
    obtain ⟨a,ha,edge⟩ := leaf
    have absence (r : ℕ) (hr : r∈S) : ¬r ∣ p+1 := fun h =>
      notmix (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hp,h⟩⟩)
    exact none a ha (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1.dyadic_edge hn hS rfl ha hp edge (Nat.lt_of_not_ge branch) absence)
  have roots : T.card ≤ L := by
    have C := (card_le_card subT).trans (card_union_le ..)
    have C' := card_union_le Lf Br
    change Lf.card ≤ W at hw
    dsimp [L]
    omega
  obtain ⟨F,H,hF,cover⟩ := cover_paths P E rise (fun a ha b hb c hc e e' => unique a ha b hb c hc (dvd e) (dvd e'))
  let I (r : ℕ) := (range (H r+1)).image (F r)
  have inj (g : ℕ → ℕ) (l : ℕ) (hm : ∀ i≤l, g i∈P) (he : ∀ i<l, E (g i) (g (i+1))) :
      Set.InjOn g (↑(range (l+1)) : Set ℕ) := by
    have mono : StrictMonoOn g (Set.Iic l) := strictMonoOn_Iic_of_lt_succ
      (fun i h => rise _ (hm i (by omega)) _ (hm (i+1) (by omega)) (he i h))
    exact mono.injOn.mono (fun i hi => by exact Nat.le_of_lt_succ (mem_range.mp hi))
  have len (r : ℕ) (hr : r∈T) : H r ≤ V := by
    by_cases sm : H r ≤ D
    · exact sm.trans (le_max_right ..)
    obtain ⟨root,member,chain⟩ := hF r hr
    let T' := @Finset.filter ℕ (fun p => ∀ c ∈ P, ¬∃ e : ℕ, p+1=c*2^e) (fun _ => Classical.propDecidable _) P
    have same : T' = T := by ext v; simp only [T',T,E,mem_filter]
    have rest (s : ℕ) (hs : s∈T.erase r) : H s ≤ D := by
      have st := mem_of_mem_erase hs
      obtain ⟨sr,ms,cs⟩ := hF s st
      have bound := hd n hn S hS h3 hq nq table hB hw (show T'.card ≤ L by simpa only [same] using roots) (F r) (H r) (F s) (H s)
        (show F r 0 ∈ T' by simpa only [same,root] using hr) (show F s 0 ∈ T' by simpa only [same,sr] using st)
        (by rw [root,sr]; exact (ne_of_mem_erase hs).symm) member chain ms cs
      omega
    have boundrest : ((T.erase r).biUnion I).card ≤ L*(D+1) := by
      calc _ ≤ ∑ s∈T.erase r,(I s).card := card_biUnion_le
           _ ≤ ∑ _s∈T.erase r,(D+1) := sum_le_sum (fun s hs => by
             have z : (I s).card ≤ (range (H s+1)).card := card_image_le
             have := rest s hs
             simp only [card_range] at z
             omega)
           _ = (T.erase r).card*(D+1) := by simp
           _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (erase_subset ..)).trans roots)
    let outside := n.primeFactors \ I r
    have sub : outside ⊆ (insert 2 S) ∪ (T.erase r).biUnion I := by
      intro p hp
      obtain ⟨hnp,hni⟩ := mem_sdiff.mp hp
      by_cases pp : p∈insert 2 S
      · exact mem_union_left _ pp
      have hpP : p∈P := mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => pp (mem_insert.mpr (Or.inl e)),hnp⟩,
        fun hs => pp (mem_insert_of_mem hs)⟩
      obtain ⟨s,hs,hi⟩ := mem_biUnion.mp (cover hpP)
      have ne : s≠r := by rintro rfl; exact hni hi
      exact mem_union_right _ (mem_biUnion.mpr ⟨s,mem_erase.mpr ⟨ne,hs⟩,hi⟩)
    have outcap : outside.card ≤ N := by
      have c := (card_le_card sub).trans (card_union_le ..)
      have ci := card_insert_le 2 S
      dsimp [N]; omega
    let powN (p : ℕ) := p^n.factorization p
    obtain ⟨x,hx⟩ := exterior_tuple outside powN N outcap
    have subI : I r ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact (elem _ (member _ (Nat.le_of_lt_succ (mem_range.mp hi)))).1
    have bal : (∏ j, (1+1/(x j:ℚ)))*(∏ j∈range (H r+1),(1+1/(F r j:ℚ)))=2 := by
      rw [hx]
      let w (p : ℕ) := 1+1/(powN p:ℚ)
      have prodI : (I r).prod w = ∏ j∈range (H r+1),(1+1/(F r j:ℚ)) := by
        rw [show I r=(range (H r+1)).image (F r) from rfl,prod_image (inj _ _ member chain)]
        apply prod_congr rfl
        intro i hi
        simp [powN,(elem _ (member i (Nat.le_of_lt_succ (mem_range.mp hi)))).2.2.2]
      rw [←prodI]
      change (n.primeFactors \ I r).prod w * (I r).prod w=2
      rw [prod_sdiff subI]
      simpa [w,powN] using balance_weight hn
    have ex (i : ℕ) (hi : i<H r) : ∃ t : ℕ, F r (i+1)+1=F r i*2^t := chain i hi
    choose! digit hdigit using ex
    have cap := hj (H r) (F r) digit x (fun i hi => (elem _ (member i hi)).2.1)
      (fun i hi => ⟨rise _ (member _ (by omega)) _ (member _ (by omega)) (chain i hi),
        (hdigit i hi).trans (Nat.mul_comm ..)⟩) bal
    exact cap.trans (le_max_left ..)
  have cardP : P.card ≤ L*(V+1) := by
    calc P.card ≤ (T.biUnion I).card := card_le_card cover
         _ ≤ ∑ r∈T,(I r).card := card_biUnion_le
         _ ≤ ∑ _r∈T,(V+1) := sum_le_sum fun r hr => by
           have c : (I r).card ≤ (range (H r+1)).card := card_image_le
           simp only [card_range] at c
           have := len r hr
           omega
         _ = T.card*(V+1) := by simp
         _ ≤ _ := Nat.mul_le_mul_right _ roots
  have cf : (range (k+1)).card ≤ P.card :=
    card_le_card_of_injOn f (fun i hi => mem i (Nat.le_of_lt_succ (mem_range.mp hi))) (inj _ _ mem edges)
  exact (Nat.le_of_succ_le (by simpa using cf)).trans (cardP.trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1
