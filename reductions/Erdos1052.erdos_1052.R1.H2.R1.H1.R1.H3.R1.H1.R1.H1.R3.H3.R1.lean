import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3

/-!
In a simple-prime chain, at most W steps arrive at a branching vertex.
Away from branches and repeated-prime divisors, each multiplier is a power
of two. We ask independently for the lengths of these dyadic runs and for
how often a single high-exponent core prime divides the shifts on a chain.
The corresponding frequency for every other core prime is bounded here
by its exact exponent. The proof supplies the explicit length bound.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1
open Finset

def H1 : Prop :=
  ∀ q B W : ℕ, ∃ D : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) →(∀ i < k, ∃ t : ℕ, f (i+1)+1 = f i * 2^t) → k ≤ D

def H2 : Prop :=
  ∀ q B W : ℕ, ∃ D : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) →(∀ i < k, f i ∣ f (i+1)+1) →
    ∀ r ∈ S, B+W < n.factorization r →
      ((Finset.range k).filter (fun i => r ∣ f (i+1)+1)).card ≤ D



theorem branch_count (P : Finset ℕ)
    (hu : ∀ c ∈ P, ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q) :
    (P.filter (fun p => 2 ≤ (P.filter (fun c => c ∣ p+1)).card)).card ≤
    (P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)).card := by
  classical
  let C := fun p : ℕ => P.filter (fun c => c ∣ p+1)
  have dis : (P : Set ℕ).PairwiseDisjoint C := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr ?_
    intro c hcp hcq
    exact hpq (hu c (mem_filter.mp hcp).1 p hp q hq (mem_filter.mp hcp).2 (mem_filter.mp hcq).2)
  have sumdeg : ∑ p ∈ P, (C p).card ≤ P.card := by
    rw [← Finset.card_biUnion dis]
    exact card_le_card (biUnion_subset.mpr (fun _ _ => filter_subset _ _))
  have hlow : ∑ p ∈ P, ((if 0 < (C p).card then 1 else 0) +
      (if 2 ≤ (C p).card then 1 else 0)) ≤ ∑ p ∈ P, (C p).card := by
    apply sum_le_sum
    intro p _
    split_ifs <;> omega
  rw [sum_add_distrib] at hlow
  have counts : (P.filter (fun p => 0 < (C p).card)).card +
      (P.filter (fun p => 2 ≤ (C p).card)).card ≤ P.card := by
    rw [Finset.card_filter (fun p => 0 < (C p).card) P, Finset.card_filter (fun p => 2 ≤ (C p).card) P]
    exact hlow.trans sumdeg
  have partition := Finset.card_filter_add_card_filter_not (s := P) (fun p => 0 < (C p).card)
  have empt (p : ℕ) : ¬ 0 < (C p).card ↔ ∀ c ∈ P, ¬c ∣ p+1 := by
    constructor
    · intro he c hc hd
      exact he (Finset.card_pos.mpr ⟨c,mem_filter.mpr ⟨hc,hd⟩⟩)
    · intro hh he
      obtain ⟨c,hc⟩ := Finset.card_pos.mp he
      exact hh c (mem_filter.mp hc).1 (mem_filter.mp hc).2
  simp only [empt] at partition
  change (P.filter (fun p => 2 ≤ (C p).card)).card ≤ _
  omega

theorem subrun_count {k D : ℕ} (good : ℕ → Prop) [DecidablePred good]
    (hrun : ∀ j : ℕ, j * (D+1) + (D+1) ≤ k →
      ∃ i : ℕ, j*(D+1) ≤ i ∧ i < j*(D+1)+(D+1) ∧ ¬good i) :
    k < (((range k).filter (fun i => ¬good i)).card + 1) * (D+1) := by
  classical
  let L := D+1
  have hL : 0 < L := by dsimp [L]; omega
  have witness (j : ℕ) (hj : j ∈ range (k/L)) :
      ∃ i : ℕ, j*L ≤ i ∧ i < (j+1)*L ∧ ¬good i := by
    have hj' := mem_range.mp hj
    have hk : (j+1)*L ≤ k := (Nat.le_div_iff_mul_le hL).mp (by omega)
    simpa only [Nat.add_mul,one_mul,L] using hrun j (by simpa [L,Nat.add_mul] using hk)
  choose! f hf1 hf2 hf3 using witness
  have hinj : k/L ≤ ((range k).filter (fun i => ¬good i)).card := by
    rw [← card_range (k/L)]
    apply card_le_card_of_injOn f
    · intro j hj
      have upper := hf2 j hj
      have hj' := mem_range.mp hj
      have hk : (j+1)*L ≤ k := (Nat.le_div_iff_mul_le hL).mp (by omega)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hf3 j hj⟩
    · intro x hx y hy heq
      have inter (x y : ℕ) (hx : x ∈ range (k/L)) (hy : y ∈ range (k/L)) (eq : f x = f y) : x ≤ y := by
        by_contra! hn
        have hv : (y+1)*L ≤ x*L := Nat.mul_le_mul_right L hn
        have h1 := hf1 x hx
        have h2 := hf2 y hy
        omega
      exact Nat.le_antisymm (inter x y hx hy heq) (inter y x hy hx heq.symm)
  exact (Nat.div_lt_iff_lt_mul hL).mp (by omega)

theorem dyadic_edge {n c p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {S P : Finset ℕ} (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hP : P = (n.primeFactors.erase 2).filter (fun r => r ∉ S))
    (hc : c ∈ P) (hp : p ∈ P) (hd : c ∣ p+1)
    (single : (P.filter (fun r => r ∣ p+1)).card < 2)
    (absent : ∀ r ∈ S, ¬r ∣ p+1) : ∃ j : ℕ, p+1 = c * 2^j := by
  classical
  have elem (r : ℕ) (hr : r ∈ P) : r.Prime ∧ r∈n.primeFactors ∧ r≠2 ∧ r∉S ∧ n.factorization r=1 := by
    rw [hP] at hr
    obtain ⟨hrem,hnot⟩ := mem_filter.mp hr
    obtain ⟨hr2,hrn⟩ := mem_erase.mp hrem
    have pr := Nat.prime_of_mem_primeFactors hrn
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hrn)
    have no : ¬2 ≤ n.factorization r := fun h => hnot ((hS _).mpr
      ⟨pr,hr2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    exact ⟨pr,hrn,hr2,hnot,by omega⟩
  have cc := elem c hc
  have pp := elem p hp
  have balance := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have dvdn := dvd_prod_of_mem (fun r => 1+r^n.factorization r) pp.2.1
  rw [balance,pp.2.2.2.2,pow_one,add_comm 1] at dvdn
  obtain ⟨k,hk⟩ := hd
  have pure : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬r ∣ k := by
    intro r hr h2 hrk
    have hshift : r ∣ p+1 := hk ▸ hrk.mul_left c
    have hrn : r ∣ n := (hr.dvd_mul.mp (hshift.trans dvdn)).resolve_left
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
    have here : r ∈ P := by rw [hP]; exact mem_filter.mpr ⟨mem_erase.mpr
      ⟨h2,Nat.mem_primeFactors.mpr ⟨hr,hrn,hn.2.ne'⟩⟩,fun h => absent r h hshift⟩
    have hrc : r=c := by
      apply Finset.card_le_one.mp (by omega : (P.filter (fun r => r ∣ p+1)).card ≤ 1) r
        (mem_filter.mpr ⟨here,hshift⟩) c (mem_filter.mpr ⟨hc,by exact ⟨k,hk⟩⟩)
    subst r
    have hsquare : c^2 ∣ 2*n := by rw [pow_two]; exact (hk ▸ (Nat.mul_dvd_mul_left c hrk) : c*c ∣ p+1).trans dvdn
    have hcop : Nat.Coprime c 2 := cc.1.coprime_iff_not_dvd.mpr (fun hd =>
      cc.2.2.1 ((Nat.prime_dvd_prime_iff_eq cc.1 Nat.prime_two).mp hd))
    exact cc.2.2.2.1 ((hS c).mpr ⟨cc.1,cc.2.2.1,(hcop.pow_left 2).dvd_of_dvd_mul_left hsquare⟩)
  obtain ⟨j,hj⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime pure
  exact ⟨j,hj ▸ hk⟩

theorem simple_charge {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime) (hr2 : r ≠ 2)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p ∈ n.primeFactors ∧ n.factorization p=1) :
    (P.filter (fun p => r ∣ p+1)).card ≤ n.factorization r := by
  let T := P.filter (fun p => r ∣ p+1)
  have sub : T ⊆ n.primeFactors := fun p hp => (hP p (mem_filter.mp hp).1).1
  have hdiv : r^T.card ∣ ∏ p ∈ T, (1+p^n.factorization p) := by
    rw [← prod_const]
    apply prod_dvd_prod_of_dvd
    intro p hp
    rw [(hP p (mem_filter.mp hp).1).2,pow_one,add_comm 1]
    exact (mem_filter.mp hp).2
  have hd := hdiv.trans (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hd
  have cop := hr.coprime_iff_not_dvd.mpr (fun d => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d))
  exact (hr.pow_dvd_iff_le_factorization hn.2.ne').mp ((cop.pow_left T.card).dvd_of_dvd_mul_left hd)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3.H3 := by
  classical
  intro pureBound coreBound q B W
  obtain ⟨L,hL⟩ := pureBound q B W
  obtain ⟨A,hA⟩ := coreBound q B W
  let V := max A (B+W)
  refine ⟨(W+B*V+1)*(L+1),?_⟩
  intro n hn S hS h3 hq hq3 table hB
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ S)
  intro P0 hW f k hmem hedge
  change (P.filter (fun p => ∀ c∈P, ¬c∣p+1)).card ≤ W at hW
  have elem (p : ℕ) (hp : p∈P) : p∈n.primeFactors ∧ p.Prime ∧ p≠2 ∧ n.factorization p=1 := by
    obtain ⟨hh,hpS⟩ := mem_filter.mp hp
    obtain ⟨hp2,hpn⟩ := mem_erase.mp hh
    have hp' := Nat.prime_of_mem_primeFactors hpn
    have hpos := hp'.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpn)
    have hnot : ¬ 2 ≤ n.factorization p := fun he => hpS ((hS _).mpr
      ⟨hp',hp2,(hp'.pow_dvd_iff_le_factorization hn.2.ne').mpr he⟩)
    exact ⟨hpn,hp',hp2,by omega⟩
  have mono : StrictMonoOn f (Set.Iic k) := by
    apply strictMonoOn_Iic_of_lt_succ
    intro i hi
    have u := elem _ (hmem i (by omega))
    have v := elem _ (hmem (i+1) (by omega))
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le u.2.1 u.2.2.1 v.2.1 v.2.2.1 (hedge i hi)
    have := u.2.1.two_le
    change f i < f (i+1)
    omega
  have count (test : ℕ → Prop) [DecidablePred test] :
      ((range k).filter (fun i => test (f (i+1)))).card ≤ (P.filter test).card := by
    apply card_le_card_of_injOn (fun i => f (i+1))
    · intro i hi
      obtain ⟨hm,hw⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hmem _ (by have := mem_range.mp hm; omega),hw⟩
    · intro i hi j hj he
      apply Nat.add_right_cancel (m:=1)
      exact mono.injOn (show i+1 ≤ k by have := mem_range.mp (mem_filter.mp hi).1; omega)
        (show j+1 ≤ k by have := mem_range.mp (mem_filter.mp hj).1; omega) he
  let branch := fun p => 2 ≤ (P.filter (fun c => c∣p+1)).card
  let Br := (range k).filter (fun i => branch (f (i+1)))
  let R := fun r => (range k).filter (fun i => r ∣ f (i+1)+1)
  have hbr : Br.card ≤ W := (count branch).trans ((branch_count P (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3.simple_unique hn hS)).trans hW)
  have per (r : ℕ) (hr : r∈S) : (R r).card ≤ V := by
    by_cases hh : B+W < n.factorization r
    · exact (hA n hn S hS h3 hq hq3 table hB hW f k hmem hedge r hr hh).trans (le_max_left _ _)
    · have er := (hS _).mp hr
      have h := simple_charge hn er.1 er.2.1 P (fun p hp => ⟨(elem p hp).1,(elem p hp).2.2.2⟩)
      exact (count (fun p => r ∣ p+1)).trans (h.trans ((Nat.le_of_not_gt hh).trans (le_max_right _ _)))
  have mixed : (S.biUnion R).card ≤ B*V := by
    calc (S.biUnion R).card ≤ ∑ r ∈ S,(R r).card := card_biUnion_le
      _ ≤ ∑ _r ∈ S,V := sum_le_sum per
      _ = S.card*V := by simp
      _ ≤ B*V := Nat.mul_le_mul_right _ hB
  let good := fun i => ∃ t : ℕ, f (i+1)+1 = f i * 2^t
  have allbad : (range k).filter (fun i => ¬good i) ⊆ Br ∪ S.biUnion R := by
    intro i hi
    obtain ⟨hm,hw⟩ := mem_filter.mp hi
    have hk := mem_range.mp hm
    by_cases hb : branch (f (i+1))
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,hb⟩)
    by_contra h
    have ha (r : ℕ) (hr : r∈S) : ¬r ∣ f (i+1)+1 := fun hh =>
      h (mem_union_right _ (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hm,hh⟩⟩))
    exact hw (dyadic_edge hn hS rfl (hmem i (by omega)) (hmem (i+1) (by omega)) (hedge i hk)
      (Nat.lt_of_not_ge hb) ha)
  have hbad := (card_le_card allbad).trans ((card_union_le _ _).trans (Nat.add_le_add hbr mixed))
  have hrun (j : ℕ) (hj : j*(L+1)+(L+1) ≤ k) :
      ∃ i : ℕ, j*(L+1) ≤ i ∧ i < j*(L+1)+(L+1) ∧ ¬good i := by
    by_contra! h
    let s := j*(L+1)
    have cap := hL n hn S hS h3 hq hq3 table hB hW (fun i => f (s+i)) (L+1)
      (fun i hi => hmem _ (by dsimp [s]; omega))
      (fun i hi => by have hh := h (s+i) (by omega) (by dsimp [s]; omega)
                      simpa only [good,Nat.add_assoc] using hh)
    omega
  exact (Nat.le_of_lt (subrun_count good hrun)).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hbad 1))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1
