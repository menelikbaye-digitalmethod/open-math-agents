import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-! A split of the binary source at one third of the exponent. Separate conservation of both components forces a gap in the possible successor products. -/
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le path_bound tail_bound exists_child)

private def BalanceAt (S : Finset ℕ) (u t : ℕ) : Prop :=
  u * (∏ p ∈ S, (p+1)) = t * ∏ p ∈ S, p

private lemma reverseStep {p w t : ℕ} {S : Finset ℕ} (hn : p ∉ S)
    (h : BalanceAt S (w*(p+1)) t) : BalanceAt (insert p S) (p*w) t := by
  unfold BalanceAt at *
  simp only [Finset.prod_insert hn]
  calc
    p*w*((p+1)* ∏ x ∈ S, (x+1)) = p*((w*(p+1))* ∏ x ∈ S, (x+1)) := by ring
    _ = t * (p * ∏ x ∈ S, x) := by rw [h]; ring

private lemma advanceStep {p w v t : ℕ} {S : Finset ℕ} (hn : p ∉ S) (hp : 0<p)
    (h : BalanceAt (insert p S) (p*w*v) t) : BalanceAt S (w*(p+1)*v) t := by
  unfold BalanceAt at *
  simp only [Finset.prod_insert hn] at h
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    p * ((w*(p+1)*v)* ∏ x ∈ S, (x+1)) = p*w*v*((p+1)* ∏ x ∈ S, (x+1)) := by ring
    _ = p * (t * ∏ x ∈ S, x) := by rw [h]; ring

private lemma splitBalanceAt (P : Finset ℕ) (hs : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (u v t : ℕ) (bal : BalanceAt P (u*v) t) :
    ∃ L R : Finset ℕ, ∃ a b : ℕ, Disjoint L R ∧ L ∪ R = P ∧ a*b=t ∧ BalanceAt L u a ∧ BalanceAt R v b := by
  induction P using Finset.induction_on_max generalizing u v t with
  | empty =>
    exact ⟨∅, ∅, u, v, by simp, by simp, by simpa [BalanceAt] using bal, by simp [BalanceAt], by simp [BalanceAt]⟩
  | insert p S lt ih =>
    have hn : p ∉ S := fun h => (lt p h).false
    have hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨prime, oddp⟩ := hs p (Finset.mem_insert_self ..)
    have seed : p ∣ u*v := by
      have d : p ∣ (u*v)*(∏ x ∈ insert p S, (x+1)) := by
        rw [bal, Finset.prod_insert hn]
        exact (Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_left _ _)
      rcases prime.dvd_mul.mp d with d | d
      · exact d
      · obtain ⟨x,hx,dx⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp d
        have h := two_mul_le prime oddp (hs x hx).1 (hs x hx).2 dx
        rcases Finset.mem_insert.mp hx with rfl | h'
        · have := prime.two_le; omega
        · have := lt x h'; omega
    rcases prime.dvd_mul.mp seed with ⟨w,rfl⟩ | ⟨w,rfl⟩
    · obtain ⟨L,R,a,b,dis,un,ab,fl,fr⟩ := ih hS _ _ _ (advanceStep hn prime.pos bal)
      have nR : p ∉ R := fun h => hn (un ▸ Finset.mem_union_right L h)
      have nL : p ∉ L := fun h => hn (un ▸ Finset.mem_union_left R h)
      exact ⟨insert p L,R,a,b, Finset.disjoint_insert_left.mpr ⟨nR,dis⟩,
        by rw [Finset.insert_union,un], ab, reverseStep nL fl, fr⟩
    · rw [Nat.mul_comm u] at bal
      obtain ⟨R,L,b,a,dis,un,ab,fr,fl⟩ := ih hS _ _ _ (advanceStep hn prime.pos bal)
      have nR : p ∉ R := fun h => hn (un ▸ Finset.mem_union_left L h)
      have nL : p ∉ L := fun h => hn (un ▸ Finset.mem_union_right R h)
      exact ⟨L,insert p R,a,b, Finset.disjoint_insert_right.mpr ⟨nL,dis.symm⟩,
        by rw [Finset.union_comm,Finset.insert_union,un], by rwa [mul_comm], fl, reverseStep nR fr⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_mul_le path_bound tail_bound exists_child B_step B_anti one_add_le_B two_pow_of_no_odd_prime)

private def gain (S : Finset ℕ) : ℚ := ∏ x ∈ S, (1+1/(x : ℚ))
private def ramp (x : ℕ) : ℚ := ((x : ℚ)+1)/((x : ℚ)-1)

private lemma gainMono {A B : Finset ℕ} (h : A ⊆ B) : gain A ≤ gain B := by
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro p _; positivity
  · intro p _ _
    have : (0 : ℚ) ≤ 1/(p : ℚ) := by positivity
    linarith

private lemma gainEquation {S : Finset ℕ} {d o : ℕ} (pos : ∀ p ∈ S, 0<p)
    (bal : BalanceAt S d o) : (d : ℚ) * gain S = o := by
  have rewriteOne {p : ℕ} (hp : 0<p) : 1+1/(p : ℚ) = ((p : ℚ)+1)/p := by
    have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  have hprod : (∏ p ∈ S, (p : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (pos p hp).ne'
  unfold BalanceAt at bal
  have eqr : (d : ℚ)*(∏ p ∈ S, ((p : ℚ)+1)) = o*∏ p ∈ S,(p : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, id_eq] using congrArg (fun n : ℕ => (n : ℚ)) bal
  unfold gain
  rw [Finset.prod_congr rfl (fun p hp => rewriteOne (pos p hp)), Finset.prod_div_distrib, ← mul_div_assoc]
  exact (div_eq_iff hprod).mpr eqr

private lemma gainAtLeastOne (S : Finset ℕ) : 1 ≤ gain S := by
  apply Finset.one_le_prod
  intro p _
  have : (0 : ℚ) ≤ 1/(p : ℚ) := by positivity
  linarith



private def Stock (T : Finset ℕ) (K : List ℕ) : Prop :=
  ∃ b : ℕ, (∏ p ∈ T, (p+1)) ∣ (2^b*K.prod)*(∏ p ∈ T,p)

private lemma listPrimeCount (K : List ℕ) (hs : ∀ r ∈ K, Nat.Prime r) :
    ArithmeticFunction.cardFactors K.prod = K.length := by
  induction K with
  | nil => simp
  | cons r xs ih =>
    have hp := hs r (by simp)
    have ot : ∀ t ∈ xs,t.Prime := fun t h => hs t (List.mem_cons_of_mem _ h)
    have nz : xs.prod ≠ 0 := List.prod_ne_zero (fun ht => (ot 0 ht).ne_zero rfl)
    simp [ArithmeticFunction.cardFactors_mul hp.ne_zero nz,
      ArithmeticFunction.cardFactors_apply_prime hp, ih ot, Nat.add_comm]

private lemma terminalCount {C T : Finset ℕ} {K : List ℕ} {g : ℕ → ℕ}
    (sub : C ⊆ T) (primeT : ∀ p ∈ T,Nat.Prime p)
    (weights : ∀ p ∈ C,(g p).Prime ∧ g p ≠ 2 ∧ g p ∉ T ∧ g p ∣ p+1)
    (primeK : ∀ r ∈ K,Nat.Prime r) (h : Stock T K) : C.card ≤ K.length := by
  obtain ⟨b,hd⟩ := h
  let v := ∏ p ∈ C,g p
  have dvd : v ∣ (2^b*K.prod)*(∏ p ∈ T,p) :=
    ((Finset.prod_dvd_prod_of_dvd g (fun p => p+1) (fun p hp => (weights p hp).2.2.2)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun p => p+1) sub)).trans hd
  have copT : Nat.Coprime v (∏ p ∈ T,p) := by
    apply Nat.Coprime.prod_left
    intro q hq
    apply Nat.Coprime.prod_right
    intro p hp
    exact (Nat.coprime_primes (weights q hq).1 (primeT p hp)).mpr
      (fun eq => (weights q hq).2.2.1 (by simpa only [eq] using hp))
  have cop2 : Nat.Coprime v (2^b) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.prod_left
    intro q hq
    exact (Nat.coprime_primes (weights q hq).1 Nat.prime_two).mpr (weights q hq).2.1
  have dv := cop2.dvd_of_dvd_mul_left (copT.dvd_of_dvd_mul_right dvd)
  have kl := (Nat.primeFactorsList_sublist_of_dvd dv
    (List.prod_ne_zero (fun ht => (primeK 0 ht).ne_zero rfl))).length_le
  have vl : ArithmeticFunction.cardFactors v=C.card := by
    have perm : (C.toList.map g).prod=v := by simp [v]
    rw [←perm,listPrimeCount]
    · simp
    · intro r hr
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      exact (weights p (by simpa using hp)).1
  change ArithmeticFunction.cardFactors v ≤ ArithmeticFunction.cardFactors K.prod at kl
  rwa [vl,listPrimeCount K primeK] at kl

private lemma stockTail {T : Finset ℕ} {K : List ℕ} {m : ℕ}
    (regular : ∀ p ∈ T,p.Prime ∧ p ≠ 2) (primeK : ∀ r ∈ K,r.Prime)
    (apart : ∀ r ∈ K, r ∉ T) (hs : Stock T K) (m4 : 4 ≤ m) (floor : ∀ p ∈ T,m ≤ p) :
    gain T ≤ ramp m ^ K.length * (((m : ℚ)+1)/((m : ℚ)-3)) := by
  classical
  obtain ⟨g,chooseG⟩ := exists_child (∅ : Finset ℕ)
  let L := T.filter fun p => g p ∉ T
  let C := L.filter fun p => g p ≠ 1
  let E := L.filter fun p => g p=1
  have hpG {p} (hn : g p ≠ 1) := (chooseG p).2.2.1 hn
  have nt {p} (h : g p ∈ T) := (regular _ h).1.ne_one
  have step {p} (hp : p ∈ T) (hn : g p ≠ 1) : 2*g p ≤ p+1 :=
    two_mul_le (hpG hn).1 (hpG hn).2.1 (regular _ hp).1 (regular _ hp).2 (chooseG p).1
  have sf : Squarefree (∏ p ∈ T,p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime _ (fun p hp => (regular p hp).1.squarefree)
    intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (regular p hp).1 (regular q hq).1).mpr ne)
  have inject {x y : ℕ} (hx : x ∈ T) (hy : y ∈ T) (hg : g x ∈ T) (eq : g x=g y) : x=y := by
    by_contra ne
    have pr := (regular _ hg).1
    have sub : ({x,y} : Finset ℕ) ⊆ T := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    have dup : g x*g x ∣ ∏ p ∈ ({x,y} : Finset ℕ),(p+1) := by
      simpa only [Finset.prod_pair ne] using Nat.mul_dvd_mul (chooseG x).1 (show g x ∣ y+1 by rw [eq]; exact (chooseG y).1)
    obtain ⟨b,hb⟩ := hs
    have twice := (dup.trans (Finset.prod_dvd_prod_of_subset _ _ _ sub)).trans hb
    have ck : Nat.Coprime (g x) K.prod := Nat.coprime_list_prod_right_iff.mpr
      (fun z hz => (Nat.coprime_primes pr (primeK z hz)).mpr (fun he => apart z hz (he ▸ hg)))
    have c2 := ((Nat.coprime_primes pr Nat.prime_two).mpr (regular _ hg).2).pow_right b
    have cc := c2.mul_right ck
    exact Nat.squarefree_iff_prime_squarefree.mp sf _ pr ((cc.mul_left cc).dvd_of_dvd_mul_left twice)
  have chain : gain T ≤ ∏ p ∈ L,ramp p := by
    apply path_bound g ramp _ T rfl (fun p hp => (regular p hp).1.pos)
    · intro p hp hgp
      have := step hp (nt hgp)
      have := (regular _ hgp).1.two_le
      omega
    · exact fun _ hx _ hy hg e => inject hx hy hg e
    · exact fun p hp => one_add_le_B (regular p hp).1.two_le
    · exact fun p hp hg => B_step (regular _ hg).1.two_le (step hp (nt hg))
  have ltT {p} (h : p ∈ L) := (Finset.mem_filter.mp h).1
  have cnt : C.card ≤ K.length := terminalCount (fun p hp => ltT (Finset.mem_filter.mp hp).1)
    (fun p hp => (regular p hp).1)
    (fun p hp => ⟨(hpG (Finset.mem_filter.mp hp).2).1,(hpG (Finset.mem_filter.mp hp).2).2.1,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,(chooseG p).1⟩) primeK hs
  have mq : (4:ℚ) ≤ m := by exact_mod_cast m4
  have mr : 1 ≤ ramp m := by unfold ramp; rw [le_div_iff₀ (by linarith)]; linarith
  have pos {p : ℕ} (hp : p ∈ T) : 0 ≤ ramp p := by
    have pq : (2:ℚ) ≤ p := by exact_mod_cast (regular p hp).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  have bounded : (∏ p ∈ C,ramp p) ≤ ramp m^K.length := by
    calc
      _ ≤ ∏ _p ∈ C,ramp m := Finset.prod_le_prod (fun p hp => pos (ltT (Finset.mem_filter.mp hp).1))
        (fun p hp => B_anti (by omega) (floor p (ltT (Finset.mem_filter.mp hp).1)))
      _ = ramp m ^ C.card := by simp
      _ ≤ _ := pow_le_pow_right₀ mr cnt
  have pure {p} (hp : p ∈ E) : ∃ j : ℕ,p+1=2^j := by
    apply two_pow_of_no_odd_prime
    intro r pr nr h
    exact Finset.notMem_empty _ ((chooseG p).2.1 (Finset.mem_filter.mp hp).2 r pr nr h)
  have ends := tail_bound E.card E m rfl m4 (fun p hp => floor p (ltT (Finset.mem_filter.mp hp).1))
    (by
      intro p hp q hq h
      obtain ⟨i,hi⟩ := pure hp
      obtain ⟨j,hj⟩ := pure hq
      have diff : i<j := by by_contra! e; have := Nat.pow_le_pow_right (by decide : 0<2) e; omega
      have v := Nat.pow_le_pow_right (by decide : 0<2) (show i+1 ≤ j by omega)
      rw [pow_succ] at v
      omega)
  have decomp : (∏ p ∈ L,ramp p)=(∏ p ∈ C,ramp p)*(∏ p ∈ E,ramp p) := by
    simpa [C,E] using (Finset.prod_filter_mul_prod_filter_not L (fun p => g p ≠ 1) ramp).symm
  exact chain.trans (decomp.le.trans (mul_le_mul bounded ends
    (Finset.prod_nonneg (fun p hp => pos (ltT (Finset.mem_filter.mp hp).1))) (pow_nonneg (by linarith) _)))


private def splitChoices : List ℕ → List (ℕ × List ℕ)
  | [] => [(1,[])]
  | p::xs => (splitChoices xs).flatMap fun e => [(e.1,p::e.2),(p*e.1,e.2)]

private lemma choiceComplete (K : List ℕ) (pr : ∀ p ∈ K,Nat.Prime p) {d : ℕ} (div : d ∣ K.prod) :
    ∃ R, (d,R) ∈ splitChoices K ∧ d*R.prod=K.prod ∧ ∀ x ∈ R,x ∈ K := by
  induction K generalizing d with
  | nil =>
    have : d=1 := Nat.dvd_one.mp div
    subst d
    exact ⟨[],by simp [splitChoices],by simp,by simp⟩
  | cons p K ih =>
    have hp := pr p (by simp)
    have old := fun x hx => pr x (List.mem_cons_of_mem p hx)
    by_cases pd : p ∣ d
    · obtain ⟨w,rfl⟩ := pd
      have dw := Nat.dvd_of_mul_dvd_mul_left hp.pos (show p*w ∣ p*K.prod from div)
      obtain ⟨R,mem,eq,sub⟩ := ih old dw
      refine ⟨R,List.mem_flatMap.mpr ⟨(w,R),mem,by simp⟩,?_,fun x hx => List.mem_cons_of_mem _ (sub x hx)⟩
      simp only [List.prod_cons,mul_assoc,eq]
    · have cp := (hp.coprime_iff_not_dvd.mpr pd).symm
      obtain ⟨R,mem,eq,sub⟩ := ih old (cp.dvd_of_dvd_mul_left (show d ∣ p*K.prod from div))
      refine ⟨p::R,List.mem_flatMap.mpr ⟨(d,R),mem,by simp⟩,?_,?_⟩
      · simp only [List.prod_cons]
        rw [mul_left_comm,eq]
      · intro x hx
        exact (List.mem_cons.mp hx).elim (fun e => e ▸ List.mem_cons_self ..) (fun h => List.mem_cons_of_mem _ (sub x h))

private lemma peelStock {T : Finset ℕ} {K : List ℕ} {p : ℕ} (hp : p ∈ T)
    (pmin : ∀ x ∈ T,p ≤ x) (reg : ∀ x ∈ T,x.Prime ∧ x ≠ 2) (pr : ∀ x ∈ K,Nat.Prime x)
    (hs : Stock T K) :
    ∃ j d R, (d,R) ∈ splitChoices K ∧ p+1 = 2^j*d ∧ 0<d ∧
      (∀ x ∈ R,x ∈ K) ∧ Stock (T.erase p) (p::R) := by
  obtain ⟨b,h⟩ := hs
  obtain ⟨j,d,od,split⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
  have po := (reg p hp).1.odd_of_ne_two (reg p hp).2
  have j0 : j ≠ 0 := by
    rintro rfl
    simp only [pow_zero,one_mul] at split
    have := Nat.odd_iff.mp od
    have := Nat.odd_iff.mp po
    omega
  have dp : 0<d := Nat.pos_of_ne_zero (by rintro rfl; simp at split)
  have dl : d<p := by
    have two := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ j by omega)
    have t := Nat.mul_le_mul_right d two
    have := (reg p hp).1.two_le
    simp only [pow_one] at t
    omega
  have dc : Nat.Coprime d (∏ q ∈ T,q) := Nat.Coprime.prod_right (fun q hq =>
    ((reg q hq).1.coprime_iff_not_dvd.mpr (fun dv => (Nat.le_of_dvd dp dv).not_gt (dl.trans_le (pmin q hq)))).symm)
  have d2 : Nat.Coprime d (2^b) := (Nat.coprime_two_right.mpr od).pow_right _
  have hd : d ∣ p+1 := ⟨2^j,split.trans (Nat.mul_comm _ _)⟩
  have dK := d2.dvd_of_dvd_mul_left (dc.dvd_of_dvd_mul_right
    ((hd.trans (Finset.dvd_prod_of_mem (fun q => q+1) hp)).trans h))
  obtain ⟨R,mem,eq,sub⟩ := choiceComplete K pr dK
  refine ⟨j,d,R,mem,split,dp,sub,b,?_⟩
  have less : d*(∏ y ∈ T.erase p,(y+1)) ∣ ∏ y ∈ T,(y+1) := by
    rw [←Finset.mul_prod_erase T (fun y => y+1) hp]
    exact Nat.mul_dvd_mul_right hd _
  apply Nat.dvd_of_mul_dvd_mul_left dp
  calc
    d*(∏ y ∈ T.erase p,(y+1)) ∣ (2^b*K.prod)*(∏ y ∈ T,y) := less.trans h
    _ = d*((2^b*(p::R).prod)*(∏ y ∈ T.erase p,y)) := by
      rw [←eq,←Finset.mul_prod_erase T (fun y => y) hp,List.prod_cons]
      ring

private def unitScale : ℕ := 2^60

private def cutHeight (lo n d k : ℕ) : ℕ :=
  (2*k+5)*n*unitScale/(lo*d-n*unitScale)+2*k+12

private def intervalCheck (lo hi : ℕ) (ban : List ℕ) : ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel+1, K, m, n, d =>
    let h := cutHeight lo n d K.length
    decide (4 ≤ h ∧ n*(h+1)^(K.length+1)*unitScale < lo*d*(h-1)^K.length*(h-3)) &&
    (splitChoices K).eraseDups.all fun e =>
      (List.range (h.log2+1)).all fun j =>
        let p := 2^j*e.1-1
        !(decide (m ≤ p ∧ p<h ∧ p ∉ ban ∧ n*(p+1)*unitScale ≤ hi*d*p) &&
          decide (2 ≤ p ∧ p.minFac=p)) ||
        intervalCheck lo hi ban fuel (p::e.2) (p+1) (n*(p+1)) (d*p)


private def normalCore : Finset ℕ := {5,7,11,13,23,31,131,389,2851,101917}

private lemma stripNineteen {a : ℕ} {P : Finset ℕ} (big : 22 ≤ a) (sub : normalCore ⊆ P)
    (h : (2^a+1)*(1+3^19)*(∏ p ∈ P,(p+1))=2^(a+1)*3^19*(∏ p ∈ P,p)) :
    BalanceAt (P \ normalCore) (2^a+1) (2^(a-22)*3^14) := by
  have num : (∏ p ∈ normalCore,(p+1)) = 92672459919914434560 := by decide
  have den : (∏ p ∈ normalCore,p) = 52839458385951682445 := by decide
  have left := Finset.prod_sdiff (f:=fun p => p+1) sub
  have right := Finset.prod_sdiff (f:=fun p => p) sub
  rw [num] at left
  rw [den] at right
  have ex : (2:ℕ)^(a+1)=2^(a-22)*2^23 := by rw [←pow_add]; congr 1; omega
  rw [←left,←right,ex] at h
  unfold BalanceAt
  ring_nf at h ⊢
  omega

private lemma ternaryOutput {o a : ℕ} (h : o ∣ 2^a*3^14) :
    ∃ i j : ℕ, j ≤ 14 ∧ o=2^i*3^j := by
  have nz : o ≠ 0 := by rintro rfl; simp at h
  obtain ⟨i,s,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have ds : s ∣ 2^a*3^14 := (show s ∣ o from ⟨2^i,by rw [eq,mul_comm]⟩).trans h
  obtain ⟨j,jl,ej⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    (((Nat.coprime_two_right.mpr odd).pow_right a).dvd_of_dvd_mul_left ds)
  exact ⟨i,j,jl,by rw [eq,ej]⟩

private lemma outputValuation (i j : ℕ) : (2^i*3^j : ℕ).factorization 3 = j := by
  rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp [Nat.factorization_pow, Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization Nat.prime_three,
    Finsupp.smul_apply]

private lemma positiveTernary {T : Finset ℕ} {D i j : ℕ} (div : 3 ∣ D)
    (simple : ∀ p ∈ T,p.Prime ∧ p ≠ 3) (h : BalanceAt T D (2^i*3^j)) : 0<j := by
  by_contra! zero
  have z : j=0 := by omega
  rw [z,pow_zero,mul_one] at h
  have d : 3 ∣ D*∏ p ∈ T,(p+1) := div.mul_right _
  rw [h] at d
  have pd := ((Nat.coprime_primes Nat.prime_three Nat.prime_two).mpr (by decide)).pow_right i
  obtain ⟨p,mem,edge⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp (pd.dvd_of_dvd_mul_left d)
  exact (simple p mem).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (simple p mem).1).mp edge).symm

private def tolerance : ℕ := 2^65
private def NearSource (s d : ℕ) : Prop :=
  tolerance*2^s ≤ (tolerance+1)*d ∧ tolerance*d ≤ (tolerance+1)*2^s

private lemma sourceForms {b : ℕ} (large : 65 ≤ b) (odd : Odd b) :
    let x := (2:ℕ)^b
    let v := x*x-x+1
    (x+1)*v = 2^(3*b)+1 ∧ 3 ∣ x+1 ∧ 3 ∣ v ∧ NearSource b (x+1) ∧ NearSource (2*b) v := by
  let x := (2:ℕ)^b
  let v := x*x-x+1
  change (x+1)*v=2^(3*b)+1 ∧ _
  have big : tolerance ≤ x := Nat.pow_le_pow_right (by decide : 0<2) large
  have xp : 2 ≤ x := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ b by omega)
  have xle : x ≤ x*x := by nlinarith
  have e3 : (2:ℕ)^(3*b)=x*x*x := by rw [Nat.mul_comm 3,pow_mul]; dsimp [x]; ring
  have e2 : (2:ℕ)^(2*b)=x*x := by rw [Nat.mul_comm 2,pow_mul]; dsimp [x]; ring
  have hd : 3 ∣ x+1 := by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2:ℕ) 1
  have eqq : v+x=x*x+1 := by dsimp [v]; omega
  refine ⟨?_,hd,?_,?_,?_⟩
  · rw [e3]
    nlinarith only [eqq, congrArg (fun z : ℕ => x*z) eqq]
  · change 3 ∣ v
    have de : v=(x+1)*(x-2)+3 := by
      have t := Nat.sub_add_cancel xp
      nlinarith only [eqq,t,congrArg (fun z : ℕ => x*z) t]
    rw [de]
    exact dvd_add (hd.mul_right _) (dvd_refl 3)
  · change tolerance*x ≤ (tolerance+1)*(x+1) ∧ tolerance*(x+1) ≤ (tolerance+1)*x
    constructor <;> nlinarith only [big]
  · change tolerance*2^(2*b) ≤ (tolerance+1)*v ∧ tolerance*v ≤ (tolerance+1)*2^(2*b)
    rw [e2]
    constructor
    · nlinarith only [eqq,big,Nat.mul_le_mul_right (x-1) big, congrArg (fun t : ℕ => tolerance*t) eqq,
        Nat.sub_add_cancel (show 1 ≤ x by omega), congrArg (fun y : ℕ => x*y) (Nat.sub_add_cancel (show 1 ≤ x by omega)),
        congrArg (fun y : ℕ => tolerance*y) (Nat.sub_add_cancel (show 1 ≤ x by omega))]
    · nlinarith only [eqq, congrArg (fun t : ℕ => tolerance*t) eqq, xp, Nat.mul_le_mul_left tolerance (show 1 ≤ x by omega)]

private def exponentCases (j l : ℕ) : Prop :=
  (j=2 ∧ l=3) ∨ (j=7 ∧ l=11) ∨ (j=12 ∧ l=19) ∨ (j=14 ∧ l=22)
private instance (j l : ℕ) : Decidable (exponentCases j l) := by unfold exponentCases; infer_instance

set_option maxRecDepth 4000 in
private lemma dyadicTable : (List.range 15).all (fun j => (List.range 24).all (fun l =>
    decide (0<j → 1000*2^l ≤ 1001*3^j → 7000*3^j<8008*2^l → exponentCases j l))) = true := by decide +kernel

private lemma classifyOutput {d s i j : ℕ} (near : NearSource s d) (j0 : 0<j) (jl : j ≤ 14)
    (lower : d ≤ 2^i*3^j) (upper : 7*(2^i*3^j)<8*d) :
    ∃ l, s=i+l ∧ exponentCases j l := by
  have rough1 : 1000*2^s ≤ 1001*d := by
    have h := near.1
    unfold tolerance at h
    omega
  have rough2 : 1000*d ≤ 1001*2^s := by
    have h := near.2
    unfold tolerance at h
    omega
  have ij : i ≤ s := by
    by_contra! bigger
    have pw := Nat.pow_le_pow_right (by decide : 0<2) (show s+1 ≤ i by omega)
    rw [pow_succ] at pw
    have t : 2^i ≤ 2^i*3^j := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  let l := s-i
  have de : s=i+l := by dsimp [l]; omega
  have mul := congrArg (fun z : ℕ => 2^z) de
  rw [pow_add] at mul
  have low : 1000*2^l ≤ 1001*3^j := by
    apply Nat.le_of_mul_le_mul_left (c:=2^i) _ (by positivity)
    nlinarith only [rough1, Nat.mul_le_mul_left 1001 lower, mul, congrArg (fun z : ℕ => 1000*z) mul]
  have high : 7000*3^j<8008*2^l := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    nlinarith only [Nat.mul_lt_mul_left (by decide : 0<1000) |>.mpr upper, rough2,
      congrArg (fun z : ℕ => 8008*z) mul]
  have l24 : l<24 := by
    by_contra! u
    have t := Nat.pow_le_pow_right (by decide : 0<2) u
    have v := Nat.pow_le_pow_right (by decide : 0<3) jl
    norm_num at t v
    omega
  exact ⟨l,de,of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp dyadicTable j
    (List.mem_range.mpr (by omega))) l (List.mem_range.mpr l24)) j0 low high⟩


private lemma capAsRatio {h k n d lo : ℕ} (h4 : 4 ≤ h) (dp : 0<d)
    (certificate : n*(h+1)^(k+1)*unitScale < lo*d*(h-1)^k*(h-3)) :
    (n:ℚ)/d*(ramp h^k*((h:ℚ)+1)/((h:ℚ)-3)) < (lo:ℚ)/unitScale := by
  have hq : (4:ℚ) ≤ h := by exact_mod_cast h4
  have dq : (0:ℚ)<d := by exact_mod_cast dp
  have sq : (0:ℚ)<(unitScale:ℚ) := by norm_num [unitScale]
  have v := (show (n:ℚ)*((h+1:ℕ):ℚ)^(k+1)*(unitScale:ℚ) <
      lo*(d:ℚ)*((h-1:ℕ):ℚ)^k*((h-3:ℕ):ℚ) by exact_mod_cast certificate)
  push_cast [Nat.cast_sub (show 1 ≤ h by omega),Nat.cast_sub (show 3 ≤ h by omega)] at v
  have eq : (n:ℚ)/d*(ramp h^k*((h:ℚ)+1)/((h:ℚ)-3)) =
      n*((h:ℚ)+1)^(k+1)/(d*((h:ℚ)-1)^k*((h:ℚ)-3)) := by
    unfold ramp
    rw [div_pow,pow_succ]
    field_simp [ne_of_gt dq,ne_of_gt (show (0:ℚ)<h-1 by linarith),ne_of_gt (show (0:ℚ)<h-3 by linarith)] <;> ring
  rw [eq,div_lt_div_iff₀ (mul_pos (mul_pos dq (pow_pos (by linarith) _)) (by linarith)) sq]
  nlinarith only [v]

private lemma scaledStep {T : Finset ℕ} {p d n : ℕ} (hp : p ∈ T) (positive : 0<p) (dp : 0<d) :
    (n:ℚ)/d*gain T = ((n*(p+1):ℕ):ℚ)/(d*p:ℕ)*gain (T.erase p) := by
  have pq : (p:ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  have dq : (d:ℚ) ≠ 0 := by exact_mod_cast dp.ne'
  unfold gain
  rw [← Finset.mul_prod_erase T (fun y => (1+1/(y:ℚ))) hp]
  push_cast
  field_simp <;> ring

private lemma replaySound (lo hi : ℕ) (ban : List ℕ) (fuel : ℕ) :
    ∀ (T : Finset ℕ) (K : List ℕ) (m n d : ℕ),
    (∀ p ∈ T,p.Prime ∧ p ≠ 2) → (∀ r ∈ K,r.Prime ∧ r < m) → Stock T K →
    (∀ p ∈ T,m ≤ p ∧ p ∉ ban) → 0<n → 0<d →
    (lo:ℚ)/unitScale ≤ (n:ℚ)/d*gain T → (n:ℚ)/d*gain T ≤ (hi:ℚ)/unitScale →
    intervalCheck lo hi ban fuel K m n d = true → False := by
  induction fuel with
  | zero => intro T K m n d _ _ _ _ _ _ _ _ h; contradiction
  | succ fuel ih =>
    intro T K m n d reg pk budget domain np dp lw uw pass
    let h := cutHeight lo n d K.length
    obtain ⟨numeric,choices⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨h4,cert⟩ := of_decide_eq_true numeric
    by_cases above : ∀ p ∈ T,h ≤ p
    · have tail := stockTail reg (fun r hr => (pk r hr).1) (fun r hr inT =>
        (pk r hr).2.not_ge (domain r inT).1) budget h4 above
      have nd : 0 ≤ (n:ℚ)/d := by positivity
      have lim := capAsRatio h4 dp cert
      have mass := mul_le_mul_of_nonneg_left tail nd
      exact (not_lt_of_ge lw) (mass.trans_lt (by simpa only [mul_div_assoc] using lim))
    · push_neg at above
      obtain ⟨small,mem,less⟩ := above
      let p := T.min' ⟨small,mem⟩
      have hp : p ∈ T := T.min'_mem _
      have pm : ∀ q ∈ T,p ≤ q := fun q hq => T.min'_le q hq
      have ph := (pm small mem).trans_lt less
      obtain ⟨j,w,R,selected,part,wp,rsub,smaller⟩ := peelStock hp pm reg (fun t ht => (pk t ht).1) budget
      have jlim : j < h.log2+1 := by
        have mul := Nat.le_mul_of_pos_right (2^j) wp
        have powLe : 2^j ≤ h := by omega
        exact Nat.lt_succ_of_le ((Nat.le_log2 (show h ≠ 0 by omega)).mpr powLe)
      have certRow := List.all_eq_true.mp (List.all_eq_true.mp choices (w,R) (by simpa using selected))
        j (List.mem_range.mpr jlim)
      have value : 2^j*w-1=p := by omega
      simp only [value] at certRow
      have eq := scaledStep (n:=n) hp (reg p hp).1.pos dp
      rw [eq] at lw uw
      have sp : 0<d*p := Nat.mul_pos dp (reg p hp).1.pos
      have gainlo : ((n*(p+1):ℕ):ℚ)/(d*p:ℕ) ≤ (hi:ℚ)/unitScale := by
        have le := mul_le_mul_of_nonneg_left (gainAtLeastOne (T.erase p))
          (show (0:ℚ) ≤ ((n*(p+1):ℕ):ℚ)/(d*p:ℕ) by positivity)
        simpa using le.trans uw
      have ni : n*(p+1)*unitScale ≤ hi*d*p := by
        have v := (div_le_div_iff₀ (by exact_mod_cast sp) (by norm_num [unitScale])).mp gainlo
        have w : n*(p+1)*unitScale ≤ hi*(d*p) := by exact_mod_cast v
        simpa only [mul_assoc] using w
      have can : decide (m ≤ p ∧ p < h ∧ p ∉ ban ∧ n*(p+1)*unitScale ≤ hi*d*p) = true :=
        decide_eq_true ⟨(domain p hp).1,ph,(domain p hp).2,ni⟩
      dsimp only [h] at can
      have pp : decide (2 ≤ p ∧ p.minFac=p)=true := decide_eq_true (Nat.prime_def_minFac.mp (reg p hp).1)
      have go : intervalCheck lo hi ban fuel (p::R) (p+1) (n*(p+1)) (d*p)=true := by
        simpa only [can,pp,Bool.and_self,Bool.not_true,Bool.false_or] using certRow
      apply ih (T.erase p) (p::R) (p+1) (n*(p+1)) (d*p)
        (fun r hr => reg r (Finset.mem_of_mem_erase hr)) _ smaller _ (by positivity) sp lw uw go
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hR
        · exact ⟨(reg _ hp).1,by omega⟩
        · exact ⟨(pk r (rsub r hR)).1,by have := (pk r (rsub r hR)).2; have := (domain p hp).1; omega⟩
      · intro r hr
        have a := Finset.mem_erase.mp hr
        exact ⟨by have := pm r a.2; omega,(domain r a.2).2⟩

private def denied : List ℕ := [3,5,7,11,13,23,31,131,389,2851,101917]
private def targetValue (j : ℕ) := if j=2 then 9*2^57 else 2187*2^49
private def withOmission (j : ℕ) := if j=2 then denied else 17::denied



private def CasesHold {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a::as => P a ∧ CasesHold P as

private lemma holdsAt {α : Type} {P : α → Prop} {L : List α} (all : CasesHold P L)
    {x : α} (mem : x ∈ L) : P x := by
  induction L with
  | nil => simp at mem
  | cons a L ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact all.1
    · exact ih all.2 later

private def rowCoverage (lo hi : ℕ) (ban : List ℕ) (K : List ℕ) (m n d : ℕ)
    (children : List (ℕ × List ℕ)) : Bool :=
  let h := cutHeight lo n d K.length
  decide (4 ≤ h ∧ n*(h+1)^(K.length+1)*unitScale < lo*d*(h-1)^K.length*(h-3)) &&
  (splitChoices K).eraseDups.all fun e =>
    (List.range (h.log2+1)).all fun j =>
      let p := 2^j*e.1-1
      !(decide (m ≤ p ∧ p<h ∧ p ∉ ban ∧ n*(p+1)*unitScale ≤ hi*d*p) &&
        decide (2 ≤ p ∧ p.minFac=p)) || decide ((p,e.2) ∈ children)

private lemma verifiedRow {lo hi m n d fuel : ℕ} {ban K : List ℕ} {children : List (ℕ × List ℕ)}
    (cover : rowCoverage lo hi ban K m n d children = true)
    (kids : CasesHold (fun e : ℕ × List ℕ =>
      intervalCheck lo hi ban fuel (e.1::e.2) (e.1+1) (n*(e.1+1)) (d*e.1) = true) children) :
    intervalCheck lo hi ban (fuel+1) K m n d = true := by
  obtain ⟨cap,rows⟩ := Bool.and_eq_true_iff.mp cover
  apply Bool.and_eq_true_iff.mpr
  refine ⟨cap,List.all_eq_true.mpr ?_⟩
  intro e he
  apply List.all_eq_true.mpr
  intro j hj
  have real := List.all_eq_true.mp (List.all_eq_true.mp rows e he) j hj
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp real with excluded | live
  · exact Or.inl excluded
  · exact Or.inr (holdsAt kids (of_decide_eq_true live))


private def offersDivisor (p : ℕ) (factors : List ℕ) : Bool :=
  factors.any fun v => decide (1<v ∧ v<p ∧ p%v=0)

private lemma rejectedByDivisor {p : ℕ} {factors : List ℕ} (h : offersDivisor p factors=true) :
    ¬(2 ≤ p ∧ p.minFac=p) := by
  intro positive
  obtain ⟨v,_,yes⟩ := List.any_eq_true.mp h
  obtain ⟨lower,upper,residue⟩ := of_decide_eq_true yes
  have pr := Nat.prime_def_minFac.mpr positive
  have choices := (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero residue)
  omega

private def factorRows (lo hi m n d : ℕ) (K ban factors : List ℕ) (kids : List (ℕ × List ℕ)) : Bool :=
  let h := cutHeight lo n d K.length
  decide (4 ≤ h ∧ n*(h+1)^(K.length+1)*unitScale < lo*d*(h-1)^K.length*(h-3)) &&
  (splitChoices K).eraseDups.all fun e =>
    (List.range (h.log2+1)).all fun j =>
      let p := 2^j*e.1-1
      !(decide (m ≤ p ∧ p<h ∧ p ∉ ban ∧ n*(p+1)*unitScale ≤ hi*d*p)) ||
        decide ((p,e.2) ∈ kids) || offersDivisor p factors

private lemma rearrangeTests {a b c f : Bool} (w : (!a || c || f)=true)
    (hf : f=true → b=false) : (!(a && b) || c)=true := by
  cases a <;> cases b <;> cases c <;> cases f <;> simp_all

private lemma factoredRow {lo hi m n d fuel : ℕ} {ban K factors : List ℕ} {children : List (ℕ × List ℕ)}
    (cover : factorRows lo hi m n d K ban factors children = true)
    (kids : CasesHold (fun e : ℕ × List ℕ =>
      intervalCheck lo hi ban fuel (e.1::e.2) (e.1+1) (n*(e.1+1)) (d*e.1) = true) children) :
    intervalCheck lo hi ban (fuel+1) K m n d = true := by
  apply verifiedRow (children:=children) _ kids
  obtain ⟨cap,rows⟩ := Bool.and_eq_true_iff.mp cover
  apply Bool.and_eq_true_iff.mpr
  refine ⟨cap,List.all_eq_true.mpr ?_⟩
  intro e he
  apply List.all_eq_true.mpr
  intro j hj
  apply rearrangeTests (List.all_eq_true.mp (List.all_eq_true.mp rows e he) j hj)
  exact fun evidence => decide_eq_false (rejectedByDivisor evidence)

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row2n0 : intervalCheck (targetValue 2-1) (targetValue 2+1) (withOmission 2)
    19 [47] 48 48 47 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row2n1 : intervalCheck (targetValue 2-1) (targetValue 2+1) (withOmission 2)
    20 [3] 4 1 1 = true :=
  factoredRow (factors:=[3]) (children:=[(47,[])]) (by decide +kernel) ⟨row2n0,True.intro⟩

private lemma fullSearchTwo : intervalCheck (targetValue 2-1) (targetValue 2+1) (withOmission 2)
    20 (List.replicate 1 3) 4 1 1 = true := row2n1

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n0 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [191,127,3,3,3,3,3] 192 24576 24257 = true :=
  factoredRow (factors:=[2,3,5,7,11,17]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n1 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    19 [127,3,3,3,3,3,3] 128 128 127 = true :=
  factoredRow (factors:=[2,3,5,7,11,17]) (children:=[(191,[127,3,3,3,3,3])]) (by decide +kernel) ⟨row7n0,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n2 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [563,383,191,127,3,3] 564 255483445248 245834094691 = true :=
  factoredRow (factors:=[2,5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n3 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [431,383,191,127,47] 432 195689447424 188196260767 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n4 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,191,127,47,3,3,3] 384 452984832 436650257 = true :=
  factoredRow (factors:=[2,3,5,7]) (children:=[(563,[383,191,127,3,3]),(431,[383,191,127,47])]) (by decide +kernel) ⟨row7n2,row7n3,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n5 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,281,191,127,3,3] 384 127741722624 122698722217 = true :=
  factoredRow (factors:=[2,3,5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n6 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [431,281,191,127] 432 143709437952 138076107769 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n7 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [281,191,127,3,3,3] 282 332660736 320362199 = true :=
  factoredRow (factors:=[2,3,5,7]) (children:=[(383,[281,191,127,3,3]),(431,[281,191,127])]) (by decide +kernel) ⟨row7n5,row7n6,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n8 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [563,191,127,3,3,3] 564 665321472 641864477 = true :=
  factoredRow (factors:=[2,5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n9 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [431,191,127,47,3] 432 509607936 491374049 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n10 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [191,127,47,3,3,3,3] 192 1179648 1140079 = true :=
  factoredRow (factors:=[2,3,5,7,11,17]) (children:=[(383,[191,127,47,3,3,3]),(281,[191,127,3,3,3]),(563,[191,127,3,3,3]),(431,[191,127,47,3])]) (by decide +kernel) ⟨row7n4,row7n7,row7n8,row7n9,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n11 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [563,383,127,3,3,3] 564 1330642944 1287089501 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n12 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [431,383,127,47,3] 432 1019215872 985320737 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n13 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [383,127,47,3,3,3,3] 384 2359296 2286127 = true :=
  factoredRow (factors:=[2,3,7]) (children:=[(563,[383,127,3,3,3]),(431,[383,127,47,3])]) (by decide +kernel) ⟨row7n11,row7n12,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n14 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [431,383,281,127] 432 287418875904 276875127097 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n15 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,281,127,3,3,3] 384 665321472 642401687 = true :=
  factoredRow (factors:=[3,7]) (children:=[(431,[383,281,127])]) (by decide +kernel) ⟨row7n14,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n16 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [431,281,127,3] 432 748486656 722911559 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n17 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [281,127,3,3,3,3] 282 1732608 1677289 = true :=
  factoredRow (factors:=[2,3,7,17]) (children:=[(383,[281,127,3,3,3]),(431,[281,127,3])]) (by decide +kernel) ⟨row7n15,row7n16,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n18 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [431,127,47,3,3] 432 2654208 2572639 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n19 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [127,47,3,3,3,3,3] 128 6144 5969 = true :=
  factoredRow (factors:=[2,3,5,7,11,17]) (children:=[(191,[127,47,3,3,3,3]),(383,[127,47,3,3,3,3]),(281,[127,3,3,3,3]),(431,[127,47,3,3])]) (by decide +kernel) ⟨row7n10,row7n13,row7n17,row7n18,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n20 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [431,383,191,47] 432 1528823808 1481860321 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n21 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [383,191,47,3,3,3] 384 3538944 3438191 = true :=
  factoredRow (factors:=[2]) (children:=[(431,[383,191,47])]) (by decide +kernel) ⟨row7n20,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n22 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,281,191,3,3] 384 997982208 966131671 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n23 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [431,281,191] 432 1122729984 1087213447 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n24 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [281,191,3,3,3] 282 2598912 2522537 = true :=
  factoredRow (factors:=[3,7]) (children:=[(383,[281,191,3,3]),(431,[281,191])]) (by decide +kernel) ⟨row7n22,row7n23,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n25 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [431,191,47,3] 432 3981312 3869087 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n26 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [191,47,3,3,3,3] 192 9216 8977 = true :=
  factoredRow (factors:=[2,3,5,7,17]) (children:=[(383,[191,47,3,3,3]),(281,[191,3,3,3]),(431,[191,47,3])]) (by decide +kernel) ⟨row7n21,row7n24,row7n25,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n27 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [383,47,3,3,3,3] 384 18432 18001 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n28 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [281,3,3,3,3] 282 13536 13207 = true :=
  factoredRow (factors:=[7,17]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n29 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,751,283,3,3] 762 71990444556288 68544238651787 = true :=
  factoredRow (factors:=[2,13]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n30 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [863,751,283,127] 864 81626960756736 77731508484221 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n31 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [751,283,127,3,3,3] 752 94475649024 90071272867 = true :=
  factoredRow (factors:=[2,13]) (children:=[(761,[751,283,3,3]),(863,[751,283,127])]) (by decide +kernel) ⟨row7n29,row7n30,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n32 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [761,751,383,283,3] 762 27644330709614592 26252443403634421 = true :=
  factoredRow (factors:=[2,3,13]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n33 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,383,283,127,3,3] 752 36278649225216 34497297508061 = true :=
  factoredRow (factors:=[2,3,5,13]) (children:=[(761,[751,383,283,3])]) (by decide +kernel) ⟨row7n32,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n34 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,383,283,47,3] 762 36761078071296 34956649006171 = true :=
  factoredRow (factors:=[2,3,13]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n35 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [761,563,383,283] 762 20733248032210944 19680593390474273 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n36 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [563,383,283,127,3] 564 27208986918912 25861489343593 = true :=
  factoredRow (factors:=[2,3,5,13]) (children:=[(761,[563,383,283])]) (by decide +kernel) ⟨row7n35,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n37 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,283,127,47,3,3] 384 48242884608 45935149811 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[(751,[383,283,127,3,3]),(761,[383,283,47,3]),(563,[383,283,127,3])]) (by decide +kernel) ⟨row7n33,row7n34,row7n36,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n38 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [761,283,47,3,3] 762 95731974144 91270624037 = true :=
  factoredRow (factors:=[2,5,13]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n39 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,563,283,3] 762 53992833417216 51385361332831 = true :=
  factoredRow (factors:=[13]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n40 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [563,283,127,3,3] 564 70856736768 67523470871 = true :=
  factoredRow (factors:=[2,5,13]) (children:=[(761,[563,283,3])]) (by decide +kernel) ⟨row7n39,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n41 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,431,283,127] 752 40813480378368 38820718605677 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n42 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [431,283,127,47] 432 54273245184 51692035427 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[(751,[431,283,127])]) (by decide +kernel) ⟨row7n41,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n43 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [863,283,127,47] 864 108546490368 103504005971 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n44 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [283,127,47,3,3,3] 284 125632512 119935117 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[(751,[283,127,3,3,3]),(383,[283,127,47,3,3]),(761,[283,47,3,3]),(563,[283,127,3,3]),(431,[283,127,47]),(863,[283,127,47])]) (by decide +kernel) ⟨row7n31,row7n37,row7n38,row7n40,row7n42,row7n43,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n45 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [761,751,71,3,3] 762 253487480832 242205790289 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n46 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [751,127,71,3,3,3] 752 332660736 318273049 = true :=
  factoredRow (factors:=[13]) (children:=[(761,[751,71,3,3])]) (by decide +kernel) ⟨row7n45,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n47 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [761,751,283,191,3] 762 13822165354807296 13091949582491317 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n48 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1151,751,283,191,127] 1152 20896501953724416 19801358698354147 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n49 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,283,191,127,3,3] 752 18139324612608 17203613117597 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[(761,[751,283,191,3]),(1151,[751,283,191,127])]) (by decide +kernel) ⟨row7n47,row7n48,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n50 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [1697,1531,751,191,127] 1698 18119607602097885806592 17118884996124185540657 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n51 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1531,751,283,191,127,3] 1532 10671146997701935104 10087734234604705681 = true :=
  factoredRow (factors:=[5]) (children:=[(1697,[1531,751,191,127])]) (by decide +kernel) ⟨row7n50,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n52 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1697,751,383,191,127] 1698 11827420105808019456 11181505549395287747 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n53 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [1531,761,751,283,191] 1532 8131414012248874549248 7676765752534181023241 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n54 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [761,751,383,283,191] 762 5307711496246001664 5014216690094174411 = true :=
  factoredRow (factors:=[3,7,19]) (children:=[(1531,[761,751,283,191])]) (by decide +kernel) ⟨row7n53,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n55 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [1531,1523,751,283,191] 1532 16262828024497749098496 15363619239302966752163 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n56 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1523,751,383,283,191] 1524 10615422992492003328 10035022364012388473 = true :=
  factoredRow (factors:=[3]) (children:=[(1531,[1523,751,283,191])]) (by decide +kernel) ⟨row7n55,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n57 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [751,383,283,191,127,3] 752 6965500651241472 6588983824039651 = true :=
  factoredRow (factors:=[2,3,5,7,13,19]) (children:=[(1531,[751,283,191,127,3]),(1697,[751,383,191,127]),(761,[751,383,283,191]),(1523,[751,383,283,191])]) (by decide +kernel) ⟨row7n51,row7n52,row7n54,row7n56,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n58 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [761,383,283,191,47] 762 7058126989688832 6676719960178661 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n59 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1531,563,283,191,127] 1532 8003360248276451328 7562442575342808653 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n60 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [563,383,283,191,127] 564 5224125488431104 4939544464626263 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[(1531,[563,283,191,127])]) (by decide +kernel) ⟨row7n59,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n61 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [383,283,191,127,47,3] 384 9262633844736 8773613613901 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[(751,[383,283,191,127,3]),(761,[383,283,191,47]),(563,[383,283,191,127])]) (by decide +kernel) ⟨row7n57,row7n58,row7n60,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n62 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,283,191,47,3] 762 18380539035648 17432689191067 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n63 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [761,563,283,191] 762 10366624016105472 9814604014570721 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n64 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [563,283,191,127,3] 564 13604493459456 12896982936361 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[(761,[563,283,191])]) (by decide +kernel) ⟨row7n63,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n65 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [1151,283,191,127,47] 1152 27787901534208 26366656056397 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n66 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [283,191,127,47,3,3] 284 24121442304 22907607347 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[(751,[283,191,127,3,3]),(383,[283,191,127,47,3]),(761,[283,191,47,3]),(563,[283,191,127,3]),(1151,[283,191,127,47])]) (by decide +kernel) ⟨row7n49,row7n61,row7n62,row7n64,row7n65,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n67 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,751,191,71,3] 762 48669596319744 46261305945199 = true :=
  factoredRow (factors:=[7,13,23]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n68 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [751,191,127,71,3,3] 752 63870861312 60790152359 = true :=
  factoredRow (factors:=[3,5,7,13,23]) (children:=[(761,[751,191,71,3])]) (by decide +kernel) ⟨row7n67,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n69 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [761,751,383,191,71] 762 18689124986781696 17718080177011217 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n70 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,383,191,127,71,3] 752 24526410743808 23282628353497 = true :=
  factoredRow (factors:=[2,3,5,7,13,23]) (children:=[(761,[751,383,191,71])]) (by decide +kernel) ⟨row7n69,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n71 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,383,191,71,47] 762 24852559822848 23592650035967 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n72 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [563,383,191,127,71] 564 18394808057856 17454220723061 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n73 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,191,127,71,47,3] 384 32614907904 31002168247 = true :=
  factoredRow (factors:=[2,3,5,7,13,23]) (children:=[(751,[383,191,127,71,3]),(761,[383,191,71,47]),(563,[383,191,127,71])]) (by decide +kernel) ⟨row7n70,row7n71,row7n72,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n74 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [761,191,71,47,3] 762 64720207872 61599608449 = true :=
  factoredRow (factors:=[7,13,23]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n75 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1523,1123,283,191] 1524 11652085394102550528 11009452191698592803 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n76 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1123,283,191,127,3] 1124 7645725324214272 7228793297241361 = true :=
  factoredRow (factors:=[3,5]) (children:=[(1523,[1123,283,191])]) (by decide +kernel) ⟨row7n75,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n77 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1531,283,281,191,127] 1532 4001680124138225664 3774505086449963111 = true :=
  factoredRow (factors:=[3,23]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n78 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [1531,1123,283,191,127] 1532 4497888459531365646336 4238769212083308573653 = true :=
  factoredRow (factors:=[3,5,23,31]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n79 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1123,383,283,191,127] 1124 2935958524498280448 2768627832843441263 = true :=
  factoredRow (factors:=[3,23]) (children:=[(1531,[1123,283,191,127])]) (by decide +kernel) ⟨row7n78,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n80 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [383,283,281,191,127] 384 2612062744215552 2465385425506181 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[(1531,[283,281,191,127]),(1123,[383,283,191,127])]) (by decide +kernel) ⟨row7n77,row7n79,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n81 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1123,761,283,191] 1124 5826042697051275264 5501111699200675721 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n82 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [761,283,281,191] 762 5183312008052736 4898585662689827 = true :=
  factoredRow (factors:=[3,7]) (children:=[(1123,[761,283,191])]) (by decide +kernel) ⟨row7n81,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n83 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [283,281,191,127,3] 284 6802246729728 6437037664507 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[(1123,[283,191,127,3]),(383,[283,281,191,127]),(761,[283,281,191])]) (by decide +kernel) ⟨row7n76,row7n80,row7n82,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n84 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1123,383,191,127,71] 1124 10337882128515072 9783137218528061 = true :=
  factoredRow (factors:=[5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n85 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [383,281,191,127,71] 384 9197404028928 8711609277407 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[(1123,[383,191,127,71])]) (by decide +kernel) ⟨row7n84,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n86 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,281,191,71] 762 18251098619904 17309489974169 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n87 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [281,191,127,71,3] 282 23951572992 22745716129 = true :=
  factoredRow (factors:=[2,3,5,7,13,23]) (children:=[(283,[281,191,127,3]),(383,[281,191,127,71]),(761,[281,191,71])]) (by decide +kernel) ⟨row7n83,row7n85,row7n86,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n88 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,563,191,71] 762 36502197239808 34680579556787 = true :=
  factoredRow (factors:=[7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n89 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [563,191,127,71,3] 564 47903145984 45572377867 = true :=
  factoredRow (factors:=[2,3,7,13,23]) (children:=[(761,[563,191,71])]) (by decide +kernel) ⟨row7n88,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n90 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [191,127,71,47,3,3] 192 84934656 80945609 = true :=
  factoredRow (factors:=[2,3,5,7,11,13,23]) (children:=[(283,[191,127,47,3,3]),(751,[191,127,71,3,3]),(383,[191,127,71,47,3]),(761,[191,71,47,3]),(281,[191,127,71,3]),(563,[191,127,71,3])]) (by decide +kernel) ⟨row7n66,row7n68,row7n73,row7n74,row7n87,row7n89,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n91 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,751,383,71,3] 762 97339192639488 92764817680687 = true :=
  factoredRow (factors:=[3,13,23]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n92 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [751,383,127,71,3,3] 752 127741722624 121898577767 = true :=
  factoredRow (factors:=[3,13,23]) (children:=[(761,[751,383,71,3])]) (by decide +kernel) ⟨row7n91,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n93 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [761,383,71,47,3] 762 129440415744 123521727937 = true :=
  factoredRow (factors:=[3,13]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n94 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,563,383,71] 762 73004394479616 69542732828531 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n95 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [563,383,127,71,3] 564 95806291968 91383354571 = true :=
  factoredRow (factors:=[3,13]) (children:=[(761,[563,383,71])]) (by decide +kernel) ⟨row7n94,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n96 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,127,71,47,3,3] 384 169869312 162315017 = true :=
  factoredRow (factors:=[2,3,5,7,13,23]) (children:=[(751,[383,127,71,3,3]),(761,[383,71,47,3]),(563,[383,127,71,3])]) (by decide +kernel) ⟨row7n92,row7n93,row7n95,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n97 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1123,383,283,127,3] 1124 15291450648428544 14495433679808593 = true :=
  factoredRow (factors:=[2,3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n98 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [761,383,283,281] 762 10366624016105472 9822818370734051 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n99 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [383,283,281,127,3] 384 13604493459456 12907777096891 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[(1123,[383,283,127,3]),(761,[383,283,281])]) (by decide +kernel) ⟨row7n97,row7n98,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n100 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,283,281,3] 762 26996416708608 25647045354397 = true :=
  factoredRow (factors:=[2,13]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n101 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [283,281,127,3,3] 284 35428368384 33701767877 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[(383,[283,281,127,3]),(761,[283,281,3])]) (by decide +kernel) ⟨row7n99,row7n100,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n102 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,383,281,71] 762 36502197239808 34709605550297 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n103 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,281,127,71,3] 384 47903145984 45610519777 = true :=
  factoredRow (factors:=[2,3,5,7,13,23]) (children:=[(761,[383,281,71])]) (by decide +kernel) ⟨row7n102,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n104 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [761,281,71,3] 762 95057805312 90625601959 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n105 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [281,127,71,3,3] 282 124747776 119087519 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[(283,[281,127,3,3]),(383,[281,127,71,3]),(761,[281,71,3])]) (by decide +kernel) ⟨row7n101,row7n103,row7n104,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n106 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [563,127,71,3,3] 564 249495552 238598837 = true :=
  factoredRow (factors:=[2,3,5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n107 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [431,127,71,47] 432 191102976 182657369 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n108 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [127,71,47,3,3,3] 128 442368 423799 = true :=
  factoredRow (factors:=[2,3,5,7,11]) (children:=[(283,[127,47,3,3,3]),(751,[127,71,3,3,3]),(191,[127,71,47,3,3]),(383,[127,71,47,3,3]),(281,[127,71,3,3]),(563,[127,71,3,3]),(431,[127,71,47])]) (by decide +kernel) ⟨row7n44,row7n46,row7n90,row7n96,row7n105,row7n106,row7n107,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n109 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [563,383,283,3] 564 212570210304 203633774359 = true :=
  factoredRow (factors:=[5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n110 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,283,47,3,3] 384 376897536 361694093 = true :=
  factoredRow (factors:=[2,5,7]) (children:=[(563,[383,283,3])]) (by decide +kernel) ⟨row7n109,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n111 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [563,283,3,3] 564 553568256 531680873 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n112 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [431,283,47] 432 424009728 407023901 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n113 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [283,47,3,3,3] 284 981504 944371 = true :=
  factoredRow (factors:=[2,3,5,7]) (children:=[(383,[283,47,3,3]),(563,[283,3,3]),(431,[283,47])]) (by decide +kernel) ⟨row7n110,row7n111,row7n112,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n114 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,383,283,191,3] 752 54417973837824 51881762394013 = true :=
  factoredRow (factors:=[2,3,7,13]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n115 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [563,383,283,191] 564 40813480378368 38894050902569 = true :=
  factoredRow (factors:=[5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n116 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,283,191,47,3] 384 72364326912 69083571763 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[(751,[383,283,191,3]),(563,[383,283,191])]) (by decide +kernel) ⟨row7n114,row7n115,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n117 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [563,283,191,3] 564 106285105152 101551046743 = true :=
  factoredRow (factors:=[2,5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n118 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [283,191,47,3,3] 284 188448768 180374861 = true :=
  factoredRow (factors:=[2,3,5,7]) (children:=[(383,[283,191,47,3]),(563,[283,191,3])]) (by decide +kernel) ⟨row7n116,row7n117,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n119 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [563,383,191,71] 564 143709437952 137434808843 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n120 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,191,71,47,3] 384 254803968 244111561 = true :=
  factoredRow (factors:=[2,3,5,7]) (children:=[(563,[383,191,71])]) (by decide +kernel) ⟨row7n119,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n121 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [383,283,281,191] 384 20406740189184 19412483665403 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n122 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [283,281,191,3] 284 53142552576 50685335941 = true :=
  factoredRow (factors:=[2,3,5,7]) (children:=[(383,[283,281,191])]) (by decide +kernel) ⟨row7n121,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n123 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,281,191,71] 384 71854718976 68595348641 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n124 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [281,191,71,3] 282 187121664 179100127 = true :=
  factoredRow (factors:=[2,3,5,7]) (children:=[(283,[281,191,3]),(383,[281,191,71])]) (by decide +kernel) ⟨row7n122,row7n123,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n125 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [563,191,71,3] 564 374243328 358837621 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n126 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [191,71,47,3,3] 192 663552 637367 = true :=
  factoredRow (factors:=[2,3,5,7]) (children:=[(283,[191,47,3,3]),(383,[191,71,47,3]),(281,[191,71,3]),(563,[191,71,3])]) (by decide +kernel) ⟨row7n118,row7n120,row7n124,row7n125,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n127 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [383,71,47,3,3] 384 1327104 1278071 = true :=
  factoredRow (factors:=[2,5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n128 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,283,281,3] 384 106285105152 101636040133 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n129 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [283,281,3,3] 284 276784128 265368251 = true :=
  factoredRow (factors:=[3,7]) (children:=[(383,[283,281,3])]) (by decide +kernel) ⟨row7n128,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n130 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,281,71,3] 384 374243328 359137951 = true :=
  factoredRow (factors:=[5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n131 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [281,71,3,3] 282 974592 937697 = true :=
  factoredRow (factors:=[5,7]) (children:=[(283,[281,3,3]),(383,[281,71,3])]) (by decide +kernel) ⟨row7n129,row7n130,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n132 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,283,127,107] 752 10203370094592 9637626196769 = true :=
  factoredRow (factors:=[3,5,19]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n133 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [283,127,107,47] 284 13568311296 12833057519 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[(751,[283,127,107])]) (by decide +kernel) ⟨row7n132,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n134 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [751,127,107,71] 752 35927359488 34055216243 = true :=
  factoredRow (factors:=[3,5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n135 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [127,107,71,47] 128 47775744 45346493 = true :=
  factoredRow (factors:=[3,7,11]) (children:=[(283,[127,107,47]),(751,[127,107,71])]) (by decide +kernel) ⟨row7n133,row7n134,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n136 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [283,107,47] 284 106002432 101047697 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n137 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [107,71,47] 108 373248 357059 = true :=
  factoredRow (factors:=[3,7,11]) (children:=[(127,[107,71,47]),(283,[107,47])]) (by decide +kernel) ⟨row7n135,row7n136,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n138 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [431,71,47] 432 1492992 1438247 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n139 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [71,47,3,3,3] 72 3456 3337 = true :=
  factoredRow (factors:=[2,3,5,7,11]) (children:=[(127,[71,47,3,3,3]),(283,[47,3,3,3]),(191,[71,47,3,3]),(383,[71,47,3,3]),(281,[71,3,3]),(107,[71,47]),(431,[71,47])]) (by decide +kernel) ⟨row7n108,row7n113,row7n126,row7n127,row7n131,row7n137,row7n138,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n140 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [761,751,421,3] 762 17008502988865536 16060778528585837 = true :=
  factoredRow (factors:=[2,3,5,13,19,29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n141 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1523,751,421,3] 1524 34017005977731072 32142661890980591 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n142 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1151,751,421,127] 1152 25713642313875456 24291663714063467 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n143 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,421,127,3,3] 752 22320870064128 21104833808917 = true :=
  factoredRow (factors:=[2,3,5,13,19,29]) (children:=[(761,[751,421,3]),(1523,[751,421,3]),(1151,[751,421,127])]) (by decide +kernel) ⟨row7n140,row7n141,row7n142,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n144 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,421,47,3] 762 22617690144768 21385856895587 = true :=
  factoredRow (factors:=[2,3,7,13,29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n145 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [761,563,421] 762 12756377241649152 12040237432215481 = true :=
  factoredRow (factors:=[3,29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n146 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [563,421,127,3] 564 16740652548096 15821599779521 = true :=
  factoredRow (factors:=[2,3,5,13,29]) (children:=[(761,[563,421])]) (by decide +kernel) ⟨row7n145,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n147 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [1151,421,127,47] 1152 34193673289728 32345757275717 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n148 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [421,127,47,3,3] 422 29682008064 28102308667 = true :=
  factoredRow (factors:=[2,3,5,7,13,29]) (children:=[(751,[421,127,3,3]),(761,[421,47,3]),(563,[421,127,3]),(1151,[421,127,47])]) (by decide +kernel) ⟨row7n143,row7n144,row7n146,row7n147,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n149 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,751,211,3] 762 40304509452288 38149117645097 = true :=
  factoredRow (factors:=[3,13]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n150 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [1151,751,211,127] 1152 60932801691648 57699913810127 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n151 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [751,211,127,3,3] 752 52893057024 50130246577 = true :=
  factoredRow (factors:=[2,3,5,13]) (children:=[(761,[751,211,3]),(1151,[751,211,127])]) (by decide +kernel) ⟨row7n149,row7n150,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n152 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1531,421,127,47,3] 1532 17461569159954432 16478435039994791 = true :=
  factoredRow (factors:=[3,5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n153 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1531,751,421,127,3] 1532 13131100008285732864 12375304715036088041 = true :=
  factoredRow (factors:=[2,3,5,23]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n154 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [1531,761,751,421] 1532 10005898206313728442368 9417606888142462999201 = true :=
  factoredRow (factors:=[3,23]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n155 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [761,751,421,383] 762 6531265147724365824 6151278176448375571 = true :=
  factoredRow (factors:=[3,19,23,29]) (children:=[(1531,[761,751,421])]) (by decide +kernel) ⟨row7n154,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n156 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [1531,1523,751,421] 1532 20011796412627456884736 18847589080999962086443 = true :=
  factoredRow (factors:=[3,23]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n157 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1523,751,421,383] 1524 13062530295448731648 12310639504245566353 = true :=
  factoredRow (factors:=[3,23]) (children:=[(1531,[1523,751,421])]) (by decide +kernel) ⟨row7n156,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n158 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [751,421,383,127,3] 752 8571214104625152 8083151348815211 = true :=
  factoredRow (factors:=[2,3,5,13,19,23,29]) (children:=[(1531,[751,421,127,3]),(761,[751,421,383]),(1523,[751,421,383])]) (by decide +kernel) ⟨row7n153,row7n155,row7n157,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n159 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1531,761,421,47] 1532 13305715699885277184 12540089065436035951 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n160 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [761,421,383,47] 762 8685193015590912 8190783191009821 = true :=
  factoredRow (factors:=[3,29]) (children:=[(1531,[761,421,47])]) (by decide +kernel) ⟨row7n159,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n161 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1531,1523,421,47] 1532 26611431399770554368 25096656565912066693 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n162 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1523,421,383,47] 1524 17370386031181824 16392329566239103 = true :=
  factoredRow (factors:=[3]) (children:=[(1531,[1523,421,47])]) (by decide +kernel) ⟨row7n161,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n163 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1531,563,421,127] 1532 9848325006214299648 9277358927517067333 = true :=
  factoredRow (factors:=[3,23]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n164 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [563,421,383,127] 564 6428410578468864 6059672715556543 = true :=
  factoredRow (factors:=[3,5,29]) (children:=[(1531,[563,421,127])]) (by decide +kernel) ⟨row7n163,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n165 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [421,383,127,47,3] 422 11397891096576 10763184219461 = true :=
  factoredRow (factors:=[2,3,5,7,13,29]) (children:=[(1531,[421,127,47,3]),(751,[421,383,127,3]),(761,[421,383,47]),(1523,[421,383,47]),(563,[421,383,127])]) (by decide +kernel) ⟨row7n152,row7n158,row7n160,row7n162,row7n164,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n166 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1531,751,211,127,3] 1532 31116350730534912 29395023076095221 = true :=
  factoredRow (factors:=[5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n167 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1531,761,751,211] 1532 23710659256667602944 22369612560908463181 = true :=
  factoredRow (factors:=[7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n168 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [761,751,383,211] 762 15476931629678592 14611112058072151 = true :=
  factoredRow (factors:=[3,19]) (children:=[(1531,[761,751,211])]) (by decide +kernel) ⟨row7n167,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n169 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1523,751,383,211] 1524 30953863259357184 29241424000583293 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n170 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,383,211,127,3] 752 20310933897216 19199884438991 = true :=
  factoredRow (factors:=[2,3,5,13,19]) (children:=[(1531,[751,211,127,3]),(761,[751,383,211]),(1523,[751,383,211])]) (by decide +kernel) ⟨row7n166,row7n168,row7n169,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n171 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,383,211,47] 762 20581026103296 19455542021401 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n172 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [563,383,211,127] 564 15233200422912 14393521889683 = true :=
  factoredRow (factors:=[3,5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n173 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,211,127,47,3] 384 27009220608 25565758241 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[(421,[383,127,47,3]),(751,[383,211,127,3]),(761,[383,211,47]),(563,[383,211,127])]) (by decide +kernel) ⟨row7n165,row7n170,row7n171,row7n172,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n174 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [761,211,47,3] 762 53596422144 50797759847 = true :=
  factoredRow (factors:=[3,13]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n175 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [1123,211,127,3] 1124 22294423535616 21064249002101 = true :=
  factoredRow (factors:=[5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n176 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1523,1123,421] 1524 14338168019613646848 13506038367914125483 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n177 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1123,421,127,3] 1124 9408246732029952 8868048829884521 = true :=
  factoredRow (factors:=[2,3,5]) (children:=[(1523,[1123,421])]) (by decide +kernel) ⟨row7n176,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n178 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1123,761,421] 1124 7169084009806823424 6748585159542120481 = true :=
  factoredRow (factors:=[3,23]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n179 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [761,421,281] 762 6378188620824576 6009425787659947 = true :=
  factoredRow (factors:=[3,29]) (children:=[(1123,[761,421])]) (by decide +kernel) ⟨row7n178,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n180 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1523,421,281] 1524 12756377241649152 12026748324055321 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n181 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [421,281,127,3] 422 8370326274048 7896748735427 = true :=
  factoredRow (factors:=[2,3,5,7,13,29]) (children:=[(1123,[421,127,3]),(761,[421,281]),(1523,[421,281])]) (by decide +kernel) ⟨row7n177,row7n179,row7n180,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n182 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1531,281,211,127] 1532 11668631523950592 10998670418618851 = true :=
  factoredRow (factors:=[7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n183 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1531,1123,211,127] 1532 13115541832920465408 12351506880108969673 = true :=
  factoredRow (factors:=[3,5,7,23]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n184 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1123,383,211,127] 1124 8561058637676544 8067607367804683 = true :=
  factoredRow (factors:=[3,7,23]) (children:=[(1531,[1123,211,127])]) (by decide +kernel) ⟨row7n183,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n185 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [3061,421,281,127] 3062 15077785584514092761088 14173777593736159525531 = true :=
  factoredRow (factors:=[7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n186 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1531,421,281,127] 1532 4924162503107149824 4630440246238536271 = true :=
  factoredRow (factors:=[3,23]) (children:=[(3061,[421,281,127])]) (by decide +kernel) ⟨row7n185,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n187 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    10 [3061,1123,421,127] 3062 16947430996993840263462912 15917152237765707147171313 = true :=
  factoredRow (factors:=[3,7,17]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n188 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [1531,1123,421,127] 1532 5534758653492436402176 5199984396525876232333 = true :=
  factoredRow (factors:=[3,5,7,23]) (children:=[(3061,[1123,421,127])]) (by decide +kernel) ⟨row7n187,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n189 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1123,421,383,127] 1124 3612766745099501568 3396462701845771543 = true :=
  factoredRow (factors:=[3,5,23]) (children:=[(1531,[1123,421,127])]) (by decide +kernel) ⟨row7n188,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n190 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [421,383,281,127] 422 3214205289234432 3024454765668541 = true :=
  factoredRow (factors:=[3,5,7,23,29]) (children:=[(1531,[421,281,127]),(1123,[421,383,127])]) (by decide +kernel) ⟨row7n186,row7n189,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n191 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [383,281,211,127] 384 7616600211456 7183978065721 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[(1531,[281,211,127]),(1123,[383,211,127]),(421,[383,281,127])]) (by decide +kernel) ⟨row7n182,row7n184,row7n190,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n192 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1123,761,211] 1124 16988350734139392 16029893490598861 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n193 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,281,211] 762 15114191044608 14274170517007 = true :=
  factoredRow (factors:=[3]) (children:=[(1123,[761,211])]) (by decide +kernel) ⟨row7n192,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n194 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [281,211,127,3] 282 19834896384 18757122887 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[(1123,[211,127,3]),(421,[281,127,3]),(383,[281,211,127]),(761,[281,211])]) (by decide +kernel) ⟨row7n175,row7n181,row7n191,row7n193,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n195 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,563,211] 762 30228382089216 28599138793861 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n196 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [563,211,127,3] 564 39669792768 37580997101 = true :=
  factoredRow (factors:=[2,3,5,13]) (children:=[(761,[563,211])]) (by decide +kernel) ⟨row7n195,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n197 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [211,127,47,3,3] 212 70336512 66751327 = true :=
  factoredRow (factors:=[2,3,5,7,11,13]) (children:=[(421,[127,47,3,3]),(751,[211,127,3,3]),(383,[211,127,47,3]),(761,[211,47,3]),(281,[211,127,3]),(563,[211,127,3])]) (by decide +kernel) ⟨row7n148,row7n151,row7n173,row7n174,row7n194,row7n196,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n198 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [761,751,53,3] 762 190115610624 180801505427 = true :=
  factoredRow (factors:=[7,13]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n199 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [751,127,53,3,3] 752 249495552 237584107 = true :=
  factoredRow (factors:=[7,13]) (children:=[(761,[751,53,3])]) (by decide +kernel) ⟨row7n198,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n200 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [761,751,421,191] 762 3265632573862182912 3067608698959894867 = true :=
  factoredRow (factors:=[3,5,7,17,19,23,29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n201 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1523,751,421,191] 1524 6531265147724365824 6139248421177292881 = true :=
  factoredRow (factors:=[3,5,7,23]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n202 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [751,421,191,127,3] 752 4285607052312576 4031023257503147 = true :=
  factoredRow (factors:=[2,3,5,7,11,13,19,23,29,37]) (children:=[(761,[751,421,191]),(1523,[751,421,191])]) (by decide +kernel) ⟨row7n200,row7n201,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n203 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [761,421,191,47] 762 4342596507795456 4084698667057117 = true :=
  factoredRow (factors:=[3,7,23,29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n204 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1523,421,191,47] 1524 8685193015590912 8174764875069631 = true :=
  factoredRow (factors:=[3,23]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n205 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [2251,421,191,127] 2252 7238390311355940864 6802354430807038261 = true :=
  factoredRow (factors:=[5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n206 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [563,421,191,127] 564 3214205289234432 3021925557888511 = true :=
  factoredRow (factors:=[3,5,7,23,29]) (children:=[(2251,[421,191,127])]) (by decide +kernel) ⟨row7n205,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n207 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [421,191,127,47,3] 422 5698945548288 5367540955397 = true :=
  factoredRow (factors:=[2,3,5,7,13,23,29]) (children:=[(751,[421,191,127,3]),(761,[421,191,47]),(1523,[421,191,47]),(563,[421,191,127])]) (by decide +kernel) ⟨row7n202,row7n203,row7n204,row7n206,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n208 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [761,751,211,191] 762 7738465814839296 7286481470213527 = true :=
  factoredRow (factors:=[3,7,19,23]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n209 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1523,751,211,191] 1524 15476931629678592 14582537817523261 = true :=
  factoredRow (factors:=[3,7,23]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n210 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,211,191,127,3] 752 10155466948608 9574877096207 = true :=
  factoredRow (factors:=[3,5,7,13,19,23]) (children:=[(761,[751,211,191]),(1523,[751,211,191])]) (by decide +kernel) ⟨row7n208,row7n209,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n211 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [3061,211,191,127,47] 3062 24326365771122868224 22883927611800462121 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n212 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1531,211,191,127,47] 1532 7944600186519552 7475964590591461 = true :=
  factoredRow (factors:=[3,5,7,23,31]) (children:=[(3061,[211,191,127,47])]) (by decide +kernel) ⟨row7n211,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n213 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    10 [6121,421,191,127,47] 6122 62846776747843592090812416 58970531303880694658551861 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n214 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [3061,421,191,127,47] 3062 10265726355413850390528 9634133524567994552941 = true :=
  factoredRow (factors:=[2,3,7,17]) (children:=[(6121,[421,191,127,47])]) (by decide +kernel) ⟨row7n213,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n215 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1531,421,191,127,47] 1532 3352621278711250944 3147381092639005081 = true :=
  factoredRow (factors:=[2,3,5,7,17,23,31]) (children:=[(3061,[421,191,127,47])]) (by decide +kernel) ⟨row7n214,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n216 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [8191,751,421,383,191,127] 8192 13481354101457135075328 12645936705345770120491 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n217 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    10 [8191,6007,421,383,191,127] 8192 80995975441554467532570624 75964141789012041113789437 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n218 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [6007,421,383,191,127] 6008 9887204033392879337472 9274098619095597743107 = true :=
  factoredRow (factors:=[3,11]) (children:=[(8191,[6007,421,383,191,127])]) (by decide +kernel) ⟨row7n217,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n219 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    10 [8191,1531,751,421,191,127] 8192 20653434483432330935402496 19360929095884374054471721 = true :=
  factoredRow (factors:=[3,5,17,19,37]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n220 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    8 [16381,3061,751,421,191,127] 16382 1036011054072635819765084417163264 970800372709746391973468162066761 = true :=
  factoredRow (factors:=[2,3,7,47]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n221 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    9 [8191,3061,751,421,191,127] 8192 63240816388269797324202442752 59263803962502068980737937981 = true :=
  factoredRow (factors:=[3,5,17,19]) (children:=[(16381,[3061,751,421,191,127])]) (by decide +kernel) ⟨row7n220,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n222 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    7 [16381,6121,751,421,191,127] 16382 6342459673032676488601846801873502208 5942269081356357665269598620010644081 = true :=
  factoredRow (factors:=[2,3,7,181]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n223 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    6 [24481,8191,751,421,191,127] 24482 116035281908760031625536623176977414619136 108707111330746901111923301468624549917621 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n224 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    5 [24481,16381,751,421,191,127] 24482 1900889988229306838089540960885244006290685952 1780731190708964987114415601357538752200549601 = true :=
  factoredRow (factors:=[3,7,181]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n225 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    6 [16381,12241,751,421,191,127] 16382 77644391317266025573463808548535414030336 72739315824883174180565156707550294195521 = true :=
  factoredRow (factors:=[2,3,7,181]) (children:=[(24481,[16381,751,421,191,127])]) (by decide +kernel) ⟨row7n224,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n226 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    7 [12241,8191,751,421,191,127] 12242 4739616122406667413836149954128642048 4440468580970830485352857377910401941 = true :=
  factoredRow (factors:=[2,3,5,7,19]) (children:=[(24481,[8191,751,421,191,127]),(16381,[12241,751,421,191,127])]) (by decide +kernel) ⟨row7n223,row7n225,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n227 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    8 [8191,6121,751,421,191,127] 8192 387160277928987699218767354527744 362753744054475164231096918381701 = true :=
  factoredRow (factors:=[2,3,5,7,17,19]) (children:=[(16381,[6121,751,421,191,127]),(12241,[8191,751,421,191,127])]) (by decide +kernel) ⟨row7n222,row7n226,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n228 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    7 [24481,751,421,191,127] 24482 14164463123627933548039138571408375808 13271531111066646454880149123260230731 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n229 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    8 [12241,751,421,191,127] 12242 578566421192220143290545648697344 542115563541793491069815331206251 = true :=
  factoredRow (factors:=[2,3,5,7,19]) (children:=[(24481,[751,421,191,127])]) (by decide +kernel) ⟨row7n228,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n230 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    9 [6121,751,421,191,127] 6122 47260776114378381252290936832 44286869009214401688572447611 = true :=
  factoredRow (factors:=[3,5,17,19]) (children:=[(8191,[6121,751,421,191,127]),(12241,[751,421,191,127])]) (by decide +kernel) ⟨row7n227,row7n229,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n231 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    7 [16381,6007,3061,421,191,127] 16382 6224354412868396005148627178316890112 5831597838867446576584623249535033327 = true :=
  factoredRow (factors:=[2,3,7,47,181]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n232 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    8 [8191,6007,3061,421,191,127] 8192 379950824860724942323808276054016 355997670402749928367292793451867 = true :=
  factoredRow (factors:=[2,3,5,17,19,41,47]) (children:=[(16381,[6007,3061,421,191,127])]) (by decide +kernel) ⟨row7n231,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n233 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    6 [16381,6121,6007,421,191,127] 16382 38105497715580320343519895585656001265664 35695210371707640495274478910403938994567 = true :=
  factoredRow (factors:=[2,3,5,7,23,181]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n234 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    4 [53887,24481,8191,6007,191,127] 53888 37567478903167557590095400638963841185327972614144 35188405950437709269130793154062305126314932861789 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n235 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    5 [24481,8191,6007,421,191,127] 24482 697139973707830270006224032047280307031769088 653003617763796634979323271922027671355149347 = true :=
  factoredRow (factors:=[2,3,5,7,11]) (children:=[(53887,[24481,8191,6007,191,127])]) (by decide +kernel) ⟨row7n234,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n236 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    3 [53887,24481,16381,6007,191,127] 53888 615430439391690928440942853267505646298042847364907008 576421277874120115537631522656694620274164915208965609 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n237 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    4 [24481,16381,6007,421,191,127] 24482 11420547049281675483241962092998545989794441199616 10696852262588752677596294517354735284468701453207 = true :=
  factoredRow (factors:=[2,3,5,7,11,181]) (children:=[(53887,[24481,16381,6007,191,127])]) (by decide +kernel) ⟨row7n236,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n238 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    4 [53887,16381,12241,6007,191,127] 53888 25138078563503428169305728832101366158730612178944 23545658995715865999658164399195074558807439042889 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n239 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    5 [16381,12241,6007,421,191,127] 16382 466487503034134281645370561759600767494258688 436945070160073227302654896342254617232494647 = true :=
  factoredRow (factors:=[2,3,5,7,181]) (children:=[(24481,[16381,6007,421,191,127]),(53887,[16381,12241,6007,191,127])]) (by decide +kernel) ⟨row7n237,row7n238,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n240 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    5 [53887,12241,8191,6007,191,127] 53888 1534493869094336965529589111958330250197204992 1437376167249610280181806019119411181173764669 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n241 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    6 [12241,8191,6007,421,191,127] 12242 28475613663419257822327588924404881424384 26673894765891778725514614269107784459587 = true :=
  factoredRow (factors:=[2,3,5,7,19]) (children:=[(24481,[8191,6007,421,191,127]),(16381,[12241,6007,421,191,127]),(53887,[12241,8191,6007,191,127])]) (by decide +kernel) ⟨row7n235,row7n239,row7n240,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n242 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    7 [8191,6121,6007,421,191,127] 8192 2326058949797358096906354266002685952 2179061740535232311536199188718877907 = true :=
  factoredRow (factors:=[2,3,5,7,17,19,41]) (children:=[(16381,[6121,6007,421,191,127]),(12241,[8191,6007,421,191,127])]) (by decide +kernel) ⟨row7n233,row7n241,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n243 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    6 [24481,6007,421,191,127] 24482 85100094446756624756619144537021521854464 79722087384177345254465055783424206001117 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n244 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    7 [12241,6007,421,191,127] 12242 3476027058522858620889598257373642752 3256488190195553500856380694555949757 = true :=
  factoredRow (factors:=[2,3,5,7,19]) (children:=[(24481,[6007,421,191,127])]) (by decide +kernel) ⟨row7n243,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n245 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    8 [6121,6007,421,191,127] 6122 283942742895185314563763948486656 266031222138350910943254692799277 = true :=
  factoredRow (factors:=[2,3,5,17,19,41]) (children:=[(8191,[6121,6007,421,191,127]),(12241,[6007,421,191,127])]) (by decide +kernel) ⟨row7n242,row7n244,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n246 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    9 [6007,3061,421,191,127] 6008 46380715925381462686011752448 43462052301642037402916956837 = true :=
  factoredRow (factors:=[3,5,17,19,41]) (children:=[(8191,[6007,3061,421,191,127]),(6121,[6007,421,191,127])]) (by decide +kernel) ⟨row7n232,row7n245,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n247 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    10 [3061,751,421,191,127] 3062 7719826219271215493677056 7235234276950563909258691 = true :=
  factoredRow (factors:=[3,5,7,17,19]) (children:=[(8191,[3061,751,421,191,127]),(6121,[751,421,191,127]),(6007,[3061,421,191,127])]) (by decide +kernel) ⟨row7n221,row7n230,row7n246,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n248 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    8 [16381,6007,1531,421,191,127] 16382 2032774138755191379865652246347776 1905128336774729361837511679037907 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n249 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    9 [8191,6007,1531,421,191,127] 8192 124085834376461444259898195968 116301101078977434945211628047 = true :=
  factoredRow (factors:=[3,5,17,19,37,41]) (children:=[(16381,[6007,1531,421,191,127])]) (by decide +kernel) ⟨row7n248,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n250 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    10 [6007,1531,421,191,127] 6008 15147196579157891145007104 14198644985835360144696817 = true :=
  factoredRow (factors:=[3,17,19,37,41]) (children:=[(8191,[6007,1531,421,191,127])]) (by decide +kernel) ⟨row7n249,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n251 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [1531,751,421,191,127] 1532 2521171201590860709888 2363683200571892815831 = true :=
  factoredRow (factors:=[3,5,7,17,23,37]) (children:=[(8191,[1531,751,421,191,127]),(3061,[751,421,191,127]),(6007,[1531,421,191,127])]) (by decide +kernel) ⟨row7n219,row7n247,row7n250,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n252 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [751,421,383,191,127] 752 1645673108088029184 1543881907623705301 = true :=
  factoredRow (factors:=[3,5,7,11,17,19,23,29]) (children:=[(8191,[751,421,383,191,127]),(6007,[421,383,191,127]),(1531,[751,421,191,127])]) (by decide +kernel) ⟨row7n216,row7n218,row7n251,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n253 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [421,383,191,127,47] 422 2188395090542592 2055768185917051 = true :=
  factoredRow (factors:=[3,5,7,17,23,29,31]) (children:=[(1531,[421,191,127,47]),(751,[421,383,191,127])]) (by decide +kernel) ⟨row7n215,row7n252,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n254 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [3061,751,211,191,127] 3062 18293427059884396904448 17185829636462147052871 = true :=
  factoredRow (factors:=[3,17]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n255 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1531,751,211,191,127] 1532 5974339340262703104 5614449407534187211 = true :=
  factoredRow (factors:=[3,5,7,17,23]) (children:=[(3061,[751,211,191,127])]) (by decide +kernel) ⟨row7n254,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n256 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [751,383,211,191,127] 752 3899699308265472 3667177927847281 = true :=
  factoredRow (factors:=[3,5,7,19,23]) (children:=[(1531,[751,211,191,127])]) (by decide +kernel) ⟨row7n255,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n257 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [383,211,191,127,47] 384 5185770356736 4883059824031 = true :=
  factoredRow (factors:=[3,5,7,23]) (children:=[(1531,[211,191,127,47]),(421,[383,191,127,47]),(751,[383,211,191,127])]) (by decide +kernel) ⟨row7n212,row7n253,row7n256,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n258 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,211,191,47] 762 10290513051648 9702372130777 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n259 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [1523,211,191,47] 1524 20581026103296 19417493765011 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n260 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1123,211,191,127] 1124 4280529318838272 4023271559401291 = true :=
  factoredRow (factors:=[3,5,7,23]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n261 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [8191,1123,421,191,127] 8192 14797892587927558422528 13873893901426565298601 = true :=
  factoredRow (factors:=[13,17]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n262 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [1123,421,191,127] 1124 1806383372549750784 1693797326507943511 = true :=
  factoredRow (factors:=[3,5,7,13,17,23]) (children:=[(8191,[1123,421,191,127])]) (by decide +kernel) ⟨row7n261,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n263 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [421,281,191,127] 422 1607102644617216 1508279008466557 = true :=
  factoredRow (factors:=[3,5,7,17,23,29]) (children:=[(1123,[421,191,127])]) (by decide +kernel) ⟨row7n262,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n264 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [281,211,191,127] 282 3808300105728 3582610471417 = true :=
  factoredRow (factors:=[3,5,7,23]) (children:=[(1123,[211,191,127]),(421,[281,191,127])]) (by decide +kernel) ⟨row7n260,row7n263,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n265 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [563,211,191,127] 564 7616600211456 7177970446291 = true :=
  factoredRow (factors:=[3,5,7,23]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n266 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [211,191,127,47,3] 212 13504610304 12749503457 = true :=
  factoredRow (factors:=[2,3,5,7,11,13]) (children:=[(421,[191,127,47,3]),(751,[211,191,127,3]),(383,[211,191,127,47]),(761,[211,191,47]),(1523,[211,191,47]),(281,[211,191,127]),(563,[211,191,127])]) (by decide +kernel) ⟨row7n207,row7n210,row7n257,row7n258,row7n259,row7n264,row7n265,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n267 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,751,191,53] 762 36502197239808 34533087536557 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n268 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [751,191,127,53,3] 752 47903145984 45378564437 = true :=
  factoredRow (factors:=[3,5,7,13,31]) (children:=[(761,[751,191,53])]) (by decide +kernel) ⟨row7n267,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n269 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [1531,751,191,127,53] 1532 28180845944635392 26608764964617001 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n270 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,383,191,127,53] 752 18394808057856 17379990179371 = true :=
  factoredRow (factors:=[3,5,7,19]) (children:=[(1531,[751,191,127,53])]) (by decide +kernel) ⟨row7n269,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n271 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,191,127,53,47] 384 24461180928 23142463621 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[(751,[383,191,127,53])]) (by decide +kernel) ⟨row7n270,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n272 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [761,191,53,47] 762 48540155904 45982806307 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n273 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,317,191,127] 752 15233200422912 14385004926529 = true :=
  factoredRow (factors:=[3,5,7,19]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n274 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [317,191,127,47] 318 20256915456 19154467279 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[(751,[317,191,127])]) (by decide +kernel) ⟨row7n273,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n275 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [1123,191,127,53] 1124 20191176032256 19067637722281 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n276 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [281,191,127,53] 282 17963679744 16979196547 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[(1123,[191,127,53])]) (by decide +kernel) ⟨row7n275,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n277 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [563,191,127,53] 564 35927359488 34018817281 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n278 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [191,127,53,47,3] 192 63700992 60424187 = true :=
  factoredRow (factors:=[2,3,5,7,11,13]) (children:=[(211,[191,127,47,3]),(751,[191,127,53,3]),(383,[191,127,53,47]),(761,[191,53,47]),(317,[191,127,47]),(281,[191,127,53]),(563,[191,127,53])]) (by decide +kernel) ⟨row7n266,row7n268,row7n271,row7n272,row7n274,row7n276,row7n277,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n279 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,751,383,53] 762 73004394479616 69246976578541 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n280 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [751,383,127,53,3] 752 95806291968 90994712981 = true :=
  factoredRow (factors:=[3,5,7,13]) (children:=[(761,[751,383,53])]) (by decide +kernel) ⟨row7n279,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n281 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [761,383,53,47] 762 97080311808 92206360291 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n282 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [563,383,127,53] 564 71854718976 68215743553 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n283 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,127,53,47,3] 384 127401984 121164731 = true :=
  factoredRow (factors:=[3,5,7,13]) (children:=[(751,[383,127,53,3]),(761,[383,53,47]),(563,[383,127,53])]) (by decide +kernel) ⟨row7n280,row7n281,row7n282,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n284 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [761,53,47,3] 762 252813312 240747677 = true :=
  factoredRow (factors:=[13]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n285 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,751,317] 762 60456764178432 57314077220359 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n286 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [751,317,127,3] 752 79339585536 75314161919 = true :=
  factoredRow (factors:=[2,13]) (children:=[(761,[751,317])]) (by decide +kernel) ⟨row7n285,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n287 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,383,317,127] 752 30466400845824 28845324014977 = true :=
  factoredRow (factors:=[3,5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n288 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,317,127,47] 384 40513830912 38409219727 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[(751,[383,317,127])]) (by decide +kernel) ⟨row7n287,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n289 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [761,317,47] 762 80394633216 76317013609 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n290 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [563,317,127] 564 59504689152 56460550147 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n291 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [317,127,47,3] 318 105504768 100285169 = true :=
  factoredRow (factors:=[2,3,7,13]) (children:=[(751,[317,127,3]),(383,[317,127,47]),(761,[317,47]),(563,[317,127])]) (by decide +kernel) ⟨row7n286,row7n288,row7n289,row7n290,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n292 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,281,127,53] 384 35927359488 34047289411 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n293 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [761,281,53] 762 71293353984 67650097237 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n294 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [317,281,127] 318 29752344576 28180132489 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n295 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [281,127,53,3] 282 93560832 88896317 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[(383,[281,127,53]),(761,[281,53]),(317,[281,127])]) (by decide +kernel) ⟨row7n292,row7n293,row7n294,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n296 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [761,563,53] 762 142586707968 135540942151 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n297 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [563,127,53,3] 564 187121664 178108991 = true :=
  factoredRow (factors:=[5,13]) (children:=[(761,[563,53])]) (by decide +kernel) ⟨row7n296,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n298 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [127,53,47,3,3] 128 331776 316357 = true :=
  factoredRow (factors:=[2,3,5,7,11,13]) (children:=[(211,[127,47,3,3]),(751,[127,53,3,3]),(191,[127,53,47,3]),(383,[127,53,47,3]),(761,[53,47,3]),(317,[127,47,3]),(281,[127,53,3]),(563,[127,53,3])]) (by decide +kernel) ⟨row7n197,row7n199,row7n278,row7n283,row7n284,row7n291,row7n295,row7n297,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n299 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [563,421,3] 564 130786348032 124579525823 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n300 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [421,47,3,3] 422 231890688 221278021 = true :=
  factoredRow (factors:=[2,5,7]) (children:=[(563,[421,3])]) (by decide +kernel) ⟨row7n299,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n301 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,421,383,3] 752 66962610192384 63646861014293 = true :=
  factoredRow (factors:=[3,13,29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n302 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [563,421,383] 564 50221957644288 47713958390209 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n303 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [421,383,47,3] 422 89046024192 84749482043 = true :=
  factoredRow (factors:=[3,7,13]) (children:=[(751,[421,383,3]),(563,[421,383])]) (by decide +kernel) ⟨row7n301,row7n302,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n304 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [563,383,211] 564 119009378304 113334818029 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n305 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,211,47,3] 384 211009536 201305183 = true :=
  factoredRow (factors:=[2,7]) (children:=[(421,[383,47,3]),(563,[383,211])]) (by decide +kernel) ⟨row7n303,row7n304,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n306 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [421,281,3] 422 65393174016 62179123901 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n307 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [421,383,281] 422 25110978822144 23814604454083 = true :=
  factoredRow (factors:=[3,7,29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n308 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,281,211] 384 59504689152 56566756423 = true :=
  factoredRow (factors:=[3,7]) (children:=[(421,[383,281])]) (by decide +kernel) ⟨row7n307,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n309 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [281,211,3] 282 154960128 147693881 = true :=
  factoredRow (factors:=[2,3,7]) (children:=[(421,[281,3]),(383,[281,211])]) (by decide +kernel) ⟨row7n306,row7n308,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n310 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [563,211,3] 564 309920256 295913363 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n311 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [211,47,3,3] 212 549504 525601 = true :=
  factoredRow (factors:=[2,3,5,7]) (children:=[(421,[47,3,3]),(383,[211,47,3]),(281,[211,3]),(563,[211,3])]) (by decide +kernel) ⟨row7n300,row7n305,row7n309,row7n310,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n312 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,421,191,3] 752 33481305096192 31740340610261 = true :=
  factoredRow (factors:=[3,7,13,29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n313 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [563,421,191] 564 25110978822144 23794689432193 = true :=
  factoredRow (factors:=[7,29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n314 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [421,191,47,3] 422 44523012096 42264102011 = true :=
  factoredRow (factors:=[2,7,13,29]) (children:=[(751,[421,191,3]),(563,[421,191])]) (by decide +kernel) ⟨row7n312,row7n313,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n315 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [751,211,191,3] 752 79339585536 75392733041 = true :=
  factoredRow (factors:=[3,7,13]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n316 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [751,421,383,191] 752 12856821156937728 12156550453729963 = true :=
  factoredRow (factors:=[3,7,29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n317 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [421,383,191,47] 422 17096836644864 16187151070213 = true :=
  factoredRow (factors:=[3,7,29]) (children:=[(751,[421,383,191])]) (by decide +kernel) ⟨row7n316,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n318 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,383,211,191] 752 30466400845824 28875416754703 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n319 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,211,191,47] 384 40513830912 38449289953 = true :=
  factoredRow (factors:=[3,7]) (children:=[(421,[383,191,47]),(751,[383,211,191])]) (by decide +kernel) ⟨row7n317,row7n318,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n320 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [421,281,191] 422 12555489411072 11876212665091 = true :=
  factoredRow (factors:=[3,7,29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n321 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [281,211,191] 282 29752344576 28209531271 = true :=
  factoredRow (factors:=[3,7]) (children:=[(421,[281,191])]) (by decide +kernel) ⟨row7n320,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n322 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [563,211,191] 564 59504689152 56519452333 = true :=
  factoredRow (factors:=[7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n323 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [211,191,47,3] 212 105504768 100389791 = true :=
  factoredRow (factors:=[2,3,7,13]) (children:=[(421,[191,47,3]),(751,[211,191,3]),(383,[211,191,47]),(281,[211,191]),(563,[211,191])]) (by decide +kernel) ⟨row7n314,row7n315,row7n319,row7n321,row7n322,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n324 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,191,53,47] 384 191102976 182224123 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n325 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [317,191,47] 318 158257152 150822577 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n326 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [281,191,53] 282 140341248 133694461 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n327 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [563,191,53] 564 280682496 267864703 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n328 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [191,53,47,3] 192 497664 475781 = true :=
  factoredRow (factors:=[2,3,5,7]) (children:=[(211,[191,47,3]),(383,[191,53,47]),(317,[191,47]),(281,[191,53]),(563,[191,53])]) (by decide +kernel) ⟨row7n323,row7n324,row7n325,row7n326,row7n327,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n329 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [563,383,53] 564 561364992 537131839 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n330 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [383,53,47,3] 384 995328 954053 = true :=
  factoredRow (factors:=[3,7]) (children:=[(563,[383,53])]) (by decide +kernel) ⟨row7n329,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n331 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,317,47] 384 316514304 302434801 = true :=
  factoredRow (factors:=[7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n332 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [317,47,3] 318 824256 789647 = true :=
  factoredRow (factors:=[3]) (children:=[(383,[317,47])]) (by decide +kernel) ⟨row7n331,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n333 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,281,53] 384 280682496 268088893 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n334 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [317,281] 318 232440192 221890807 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n335 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [281,53,3] 282 730944 699971 = true :=
  factoredRow (factors:=[3]) (children:=[(383,[281,53]),(317,[281])]) (by decide +kernel) ⟨row7n333,row7n334,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n336 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [19927,16381,283,127] 19928 18143304235313409294336 16995795223748412896117 = true :=
  factoredRow (factors:=[2,3,7,11,181]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n337 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [16381,283,127,53,47] 16382 910442805866790912 852902856614061971 = true :=
  factoredRow (factors:=[2,3,5,7,11,13,181]) (children:=[(19927,[16381,283,127])]) (by decide +kernel) ⟨row7n336,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n338 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [16381,13567,283,127,47] 16382 12352887990000619094016 11571333055682978760557 = true :=
  factoredRow (factors:=[2,3,5,7,11,17,43,181]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n339 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [13567,8191,283,127,47] 13568 754052496032268288 706387464482203697 = true :=
  factoredRow (factors:=[2,3,5,7,11,43]) (children:=[(16381,[13567,283,127,47])]) (by decide +kernel) ⟨row7n338,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n340 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [19927,8191,283,127] 19928 1107514603547394048 1037530994673610457 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n341 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [8191,283,127,53,47] 8192 55575803068416 52066592797391 = true :=
  factoredRow (factors:=[2,3,5,7,13,53]) (children:=[(16381,[283,127,53,47]),(13567,[8191,283,127,47]),(19927,[8191,283,127])]) (by decide +kernel) ⟨row7n337,row7n339,row7n340,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n342 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [131071,16381,3391,283,127,47] 131072 404779433656340286472716288 379082705612616480993790931 = true :=
  factoredRow (factors:=[2,3,5,11]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n343 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    10 [131071,27127,16381,283,127,47] 131072 10980856476229199291431847460864 10283376555153447279918566585237 = true :=
  factoredRow (factors:=[3,5,11,19]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n344 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    8 [524287,131071,71881,27127,16381,47] 524288 413834110684001627519951337780321215053824 387542144929332313297088364190945249396739 = true :=
  factoredRow (factors:=[11]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n345 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    9 [131071,71881,27127,16381,47] 131072 789325925224307303466704059181826048 739179390160984943927826484713420797 = true :=
  factoredRow (factors:=[3,5,11,19,233]) (children:=[(524287,[131071,71881,27127,16381,47])]) (by decide +kernel) ⟨row7n344,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n346 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    10 [71881,27127,16381,47] 71882 6022078897280176570638306115584 5639534223138489398324774242307 = true :=
  factoredRow (factors:=[3,5,7,11,233]) (children:=[(131071,[71881,27127,16381,47])]) (by decide +kernel) ⟨row7n345,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n347 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [27127,16381,283,127,47] 27128 83777286348184198695616512 78456535428534513965091947 = true :=
  factoredRow (factors:=[2,3,5,7,11,17,19,43,83,181,227]) (children:=[(131071,[27127,16381,283,127,47]),(71881,[27127,16381,47])]) (by decide +kernel) ⟨row7n343,row7n346,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n348 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    10 [131071,71881,16381,3391,47] 131072 29096355250085052472231792214016 27248843962140485270314685911211 = true :=
  factoredRow (factors:=[2,3,11,233]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n349 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [71881,16381,3391,47] 71882 221987573624306125429014528 207893767211209842530496341 = true :=
  factoredRow (factors:=[2,3,7,13,233]) (children:=[(131071,[71881,16381,3391,47])]) (by decide +kernel) ⟨row7n348,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n350 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [16381,3391,283,127,47] 16382 3088221997500154773504 2892193586778284143661 = true :=
  factoredRow (factors:=[2,3,5,7,11,13,17,43,83,181]) (children:=[(131071,[16381,3391,283,127,47]),(27127,[16381,283,127,47]),(71881,[16381,3391,47])]) (by decide +kernel) ⟨row7n342,row7n347,row7n349,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n351 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [131071,27127,8191,283,127,47] 131072 670300114529923043061399552 627762441557502428418201977 = true :=
  factoredRow (factors:=[3,5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n352 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    10 [131071,71881,27127,8191,47] 131072 48182512832639928181339522596864 45124192061594832057128776308737 = true :=
  factoredRow (factors:=[233]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n353 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [71881,27127,8191,47] 71882 367603399907226014567104512 344272890735516110025320447 = true :=
  factoredRow (factors:=[3]) (children:=[(131071,[71881,27127,8191,47])]) (by decide +kernel) ⟨row7n352,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n354 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [27127,8191,283,127,47] 27128 5113984028090843529216 4789483879405073802887 = true :=
  factoredRow (factors:=[2,3,7,11,17,43,83,227]) (children:=[(131071,[27127,8191,283,127,47]),(71881,[27127,8191,47])]) (by decide +kernel) ⟨row7n351,row7n353,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n355 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [71881,8191,3391,47] 71882 13550700379947877269504 12691152384543669039161 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n356 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [8191,3391,283,127,47] 8192 188513124008067072 176557816175952881 = true :=
  factoredRow (factors:=[2,3,5,7,11,17,43,53,83]) (children:=[(16381,[3391,283,127,47]),(27127,[8191,283,127,47]),(71881,[8191,3391,47])]) (by decide +kernel) ⟨row7n350,row7n354,row7n355,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n357 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [27557983,8191,283,47] 27557984 35232772505595754131159515136 32993479648882247967548774963 = true :=
  factoredRow (factors:=[3,5,31]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n358 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    9 [98554111,55549951,4600447] 98554112 32200153299259303394043244875476765987831808 30153598616592214778944331947051106430424787 = true :=
  factoredRow (factors:=[11]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n359 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    10 [55549951,4600447,8191,47] 55549952 326725619518131352997663302729334784 305959825629112668663251723178255917 = true :=
  factoredRow (factors:=[3,11]) (children:=[(98554111,[55549951,4600447])]) (by decide +kernel) ⟨row7n358,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n360 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    10 [98554111,4600447,6781] 98554112 579661226336600675983360793461653504 542819535819072365679392443515406637 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n361 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [4600447,8191,6781,47] 4600448 5881654398515616233073672192 5507832502482543479889869267 = true :=
  factoredRow (factors:=[2,3,5,11,13,17,31,43,47,1531,3659]) (children:=[(55549951,[4600447,8191,47]),(98554111,[4600447,6781])]) (by decide +kernel) ⟨row7n359,row7n360,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n362 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    10 [27557983,13620223,8191] 27557984 479878253667255424715317975883710464 449378550363737918059311078372876749 = true :=
  factoredRow (factors:=[3,31]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n363 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    11 [13620223,8191,6781,127] 13620224 17413401998754895304218116096 16306656055479021017587211603 = true :=
  factoredRow (factors:=[3,5,17,31,113,887,1531]) (children:=[(27557983,[13620223,8191])]) (by decide +kernel) ⟨row7n362,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n364 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [8191,6781,283,127,47] 8192 1278496007022710882304 1197238551489136486061 = true :=
  factoredRow (factors:=[2,3,5,7,13,17,23,31,41,43,47,113,167,887,1531,1597,1607,4003,4339]) (children:=[(27557983,[8191,283,47]),(4600447,[8191,6781,47]),(13620223,[8191,6781,127])]) (by decide +kernel) ⟨row7n357,row7n361,row7n363,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n365 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    12 [71881,6781,47] 71882 11218365475684387651584 10506495460821709163051 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n366 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [6781,283,127,47] 6782 156066407107264512 146165126539999571 = true :=
  factoredRow (factors:=[2,3,5,7,11,17,43,53,71,83]) (children:=[(8191,[6781,283,127,47]),(71881,[6781,47])]) (by decide +kernel) ⟨row7n364,row7n365,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n367 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [27127,283,127,47] 27128 624265628429058048 584725171457096057 = true :=
  factoredRow (factors:=[2,3,7,11,17,83,227]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n368 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [3391,283,127,47] 3392 23011855958016 21555099032591 = true :=
  factoredRow (factors:=[2,3,5,7,11,17,53]) (children:=[(8191,[3391,283,127,47]),(6781,[283,127,47]),(27127,[283,127,47])]) (by decide +kernel) ⟨row7n356,row7n366,row7n367,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n369 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [13567,283,127,47] 13568 92047423832064 86239465813967 = true :=
  factoredRow (factors:=[3,5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n370 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [19927,283,127] 19928 135194653753344 126667195052327 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n371 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [283,127,53,47] 284 6784155648 6356561201 = true :=
  factoredRow (factors:=[2,3,5,17,23,31,53]) (children:=[(8191,[283,127,53,47]),(3391,[283,127,47]),(13567,[283,127,47]),(19927,[283,127])]) (by decide +kernel) ⟨row7n341,row7n368,row7n369,row7n370,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n372 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [3391,751,127,71] 3392 60932801691648 57200987185427 = true :=
  factoredRow (factors:=[3,7,17]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n373 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [751,127,71,53] 752 17963679744 16868471597 = true :=
  factoredRow (factors:=[2,3,5,7,17,19,23]) (children:=[(3391,[751,127,71])]) (by decide +kernel) ⟨row7n372,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n374 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [127,71,53,47] 128 23887872 22461347 = true :=
  factoredRow (factors:=[2,3,5,7,11,23,31]) (children:=[(283,[127,53,47]),(751,[127,71,53])]) (by decide +kernel) ⟨row7n371,row7n373,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n375 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [751,283,53] 752 39856914432 37588798913 = true :=
  factoredRow (factors:=[3,7,19]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n376 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [283,53,47] 284 53001216 50051663 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[(751,[283,53])]) (by decide +kernel) ⟨row7n375,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n377 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,421,71] 752 12555489411072 11798765357741 = true :=
  factoredRow (factors:=[3,5,19,23,29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n378 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [421,71,47] 422 16696129536 15710739491 = true :=
  factoredRow (factors:=[3,5,7,23,29]) (children:=[(751,[421,71])]) (by decide +kernel) ⟨row7n377,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n379 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [8191,421,283,47] 8192 38844012857131008 36418326809331023 = true :=
  factoredRow (factors:=[5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n380 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [421,283,47] 422 4741700788224 4446139275953 = true :=
  factoredRow (factors:=[3,7,23,29,31]) (children:=[(8191,[421,283,47])]) (by decide +kernel) ⟨row7n379,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n381 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,283,211] 752 8449665859584 7931236570643 = true :=
  factoredRow (factors:=[3,7,19,23,31]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n382 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [283,211,47] 284 11236257792 10560900893 = true :=
  factoredRow (factors:=[3,5,7,23,31]) (children:=[(421,[283,47]),(751,[283,211])]) (by decide +kernel) ⟨row7n380,row7n381,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n383 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [751,211,71] 752 29752344576 28025570921 = true :=
  factoredRow (factors:=[3,5,7,19]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n384 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [211,71,47] 212 39564288 37317671 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[(421,[71,47]),(283,[211,47]),(751,[211,71])]) (by decide +kernel) ⟨row7n378,row7n382,row7n383,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n385 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [751,71,53] 752 140341248 132822611 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n386 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [71,53,47] 72 186624 176861 = true :=
  factoredRow (factors:=[3,7,11]) (children:=[(127,[71,53,47]),(283,[53,47]),(211,[71,47]),(751,[71,53])]) (by decide +kernel) ⟨row7n374,row7n376,row7n384,row7n385,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n387 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [53,47,3,3] 54 2592 2491 = true :=
  factoredRow (factors:=[2,3,5,7,11]) (children:=[(127,[53,47,3,3]),(211,[47,3,3]),(191,[53,47,3]),(383,[53,47,3]),(317,[47,3]),(281,[53,3]),(71,[53,47])]) (by decide +kernel) ⟨row7n298,row7n311,row7n328,row7n330,row7n332,row7n335,row7n386,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n388 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [751,383,191,127,107] 752 36789616115712 35087904701749 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n389 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,191,127,107,47] 384 48922361856 46721577499 = true :=
  factoredRow (factors:=[3,7]) (children:=[(751,[383,191,127,107])]) (by decide +kernel) ⟨row7n388,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n390 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [641,191,127,47] 642 81792073728 78194598373 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n391 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [281,191,127,107] 282 35927359488 34278755293 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n392 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [563,191,127,107] 564 71854718976 68679499039 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n393 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [191,127,107,47,3] 192 127401984 121988453 = true :=
  factoredRow (factors:=[2,3,7,11]) (children:=[(383,[191,127,107,47]),(641,[191,127,47]),(281,[191,127,107]),(563,[191,127,107])]) (by decide +kernel) ⟨row7n389,row7n390,row7n391,row7n392,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n394 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [563,383,127,107] 564 143709437952 137718576607 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n395 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,127,107,47,3] 384 254803968 244615589 = true :=
  factoredRow (factors:=[3,7]) (children:=[(563,[383,127,107])]) (by decide +kernel) ⟨row7n394,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n396 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,281,127,107] 384 71854718976 68736980509 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n397 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [281,127,107,3] 282 187121664 179469923 = true :=
  factoredRow (factors:=[2,3,7]) (children:=[(383,[281,127,107])]) (by decide +kernel) ⟨row7n396,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n398 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [127,107,47,3,3] 128 663552 638683 = true :=
  factoredRow (factors:=[2,3,7,11]) (children:=[(191,[127,107,47,3]),(383,[127,107,47,3]),(281,[127,107,3])]) (by decide +kernel) ⟨row7n393,row7n395,row7n397,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n399 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,191,107,47] 384 382205952 367886437 = true :=
  factoredRow (factors:=[7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n400 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [281,191,107] 282 280682496 269911459 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n401 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [191,107,47,3] 192 995328 960539 = true :=
  factoredRow (factors:=[2,3,7]) (children:=[(383,[191,107,47]),(281,[191,107])]) (by decide +kernel) ⟨row7n399,row7n400,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n402 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [281,107,3] 282 1461888 1413149 = true :=
  factoredRow (factors:=[2]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n403 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [107,47,3,3] 108 5184 5029 = true :=
  factoredRow (factors:=[2,3,7,11]) (children:=[(127,[107,47,3,3]),(191,[107,47,3]),(281,[107,3])]) (by decide +kernel) ⟨row7n398,row7n401,row7n402,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n404 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    19 [47,3,3,3,3,3] 48 48 47 = true :=
  factoredRow (factors:=[2,3,5,7,11,17]) (children:=[(127,[47,3,3,3,3,3]),(191,[47,3,3,3,3]),(383,[47,3,3,3,3]),(281,[3,3,3,3]),(71,[47,3,3,3]),(53,[47,3,3]),(107,[47,3,3])]) (by decide +kernel) ⟨row7n19,row7n26,row7n27,row7n28,row7n139,row7n387,row7n403,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n405 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    19 [191,3,3,3,3,3] 192 192 191 = true :=
  factoredRow (factors:=[2,3,5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n406 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [431,383,283,127] 432 434185961472 421235097203 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n407 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,283,127,3,3,3] 384 1005060096 977343613 = true :=
  factoredRow (factors:=[]) (children:=[(431,[383,283,127])]) (by decide +kernel) ⟨row7n406,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n408 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [431,283,127,3] 432 1130692608 1099830541 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n409 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [283,127,3,3,3,3] 284 2617344 2551811 = true :=
  factoredRow (factors:=[2,7,17]) (children:=[(383,[283,127,3,3,3]),(431,[283,127,3])]) (by decide +kernel) ⟨row7n407,row7n408,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n410 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,283,191,127,3,3] 384 192971538432 186672630083 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n411 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [431,283,191,127] 432 217092980736 210067633331 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n412 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [283,191,127,3,3,3] 284 502530048 487395901 = true :=
  factoredRow (factors:=[2,3,7]) (children:=[(383,[283,191,127,3,3]),(431,[283,191,127])]) (by decide +kernel) ⟨row7n410,row7n411,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n413 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,191,127,71,3,3] 384 679477248 659620601 = true :=
  factoredRow (factors:=[5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n414 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [431,191,127,71] 432 764411904 742288457 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n415 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [191,127,71,3,3,3] 192 1769472 1722247 = true :=
  factoredRow (factors:=[2,3,5,7,11]) (children:=[(283,[191,127,3,3,3]),(383,[191,127,71,3,3]),(431,[191,127,71])]) (by decide +kernel) ⟨row7n412,row7n413,row7n414,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n416 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [383,127,71,3,3,3] 384 3538944 3453511 = true :=
  factoredRow (factors:=[5]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n417 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [127,71,3,3,3,3] 128 9216 9017 = true :=
  factoredRow (factors:=[2,3,5,7,11,17]) (children:=[(283,[127,3,3,3,3]),(191,[127,71,3,3,3]),(383,[127,71,3,3,3])]) (by decide +kernel) ⟨row7n409,row7n415,row7n416,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n418 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [283,3,3,3,3] 284 20448 20093 = true :=
  factoredRow (factors:=[7,17]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n419 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [283,191,3,3,3] 284 3926016 3837763 = true :=
  factoredRow (factors:=[7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n420 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [191,71,3,3,3] 192 13824 13561 = true :=
  factoredRow (factors:=[2,3,5,7]) (children:=[(283,[191,3,3,3])]) (by decide +kernel) ⟨row7n419,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n421 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,283,127,107] 384 108546490368 104575766591 = true :=
  factoredRow (factors:=[7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n422 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [283,127,107,3] 284 282673152 273043777 = true :=
  factoredRow (factors:=[2,7]) (children:=[(383,[283,127,107])]) (by decide +kernel) ⟨row7n421,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n423 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [283,191,127,107] 284 54273245184 52151361407 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n424 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [191,127,107,71] 192 191102976 184280429 = true :=
  factoredRow (factors:=[3,7,11]) (children:=[(283,[191,127,107])]) (by decide +kernel) ⟨row7n423,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n425 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,127,107,71] 384 382205952 369525677 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n426 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [127,107,71,3] 128 995328 964819 = true :=
  factoredRow (factors:=[2,3,11]) (children:=[(283,[127,107,3]),(191,[127,107,71]),(383,[127,107,71])]) (by decide +kernel) ⟨row7n422,row7n424,row7n425,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n427 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [283,191,107] 284 424009728 410640641 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n428 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [191,107,71] 192 1492992 1451027 = true :=
  factoredRow (factors:=[3]) (children:=[(283,[191,107])]) (by decide +kernel) ⟨row7n427,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n429 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [107,71,3] 108 7776 7597 = true :=
  factoredRow (factors:=[2,3]) (children:=[(127,[107,71,3]),(191,[107,71])]) (by decide +kernel) ⟨row7n426,row7n428,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n430 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    19 [71,3,3,3,3] 72 72 71 = true :=
  factoredRow (factors:=[2,3,5,7,11]) (children:=[(127,[71,3,3,3,3]),(283,[3,3,3,3]),(191,[71,3,3,3]),(107,[71,3])]) (by decide +kernel) ⟨row7n417,row7n418,row7n420,row7n429,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n431 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [431,421,127] 432 267138072576 257704149691 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n432 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [421,127,3,3,3] 422 618375168 597921461 = true :=
  factoredRow (factors:=[]) (children:=[(431,[421,127])]) (by decide +kernel) ⟨row7n431,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n433 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [421,383,127,3,3] 422 237456064512 229003919563 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n434 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,211,127,3,3] 384 562692096 543952303 = true :=
  factoredRow (factors:=[]) (children:=[(421,[383,127,3,3])]) (by decide +kernel) ⟨row7n433,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n435 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [431,211,127] 432 633028608 612123871 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n436 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [211,127,3,3,3] 212 1465344 1420241 = true :=
  factoredRow (factors:=[2,3,5,7,11]) (children:=[(421,[127,3,3,3]),(383,[211,127,3,3]),(431,[211,127])]) (by decide +kernel) ⟨row7n432,row7n434,row7n435,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n437 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [421,191,127,3,3] 422 118728032256 114202999051 = true :=
  factoredRow (factors:=[2,3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n438 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [421,383,191,127,3] 422 45591564386304 43739748636533 = true :=
  factoredRow (factors:=[2,3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n439 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,211,191,127,3] 384 108036882432 103894889873 = true :=
  factoredRow (factors:=[2,3,7]) (children:=[(421,[383,191,127,3])]) (by decide +kernel) ⟨row7n438,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n440 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [211,191,127,3,3] 212 281346048 271266031 = true :=
  factoredRow (factors:=[2,3,7,11]) (children:=[(421,[191,127,3,3]),(383,[211,191,127,3])]) (by decide +kernel) ⟨row7n437,row7n439,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n441 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,191,127,53,3] 384 509607936 492392843 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n442 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,317,191,127] 384 162055323648 156088531231 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n443 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [317,191,127,3] 318 422019072 407541857 = true :=
  factoredRow (factors:=[2,3]) (children:=[(383,[317,191,127])]) (by decide +kernel) ⟨row7n442,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n444 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [191,127,53,3,3] 192 1327104 1285621 = true :=
  factoredRow (factors:=[2,3,7,11]) (children:=[(211,[191,127,3,3]),(383,[191,127,53,3]),(317,[191,127,3])]) (by decide +kernel) ⟨row7n440,row7n441,row7n443,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n445 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [383,127,53,3,3] 384 2654208 2577973 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n446 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [317,127,3,3] 318 2198016 2133727 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n447 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [127,53,3,3,3] 128 6912 6731 = true :=
  factoredRow (factors:=[2,3,5,7,11]) (children:=[(211,[127,3,3,3]),(191,[127,53,3,3]),(383,[127,53,3,3]),(317,[127,3,3])]) (by decide +kernel) ⟨row7n436,row7n444,row7n445,row7n446,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n448 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [211,3,3,3] 212 11448 11183 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n449 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [211,191,3,3] 212 2198016 2135953 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n450 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [317,191,3] 318 3297024 3208991 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n451 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [191,53,3,3] 192 10368 10123 = true :=
  factoredRow (factors:=[3,7]) (children:=[(211,[191,3,3]),(317,[191,3])]) (by decide +kernel) ⟨row7n449,row7n450,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n452 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,283,127,53] 384 54273245184 51799211489 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n453 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [317,283,127] 318 44945031168 42872976611 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n454 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [283,127,53,3] 284 141336576 135245983 = true :=
  factoredRow (factors:=[2,3,5,7]) (children:=[(383,[283,127,53]),(317,[283,127])]) (by decide +kernel) ⟨row7n452,row7n453,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n455 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [421,127,71,3] 422 44523012096 42452423731 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n456 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [761,421,283] 762 9635136001671168 9142681331979353 = true :=
  factoredRow (factors:=[29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n457 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [421,283,127,3] 422 12644535435264 12014035915873 = true :=
  factoredRow (factors:=[2,3,5,7,13,29]) (children:=[(761,[421,283])]) (by decide +kernel) ⟨row7n456,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n458 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [421,383,283,127] 422 4855501607141376 4601375755779359 = true :=
  factoredRow (factors:=[3,5,7,29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n459 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [383,283,211,127] 384 11505927979008 10929633624179 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[(421,[383,283,127])]) (by decide +kernel) ⟨row7n458,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n460 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [761,283,211] 762 22832075833344 21716582736293 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n461 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [283,211,127,3] 284 29963354112 28536902413 = true :=
  factoredRow (factors:=[2,3,5,7,13]) (children:=[(421,[283,127,3]),(383,[283,211,127]),(761,[283,211])]) (by decide +kernel) ⟨row7n457,row7n459,row7n460,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n462 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [421,383,127,71] 422 17096836644864 16259278288973 = true :=
  factoredRow (factors:=[3,7,29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n463 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,211,127,71] 384 40513830912 38620613513 = true :=
  factoredRow (factors:=[3,7]) (children:=[(421,[383,127,71])]) (by decide +kernel) ⟨row7n462,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n464 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [211,127,71,3] 212 105504768 100837111 = true :=
  factoredRow (factors:=[2,3,5,7,11]) (children:=[(421,[127,71,3]),(283,[211,127,3]),(383,[211,127,71])]) (by decide +kernel) ⟨row7n455,row7n461,row7n463,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n465 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [283,191,127,53] 284 27136622592 25831982753 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n466 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [421,191,127,71] 422 8548418322432 8108412932621 = true :=
  factoredRow (factors:=[3,5,7,29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n467 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    13 [421,283,191,127] 422 2427750803570688 2294680859931743 = true :=
  factoredRow (factors:=[3,5,7,29]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n468 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [283,211,191,127] 284 5752963989504 5450548360883 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[(421,[283,191,127])]) (by decide +kernel) ⟨row7n467,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n469 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [211,191,127,71] 212 20256915456 19259888201 = true :=
  factoredRow (factors:=[3,7,11]) (children:=[(421,[191,127,71]),(283,[211,191,127])]) (by decide +kernel) ⟨row7n466,row7n468,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n470 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [191,127,71,53] 192 95551488 91279091 = true :=
  factoredRow (factors:=[3,7,11]) (children:=[(283,[191,127,53]),(211,[191,127,71])]) (by decide +kernel) ⟨row7n465,row7n469,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n471 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,127,71,53] 384 191102976 183036083 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n472 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [317,127,71] 318 158257152 151494617 = true :=
  factoredRow (factors:=[3,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n473 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [127,71,53,3] 128 497664 477901 = true :=
  factoredRow (factors:=[2,3,5,7,11]) (children:=[(283,[127,53,3]),(211,[127,71,3]),(191,[127,71,53]),(383,[127,71,53]),(317,[127,71])]) (by decide +kernel) ⟨row7n454,row7n464,row7n470,row7n471,row7n472,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n474 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,283,53] 384 424009728 407867807 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n475 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [317,283] 318 351133056 337582493 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n476 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [283,53,3] 284 1104192 1064929 = true :=
  factoredRow (factors:=[]) (children:=[(383,[283,53]),(317,[283])]) (by decide +kernel) ⟨row7n474,row7n475,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n477 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [421,283,3] 422 98785433088 94598707999 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n478 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [421,383,283] 422 37933606305792 36231305163617 = true :=
  factoredRow (factors:=[5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n479 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [383,283,211] 384 89890062336 86060107277 = true :=
  factoredRow (factors:=[]) (children:=[(421,[383,283])]) (by decide +kernel) ⟨row7n478,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n480 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [283,211,3] 284 234088704 224700019 = true :=
  factoredRow (factors:=[]) (children:=[(421,[283,3]),(383,[283,211])]) (by decide +kernel) ⟨row7n477,row7n479,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n481 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [421,383,71] 422 133569036288 128025813299 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n482 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [383,211,71] 384 316514304 304099319 = true :=
  factoredRow (factors:=[]) (children:=[(421,[383,71])]) (by decide +kernel) ⟨row7n481,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n483 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [211,71,3] 212 824256 793993 = true :=
  factoredRow (factors:=[2,3]) (children:=[(283,[211,3]),(383,[211,71])]) (by decide +kernel) ⟨row7n480,row7n482,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n484 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [283,191,53] 284 212004864 203401439 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n485 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [421,191,71] 422 66784518144 63845771123 = true :=
  factoredRow (factors:=[7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n486 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    14 [421,283,191] 422 18966803152896 18068353227809 = true :=
  factoredRow (factors:=[5,7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n487 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [283,211,191] 284 44945031168 42917703629 = true :=
  factoredRow (factors:=[3,5,7]) (children:=[(421,[283,191])]) (by decide +kernel) ⟨row7n486,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n488 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [211,191,71] 212 158257152 151652663 = true :=
  factoredRow (factors:=[3]) (children:=[(421,[191,71]),(283,[211,191])]) (by decide +kernel) ⟨row7n485,row7n487,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n489 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [191,71,53] 192 746496 718733 = true :=
  factoredRow (factors:=[3]) (children:=[(283,[191,53]),(211,[191,71])]) (by decide +kernel) ⟨row7n484,row7n488,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n490 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [317,71] 318 1236384 1192871 = true :=
  factoredRow (factors:=[]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n491 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [71,53,3] 72 3888 3763 = true :=
  factoredRow (factors:=[2,3,5]) (children:=[(127,[71,53,3]),(283,[53,3]),(211,[71,3]),(191,[71,53]),(317,[71])]) (by decide +kernel) ⟨row7n473,row7n476,row7n483,row7n489,row7n490,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n492 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    15 [421,127,107] 422 66784518144 63977596327 = true :=
  factoredRow (factors:=[7]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n493 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    16 [211,127,107] 212 158257152 151965787 = true :=
  factoredRow (factors:=[3,7,11]) (children:=[(421,[127,107])]) (by decide +kernel) ⟨row7n492,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n494 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [127,107,53] 128 746496 720217 = true :=
  factoredRow (factors:=[3,11]) (children:=[(211,[127,107])]) (by decide +kernel) ⟨row7n493,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n495 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [211,107] 212 1236384 1196581 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n496 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [107,53] 108 5832 5671 = true :=
  factoredRow (factors:=[3]) (children:=[(127,[107,53]),(211,[107])]) (by decide +kernel) ⟨row7n494,row7n495,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n497 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    19 [53,3,3,3] 54 54 53 = true :=
  factoredRow (factors:=[2,3,5,7,11]) (children:=[(127,[53,3,3,3]),(211,[3,3,3]),(191,[53,3,3]),(71,[53,3]),(107,[53])]) (by decide +kernel) ⟨row7n447,row7n448,row7n451,row7n491,row7n496,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n498 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    17 [191,127,107,3,3] 192 2654208 2595499 = true :=
  factoredRow (factors:=[2,3,7,11]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n499 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [127,107,3,3,3] 128 13824 13589 = true :=
  factoredRow (factors:=[2,3,5,7,11]) (children:=[(191,[127,107,3,3])]) (by decide +kernel) ⟨row7n498,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n500 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    18 [191,107,3,3] 192 20736 20437 = true :=
  factoredRow (factors:=[3]) (children:=[]) (by decide +kernel) True.intro

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n501 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    19 [107,3,3,3] 108 108 107 = true :=
  factoredRow (factors:=[3,5,11]) (children:=[(127,[107,3,3,3]),(191,[107,3,3])]) (by decide +kernel) ⟨row7n499,row7n500,True.intro⟩

set_option maxRecDepth 12000 in set_option maxHeartbeats 4000000 in private lemma row7n502 : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    20 [3,3,3,3,3,3] 4 1 1 = true :=
  factoredRow (factors:=[2,3,5,7,11]) (children:=[(127,[3,3,3,3,3,3]),(47,[3,3,3,3,3]),(191,[3,3,3,3,3]),(71,[3,3,3,3]),(53,[3,3,3]),(107,[3,3,3])]) (by decide +kernel) ⟨row7n1,row7n404,row7n405,row7n430,row7n497,row7n501,True.intro⟩

private lemma fullSearchSeven : intervalCheck (targetValue 7-1) (targetValue 7+1) (withOmission 7)
    20 (List.replicate 6 3) 4 1 1 = true := row7n502


private lemma oneLessFactor {T : Finset ℕ} {D i j : ℕ} (h : BalanceAt T D (2^i*3^j))
    (div : 3 ∣ D) (j0 : 0<j) : Stock T (List.replicate (j-1) 3) := by
  obtain ⟨z,rfl⟩ := div
  have pow3 : (3:ℕ)^j=3*3^(j-1) := by
    conv_lhs => rw [show j=1+(j-1) by omega,pow_add,pow_one]
  have reduced : z*(∏ p ∈ T,(p+1))=(2^i*3^(j-1))*(∏ p ∈ T,p) := by
    unfold BalanceAt at h
    rw [pow3] at h
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    calc
      3*(z*(∏ p ∈ T,(p+1))) = _ := (mul_assoc ..).symm
      _ = _ := h
      _ = _ := by ring
  exact ⟨i,z,by simp only [List.prod_replicate]; rw [←reduced,mul_comm]⟩

private lemma dyadicWindow {T : Finset ℕ} {D i j l s : ℕ} (dp : 0<D)
    (eqn : (D:ℚ)*gain T=(2^i*3^j:ℕ)) (near : NearSource s D)
    (se : s=i+l) (index : (j=2 ∧ l=3) ∨ (j=7 ∧ l=11)) :
    ((targetValue j-1:ℕ):ℚ)/unitScale ≤ gain T ∧ gain T ≤ ((targetValue j+1:ℕ):ℚ)/unitScale := by
  have natBounds : (targetValue j-1)*D ≤ unitScale*(2^i*3^j) ∧
      unitScale*(2^i*3^j) ≤ (targetValue j+1)*D := by
    obtain ⟨a,b⟩ := near
    rw [se,pow_add] at a b
    rcases index with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      norm_num [tolerance,targetValue,unitScale] at a b ⊢ <;> omega
  have pos : (0:ℚ)<(unitScale:ℚ) := by norm_num [unitScale]
  have dq : (0:ℚ)<D := by exact_mod_cast dp
  have ge : gain T=((2^i*3^j:ℕ):ℚ)/D := (eq_div_iff dq.ne').mpr (by simpa [mul_comm] using eqn)
  rw [ge,div_le_div_iff₀ pos dq,div_le_div_iff₀ dq pos]
  constructor
  · exact_mod_cast (show (targetValue j-1)*D ≤ (2^i*3^j)*unitScale by simpa [mul_comm] using natBounds.1)
  · exact_mod_cast (show (2^i*3^j)*unitScale ≤ (targetValue j+1)*D by simpa [mul_comm] using natBounds.2)

private lemma impossibleWindow {T : Finset ℕ} {D i j l s : ℕ}
    (regular : ∀ p ∈ T,p.Prime ∧ p≠2 ∧ p ∉ denied)
    (div : 3 ∣ D) (dp : 0<D) (bal : BalanceAt T D (2^i*3^j)) (near : NearSource s D)
    (se : s=i+l) (idx : (j=2 ∧ l=3) ∨ (j=7 ∧ l=11 ∧ 17∉T)) : False := by
  have base : (j=2 ∧ l=3) ∨ (j=7 ∧ l=11) := idx.imp id (fun z => ⟨z.1,z.2.1⟩)
  have budget := oneLessFactor bal div (by rcases base with h|h <;> omega)
  have w := dyadicWindow dp (gainEquation (fun p hp => (regular p hp).1.pos) bal) near se base
  have dom : ∀ p ∈ T,4≤p ∧ p ∉ withOmission j := by
    intro p hp
    obtain ⟨pr,odd,free⟩ := regular p hp
    have three : p≠3 := fun eq => free (by subst p; decide)
    have ge := pr.two_le
    refine ⟨by omega,?_⟩
    rcases idx with ⟨rfl,_⟩ | ⟨rfl,_,hm⟩
    · exact free
    · change p ∉ 17::denied
      rw [List.mem_cons,not_or]
      exact ⟨fun eq => hm (eq ▸ hp),free⟩
  have pass : intervalCheck (targetValue j-1) (targetValue j+1) (withOmission j) 20
      (List.replicate (j-1) 3) 4 1 1=true := by
    rcases base with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact fullSearchTwo
    · exact fullSearchSeven
  exact replaySound _ _ _ 20 T _ 4 1 1 (fun p hp => ⟨(regular p hp).1,(regular p hp).2.1⟩)
    (by intro x hx; have e : x=3 := (List.mem_replicate.mp hx).2; subst x; decide)
    budget dom (by decide) (by decide) (by simpa using w.1) (by simpa using w.2) pass

private lemma sectorBounds {S T : Finset ℕ} {D o : ℕ} (reg : ∀ p∈S,p.Prime)
    (sub : T ⊆ S) (dp : 0<D) (eqn : BalanceAt T D o) (limit : gain S < 8/7) :
    D ≤ o ∧ 7*o<8*D := by
  have e := gainEquation (fun p hp => (reg p (sub hp)).pos) eqn
  have dq : (0:ℚ)<D := by exact_mod_cast dp
  have a := mul_le_mul_of_nonneg_left (gainAtLeastOne T) dq.le
  have b := mul_lt_mul_of_pos_left ((gainMono sub).trans_lt limit) dq
  rw [e,mul_one] at a
  rw [e] at b
  exact ⟨by exact_mod_cast a,by exact_mod_cast (show (7:ℚ)*o<8*D by linarith)⟩

private lemma allowedPair {j j' l l' : ℕ} (a : exponentCases j l) (b : exponentCases j' l') (sum : j+j'=14) :
    (j=2 ∧ l=3) ∨ (j'=2 ∧ l'=3) ∨ (j=7 ∧ l=11 ∧ j'=7 ∧ l'=11) := by
  unfold exponentCases at a b
  omega

set_option maxHeartbeats 2000000 in
private lemma splitThirds {S : Finset ℕ} {b : ℕ} (bl : 65≤b) (odd : Odd b)
    (reg : ∀ p∈S,p.Prime ∧ p≠2 ∧ p ∉ denied)
    (root : BalanceAt S (2^(3*b)+1) (2^(3*b-22)*3^14)) : False := by
  let x := (2:ℕ)^b
  let u := x+1
  let v := x*x-x+1
  obtain ⟨uv,threeU,threeV,nearU,nearV⟩ := sourceForms bl odd
  have up : 0<u := Nat.succ_pos _
  have vp : 0<v := Nat.succ_pos _
  have eq := gainEquation (fun p hp => (reg p hp).1.pos) root
  have cap : gain S < 8/7 := by
    push_cast at eq
    have exp : (2:ℚ)^(3*b)=2^(3*b-22)*2^22 := by
      rw [←pow_add]; congr 1; omega
    rw [exp] at eq
    have a := gainAtLeastOne S
    by_contra! fail
    have c := mul_nonneg (show 0≤gain S-8/7 by linarith) (show 0≤(2:ℚ)^(3*b-22) by positivity)
    have d : 0<(2:ℚ)^(3*b-22) := by positivity
    norm_num at eq
    nlinarith only [eq,c,a,d]
  rw [←uv] at root
  obtain ⟨L,R,left,right,dis,whole,outputs,el,er⟩ := splitBalanceAt S
    (fun p hp => ⟨(reg p hp).1,(reg p hp).2.1⟩) u v _ root
  have ls : L⊆S := whole ▸ Finset.subset_union_left
  have rs : R⊆S := whole ▸ Finset.subset_union_right
  obtain ⟨i,j,jl,rfl⟩ := ternaryOutput (show left ∣ 2^(3*b-22)*3^14 from ⟨right,outputs.symm⟩)
  obtain ⟨i',j',jr,rfl⟩ := ternaryOutput (show right ∣ 2^(3*b-22)*3^14 from ⟨2^i*3^j,by rw [←outputs,mul_comm]⟩)
  have total : j+j'=14 := by
    have f := congrArg (fun z : ℕ => z.factorization 3) outputs
    change ((2^i*3^j)*(2^i'*3^j'):ℕ).factorization 3 = _ at f
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      outputValuation,outputValuation,outputValuation] at f
    exact f
  have nob : ∀ p∈S,p.Prime ∧ p≠3 := fun p hp =>
    ⟨(reg p hp).1,fun eq => (reg p hp).2.2 (by subst p; decide)⟩
  have jpos := positiveTernary threeU (fun p hp => nob p (ls hp)) el
  have j'pos := positiveTernary threeV (fun p hp => nob p (rs hp)) er
  have llim := sectorBounds (fun p hp => (reg p hp).1) ls up el cap
  have rlim := sectorBounds (fun p hp => (reg p hp).1) rs vp er cap
  obtain ⟨k,ik,lk⟩ := classifyOutput nearU jpos jl llim.1 llim.2
  obtain ⟨k',ir,rk⟩ := classifyOutput nearV j'pos jr rlim.1 rlim.2
  have leftBad := impossibleWindow (fun p hp => reg p (ls hp)) threeU up el nearU ik
  have rightBad := impossibleWindow (fun p hp => reg p (rs hp)) threeV vp er nearV ir
  rcases allowedPair lk rk total with pair | pair | ⟨jseven,kleft,rseven,kright⟩
  · exact leftBad (Or.inl pair)
  · exact rightBad (Or.inl pair)
  · by_cases present : 17∈L
    · exact rightBad (Or.inr ⟨rseven,kright,fun h => (Finset.disjoint_left.mp dis) present h⟩)
    · exact leftBad (Or.inr ⟨jseven,kleft,present⟩)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)

private lemma nineteenNodes {a : ℕ} {P : Finset ℕ} (reg : ∀ p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+3^19)*(∏ p∈P,(p+1))=2^(a+1)*3^19*(∏ p∈P,p)) : normalCore ⊆ P := by
  obtain ⟨step,_,_,_,_,_,fixed,_⟩ := facts reg (prime_dvd_prime_pow Nat.prime_three) bal
  have mem101917 := fixed 101917 (by norm_num : Nat.Prime 101917) (by decide) (by decide) (by decide)
  have mem2851 := fixed 2851 (by norm_num : Nat.Prime 2851) (by decide) (by decide) (by decide)
  have mem389 := step 389 (by norm_num : Nat.Prime 389) (by decide) (by decide) 101917 mem101917 (by decide)
  have mem131 := step 131 (by norm_num : Nat.Prime 131) (by decide) (by decide) 101917 mem101917 (by decide)
  have mem31 := step 31 (by norm_num : Nat.Prime 31) (by decide) (by decide) 2851 mem2851 (by decide)
  have mem23 := step 23 (by norm_num : Nat.Prime 23) (by decide) (by decide) 2851 mem2851 (by decide)
  have mem13 := step 13 (by norm_num : Nat.Prime 13) (by decide) (by decide) 389 mem389 (by decide)
  have mem5 := step 5 (by norm_num : Nat.Prime 5) (by decide) (by decide) 389 mem389 (by decide)
  have mem11 := step 11 (by norm_num : Nat.Prime 11) (by decide) (by decide) 131 mem131 (by decide)
  have mem7 := step 7 (by norm_num : Nat.Prime 7) (by decide) (by decide) 13 mem13 (by decide)
  intro r hr
  simp only [normalCore,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  refine ⟨0,?_⟩
  intro n perfect repeated exponent parity floor excluded smallCount thirds lastResidue largeList
  clear excluded smallCount lastResidue largeList
  have nz := perfect.2.ne'
  have three : 3∣n := (show 3∣3^2 by decide).trans ((repeated 3).mpr rfl).2.2
  have regular {p : ℕ} (hp : p∈n.primeFactors) (odd : p≠2) (other : p≠3) : n.factorization p=1 := by
    obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hp
    have pos := prime.factorization_pos_of_dvd nz div
    by_contra neq
    exact other ((repeated p).mp ⟨prime,odd,(prime.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩)
  obtain ⟨support,balance⟩ := kernel_balance_one perfect (Nat.prime_three.mem_primeFactors three nz)
    (by decide) (fun p hp h2 h3 => regular hp h2 h3)
  rw [exponent,Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  change (2^(padicValNat 2 n)+1)*(1+3^19)*(∏ p∈P,(p+1)) = _ at balance
  have rooted := stripNineteen (by omega) (nineteenNodes support balance) balance
  let b := padicValNat 2 n/3
  have eq : padicValNat 2 n=3*b := by dsimp [b]; omega
  rw [eq] at rooted
  exfalso
  apply splitThirds (b:=b) (by omega) (Nat.odd_iff.mpr (by omega)) _ rooted
  intro p hp
  obtain ⟨old,outside⟩ := Finset.mem_sdiff.mp hp
  refine ⟨(support p old).1,(support p old).2,?_⟩
  intro banned
  have dom : denied.toFinset = insert 3 normalCore := by decide
  have inside := List.mem_toFinset.mpr banned
  rw [dom,Finset.mem_insert] at inside
  rcases inside with rfl | yes
  · exact (Finset.mem_filter.mp old).2 (Finset.mem_singleton_self 3)
  · exact outside yes
