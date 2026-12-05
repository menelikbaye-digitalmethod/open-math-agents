import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1

/-! A finite weighted-prime proof excluding exactly three repeated odd primes. -/

/- Rational certificate for the finite part of the two-repeat root bound. -/

namespace NoFive
open Finset

def eligible (p : ℕ) : Bool :=
  decide (7 ≤ p ∧ p%6=1 ∧ p%5≠4) &&
    [5,7,11,13,17,19,23,29,31,37,41,43,47,53].all (fun d => decide (p=d ∨ p%d≠0))

def weight (p : ℕ) : ℚ :=
  match p with
  | 7 => 512/411
  | 13 => 448/411
  | 31 => 256/243
  | 37 => 266/255
  | 43 => 77/75
  | 61 => 248/243
  | 67 => 119/117
  | 73 => 259/255
  | 97 => 784/771
  | 103 => 416/411
  | 127 => 112/111
  | 151 => 133/132
  | 157 => 79/78
  | 163 => 656/651
  | 181 => 728/723
  | 193 => 776/771
  | q => ((q:ℚ)+1)/((q:ℚ)-1)

end NoFive

namespace NoFive
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B B_step B_anti two_mul_le)

theorem eligible_of_prime {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h6 : p%6=1) (h5 : p%5≠4) :
    eligible p := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨h7,h6,h5⟩,?_⟩
  intro d hd
  have hbig : 1<d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    omega
  by_cases e : p=d
  · exact Or.inl e
  · right
    intro h0
    have h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega

theorem weight_large {p : ℕ} (h : 200<p) : weight p=((p:ℚ)+1)/((p:ℚ)-1) := by
  unfold weight
  split <;> first | rfl | omega

set_option maxRecDepth 12000 in
theorem small_weights : ∀ p : Fin 201, eligible p.val →
    (1+1/(p.val:ℚ) ≤ weight p.val) ∧
    weight p.val ≤ ((p.val:ℚ)+1)/((p.val:ℚ)-1) ∧
    (1+1/(p.val:ℚ))*((3002:ℚ)/3000) ≤ weight p.val := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem small_edges : ∀ c : Fin 201, eligible c.val → ∀ t : Fin 72,
    let p := (6*t.val+2)*c.val-1
    p≤3000 → eligible p → (1+1/(c.val:ℚ))*weight p ≤ weight c.val := by decide +kernel

theorem weight_bounds {p : ℕ} (el : eligible p) :
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  by_cases h : 200<p
  · rw [weight_large h]
    exact ⟨one_add_le_B (by omega),le_rfl⟩
  · have H := small_weights ⟨p,by omega⟩ el
    exact ⟨H.1,H.2.1⟩

theorem weight_step {c p : ℕ} (cp : c.Prime) (cb : 7 ≤ c) (cm : c%6=1) (cf : c%5≠4)
    (pp : p.Prime) (pb : 7 ≤ p) (pm : p%6=1) (pf : p%5≠4) (div : c∣p+1) :
    (1+1/(c:ℚ))*weight p ≤ weight c := by
  have ec := eligible_of_prime cp cb cm cf
  have ep := eligible_of_prime pp pb pm pf
  have le := two_mul_le cp (by omega) pp (by omega) div
  by_cases bc : 200<c
  · rw [weight_large bc,weight_large (by omega : 200<p)]
    exact B_step (by omega) le
  by_cases bp : 3000<p
  · rw [weight_large (by omega : 200<p)]
    have hab := B_anti (a:=3001) (b:=p) (by norm_num) (by omega)
    have tab := (small_weights ⟨c,by omega⟩ ec).2.2
    change (1+1/(c:ℚ))*(3002/3000) ≤ weight c at tab
    norm_num at hab
    rw [show (3002:ℚ)/3000=1501/1500 by norm_num] at tab
    exact (mul_le_mul_of_nonneg_left hab (by positivity)).trans tab
  obtain ⟨u,hu⟩ := div
  have um : u%6=2 := by
    have eq := congrArg (fun x : ℕ => x%6) hu
    change (p+1)%6 = (c*u)%6 at eq
    rw [Nat.add_mod,Nat.mul_mod,cm,pm] at eq
    simpa using eq.symm
  have huB : u≤429 := by nlinarith [Nat.sub_add_cancel cb, Nat.zero_le (c-7),mul_nonneg (by omega : 0≤c-7) (Nat.zero_le u)]
  let t : Fin 72 := ⟨u/6,by omega⟩
  have et : 6*t.val+2=u := by dsimp [t]; omega
  have pe : (6*t.val+2)*c-1=p := by rw [et,mul_comm,←hu]; omega
  have tab := small_edges ⟨c,by omega⟩ ec t
  dsimp only at tab
  rw [pe] at tab
  exact tab (by omega) ep

end NoFive

/- Uniform estimates for the part of a three-dimensional geometric series
outside a finite box. The statements apply to arbitrary finite sets. -/

namespace NoFive
open Finset

set_option maxHeartbeats 800000 in
theorem geometric_sum {x : ℚ} (hx : 0 ≤ x) (hlt : x < 1) (n : ℕ) :
    ∀ (s : Finset ℕ) (a : ℕ), s.card=n → (∀ i∈s, a ≤ i) → ∑ i∈s, x^i ≤ x^a/(1-x) := by
  induction n with
  | zero =>
    intro s a h _
    rw [Finset.card_eq_zero.mp h]
    simpa using div_nonneg (pow_nonneg hx a) (by linarith : 0 ≤ 1-x)
  | succ n ih =>
    intro s a h ha
    have ne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.min' ne
    have hm := s.min'_mem ne
    have ham : a ≤ m := ha m hm
    have rest := ih (s.erase m) (m+1) (by rw [Finset.card_erase_of_mem hm,h]; rfl) (by
      intro i hi
      have hl : m ≤ i := s.min'_le _ (Finset.mem_of_mem_erase hi)
      have hne := Finset.ne_of_mem_erase hi
      omega)
    rw [←Finset.add_sum_erase _ _ hm]
    calc
      _ ≤ x^m+x^(m+1)/(1-x) := add_le_add le_rfl rest
      _ = x^m/(1-x) := by rw [pow_succ]; field_simp [ne_of_gt (sub_pos.mpr hlt)] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_of_le_one hx hlt.le ham) (by linarith)

theorem prod_bound_by_sum {ι : Type*} (F : Finset ι) (x : ι → ℚ)
    (hx : ∀ i∈F, 0≤x i) {C : ℚ} (hC : ∑ i∈F,x i ≤ C) (hlt : C<1) :
    ∏ i∈F,(1+x i) ≤ 1/(1-C) := by
  classical
  have main : ∀ G : Finset ι, G ⊆ F → (1-∑ i∈G,x i)*(∏ i∈G,(1+x i)) ≤ 1 := by
    intro G
    induction G using Finset.induction_on with
    | empty => simp
    | @insert t G ht ih =>
      intro hg
      have g : G ⊆ F := (Finset.subset_insert _ _).trans hg
      have v := hx t (hg (Finset.mem_insert_self ..))
      have s : 0≤ ∑ i∈G,x i := Finset.sum_nonneg fun i hi => hx i (g hi)
      have pos : 0 ≤ ∏ i∈G,(1+x i) := Finset.prod_nonneg fun i hi => by have := hx i (g hi); linarith
      have step : (1-(x t+∑ i∈G,x i))*(1+x t) ≤ 1-∑ i∈G,x i := by nlinarith [mul_nonneg v s,sq_nonneg (x t)]
      rw [Finset.sum_insert ht,Finset.prod_insert ht,←mul_assoc]
      exact (mul_le_mul_of_nonneg_right step pos).trans (ih g)
  have pos : 0≤∏ i∈F,(1+x i) := Finset.prod_nonneg fun i hi => by have := hx i hi; linarith
  apply (le_div_iff₀ (by linarith : 0<1-C)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith) pos).trans (main F (Finset.Subset.refl F))

end NoFive

/- The analytic cutoff for the largest of three repeated odd primes. -/

namespace NoFiveThirdTail
open Finset

theorem product_of_projection_sums {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (α×β)) (u : α→ℚ) (v : β→ℚ)
    (hu : ∀ a, 0≤u a) (hv : ∀ b, 0≤v b) :
    ∑ t∈F, u t.1*v t.2 ≤
      (∑ a∈F.image Prod.fst,u a)*(∑ b∈F.image Prod.snd,v b) := by
  have sub : F ⊆ F.image Prod.fst ×ˢ F.image Prod.snd :=
    fun t ht => mem_product.mpr ⟨mem_image_of_mem _ ht,mem_image_of_mem _ ht⟩
  calc
    _ ≤ ∑ t∈F.image Prod.fst ×ˢ F.image Prod.snd, u t.1*v t.2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => mul_nonneg (hu _) (hv _))
    _ = _ := by rw [Finset.sum_mul_sum,Finset.sum_product]

end NoFiveThirdTail

/- Simple prime factors and roots of their divisibility paths. -/

namespace NoFiveArbitrary
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_child path_bound kernel_balance two_dvd_of_isUnitaryPerfect two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

theorem forest {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (squares : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (nf : ¬5∣n) (simple : ∀ q ∈ n.primeFactors, q≠2 → n.factorization q=1 → q%3≠2)
    (allowed : ℕ → Prop)
    (allowed_of : ∀ p∈n.primeFactors, p≠2 → p≠3 → p∉S → allowed p)
    (w : ℕ→ℚ)
    (start : ∀ p : ℕ, p.Prime → 7≤p → p%6=1 → p%5≠4 → allowed p → 1+1/(p:ℚ)≤w p)
    (step : ∀ c p : ℕ, c.Prime → 7≤c → c%6=1 → c%5≠4 →
      p.Prime → 7≤p → p%6=1 → p%5≠4 → c∣p+1 → allowed c → allowed p → (1+1/(c:ℚ))*w p≤w c) :
    ∃ L : Finset ℕ, L ⊆ (n.primeFactors.erase 2).filter (fun p => p∉insert 3 S) ∧ (∀ p∈L, p.Prime ∧ 7≤p ∧ p%6=1 ∧ p%5≠4 ∧ p∉S ∧ allowed p ∧
        ∀ q, q.Prime → q∣p+1 → q=2 ∨ q∈S) ∧
      (∏ p∈(n.primeFactors.erase 2).filter (fun p => p ∉ (insert 3 S)), (1+1/(p:ℚ))) ≤
        ∏ p∈L,w p := by
  classical
  let N : Finset ℕ := insert 3 S
  let P := (n.primeFactors.erase 2).filter fun p => p∉N
  have simp_exp : ∀ q∈n.primeFactors, q≠2 → q∉N → n.factorization q=1 := by
    intro q hq hq2 hout
    have pos := fact_pos hq
    by_contra he
    have pp := Nat.prime_of_mem_primeFactors hq
    have mem := (squares q).mpr ⟨pp,hq2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    exact hout (Finset.mem_insert_of_mem mem)
  have hP (p) (hp : p∈P) : p.Prime ∧ 7≤p ∧ p%6=1 ∧ p%5≠4 ∧ p∉S := by
    obtain ⟨he,ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2,hm⟩ := Finset.mem_erase.mp he
    have ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp hm
    have pe := simp_exp p hm h2 ho
    have pm := simple p hm h2 pe
    have h3 : p≠3 := by intro h; subst p; exact ho (by simp [N])
    have hmod : p%3≠0 := by
      intro heq
      exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero heq)).symm
    have oddp := Nat.odd_iff.mp (pp.odd_of_ne_two h2)
    have pbig := pp.two_le
    have pf : p%5≠4 := by
      intro m
      apply nf
      apply Erdos1052H2R3.factor_dvd_n (d:=1) hn pp pn (by decide : Nat.Prime 5) (by decide)
      · simp [pe]
      · rw [pow_one,Nat.dvd_iff_mod_eq_zero]; omega
    exact ⟨pp,by omega,by omega,pf,fun h => ho (Finset.mem_insert_of_mem h)⟩
  have ap {p : ℕ} (hp : p∈P) : allowed p := by
    obtain ⟨he,ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨ntwo,hm⟩ := Finset.mem_erase.mp he
    exact allowed_of p hm ntwo (fun h => ho (by simp [N,h])) (fun h => ho (Finset.mem_insert_of_mem h))
  have E := kernel_balance hn (two_dvd_of_isUnitaryPerfect hn) simp_exp
  have hprime : ∀ p∈P, p.Prime ∧ p≠2 := fun p hp => ⟨(hP p hp).1,by have := (hP p hp).2.1; omega⟩
  have base : ∀ c : ℕ, c.Prime →
      c ∣ (∏ v∈(n.primeFactors.erase 2).filter (fun v => v∈N), v^n.factorization v) → c∈N := by
    intro c hc hd
    obtain ⟨v,hv,hcv⟩ := (hc.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hv',hvn⟩ := Finset.mem_filter.mp hv
    have vp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hv')
    have eq := (Nat.prime_dvd_prime_iff_eq hc vp).mp (hc.dvd_of_dvd_pow hcv)
    exact eq.symm ▸ hvn
  have hf := facts hprime base E
  obtain ⟨g,hg⟩ := exists_child N
  let L := P.filter fun q => g q∉P
  have ge {p} (hp:p∈P) (hn1:g p≠1) : g p∈P := by
    obtain ⟨hgp,hg2,hgN⟩ := (hg p).2.2.1 hn1
    exact hf.1 _ hgp hg2 hgN p hp (hg p).1
  have pbound := path_bound g w _ P rfl (fun p hp => by have := (hP p hp).2.1; omega) (by
    intro p hp hp'
    have cp := (hP _ hp').1
    have pp := (hP _ hp).1
    have le := two_mul_le cp (hprime _ hp').2 pp (hprime _ hp).2 (hg p).1
    have := cp.two_le
    omega) (by
    intro p hp q hq hgP eq
    have cprime := (hP _ hgP).1
    have hn1 := cprime.ne_one
    obtain ⟨_,h2,hN⟩ := (hg p).2.2.1 hn1
    exact hf.2.2.1 _ cprime h2 hN p hp q hq (hg p).1 (eq.symm ▸ (hg q).1)) (by
    intro p hp
    obtain ⟨pp,big,modd,modf,_⟩ := hP p hp
    exact start p pp big modd modf (ap hp)) (by
    intro p hp hgp
    obtain ⟨cp,cb,cm,cf,_⟩ := hP _ hgp
    obtain ⟨pp,pb,pm,pf,_⟩ := hP _ hp
    exact step _ p cp cb cm cf pp pb pm pf (hg p).1 (ap hgp) (ap hp))
  refine ⟨L,Finset.filter_subset _ _,?_,pbound⟩
  intro p hp
  obtain ⟨hpP,hnot⟩ := Finset.mem_filter.mp hp
  obtain ⟨pp,big,modd,modf,outsideS⟩ := hP p hpP
  have hg1 : g p=1 := by by_contra he; exact hnot (ge hpP he)
  refine ⟨pp,big,modd,modf,outsideS,ap hpP,?_⟩
  intro d dp dvd
  by_cases d2 : d=2
  · exact Or.inl d2
  · have H := (hg p).2.1 hg1 d dp d2 dvd
    have hd3 : d≠3 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd dvd; omega
    simpa [N,hd3,d2] using H

end NoFiveArbitrary

/- Unitary abundance and shared root-shift budgets for any repeated-prime set. -/

namespace NoFiveArbitrary
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos)

theorem general_abundance {n b : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (hb : 1≤b) (ha : b≤padicValNat 2 n)
    (squares : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (E : ℕ → ℕ) (hE : ∀ q∈S,E q≤n.factorization q) :
    2 ≤ (1+(1:ℚ)/2^b)*(4/3)*(∏ q∈S,(1+1/(q:ℚ)^E q))*
      ∏ p∈(n.primeFactors.erase 2).filter (fun p => p∉insert 3 S), (1+1/(p:ℚ)) := by
  classical
  let a := padicValNat 2 n
  let T := (n.primeFactors.erase 2).erase 3
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S)
  let f := fun p : ℕ => (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p
  have st : S⊆T := by
    intro q hq
    obtain ⟨qp,ntwo,dd⟩ := (squares q).mp hq
    have n3 : q≠3 := by
      rintro rfl
      have := (qp.pow_dvd_iff_le_factorization hn.2.ne').mp dd
      omega
    exact mem_erase.mpr ⟨n3,mem_erase.mpr ⟨ntwo,Nat.mem_primeFactors.mpr
      ⟨qp,dvd_trans (dvd_pow_self q (by decide : 2≠0)) dd,hn.2.ne'⟩⟩⟩
  have fs : T.filter (fun q => q∈S)=S := by ext q; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => st h)
  have fp : T.filter (fun q => q∉S)=P := by ext q; simp [T,P,and_left_comm,and_assoc,and_comm]
  have ff {q : ℕ} (qp : 1<q) : f q=1+1/(q:ℚ)^n.factorization q := by
    have pq : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
    dsimp [f]
    field_simp <;> ring
  have same {p} (hp : p∈P) : f p=1+1/(p:ℚ) := by
    obtain ⟨he,hout⟩ := mem_filter.mp hp
    obtain ⟨h2,hm⟩ := mem_erase.mp he
    have pp := Nat.prime_of_mem_primeFactors hm
    have e : n.factorization p=1 := by
      have pos := fact_pos hm
      by_contra hh
      exact hout (mem_insert_of_mem ((squares p).mpr
        ⟨pp,h2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩))
    rw [ff pp.one_lt,e,pow_one]
  have sb {q} (hq : q∈S) : f q≤1+1/(q:ℚ)^E q := by
    have qp := ((squares q).mp hq).1
    have g : (1:ℚ) ≤ q := by exact_mod_cast qp.one_lt.le
    rw [ff qp.one_lt]
    gcongr
    exact hE q hq
  have split := Finset.prod_filter_mul_prod_filter_not T (fun q => q∈S) f
  rw [fs,fp,Finset.prod_congr (s₂:=P) rfl (fun p hp => same hp)] at split
  have exactProd : 2 = (1+(1:ℚ)/2^a)*(4/3)*(∏ p∈T,f p) := by
    change 2 = (1+(1:ℚ)/2^a)*(4/3)*(∏ p∈(n.primeFactors.erase 2).erase 3,
      ((1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p))
    rw [Erdos1052H2R3.weight_R_eq hn h3]
    change 2 = (1+(1:ℚ)/2^a)*(4/3)*(3*2^(a-1)/(1+2^a))
    have aa : a=(a-1)+1 := by dsimp [a]; omega
    have pwr : (2:ℚ)^a = 2*(2:ℚ)^(a-1) := by nth_rw 1 [aa]; rw [pow_succ,mul_comm]
    rw [pwr]
    have pos : (0:ℚ)<2^(a-1) := by positivity
    field_simp <;> ring
  have bin : 1+(1:ℚ)/2^a ≤ 1+1/2^b := by have ba : b≤a := ha; gcongr <;> norm_num
  have rp : (∏ p∈S,f p)≤∏ p∈S,(1+1/(p:ℚ)^E p) :=
    prod_le_prod (fun _ _ => by dsimp [f]; positivity) (fun _ h => sb h)
  have pp : 0≤∏ p∈P,(1+1/(p:ℚ)) := prod_nonneg fun _ _ => by positivity
  have rr : 0≤∏ p∈S,f p := prod_nonneg fun _ _ => by dsimp [f]; positivity
  calc
    2 = _ := exactProd
    _ = (1+(1:ℚ)/2^a)*(4/3)*(∏ p∈S,f p)*(∏ p∈P,(1+1/(p:ℚ))) := by rw [←split]; ring
    _ ≤ _ := by gcongr

theorem root_budget {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (rp : r.Prime) (r2 : r≠2)
    (L : Finset ℕ) (sub : L⊆n.primeFactors) (simple : ∀ p∈L,n.factorization p=1) :
    ∑ p∈L,(p+1).factorization r ≤ n.factorization r := by
  have eq := congrArg (fun x : ℕ => x.factorization r) (prod_eq_two_mul hn)
  change (∏ p∈n.primeFactors, (1+p^n.factorization p)).factorization r=(2*n).factorization r at eq
  have nr2 : ¬r∣2 := fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nr2,zero_add] at eq
  calc
    _ = ∑ p∈L,(1+p^n.factorization p).factorization r := by
      apply sum_congr rfl
      intro p hp
      rw [simple p hp,pow_one,add_comm]
    _ ≤ ∑ p∈n.primeFactors,(1+p^n.factorization p).factorization r :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    _ = _ := eq

end NoFiveArbitrary

/- No three-repeat unitary perfect number in the odd, no-five branch
can have a repeated prime greater than 401. -/

namespace NoFiveThirdActual
open Finset
open NoFive

theorem four_form {p r z t : ℕ} (hp : Odd p) (hr : 7≤r) (hz : r<z) (ht : z<t)
    (h : ∀ d : ℕ, d.Prime → d∣p+1 → d=2 ∨ d∈({r,z,t}:Finset ℕ)) :
    ∃ i j k l : ℕ, p+1=2^(i+1)*r^j*z^k*t^l := by
  classical
  let s : Finset ℕ := {2,r,z,t}
  let f := (p+1).factorization
  have h0 : p+1≠0 := by omega
  have sub : (p+1).primeFactors⊆s := by
    intro d hd
    obtain ⟨dp,dd,_⟩ := Nat.mem_primeFactors.mp hd
    simpa [s] using h d dp dd
  have eq : (∏ q∈(p+1).primeFactors,q^f q)=∏ q∈s,q^f q := by
    apply Finset.prod_subset sub
    intro q _ hnq
    have zero : f q=0 := by
      by_contra hh
      exact hnq (by rw [←Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hh)
    simp [zero]
  have hd : 2∣p+1 := by obtain ⟨v,hv⟩ := hp; exact ⟨v+1,by omega⟩
  have pos : 1≤f 2 := (Nat.prime_two.pow_dvd_iff_le_factorization h0).mp (by simpa using hd)
  refine ⟨f 2-1,f r,f z,f t,?_⟩
  rw [Nat.sub_add_cancel pos]
  have h2r : (2:ℕ)≠r := by omega
  have h2z : (2:ℕ)≠z := by omega
  have h2t : (2:ℕ)≠t := by omega
  have rt := (hz.trans ht).ne
  simpa [s,h2r,h2z,h2t,hz.ne,ht.ne,rt,mul_assoc] using (Nat.prod_primeFactors_pow_factorization h0).trans eq

end NoFiveThirdActual

/- Finite product certificate with a geometric remainder. Each cell of U
can be chosen independently. A lower bound for a prime slot may be shared
by several consecutive primes. -/

namespace NoFiveGrid
open Finset

def cell (r z t : ℕ) (v : (ℕ×ℕ)×(ℕ×ℕ)) : ℕ :=
  2^(v.1.1+1)*r^v.1.2*z^v.2.1*t^v.2.2

def mass (r z t : ℕ) : ℚ :=
  ((r:ℚ)/(r-1))*((z:ℚ)/(z-1))*((t:ℚ)/(t-1))

theorem pair_sum (F : Finset (ℕ×ℕ)) {x y : ℚ} (xp : 0≤x) (xl : x<1) (yp : 0≤y) (yl : y<1) :
    ∑ a∈F, x^a.1*y^a.2 ≤ (1/(1-x))*(1/(1-y)) := by
  have hx := NoFive.geometric_sum xp xl (F.image Prod.fst).card (F.image Prod.fst) 0 rfl (fun _ _ => Nat.zero_le _)
  have hy := NoFive.geometric_sum yp yl (F.image Prod.snd).card (F.image Prod.snd) 0 rfl (fun _ _ => Nat.zero_le _)
  simp only [pow_zero] at hx hy
  have h := NoFiveThirdTail.product_of_projection_sums F (fun i => x^i) (fun i => y^i)
    (fun _ => pow_nonneg xp _) (fun _ => pow_nonneg yp _)
  exact h.trans (mul_le_mul hx hy (sum_nonneg fun _ _ => pow_nonneg yp _) (by positivity))

theorem total (F : Finset ((ℕ×ℕ)×(ℕ×ℕ))) {r z t : ℕ} (hr : 2≤r) (hz : 2≤z) (ht : 2≤t) :
    ∑ v∈F, (1:ℚ)/(cell r z t v) ≤ mass r z t := by
  have pr : (1:ℚ)<r := by exact_mod_cast hr
  have pz : (1:ℚ)<z := by exact_mod_cast hz
  have pt : (1:ℚ)<t := by exact_mod_cast ht
  let f := fun v : ℕ×ℕ => (1/2:ℚ)^v.1*(1/(r:ℚ))^v.2
  let g := fun v : ℕ×ℕ => (1/(z:ℚ))^v.1*(1/(t:ℚ))^v.2
  have b := NoFiveThirdTail.product_of_projection_sums F f g
    (fun _ => by dsimp [f]; positivity) (fun _ => by dsimp [g]; positivity)
  have ab := pair_sum (F.image Prod.fst) (x:=1/2) (y:=1/r) (by norm_num) (by norm_num)
    (by positivity) ((div_lt_one (by positivity)).mpr pr)
  have cd := pair_sum (F.image Prod.snd) (x:=1/z) (y:=1/t) (by positivity) ((div_lt_one (by positivity)).mpr pz)
    (by positivity) ((div_lt_one (by positivity)).mpr pt)
  have abpos : (0:ℚ)≤(1/(1-1/2))*(1/(1-1/(r:ℚ))) := by
    apply mul_nonneg (by norm_num)
    apply div_nonneg zero_le_one
    exact sub_nonneg.mpr ((div_lt_one (by positivity)).mpr pr).le
  have both := b.trans (mul_le_mul ab cd (sum_nonneg fun _ _ => by dsimp [g]; positivity) abpos)
  have eq (v) : (1:ℚ)/cell r z t v = (1/2)*(f v.1*g v.2) := by
    simp only [cell,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,f,g,div_pow,one_pow]
    ring
  simp_rw [eq]
  rw [←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left both (by norm_num : (0:ℚ)≤1/2)).trans
  unfold mass
  have ident {q : ℚ} (hq : 1<q) : 1/(1-1/q)=q/(q-1) := by
    field_simp [ne_of_gt (by linarith : 0<q),ne_of_gt (by linarith : 0<q-1)]
  rw [ident pr,ident pz,ident pt]
  ring_nf
  exact le_rfl

/-- An arbitrary finite set U records the cells whose contributions are
known. For every finite set of occupied cells, its remaining product is
bounded using the unused reciprocal mass. -/
theorem grid_bound {α : Type*} [DecidableEq α] (T U : Finset α)
    (w cap cost : α → ℚ) (totalCost : ℚ)
    (total_le : ∀ F : Finset α, ∑ v∈F,cost v ≤ totalCost)
    (nonneg : ∀ v∈T,1≤w v) (cap_lo : ∀ v∈U,1≤cap v)
    (inside : ∀ v∈T,v∈U → w v≤cap v)
    (outside : ∀ v∈T,v∉U → w v-1≤4*cost v)
    (small : 4*(totalCost-∑ v∈U,cost v)<1) :
    ∏ v∈T,w v ≤ (∏ v∈U,cap v)/(1-4*(totalCost-∑ v∈U,cost v)) := by
  classical
  let A := T.filter fun v => v∈U
  let B := T.filter fun v => v∉U
  have sub (v) (h : v∈A) := (mem_filter.mp h).2
  have i1 : (∏ v∈A,w v)≤∏ v∈U,cap v := by
    apply (prod_le_prod (s:=A) (fun v hv => zero_le_one.trans (nonneg v (mem_filter.mp hv).1))
      (fun v hv => inside v (mem_filter.mp hv).1 (sub v hv))).trans
    exact prod_le_prod_of_subset_of_one_le sub (fun v hv => zero_le_one.trans (cap_lo v (sub v hv))) (fun v hv _ => cap_lo v hv)
  have dis : Disjoint B U := disjoint_left.mpr (fun _ h e => (mem_filter.mp h).2 e)
  have costs := total_le (B∪U)
  rw [sum_union dis] at costs
  have mx : ∑ v∈B,(w v-1) ≤ 4*(totalCost-∑ v∈U,cost v) := by
    have h := sum_le_sum (s:=B) (fun v hv => outside v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
    rw [←mul_sum] at h
    linarith
  have i2 := NoFive.prod_bound_by_sum B (fun v => w v-1)
    (fun v hv => sub_nonneg.mpr (nonneg v (mem_filter.mp hv).1)) mx small
  simp only [add_sub_cancel] at i2
  rw [←prod_filter_mul_prod_filter_not T (fun v => v∈U) w]
  change (∏ v∈A,w v)*(∏ v∈B,w v)≤_
  simpa only [mul_one_div] using mul_le_mul i1 i2
    (prod_nonneg fun v hv => zero_le_one.trans (nonneg v (mem_filter.mp hv).1))
    (prod_nonneg fun v hv => zero_le_one.trans (cap_lo v hv))

end NoFiveGrid

/- Computational cells for three sorted repeated primes, with the first k slots fixed. -/

namespace NoFiveGrid
open Finset
abbrev Index := (ℕ×ℕ)×(ℕ×ℕ)

def exps (a K m : ℕ) : List ℕ :=
  (List.range (K.log2+1)).takeWhile fun i => decide (m*a^i≤K)

def cells (r z t K : ℕ) : Finset Index :=
  ((exps 2 K 2).flatMap fun i =>
    let b := 2^(i+1)
    (exps r K b).flatMap fun j =>
      let c := b*r^j
      (exps z K c).flatMap fun k =>
        (exps t K (c*z^k)).map fun h => ((i,j),(k,h))).toFinset

def floating (k : ℕ) (v : Index) : Prop :=
  (k<1 ∧ v.1.2≠0) ∨ (k<2 ∧ v.2.1≠0) ∨ (k<3 ∧ v.2.2≠0)

instance (k : ℕ) (v : Index) : Decidable (floating k v) := by unfold floating; infer_instance

def slotCap (R Z T k : ℕ) (v : Index) : ℚ :=
  let m := cell R Z T v
  let p := m-1
  if floating k v then max 1 (if 4 ≤ m then (m:ℚ)/(m-2) else 10)
  else if NoFive.eligible p ∧ (1≤k → p≠R) ∧ (2≤k → p≠Z) ∧ (3≤k → p≠T)
       then max 1 (NoFive.weight p) else 1

def delta (R Z T : ℕ) (U : Finset Index) : ℚ :=
  4*(mass R Z T - ∑ v∈U, (1:ℚ)/cell R Z T v)

def leading (R Z T : ℕ) : ℚ :=
  (1+(1:ℚ)/2^23)*(4/3)*(1+1/(R:ℚ)^2)*(1+1/(Z:ℚ)^2)*(1+1/(T:ℚ)^2)

def checked (R Z T k K : ℕ) : Bool :=
  let U := cells R Z T K
  let d := delta R Z T U
  decide (d<1 ∧ leading R Z T*(∏ v∈U,slotCap R Z T k v)<2*(1-d))

end NoFiveGrid

/- Lift a finite certificate for interval endpoints to any three primes in it. -/

namespace NoFiveGrid
open Finset
open NoFive (weight eligible weight_bounds eligible_of_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)

structure Covers (R Z T k r z t : ℕ) : Prop where
  baseR : 7≤R
  baseZ : 7≤Z
  baseT : 7≤T
  lowR : R≤r
  lowZ : Z≤z
  lowT : T≤t
  eqR : 1≤k → r=R
  eqZ : 2≤k → z=Z
  eqT : 3≤k → t=T

theorem lower_cell {R Z T k r z t : ℕ} (h : Covers R Z T k r z t) (v : Index) :
    cell R Z T v ≤ cell r z t v := by
  unfold cell
  gcongr <;> first | exact h.lowR | exact h.lowZ | exact h.lowT

theorem slot_ge_one (R Z T k : ℕ) (v : Index) : 1 ≤ slotCap R Z T k v := by
  simp only [slotCap]
  split <;> first | exact le_max_left .. | split <;> first | exact le_max_left .. | exact le_rfl

theorem fixed_cell {R Z T k r z t : ℕ} (h : Covers R Z T k r z t) (v : Index)
    (nf : ¬floating k v) : cell r z t v = cell R Z T v := by
  unfold floating at nf
  have eqp {u V e b : ℕ} (fix : b≤k → u=V) (flat : k<b → e=0) : u^e=V^e := by
    by_cases hb : b≤k
    · rw [fix hb]
    · simp [flat (by omega)]
  unfold cell
  rw [eqp h.eqR (by omega : k<1 → v.1.2=0),eqp h.eqZ (by omega : k<2 → v.2.1=0),
    eqp h.eqT (by omega : k<3 → v.2.2=0)]

theorem cap_sound {R Z T k r z t p : ℕ} (h : Covers R Z T k r z t) (v : Index)
    (el : eligible p) (pb : 7≤p) (pr : p≠r) (pz : p≠z) (pt : p≠t)
    (form : p+1=cell r z t v) : weight p ≤ slotCap R Z T k v := by
  let m := cell R Z T v
  have le : m≤p+1 := (lower_cell h v).trans_eq form.symm
  simp only [slotCap]
  split
  next fl =>
    apply le_trans _ (le_max_right ..)
    change weight p ≤ if 4 ≤ m then (m:ℚ)/(m-2) else 10
    split
    next big =>
      have anti := B_anti (a:=m-1) (b:=p) (by omega) (by omega)
      apply (weight_bounds el).2.trans (anti.trans ?_)
      rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
      apply le_of_eq
      congr 1 <;> ring
    next =>
      apply (weight_bounds el).2.trans
      have pq : (7:ℚ)≤p := by exact_mod_cast pb
      apply (div_le_iff₀ (by linarith)).mpr
      linarith
  next nf =>
    have e := fixed_cell h v nf
    have eqp : cell R Z T v-1=p := by omega
    rw [eqp,if_pos ⟨el,fun hk eq => pr (eq.trans (h.eqR hk).symm),
      fun hk eq => pz (eq.trans (h.eqZ hk).symm),fun hk eq => pt (eq.trans (h.eqT hk).symm)⟩]
    exact le_max_right .. 

theorem root_tail {R Z T k r z t p : ℕ} (h : Covers R Z T k r z t) (v : Index)
    (ep : eligible p) (pb : 7≤p) (form : p+1=cell r z t v) :
    weight p - 1 ≤ 4*((1:ℚ)/cell R Z T v) := by
  have pq : (7:ℚ)≤p := by exact_mod_cast pb
  have lo : 0<cell R Z T v := by
    have := h.baseR; have := h.baseZ; have := h.baseT
    unfold cell
    positivity
  have le := (lower_cell h v).trans_eq form.symm
  have lq : (cell R Z T v:ℚ)≤p+1 := by exact_mod_cast le
  have b : ((p:ℚ)+1)/((p:ℚ)-1) ≤ 1+4/((p:ℚ)+1) := by
    field_simp [(show (0:ℚ)<p-1 by linarith),(show (0:ℚ)<p+1 by linarith)]
    nlinarith
  have g : 4/((p:ℚ)+1) ≤ 4/(cell R Z T v:ℚ) := by gcongr
  rw [mul_one_div]
  linarith [(weight_bounds ep).2]

theorem interval_product {R Z T k K r z t : ℕ} (h : Covers R Z T k r z t)
    (ok : checked R Z T k K) (L : Finset ℕ)
    (roots : ∀ p∈L, eligible p ∧ 7≤p ∧ p≠r ∧ p≠z ∧ p≠t ∧ ∃ v : Index,p+1=cell r z t v) :
    leading r z t*(∏ p∈L,weight p)<2 := by
  classical
  let U := cells R Z T K
  let d := delta R Z T U
  have checked' : d<1 ∧ leading R Z T*(∏ v∈U,slotCap R Z T k v)<2*(1-d) := by
    simpa only [checked,U,d,decide_eq_true_eq] using ok
  have ex : ∀ p, ∃ v : Index,p∈L → p+1=cell r z t v := by
    intro p
    by_cases hp : p∈L
    · obtain ⟨v,f⟩ := (roots p hp).2.2.2.2.2
      exact ⟨v,fun _ => f⟩
    · exact ⟨((0,0),(0,0)),fun h => (hp h).elim⟩
  choose g form using ex
  let F := L.image g
  let w := fun v => weight (cell r z t v-1)
  have eqp {p} (hp:p∈L) : cell r z t (g p)-1=p := by have := form p hp; omega
  have bij : (∏ v∈F,w v)=(∏ p∈L,weight p) := by
    dsimp only [F]
    rw [prod_image (by
      intro p hp q hq eq
      have f := form p hp
      rw [eq,←form q hq] at f
      omega)]
    exact prod_congr rfl (fun p hp => by simp [w,eqp hp])
  have hr := h.baseR
  have hz := h.baseZ
  have ht := h.baseT
  have lr := h.lowR
  have lz := h.lowZ
  have lt := h.lowT
  have cap := grid_bound F U w (slotCap R Z T k) (fun v => (1:ℚ)/cell R Z T v) (mass R Z T)
    (fun A => total A (by omega) (by omega) (by omega))
    (by intro v hv; obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
        simp only [w,eqp hp]
        exact (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/p)).trans (weight_bounds (roots p hp).1).1)
    (fun v _ => slot_ge_one R Z T k v)
    (by intro v hv _; obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
        obtain ⟨el,pb,pr,pz,pt,_⟩ := roots p hp
        simpa only [w,eqp hp] using cap_sound h (g p) el pb pr pz pt (form p hp))
    (by intro v hv _; obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
        simpa only [w,eqp hp] using root_tail h (g p) (roots p hp).1 (roots p hp).2.1 (form p hp))
    checked'.1
  rw [bij] at cap
  change _ ≤ (∏ v∈U,slotCap R Z T k v)/(1-d) at cap
  have lead : leading r z t≤leading R Z T := by
    have rq : (R:ℚ)≤r := by exact_mod_cast lr
    have zq : (Z:ℚ)≤z := by exact_mod_cast lz
    have tq : (T:ℚ)≤t := by exact_mod_cast lt
    unfold leading
    gcongr
  have lp : 0≤∏ p∈L,weight p := prod_nonneg fun p hp =>
    le_trans (by positivity : 0≤1+1/(p:ℚ)) (weight_bounds (roots p hp).1).1
  have b := mul_le_mul lead cap lp (by unfold leading; positivity)
  apply lt_of_le_of_lt b
  rw [←mul_div_assoc]
  exact (div_lt_iff₀ (by linarith [checked'.1])).mpr checked'.2

end NoFiveGrid

/- Root system and abundance certificate for a putative triple. -/

namespace NoFiveGrid
open Finset
open NoFive (weight eligible_of_prime weight_step weight_bounds)

def feasible (r z t : ℕ) : Prop :=
  ∃ L : Finset ℕ, (2≤leading r z t*(∏ p∈L,weight p)) ∧
    ∀ p∈L, NoFive.eligible p ∧ 7≤p ∧ p≠r ∧ p≠z ∧ p≠t ∧ ∃ v : Index,p+1=cell r z t v

theorem feasible_of_perfect {n r z t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (nf : ¬5∣n) (odd : padicValNat 2 n%2=1)
    (hr : 7≤r) (hz : r<z) (ht : z<t)
    (squares : ∀ q, q∈({r,z,t}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n) : feasible r z t := by
  classical
  let S : Finset ℕ := {r,z,t}
  have hs : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n := squares
  have ro := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_odd hn hs h3 odd
  have hc : 2≤S.card := by simp [S,hz.ne,ht.ne,(hz.trans ht).ne]
  have ha := Erdos1052H2R3.a_ge_23_of_not_five hn hs hc h3 odd ro.1 ro.2.1 nf
  have low := NoFiveArbitrary.general_abundance (b:=23) hn h3 (by decide) ha hs (fun _ => 2)
    (fun q hq => by
      obtain ⟨pr,_,dd⟩ := (hs q).mp hq
      exact (pr.pow_dvd_iff_le_factorization hn.2.ne').mp dd)
  obtain ⟨L,_,roots,forestBound⟩ := NoFiveArbitrary.forest hn hs nf ro.2.1 (fun _ => True)
    (fun _ _ _ _ _ => trivial) weight (fun _ hp h7 h6 h5 _ => (weight_bounds (eligible_of_prime hp h7 h6 h5)).1)
    (fun _ _ cp cb cm cf pp pb pm pf div _ _ => weight_step cp cb cm cf pp pb pm pf div)
  have large := low.trans (mul_le_mul_of_nonneg_left forestBound (by positivity))
  refine ⟨L,?_,?_⟩
  · simpa only [leading,S,Finset.prod_insert (by simp [hz.ne,(hz.trans ht).ne] : r∉({z,t}:Finset ℕ)),
      Finset.prod_insert (by simp [ht.ne] : z∉({t}:Finset ℕ)),Finset.prod_singleton,←mul_assoc] using large
  intro p hp
  obtain ⟨pp,pb,pm,pf,hout,_,sup⟩ := roots p hp
  obtain ⟨i,j,k,h,he⟩ := NoFiveThirdActual.four_form (pp.odd_of_ne_two (by omega)) hr hz ht sup
  exact ⟨eligible_of_prime pp pb pm pf,pb,fun eq => hout (by simp [S,eq]),fun eq => hout (by simp [S,eq]),
    fun eq => hout (by simp [S,eq]),((i,j),(k,h)),he⟩

def candidate (r z t : ℕ) : Prop := r=11 ∧ (z=13 ∨ z=17) ∧ t=19

end NoFiveGrid

/- Exact interval certificates for the finite three-prime sieve. -/

namespace NoFiveGrid

set_option maxRecDepth 16000 in
theorem c0 : checked 7 11 13 3 500 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c1 : checked 7 11 17 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c2 : checked 7 11 19 2 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c3 : checked 7 13 17 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c4 : checked 7 17 19 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c5 : checked 7 19 23 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c6 : checked 7 23 29 1 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c7 : checked 11 13 17 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c8 : checked 11 13 23 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c9 : checked 11 13 29 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c10 : checked 11 13 31 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c11 : checked 11 13 37 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c12 : checked 11 13 41 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c13 : checked 11 13 43 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c14 : checked 11 13 47 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c15 : checked 11 13 53 2 100000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c16 : checked 11 17 23 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c17 : checked 11 17 29 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c18 : checked 11 17 31 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c19 : checked 11 17 37 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c20 : checked 11 17 41 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c21 : checked 11 17 43 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c22 : checked 11 17 47 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c23 : checked 11 17 53 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c24 : checked 11 17 59 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c25 : checked 11 17 61 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c26 : checked 11 17 67 2 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c27 : checked 11 19 23 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c28 : checked 11 19 29 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c29 : checked 11 19 31 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c30 : checked 11 19 37 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c31 : checked 11 19 41 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c32 : checked 11 19 43 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c33 : checked 11 19 47 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c34 : checked 11 19 53 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c35 : checked 11 19 59 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c36 : checked 11 19 61 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c37 : checked 11 19 67 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c38 : checked 11 19 71 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c39 : checked 11 19 73 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c40 : checked 11 19 79 3 100000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c41 : checked 11 19 83 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c42 : checked 11 19 89 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c43 : checked 11 19 97 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c44 : checked 11 19 101 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c45 : checked 11 19 103 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c46 : checked 11 19 107 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c47 : checked 11 19 109 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c48 : checked 11 19 113 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c49 : checked 11 19 127 2 100000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c50 : checked 11 23 29 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c51 : checked 11 23 31 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c52 : checked 11 23 37 2 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c53 : checked 11 29 31 3 500 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c54 : checked 11 29 37 2 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c55 : checked 11 31 37 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c56 : checked 11 37 41 2 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c57 : checked 11 41 43 2 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c58 : checked 11 43 47 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c59 : checked 11 47 53 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c60 : checked 11 53 59 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c61 : checked 11 59 61 1 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c62 : checked 13 17 19 3 100000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c63 : checked 13 17 23 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c64 : checked 13 17 29 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c65 : checked 13 17 31 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c66 : checked 13 17 37 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c67 : checked 13 17 41 2 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c68 : checked 13 19 23 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c69 : checked 13 19 29 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c70 : checked 13 19 31 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c71 : checked 13 19 37 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c72 : checked 13 19 41 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c73 : checked 13 19 43 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c74 : checked 13 19 47 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c75 : checked 13 19 53 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c76 : checked 13 19 59 2 100000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c77 : checked 13 23 29 2 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c78 : checked 13 29 31 2 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c79 : checked 13 31 37 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c80 : checked 13 37 41 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c81 : checked 13 41 43 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c82 : checked 13 43 47 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c83 : checked 13 47 53 1 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c84 : checked 17 19 23 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c85 : checked 17 19 29 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c86 : checked 17 19 31 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c87 : checked 17 19 37 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c88 : checked 17 19 41 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c89 : checked 17 19 43 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c90 : checked 17 19 47 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c91 : checked 17 19 53 3 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c92 : checked 17 19 59 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c93 : checked 17 19 61 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c94 : checked 17 19 67 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c95 : checked 17 19 71 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c96 : checked 17 19 73 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c97 : checked 17 19 79 2 100000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c98 : checked 17 23 29 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c99 : checked 17 23 31 2 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c100 : checked 17 29 31 2 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c101 : checked 17 31 37 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c102 : checked 17 37 41 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c103 : checked 17 41 43 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c104 : checked 17 43 47 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c105 : checked 17 47 53 1 100000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c106 : checked 19 23 29 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c107 : checked 19 23 31 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c108 : checked 19 23 37 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c109 : checked 19 23 41 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c110 : checked 19 23 43 2 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c111 : checked 19 29 31 3 500 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c112 : checked 19 29 37 3 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c113 : checked 19 29 41 2 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c114 : checked 19 31 37 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c115 : checked 19 37 41 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c116 : checked 19 41 43 2 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c117 : checked 19 43 47 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c118 : checked 19 47 53 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c119 : checked 19 53 59 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c120 : checked 19 59 61 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c121 : checked 19 61 67 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c122 : checked 19 67 71 1 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c123 : checked 23 29 31 2 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c124 : checked 23 31 37 2 500 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c125 : checked 23 37 41 1 100000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c126 : checked 29 31 37 2 500 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c127 : checked 29 37 41 1 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c128 : checked 31 37 41 1 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c129 : checked 37 41 43 1 30000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c130 : checked 41 43 47 1 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c131 : checked 43 47 53 1 3000 := by decide +kernel

set_option maxRecDepth 16000 in
theorem c132 : checked 47 53 59 0 30000 := by decide +kernel

end NoFiveGrid

/- Exhaustion of the interval tree for the three-repeat branch. -/

namespace NoFiveGrid

theorem gap_7 {q : ℕ} (pr : q.Prime) (lo : 7<q) : 11≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_11 {q : ℕ} (pr : q.Prime) (lo : 11<q) : 13≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_13 {q : ℕ} (pr : q.Prime) (lo : 13<q) : 17≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_17 {q : ℕ} (pr : q.Prime) (lo : 17<q) : 19≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_19 {q : ℕ} (pr : q.Prime) (lo : 19<q) : 23≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_23 {q : ℕ} (pr : q.Prime) (lo : 23<q) : 29≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_29 {q : ℕ} (pr : q.Prime) (lo : 29<q) : 31≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_31 {q : ℕ} (pr : q.Prime) (lo : 31<q) : 37≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_37 {q : ℕ} (pr : q.Prime) (lo : 37<q) : 41≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_41 {q : ℕ} (pr : q.Prime) (lo : 41<q) : 43≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_43 {q : ℕ} (pr : q.Prime) (lo : 43<q) : 47≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_47 {q : ℕ} (pr : q.Prime) (lo : 47<q) : 53≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_53 {q : ℕ} (pr : q.Prime) (lo : 53<q) : 59≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_59 {q : ℕ} (pr : q.Prime) (lo : 59<q) : 61≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_61 {q : ℕ} (pr : q.Prime) (lo : 61<q) : 67≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_67 {q : ℕ} (pr : q.Prime) (lo : 67<q) : 71≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_71 {q : ℕ} (pr : q.Prime) (lo : 71<q) : 73≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_73 {q : ℕ} (pr : q.Prime) (lo : 73<q) : 79≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_79 {q : ℕ} (pr : q.Prime) (lo : 79<q) : 83≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_83 {q : ℕ} (pr : q.Prime) (lo : 83<q) : 89≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_89 {q : ℕ} (pr : q.Prime) (lo : 89<q) : 97≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_97 {q : ℕ} (pr : q.Prime) (lo : 97<q) : 101≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_101 {q : ℕ} (pr : q.Prime) (lo : 101<q) : 103≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_103 {q : ℕ} (pr : q.Prime) (lo : 103<q) : 107≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_107 {q : ℕ} (pr : q.Prime) (lo : 107<q) : 109≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_109 {q : ℕ} (pr : q.Prime) (lo : 109<q) : 113≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem gap_113 {q : ℕ} (pr : q.Prime) (lo : 113<q) : 127≤q := by
  by_contra! hi
  interval_cases q <;> norm_num at pr

theorem case_7_11_13_17  (hyp : feasible 7 11 13) : candidate 7 11 13 := by
  have h : Covers 7 11 13 3 7 11 13 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c0 L roots)) lb).elim

theorem case_7_11_17_19  (hyp : feasible 7 11 17) : candidate 7 11 17 := by
  have h : Covers 7 11 17 3 7 11 17 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c1 L roots)) lb).elim

theorem case_7_11_19 {t : ℕ} (Pt : Nat.Prime t) (lo : 19≤t) (hyp : feasible 7 11 t) : candidate 7 11 t := by
  have h : Covers 7 11 19 2 7 11 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c2 L roots)) lb).elim

theorem case_7_11_17 {t : ℕ} (Pt : Nat.Prime t) (lo : 17≤t) (hyp : feasible 7 11 t) : candidate 7 11 t := by
  by_cases eq : t=17
  · subst t
    exact case_7_11_17_19 hyp
  · exact case_7_11_19 Pt (gap_17 Pt (by omega)) hyp

theorem case_7_11_13 {t : ℕ} (Pt : Nat.Prime t) (lo : 13≤t) (hyp : feasible 7 11 t) : candidate 7 11 t := by
  by_cases eq : t=13
  · subst t
    exact case_7_11_13_17 hyp
  · exact case_7_11_17 Pt (gap_13 Pt (by omega)) hyp

theorem case_7_13_17 {t : ℕ} (Pt : Nat.Prime t) (lo : 17≤t) (hyp : feasible 7 13 t) : candidate 7 13 t := by
  have h : Covers 7 13 17 2 7 13 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c3 L roots)) lb).elim

theorem case_7_17_19 {t : ℕ} (Pt : Nat.Prime t) (lo : 19≤t) (hyp : feasible 7 17 t) : candidate 7 17 t := by
  have h : Covers 7 17 19 2 7 17 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c4 L roots)) lb).elim

theorem case_7_19_23 {t : ℕ} (Pt : Nat.Prime t) (lo : 23≤t) (hyp : feasible 7 19 t) : candidate 7 19 t := by
  have h : Covers 7 19 23 2 7 19 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c5 L roots)) lb).elim

theorem case_7_23 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 23≤z) (hyp : feasible 7 z t) : candidate 7 z t := by
  have lot := gap_23 Pt (by omega)
  have h : Covers 7 23 29 1 7 z t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c6 L roots)) lb).elim

theorem case_7_19 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 19≤z) (hyp : feasible 7 z t) : candidate 7 z t := by
  by_cases eq : z=19
  · subst z
    exact case_7_19_23 Pt (gap_19 Pt (by omega)) hyp
  · exact case_7_23 Pz Pt ltt (gap_19 Pz (by omega)) hyp

theorem case_7_17 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 17≤z) (hyp : feasible 7 z t) : candidate 7 z t := by
  by_cases eq : z=17
  · subst z
    exact case_7_17_19 Pt (gap_17 Pt (by omega)) hyp
  · exact case_7_19 Pz Pt ltt (gap_17 Pz (by omega)) hyp

theorem case_7_13 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 13≤z) (hyp : feasible 7 z t) : candidate 7 z t := by
  by_cases eq : z=13
  · subst z
    exact case_7_13_17 Pt (gap_13 Pt (by omega)) hyp
  · exact case_7_17 Pz Pt ltt (gap_13 Pz (by omega)) hyp

theorem case_7_11 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 11≤z) (hyp : feasible 7 z t) : candidate 7 z t := by
  by_cases eq : z=11
  · subst z
    exact case_7_11_13 Pt (gap_11 Pt (by omega)) hyp
  · exact case_7_13 Pz Pt ltt (gap_11 Pz (by omega)) hyp

theorem case_11_13_17_19  (hyp : feasible 11 13 17) : candidate 11 13 17 := by
  have h : Covers 11 13 17 3 11 13 17 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c7 L roots)) lb).elim

theorem case_11_13_19_23  (hyp : feasible 11 13 19) : candidate 11 13 19 := by
  unfold candidate
  decide

theorem case_11_13_23_29  (hyp : feasible 11 13 23) : candidate 11 13 23 := by
  have h : Covers 11 13 23 3 11 13 23 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c8 L roots)) lb).elim

theorem case_11_13_29_31  (hyp : feasible 11 13 29) : candidate 11 13 29 := by
  have h : Covers 11 13 29 3 11 13 29 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c9 L roots)) lb).elim

theorem case_11_13_31_37  (hyp : feasible 11 13 31) : candidate 11 13 31 := by
  have h : Covers 11 13 31 3 11 13 31 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c10 L roots)) lb).elim

theorem case_11_13_37_41  (hyp : feasible 11 13 37) : candidate 11 13 37 := by
  have h : Covers 11 13 37 3 11 13 37 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c11 L roots)) lb).elim

theorem case_11_13_41_43  (hyp : feasible 11 13 41) : candidate 11 13 41 := by
  have h : Covers 11 13 41 3 11 13 41 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c12 L roots)) lb).elim

theorem case_11_13_43_47  (hyp : feasible 11 13 43) : candidate 11 13 43 := by
  have h : Covers 11 13 43 3 11 13 43 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c13 L roots)) lb).elim

theorem case_11_13_47_53  (hyp : feasible 11 13 47) : candidate 11 13 47 := by
  have h : Covers 11 13 47 3 11 13 47 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c14 L roots)) lb).elim

theorem case_11_13_53 {t : ℕ} (Pt : Nat.Prime t) (lo : 53≤t) (hyp : feasible 11 13 t) : candidate 11 13 t := by
  have h : Covers 11 13 53 2 11 13 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c15 L roots)) lb).elim

theorem case_11_13_47 {t : ℕ} (Pt : Nat.Prime t) (lo : 47≤t) (hyp : feasible 11 13 t) : candidate 11 13 t := by
  by_cases eq : t=47
  · subst t
    exact case_11_13_47_53 hyp
  · exact case_11_13_53 Pt (gap_47 Pt (by omega)) hyp

theorem case_11_13_43 {t : ℕ} (Pt : Nat.Prime t) (lo : 43≤t) (hyp : feasible 11 13 t) : candidate 11 13 t := by
  by_cases eq : t=43
  · subst t
    exact case_11_13_43_47 hyp
  · exact case_11_13_47 Pt (gap_43 Pt (by omega)) hyp

theorem case_11_13_41 {t : ℕ} (Pt : Nat.Prime t) (lo : 41≤t) (hyp : feasible 11 13 t) : candidate 11 13 t := by
  by_cases eq : t=41
  · subst t
    exact case_11_13_41_43 hyp
  · exact case_11_13_43 Pt (gap_41 Pt (by omega)) hyp

theorem case_11_13_37 {t : ℕ} (Pt : Nat.Prime t) (lo : 37≤t) (hyp : feasible 11 13 t) : candidate 11 13 t := by
  by_cases eq : t=37
  · subst t
    exact case_11_13_37_41 hyp
  · exact case_11_13_41 Pt (gap_37 Pt (by omega)) hyp

theorem case_11_13_31 {t : ℕ} (Pt : Nat.Prime t) (lo : 31≤t) (hyp : feasible 11 13 t) : candidate 11 13 t := by
  by_cases eq : t=31
  · subst t
    exact case_11_13_31_37 hyp
  · exact case_11_13_37 Pt (gap_31 Pt (by omega)) hyp

theorem case_11_13_29 {t : ℕ} (Pt : Nat.Prime t) (lo : 29≤t) (hyp : feasible 11 13 t) : candidate 11 13 t := by
  by_cases eq : t=29
  · subst t
    exact case_11_13_29_31 hyp
  · exact case_11_13_31 Pt (gap_29 Pt (by omega)) hyp

theorem case_11_13_23 {t : ℕ} (Pt : Nat.Prime t) (lo : 23≤t) (hyp : feasible 11 13 t) : candidate 11 13 t := by
  by_cases eq : t=23
  · subst t
    exact case_11_13_23_29 hyp
  · exact case_11_13_29 Pt (gap_23 Pt (by omega)) hyp

theorem case_11_13_19 {t : ℕ} (Pt : Nat.Prime t) (lo : 19≤t) (hyp : feasible 11 13 t) : candidate 11 13 t := by
  by_cases eq : t=19
  · subst t
    exact case_11_13_19_23 hyp
  · exact case_11_13_23 Pt (gap_19 Pt (by omega)) hyp

theorem case_11_13_17 {t : ℕ} (Pt : Nat.Prime t) (lo : 17≤t) (hyp : feasible 11 13 t) : candidate 11 13 t := by
  by_cases eq : t=17
  · subst t
    exact case_11_13_17_19 hyp
  · exact case_11_13_19 Pt (gap_17 Pt (by omega)) hyp

theorem case_11_17_19_23  (hyp : feasible 11 17 19) : candidate 11 17 19 := by
  unfold candidate
  decide

theorem case_11_17_23_29  (hyp : feasible 11 17 23) : candidate 11 17 23 := by
  have h : Covers 11 17 23 3 11 17 23 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c16 L roots)) lb).elim

theorem case_11_17_29_31  (hyp : feasible 11 17 29) : candidate 11 17 29 := by
  have h : Covers 11 17 29 3 11 17 29 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c17 L roots)) lb).elim

theorem case_11_17_31_37  (hyp : feasible 11 17 31) : candidate 11 17 31 := by
  have h : Covers 11 17 31 3 11 17 31 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c18 L roots)) lb).elim

theorem case_11_17_37_41  (hyp : feasible 11 17 37) : candidate 11 17 37 := by
  have h : Covers 11 17 37 3 11 17 37 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c19 L roots)) lb).elim

theorem case_11_17_41_43  (hyp : feasible 11 17 41) : candidate 11 17 41 := by
  have h : Covers 11 17 41 3 11 17 41 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c20 L roots)) lb).elim

theorem case_11_17_43_47  (hyp : feasible 11 17 43) : candidate 11 17 43 := by
  have h : Covers 11 17 43 3 11 17 43 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c21 L roots)) lb).elim

theorem case_11_17_47_53  (hyp : feasible 11 17 47) : candidate 11 17 47 := by
  have h : Covers 11 17 47 3 11 17 47 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c22 L roots)) lb).elim

theorem case_11_17_53_59  (hyp : feasible 11 17 53) : candidate 11 17 53 := by
  have h : Covers 11 17 53 3 11 17 53 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c23 L roots)) lb).elim

theorem case_11_17_59_61  (hyp : feasible 11 17 59) : candidate 11 17 59 := by
  have h : Covers 11 17 59 3 11 17 59 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c24 L roots)) lb).elim

theorem case_11_17_61_67  (hyp : feasible 11 17 61) : candidate 11 17 61 := by
  have h : Covers 11 17 61 3 11 17 61 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c25 L roots)) lb).elim

theorem case_11_17_67 {t : ℕ} (Pt : Nat.Prime t) (lo : 67≤t) (hyp : feasible 11 17 t) : candidate 11 17 t := by
  have h : Covers 11 17 67 2 11 17 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c26 L roots)) lb).elim

theorem case_11_17_61 {t : ℕ} (Pt : Nat.Prime t) (lo : 61≤t) (hyp : feasible 11 17 t) : candidate 11 17 t := by
  by_cases eq : t=61
  · subst t
    exact case_11_17_61_67 hyp
  · exact case_11_17_67 Pt (gap_61 Pt (by omega)) hyp

theorem case_11_17_59 {t : ℕ} (Pt : Nat.Prime t) (lo : 59≤t) (hyp : feasible 11 17 t) : candidate 11 17 t := by
  by_cases eq : t=59
  · subst t
    exact case_11_17_59_61 hyp
  · exact case_11_17_61 Pt (gap_59 Pt (by omega)) hyp

theorem case_11_17_53 {t : ℕ} (Pt : Nat.Prime t) (lo : 53≤t) (hyp : feasible 11 17 t) : candidate 11 17 t := by
  by_cases eq : t=53
  · subst t
    exact case_11_17_53_59 hyp
  · exact case_11_17_59 Pt (gap_53 Pt (by omega)) hyp

theorem case_11_17_47 {t : ℕ} (Pt : Nat.Prime t) (lo : 47≤t) (hyp : feasible 11 17 t) : candidate 11 17 t := by
  by_cases eq : t=47
  · subst t
    exact case_11_17_47_53 hyp
  · exact case_11_17_53 Pt (gap_47 Pt (by omega)) hyp

theorem case_11_17_43 {t : ℕ} (Pt : Nat.Prime t) (lo : 43≤t) (hyp : feasible 11 17 t) : candidate 11 17 t := by
  by_cases eq : t=43
  · subst t
    exact case_11_17_43_47 hyp
  · exact case_11_17_47 Pt (gap_43 Pt (by omega)) hyp

theorem case_11_17_41 {t : ℕ} (Pt : Nat.Prime t) (lo : 41≤t) (hyp : feasible 11 17 t) : candidate 11 17 t := by
  by_cases eq : t=41
  · subst t
    exact case_11_17_41_43 hyp
  · exact case_11_17_43 Pt (gap_41 Pt (by omega)) hyp

theorem case_11_17_37 {t : ℕ} (Pt : Nat.Prime t) (lo : 37≤t) (hyp : feasible 11 17 t) : candidate 11 17 t := by
  by_cases eq : t=37
  · subst t
    exact case_11_17_37_41 hyp
  · exact case_11_17_41 Pt (gap_37 Pt (by omega)) hyp

theorem case_11_17_31 {t : ℕ} (Pt : Nat.Prime t) (lo : 31≤t) (hyp : feasible 11 17 t) : candidate 11 17 t := by
  by_cases eq : t=31
  · subst t
    exact case_11_17_31_37 hyp
  · exact case_11_17_37 Pt (gap_31 Pt (by omega)) hyp

theorem case_11_17_29 {t : ℕ} (Pt : Nat.Prime t) (lo : 29≤t) (hyp : feasible 11 17 t) : candidate 11 17 t := by
  by_cases eq : t=29
  · subst t
    exact case_11_17_29_31 hyp
  · exact case_11_17_31 Pt (gap_29 Pt (by omega)) hyp

theorem case_11_17_23 {t : ℕ} (Pt : Nat.Prime t) (lo : 23≤t) (hyp : feasible 11 17 t) : candidate 11 17 t := by
  by_cases eq : t=23
  · subst t
    exact case_11_17_23_29 hyp
  · exact case_11_17_29 Pt (gap_23 Pt (by omega)) hyp

theorem case_11_17_19 {t : ℕ} (Pt : Nat.Prime t) (lo : 19≤t) (hyp : feasible 11 17 t) : candidate 11 17 t := by
  by_cases eq : t=19
  · subst t
    exact case_11_17_19_23 hyp
  · exact case_11_17_23 Pt (gap_19 Pt (by omega)) hyp

theorem case_11_19_23_29  (hyp : feasible 11 19 23) : candidate 11 19 23 := by
  have h : Covers 11 19 23 3 11 19 23 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c27 L roots)) lb).elim

theorem case_11_19_29_31  (hyp : feasible 11 19 29) : candidate 11 19 29 := by
  have h : Covers 11 19 29 3 11 19 29 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c28 L roots)) lb).elim

theorem case_11_19_31_37  (hyp : feasible 11 19 31) : candidate 11 19 31 := by
  have h : Covers 11 19 31 3 11 19 31 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c29 L roots)) lb).elim

theorem case_11_19_37_41  (hyp : feasible 11 19 37) : candidate 11 19 37 := by
  have h : Covers 11 19 37 3 11 19 37 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c30 L roots)) lb).elim

theorem case_11_19_41_43  (hyp : feasible 11 19 41) : candidate 11 19 41 := by
  have h : Covers 11 19 41 3 11 19 41 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c31 L roots)) lb).elim

theorem case_11_19_43_47  (hyp : feasible 11 19 43) : candidate 11 19 43 := by
  have h : Covers 11 19 43 3 11 19 43 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c32 L roots)) lb).elim

theorem case_11_19_47_53  (hyp : feasible 11 19 47) : candidate 11 19 47 := by
  have h : Covers 11 19 47 3 11 19 47 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c33 L roots)) lb).elim

theorem case_11_19_53_59  (hyp : feasible 11 19 53) : candidate 11 19 53 := by
  have h : Covers 11 19 53 3 11 19 53 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c34 L roots)) lb).elim

theorem case_11_19_59_61  (hyp : feasible 11 19 59) : candidate 11 19 59 := by
  have h : Covers 11 19 59 3 11 19 59 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c35 L roots)) lb).elim

theorem case_11_19_61_67  (hyp : feasible 11 19 61) : candidate 11 19 61 := by
  have h : Covers 11 19 61 3 11 19 61 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c36 L roots)) lb).elim

theorem case_11_19_67_71  (hyp : feasible 11 19 67) : candidate 11 19 67 := by
  have h : Covers 11 19 67 3 11 19 67 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c37 L roots)) lb).elim

theorem case_11_19_71_73  (hyp : feasible 11 19 71) : candidate 11 19 71 := by
  have h : Covers 11 19 71 3 11 19 71 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c38 L roots)) lb).elim

theorem case_11_19_73_79  (hyp : feasible 11 19 73) : candidate 11 19 73 := by
  have h : Covers 11 19 73 3 11 19 73 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c39 L roots)) lb).elim

theorem case_11_19_79_83  (hyp : feasible 11 19 79) : candidate 11 19 79 := by
  have h : Covers 11 19 79 3 11 19 79 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c40 L roots)) lb).elim

theorem case_11_19_83_89  (hyp : feasible 11 19 83) : candidate 11 19 83 := by
  have h : Covers 11 19 83 3 11 19 83 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c41 L roots)) lb).elim

theorem case_11_19_89_97  (hyp : feasible 11 19 89) : candidate 11 19 89 := by
  have h : Covers 11 19 89 3 11 19 89 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c42 L roots)) lb).elim

theorem case_11_19_97_101  (hyp : feasible 11 19 97) : candidate 11 19 97 := by
  have h : Covers 11 19 97 3 11 19 97 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c43 L roots)) lb).elim

theorem case_11_19_101_103  (hyp : feasible 11 19 101) : candidate 11 19 101 := by
  have h : Covers 11 19 101 3 11 19 101 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c44 L roots)) lb).elim

theorem case_11_19_103_107  (hyp : feasible 11 19 103) : candidate 11 19 103 := by
  have h : Covers 11 19 103 3 11 19 103 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c45 L roots)) lb).elim

theorem case_11_19_107_109  (hyp : feasible 11 19 107) : candidate 11 19 107 := by
  have h : Covers 11 19 107 3 11 19 107 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c46 L roots)) lb).elim

theorem case_11_19_109_113  (hyp : feasible 11 19 109) : candidate 11 19 109 := by
  have h : Covers 11 19 109 3 11 19 109 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c47 L roots)) lb).elim

theorem case_11_19_113_127  (hyp : feasible 11 19 113) : candidate 11 19 113 := by
  have h : Covers 11 19 113 3 11 19 113 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c48 L roots)) lb).elim

theorem case_11_19_127 {t : ℕ} (Pt : Nat.Prime t) (lo : 127≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  have h : Covers 11 19 127 2 11 19 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c49 L roots)) lb).elim

theorem case_11_19_113 {t : ℕ} (Pt : Nat.Prime t) (lo : 113≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=113
  · subst t
    exact case_11_19_113_127 hyp
  · exact case_11_19_127 Pt (gap_113 Pt (by omega)) hyp

theorem case_11_19_109 {t : ℕ} (Pt : Nat.Prime t) (lo : 109≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=109
  · subst t
    exact case_11_19_109_113 hyp
  · exact case_11_19_113 Pt (gap_109 Pt (by omega)) hyp

theorem case_11_19_107 {t : ℕ} (Pt : Nat.Prime t) (lo : 107≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=107
  · subst t
    exact case_11_19_107_109 hyp
  · exact case_11_19_109 Pt (gap_107 Pt (by omega)) hyp

theorem case_11_19_103 {t : ℕ} (Pt : Nat.Prime t) (lo : 103≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=103
  · subst t
    exact case_11_19_103_107 hyp
  · exact case_11_19_107 Pt (gap_103 Pt (by omega)) hyp

theorem case_11_19_101 {t : ℕ} (Pt : Nat.Prime t) (lo : 101≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=101
  · subst t
    exact case_11_19_101_103 hyp
  · exact case_11_19_103 Pt (gap_101 Pt (by omega)) hyp

theorem case_11_19_97 {t : ℕ} (Pt : Nat.Prime t) (lo : 97≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=97
  · subst t
    exact case_11_19_97_101 hyp
  · exact case_11_19_101 Pt (gap_97 Pt (by omega)) hyp

theorem case_11_19_89 {t : ℕ} (Pt : Nat.Prime t) (lo : 89≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=89
  · subst t
    exact case_11_19_89_97 hyp
  · exact case_11_19_97 Pt (gap_89 Pt (by omega)) hyp

theorem case_11_19_83 {t : ℕ} (Pt : Nat.Prime t) (lo : 83≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=83
  · subst t
    exact case_11_19_83_89 hyp
  · exact case_11_19_89 Pt (gap_83 Pt (by omega)) hyp

theorem case_11_19_79 {t : ℕ} (Pt : Nat.Prime t) (lo : 79≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=79
  · subst t
    exact case_11_19_79_83 hyp
  · exact case_11_19_83 Pt (gap_79 Pt (by omega)) hyp

theorem case_11_19_73 {t : ℕ} (Pt : Nat.Prime t) (lo : 73≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=73
  · subst t
    exact case_11_19_73_79 hyp
  · exact case_11_19_79 Pt (gap_73 Pt (by omega)) hyp

theorem case_11_19_71 {t : ℕ} (Pt : Nat.Prime t) (lo : 71≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=71
  · subst t
    exact case_11_19_71_73 hyp
  · exact case_11_19_73 Pt (gap_71 Pt (by omega)) hyp

theorem case_11_19_67 {t : ℕ} (Pt : Nat.Prime t) (lo : 67≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=67
  · subst t
    exact case_11_19_67_71 hyp
  · exact case_11_19_71 Pt (gap_67 Pt (by omega)) hyp

theorem case_11_19_61 {t : ℕ} (Pt : Nat.Prime t) (lo : 61≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=61
  · subst t
    exact case_11_19_61_67 hyp
  · exact case_11_19_67 Pt (gap_61 Pt (by omega)) hyp

theorem case_11_19_59 {t : ℕ} (Pt : Nat.Prime t) (lo : 59≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=59
  · subst t
    exact case_11_19_59_61 hyp
  · exact case_11_19_61 Pt (gap_59 Pt (by omega)) hyp

theorem case_11_19_53 {t : ℕ} (Pt : Nat.Prime t) (lo : 53≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=53
  · subst t
    exact case_11_19_53_59 hyp
  · exact case_11_19_59 Pt (gap_53 Pt (by omega)) hyp

theorem case_11_19_47 {t : ℕ} (Pt : Nat.Prime t) (lo : 47≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=47
  · subst t
    exact case_11_19_47_53 hyp
  · exact case_11_19_53 Pt (gap_47 Pt (by omega)) hyp

theorem case_11_19_43 {t : ℕ} (Pt : Nat.Prime t) (lo : 43≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=43
  · subst t
    exact case_11_19_43_47 hyp
  · exact case_11_19_47 Pt (gap_43 Pt (by omega)) hyp

theorem case_11_19_41 {t : ℕ} (Pt : Nat.Prime t) (lo : 41≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=41
  · subst t
    exact case_11_19_41_43 hyp
  · exact case_11_19_43 Pt (gap_41 Pt (by omega)) hyp

theorem case_11_19_37 {t : ℕ} (Pt : Nat.Prime t) (lo : 37≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=37
  · subst t
    exact case_11_19_37_41 hyp
  · exact case_11_19_41 Pt (gap_37 Pt (by omega)) hyp

theorem case_11_19_31 {t : ℕ} (Pt : Nat.Prime t) (lo : 31≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=31
  · subst t
    exact case_11_19_31_37 hyp
  · exact case_11_19_37 Pt (gap_31 Pt (by omega)) hyp

theorem case_11_19_29 {t : ℕ} (Pt : Nat.Prime t) (lo : 29≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=29
  · subst t
    exact case_11_19_29_31 hyp
  · exact case_11_19_31 Pt (gap_29 Pt (by omega)) hyp

theorem case_11_19_23 {t : ℕ} (Pt : Nat.Prime t) (lo : 23≤t) (hyp : feasible 11 19 t) : candidate 11 19 t := by
  by_cases eq : t=23
  · subst t
    exact case_11_19_23_29 hyp
  · exact case_11_19_29 Pt (gap_23 Pt (by omega)) hyp

theorem case_11_23_29_31  (hyp : feasible 11 23 29) : candidate 11 23 29 := by
  have h : Covers 11 23 29 3 11 23 29 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c50 L roots)) lb).elim

theorem case_11_23_31_37  (hyp : feasible 11 23 31) : candidate 11 23 31 := by
  have h : Covers 11 23 31 3 11 23 31 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c51 L roots)) lb).elim

theorem case_11_23_37 {t : ℕ} (Pt : Nat.Prime t) (lo : 37≤t) (hyp : feasible 11 23 t) : candidate 11 23 t := by
  have h : Covers 11 23 37 2 11 23 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c52 L roots)) lb).elim

theorem case_11_23_31 {t : ℕ} (Pt : Nat.Prime t) (lo : 31≤t) (hyp : feasible 11 23 t) : candidate 11 23 t := by
  by_cases eq : t=31
  · subst t
    exact case_11_23_31_37 hyp
  · exact case_11_23_37 Pt (gap_31 Pt (by omega)) hyp

theorem case_11_23_29 {t : ℕ} (Pt : Nat.Prime t) (lo : 29≤t) (hyp : feasible 11 23 t) : candidate 11 23 t := by
  by_cases eq : t=29
  · subst t
    exact case_11_23_29_31 hyp
  · exact case_11_23_31 Pt (gap_29 Pt (by omega)) hyp

theorem case_11_29_31_37  (hyp : feasible 11 29 31) : candidate 11 29 31 := by
  have h : Covers 11 29 31 3 11 29 31 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c53 L roots)) lb).elim

theorem case_11_29_37 {t : ℕ} (Pt : Nat.Prime t) (lo : 37≤t) (hyp : feasible 11 29 t) : candidate 11 29 t := by
  have h : Covers 11 29 37 2 11 29 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c54 L roots)) lb).elim

theorem case_11_29_31 {t : ℕ} (Pt : Nat.Prime t) (lo : 31≤t) (hyp : feasible 11 29 t) : candidate 11 29 t := by
  by_cases eq : t=31
  · subst t
    exact case_11_29_31_37 hyp
  · exact case_11_29_37 Pt (gap_31 Pt (by omega)) hyp

theorem case_11_31_37 {t : ℕ} (Pt : Nat.Prime t) (lo : 37≤t) (hyp : feasible 11 31 t) : candidate 11 31 t := by
  have h : Covers 11 31 37 2 11 31 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c55 L roots)) lb).elim

theorem case_11_37_41 {t : ℕ} (Pt : Nat.Prime t) (lo : 41≤t) (hyp : feasible 11 37 t) : candidate 11 37 t := by
  have h : Covers 11 37 41 2 11 37 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c56 L roots)) lb).elim

theorem case_11_41_43 {t : ℕ} (Pt : Nat.Prime t) (lo : 43≤t) (hyp : feasible 11 41 t) : candidate 11 41 t := by
  have h : Covers 11 41 43 2 11 41 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c57 L roots)) lb).elim

theorem case_11_43_47 {t : ℕ} (Pt : Nat.Prime t) (lo : 47≤t) (hyp : feasible 11 43 t) : candidate 11 43 t := by
  have h : Covers 11 43 47 2 11 43 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c58 L roots)) lb).elim

theorem case_11_47_53 {t : ℕ} (Pt : Nat.Prime t) (lo : 53≤t) (hyp : feasible 11 47 t) : candidate 11 47 t := by
  have h : Covers 11 47 53 2 11 47 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c59 L roots)) lb).elim

theorem case_11_53_59 {t : ℕ} (Pt : Nat.Prime t) (lo : 59≤t) (hyp : feasible 11 53 t) : candidate 11 53 t := by
  have h : Covers 11 53 59 2 11 53 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c60 L roots)) lb).elim

theorem case_11_59 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 59≤z) (hyp : feasible 11 z t) : candidate 11 z t := by
  have lot := gap_59 Pt (by omega)
  have h : Covers 11 59 61 1 11 z t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c61 L roots)) lb).elim

theorem case_11_53 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 53≤z) (hyp : feasible 11 z t) : candidate 11 z t := by
  by_cases eq : z=53
  · subst z
    exact case_11_53_59 Pt (gap_53 Pt (by omega)) hyp
  · exact case_11_59 Pz Pt ltt (gap_53 Pz (by omega)) hyp

theorem case_11_47 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 47≤z) (hyp : feasible 11 z t) : candidate 11 z t := by
  by_cases eq : z=47
  · subst z
    exact case_11_47_53 Pt (gap_47 Pt (by omega)) hyp
  · exact case_11_53 Pz Pt ltt (gap_47 Pz (by omega)) hyp

theorem case_11_43 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 43≤z) (hyp : feasible 11 z t) : candidate 11 z t := by
  by_cases eq : z=43
  · subst z
    exact case_11_43_47 Pt (gap_43 Pt (by omega)) hyp
  · exact case_11_47 Pz Pt ltt (gap_43 Pz (by omega)) hyp

theorem case_11_41 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 41≤z) (hyp : feasible 11 z t) : candidate 11 z t := by
  by_cases eq : z=41
  · subst z
    exact case_11_41_43 Pt (gap_41 Pt (by omega)) hyp
  · exact case_11_43 Pz Pt ltt (gap_41 Pz (by omega)) hyp

theorem case_11_37 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 37≤z) (hyp : feasible 11 z t) : candidate 11 z t := by
  by_cases eq : z=37
  · subst z
    exact case_11_37_41 Pt (gap_37 Pt (by omega)) hyp
  · exact case_11_41 Pz Pt ltt (gap_37 Pz (by omega)) hyp

theorem case_11_31 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 31≤z) (hyp : feasible 11 z t) : candidate 11 z t := by
  by_cases eq : z=31
  · subst z
    exact case_11_31_37 Pt (gap_31 Pt (by omega)) hyp
  · exact case_11_37 Pz Pt ltt (gap_31 Pz (by omega)) hyp

theorem case_11_29 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 29≤z) (hyp : feasible 11 z t) : candidate 11 z t := by
  by_cases eq : z=29
  · subst z
    exact case_11_29_31 Pt (gap_29 Pt (by omega)) hyp
  · exact case_11_31 Pz Pt ltt (gap_29 Pz (by omega)) hyp

theorem case_11_23 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 23≤z) (hyp : feasible 11 z t) : candidate 11 z t := by
  by_cases eq : z=23
  · subst z
    exact case_11_23_29 Pt (gap_23 Pt (by omega)) hyp
  · exact case_11_29 Pz Pt ltt (gap_23 Pz (by omega)) hyp

theorem case_11_19 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 19≤z) (hyp : feasible 11 z t) : candidate 11 z t := by
  by_cases eq : z=19
  · subst z
    exact case_11_19_23 Pt (gap_19 Pt (by omega)) hyp
  · exact case_11_23 Pz Pt ltt (gap_19 Pz (by omega)) hyp

theorem case_11_17 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 17≤z) (hyp : feasible 11 z t) : candidate 11 z t := by
  by_cases eq : z=17
  · subst z
    exact case_11_17_19 Pt (gap_17 Pt (by omega)) hyp
  · exact case_11_19 Pz Pt ltt (gap_17 Pz (by omega)) hyp

theorem case_11_13 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 13≤z) (hyp : feasible 11 z t) : candidate 11 z t := by
  by_cases eq : z=13
  · subst z
    exact case_11_13_17 Pt (gap_13 Pt (by omega)) hyp
  · exact case_11_17 Pz Pt ltt (gap_13 Pz (by omega)) hyp

theorem case_13_17_19_23  (hyp : feasible 13 17 19) : candidate 13 17 19 := by
  have h : Covers 13 17 19 3 13 17 19 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c62 L roots)) lb).elim

theorem case_13_17_23_29  (hyp : feasible 13 17 23) : candidate 13 17 23 := by
  have h : Covers 13 17 23 3 13 17 23 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c63 L roots)) lb).elim

theorem case_13_17_29_31  (hyp : feasible 13 17 29) : candidate 13 17 29 := by
  have h : Covers 13 17 29 3 13 17 29 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c64 L roots)) lb).elim

theorem case_13_17_31_37  (hyp : feasible 13 17 31) : candidate 13 17 31 := by
  have h : Covers 13 17 31 3 13 17 31 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c65 L roots)) lb).elim

theorem case_13_17_37_41  (hyp : feasible 13 17 37) : candidate 13 17 37 := by
  have h : Covers 13 17 37 3 13 17 37 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c66 L roots)) lb).elim

theorem case_13_17_41 {t : ℕ} (Pt : Nat.Prime t) (lo : 41≤t) (hyp : feasible 13 17 t) : candidate 13 17 t := by
  have h : Covers 13 17 41 2 13 17 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c67 L roots)) lb).elim

theorem case_13_17_37 {t : ℕ} (Pt : Nat.Prime t) (lo : 37≤t) (hyp : feasible 13 17 t) : candidate 13 17 t := by
  by_cases eq : t=37
  · subst t
    exact case_13_17_37_41 hyp
  · exact case_13_17_41 Pt (gap_37 Pt (by omega)) hyp

theorem case_13_17_31 {t : ℕ} (Pt : Nat.Prime t) (lo : 31≤t) (hyp : feasible 13 17 t) : candidate 13 17 t := by
  by_cases eq : t=31
  · subst t
    exact case_13_17_31_37 hyp
  · exact case_13_17_37 Pt (gap_31 Pt (by omega)) hyp

theorem case_13_17_29 {t : ℕ} (Pt : Nat.Prime t) (lo : 29≤t) (hyp : feasible 13 17 t) : candidate 13 17 t := by
  by_cases eq : t=29
  · subst t
    exact case_13_17_29_31 hyp
  · exact case_13_17_31 Pt (gap_29 Pt (by omega)) hyp

theorem case_13_17_23 {t : ℕ} (Pt : Nat.Prime t) (lo : 23≤t) (hyp : feasible 13 17 t) : candidate 13 17 t := by
  by_cases eq : t=23
  · subst t
    exact case_13_17_23_29 hyp
  · exact case_13_17_29 Pt (gap_23 Pt (by omega)) hyp

theorem case_13_17_19 {t : ℕ} (Pt : Nat.Prime t) (lo : 19≤t) (hyp : feasible 13 17 t) : candidate 13 17 t := by
  by_cases eq : t=19
  · subst t
    exact case_13_17_19_23 hyp
  · exact case_13_17_23 Pt (gap_19 Pt (by omega)) hyp

theorem case_13_19_23_29  (hyp : feasible 13 19 23) : candidate 13 19 23 := by
  have h : Covers 13 19 23 3 13 19 23 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c68 L roots)) lb).elim

theorem case_13_19_29_31  (hyp : feasible 13 19 29) : candidate 13 19 29 := by
  have h : Covers 13 19 29 3 13 19 29 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c69 L roots)) lb).elim

theorem case_13_19_31_37  (hyp : feasible 13 19 31) : candidate 13 19 31 := by
  have h : Covers 13 19 31 3 13 19 31 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c70 L roots)) lb).elim

theorem case_13_19_37_41  (hyp : feasible 13 19 37) : candidate 13 19 37 := by
  have h : Covers 13 19 37 3 13 19 37 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c71 L roots)) lb).elim

theorem case_13_19_41_43  (hyp : feasible 13 19 41) : candidate 13 19 41 := by
  have h : Covers 13 19 41 3 13 19 41 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c72 L roots)) lb).elim

theorem case_13_19_43_47  (hyp : feasible 13 19 43) : candidate 13 19 43 := by
  have h : Covers 13 19 43 3 13 19 43 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c73 L roots)) lb).elim

theorem case_13_19_47_53  (hyp : feasible 13 19 47) : candidate 13 19 47 := by
  have h : Covers 13 19 47 3 13 19 47 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c74 L roots)) lb).elim

theorem case_13_19_53_59  (hyp : feasible 13 19 53) : candidate 13 19 53 := by
  have h : Covers 13 19 53 3 13 19 53 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c75 L roots)) lb).elim

theorem case_13_19_59 {t : ℕ} (Pt : Nat.Prime t) (lo : 59≤t) (hyp : feasible 13 19 t) : candidate 13 19 t := by
  have h : Covers 13 19 59 2 13 19 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c76 L roots)) lb).elim

theorem case_13_19_53 {t : ℕ} (Pt : Nat.Prime t) (lo : 53≤t) (hyp : feasible 13 19 t) : candidate 13 19 t := by
  by_cases eq : t=53
  · subst t
    exact case_13_19_53_59 hyp
  · exact case_13_19_59 Pt (gap_53 Pt (by omega)) hyp

theorem case_13_19_47 {t : ℕ} (Pt : Nat.Prime t) (lo : 47≤t) (hyp : feasible 13 19 t) : candidate 13 19 t := by
  by_cases eq : t=47
  · subst t
    exact case_13_19_47_53 hyp
  · exact case_13_19_53 Pt (gap_47 Pt (by omega)) hyp

theorem case_13_19_43 {t : ℕ} (Pt : Nat.Prime t) (lo : 43≤t) (hyp : feasible 13 19 t) : candidate 13 19 t := by
  by_cases eq : t=43
  · subst t
    exact case_13_19_43_47 hyp
  · exact case_13_19_47 Pt (gap_43 Pt (by omega)) hyp

theorem case_13_19_41 {t : ℕ} (Pt : Nat.Prime t) (lo : 41≤t) (hyp : feasible 13 19 t) : candidate 13 19 t := by
  by_cases eq : t=41
  · subst t
    exact case_13_19_41_43 hyp
  · exact case_13_19_43 Pt (gap_41 Pt (by omega)) hyp

theorem case_13_19_37 {t : ℕ} (Pt : Nat.Prime t) (lo : 37≤t) (hyp : feasible 13 19 t) : candidate 13 19 t := by
  by_cases eq : t=37
  · subst t
    exact case_13_19_37_41 hyp
  · exact case_13_19_41 Pt (gap_37 Pt (by omega)) hyp

theorem case_13_19_31 {t : ℕ} (Pt : Nat.Prime t) (lo : 31≤t) (hyp : feasible 13 19 t) : candidate 13 19 t := by
  by_cases eq : t=31
  · subst t
    exact case_13_19_31_37 hyp
  · exact case_13_19_37 Pt (gap_31 Pt (by omega)) hyp

theorem case_13_19_29 {t : ℕ} (Pt : Nat.Prime t) (lo : 29≤t) (hyp : feasible 13 19 t) : candidate 13 19 t := by
  by_cases eq : t=29
  · subst t
    exact case_13_19_29_31 hyp
  · exact case_13_19_31 Pt (gap_29 Pt (by omega)) hyp

theorem case_13_19_23 {t : ℕ} (Pt : Nat.Prime t) (lo : 23≤t) (hyp : feasible 13 19 t) : candidate 13 19 t := by
  by_cases eq : t=23
  · subst t
    exact case_13_19_23_29 hyp
  · exact case_13_19_29 Pt (gap_23 Pt (by omega)) hyp

theorem case_13_23_29 {t : ℕ} (Pt : Nat.Prime t) (lo : 29≤t) (hyp : feasible 13 23 t) : candidate 13 23 t := by
  have h : Covers 13 23 29 2 13 23 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c77 L roots)) lb).elim

theorem case_13_29_31 {t : ℕ} (Pt : Nat.Prime t) (lo : 31≤t) (hyp : feasible 13 29 t) : candidate 13 29 t := by
  have h : Covers 13 29 31 2 13 29 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c78 L roots)) lb).elim

theorem case_13_31_37 {t : ℕ} (Pt : Nat.Prime t) (lo : 37≤t) (hyp : feasible 13 31 t) : candidate 13 31 t := by
  have h : Covers 13 31 37 2 13 31 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c79 L roots)) lb).elim

theorem case_13_37_41 {t : ℕ} (Pt : Nat.Prime t) (lo : 41≤t) (hyp : feasible 13 37 t) : candidate 13 37 t := by
  have h : Covers 13 37 41 2 13 37 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c80 L roots)) lb).elim

theorem case_13_41_43 {t : ℕ} (Pt : Nat.Prime t) (lo : 43≤t) (hyp : feasible 13 41 t) : candidate 13 41 t := by
  have h : Covers 13 41 43 2 13 41 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c81 L roots)) lb).elim

theorem case_13_43_47 {t : ℕ} (Pt : Nat.Prime t) (lo : 47≤t) (hyp : feasible 13 43 t) : candidate 13 43 t := by
  have h : Covers 13 43 47 2 13 43 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c82 L roots)) lb).elim

theorem case_13_47 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 47≤z) (hyp : feasible 13 z t) : candidate 13 z t := by
  have lot := gap_47 Pt (by omega)
  have h : Covers 13 47 53 1 13 z t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c83 L roots)) lb).elim

theorem case_13_43 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 43≤z) (hyp : feasible 13 z t) : candidate 13 z t := by
  by_cases eq : z=43
  · subst z
    exact case_13_43_47 Pt (gap_43 Pt (by omega)) hyp
  · exact case_13_47 Pz Pt ltt (gap_43 Pz (by omega)) hyp

theorem case_13_41 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 41≤z) (hyp : feasible 13 z t) : candidate 13 z t := by
  by_cases eq : z=41
  · subst z
    exact case_13_41_43 Pt (gap_41 Pt (by omega)) hyp
  · exact case_13_43 Pz Pt ltt (gap_41 Pz (by omega)) hyp

theorem case_13_37 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 37≤z) (hyp : feasible 13 z t) : candidate 13 z t := by
  by_cases eq : z=37
  · subst z
    exact case_13_37_41 Pt (gap_37 Pt (by omega)) hyp
  · exact case_13_41 Pz Pt ltt (gap_37 Pz (by omega)) hyp

theorem case_13_31 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 31≤z) (hyp : feasible 13 z t) : candidate 13 z t := by
  by_cases eq : z=31
  · subst z
    exact case_13_31_37 Pt (gap_31 Pt (by omega)) hyp
  · exact case_13_37 Pz Pt ltt (gap_31 Pz (by omega)) hyp

theorem case_13_29 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 29≤z) (hyp : feasible 13 z t) : candidate 13 z t := by
  by_cases eq : z=29
  · subst z
    exact case_13_29_31 Pt (gap_29 Pt (by omega)) hyp
  · exact case_13_31 Pz Pt ltt (gap_29 Pz (by omega)) hyp

theorem case_13_23 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 23≤z) (hyp : feasible 13 z t) : candidate 13 z t := by
  by_cases eq : z=23
  · subst z
    exact case_13_23_29 Pt (gap_23 Pt (by omega)) hyp
  · exact case_13_29 Pz Pt ltt (gap_23 Pz (by omega)) hyp

theorem case_13_19 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 19≤z) (hyp : feasible 13 z t) : candidate 13 z t := by
  by_cases eq : z=19
  · subst z
    exact case_13_19_23 Pt (gap_19 Pt (by omega)) hyp
  · exact case_13_23 Pz Pt ltt (gap_19 Pz (by omega)) hyp

theorem case_13_17 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 17≤z) (hyp : feasible 13 z t) : candidate 13 z t := by
  by_cases eq : z=17
  · subst z
    exact case_13_17_19 Pt (gap_17 Pt (by omega)) hyp
  · exact case_13_19 Pz Pt ltt (gap_17 Pz (by omega)) hyp

theorem case_17_19_23_29  (hyp : feasible 17 19 23) : candidate 17 19 23 := by
  have h : Covers 17 19 23 3 17 19 23 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c84 L roots)) lb).elim

theorem case_17_19_29_31  (hyp : feasible 17 19 29) : candidate 17 19 29 := by
  have h : Covers 17 19 29 3 17 19 29 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c85 L roots)) lb).elim

theorem case_17_19_31_37  (hyp : feasible 17 19 31) : candidate 17 19 31 := by
  have h : Covers 17 19 31 3 17 19 31 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c86 L roots)) lb).elim

theorem case_17_19_37_41  (hyp : feasible 17 19 37) : candidate 17 19 37 := by
  have h : Covers 17 19 37 3 17 19 37 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c87 L roots)) lb).elim

theorem case_17_19_41_43  (hyp : feasible 17 19 41) : candidate 17 19 41 := by
  have h : Covers 17 19 41 3 17 19 41 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c88 L roots)) lb).elim

theorem case_17_19_43_47  (hyp : feasible 17 19 43) : candidate 17 19 43 := by
  have h : Covers 17 19 43 3 17 19 43 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c89 L roots)) lb).elim

theorem case_17_19_47_53  (hyp : feasible 17 19 47) : candidate 17 19 47 := by
  have h : Covers 17 19 47 3 17 19 47 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c90 L roots)) lb).elim

theorem case_17_19_53_59  (hyp : feasible 17 19 53) : candidate 17 19 53 := by
  have h : Covers 17 19 53 3 17 19 53 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c91 L roots)) lb).elim

theorem case_17_19_59_61  (hyp : feasible 17 19 59) : candidate 17 19 59 := by
  have h : Covers 17 19 59 3 17 19 59 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c92 L roots)) lb).elim

theorem case_17_19_61_67  (hyp : feasible 17 19 61) : candidate 17 19 61 := by
  have h : Covers 17 19 61 3 17 19 61 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c93 L roots)) lb).elim

theorem case_17_19_67_71  (hyp : feasible 17 19 67) : candidate 17 19 67 := by
  have h : Covers 17 19 67 3 17 19 67 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c94 L roots)) lb).elim

theorem case_17_19_71_73  (hyp : feasible 17 19 71) : candidate 17 19 71 := by
  have h : Covers 17 19 71 3 17 19 71 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c95 L roots)) lb).elim

theorem case_17_19_73_79  (hyp : feasible 17 19 73) : candidate 17 19 73 := by
  have h : Covers 17 19 73 3 17 19 73 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c96 L roots)) lb).elim

theorem case_17_19_79 {t : ℕ} (Pt : Nat.Prime t) (lo : 79≤t) (hyp : feasible 17 19 t) : candidate 17 19 t := by
  have h : Covers 17 19 79 2 17 19 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c97 L roots)) lb).elim

theorem case_17_19_73 {t : ℕ} (Pt : Nat.Prime t) (lo : 73≤t) (hyp : feasible 17 19 t) : candidate 17 19 t := by
  by_cases eq : t=73
  · subst t
    exact case_17_19_73_79 hyp
  · exact case_17_19_79 Pt (gap_73 Pt (by omega)) hyp

theorem case_17_19_71 {t : ℕ} (Pt : Nat.Prime t) (lo : 71≤t) (hyp : feasible 17 19 t) : candidate 17 19 t := by
  by_cases eq : t=71
  · subst t
    exact case_17_19_71_73 hyp
  · exact case_17_19_73 Pt (gap_71 Pt (by omega)) hyp

theorem case_17_19_67 {t : ℕ} (Pt : Nat.Prime t) (lo : 67≤t) (hyp : feasible 17 19 t) : candidate 17 19 t := by
  by_cases eq : t=67
  · subst t
    exact case_17_19_67_71 hyp
  · exact case_17_19_71 Pt (gap_67 Pt (by omega)) hyp

theorem case_17_19_61 {t : ℕ} (Pt : Nat.Prime t) (lo : 61≤t) (hyp : feasible 17 19 t) : candidate 17 19 t := by
  by_cases eq : t=61
  · subst t
    exact case_17_19_61_67 hyp
  · exact case_17_19_67 Pt (gap_61 Pt (by omega)) hyp

theorem case_17_19_59 {t : ℕ} (Pt : Nat.Prime t) (lo : 59≤t) (hyp : feasible 17 19 t) : candidate 17 19 t := by
  by_cases eq : t=59
  · subst t
    exact case_17_19_59_61 hyp
  · exact case_17_19_61 Pt (gap_59 Pt (by omega)) hyp

theorem case_17_19_53 {t : ℕ} (Pt : Nat.Prime t) (lo : 53≤t) (hyp : feasible 17 19 t) : candidate 17 19 t := by
  by_cases eq : t=53
  · subst t
    exact case_17_19_53_59 hyp
  · exact case_17_19_59 Pt (gap_53 Pt (by omega)) hyp

theorem case_17_19_47 {t : ℕ} (Pt : Nat.Prime t) (lo : 47≤t) (hyp : feasible 17 19 t) : candidate 17 19 t := by
  by_cases eq : t=47
  · subst t
    exact case_17_19_47_53 hyp
  · exact case_17_19_53 Pt (gap_47 Pt (by omega)) hyp

theorem case_17_19_43 {t : ℕ} (Pt : Nat.Prime t) (lo : 43≤t) (hyp : feasible 17 19 t) : candidate 17 19 t := by
  by_cases eq : t=43
  · subst t
    exact case_17_19_43_47 hyp
  · exact case_17_19_47 Pt (gap_43 Pt (by omega)) hyp

theorem case_17_19_41 {t : ℕ} (Pt : Nat.Prime t) (lo : 41≤t) (hyp : feasible 17 19 t) : candidate 17 19 t := by
  by_cases eq : t=41
  · subst t
    exact case_17_19_41_43 hyp
  · exact case_17_19_43 Pt (gap_41 Pt (by omega)) hyp

theorem case_17_19_37 {t : ℕ} (Pt : Nat.Prime t) (lo : 37≤t) (hyp : feasible 17 19 t) : candidate 17 19 t := by
  by_cases eq : t=37
  · subst t
    exact case_17_19_37_41 hyp
  · exact case_17_19_41 Pt (gap_37 Pt (by omega)) hyp

theorem case_17_19_31 {t : ℕ} (Pt : Nat.Prime t) (lo : 31≤t) (hyp : feasible 17 19 t) : candidate 17 19 t := by
  by_cases eq : t=31
  · subst t
    exact case_17_19_31_37 hyp
  · exact case_17_19_37 Pt (gap_31 Pt (by omega)) hyp

theorem case_17_19_29 {t : ℕ} (Pt : Nat.Prime t) (lo : 29≤t) (hyp : feasible 17 19 t) : candidate 17 19 t := by
  by_cases eq : t=29
  · subst t
    exact case_17_19_29_31 hyp
  · exact case_17_19_31 Pt (gap_29 Pt (by omega)) hyp

theorem case_17_19_23 {t : ℕ} (Pt : Nat.Prime t) (lo : 23≤t) (hyp : feasible 17 19 t) : candidate 17 19 t := by
  by_cases eq : t=23
  · subst t
    exact case_17_19_23_29 hyp
  · exact case_17_19_29 Pt (gap_23 Pt (by omega)) hyp

theorem case_17_23_29_31  (hyp : feasible 17 23 29) : candidate 17 23 29 := by
  have h : Covers 17 23 29 3 17 23 29 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c98 L roots)) lb).elim

theorem case_17_23_31 {t : ℕ} (Pt : Nat.Prime t) (lo : 31≤t) (hyp : feasible 17 23 t) : candidate 17 23 t := by
  have h : Covers 17 23 31 2 17 23 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c99 L roots)) lb).elim

theorem case_17_23_29 {t : ℕ} (Pt : Nat.Prime t) (lo : 29≤t) (hyp : feasible 17 23 t) : candidate 17 23 t := by
  by_cases eq : t=29
  · subst t
    exact case_17_23_29_31 hyp
  · exact case_17_23_31 Pt (gap_29 Pt (by omega)) hyp

theorem case_17_29_31 {t : ℕ} (Pt : Nat.Prime t) (lo : 31≤t) (hyp : feasible 17 29 t) : candidate 17 29 t := by
  have h : Covers 17 29 31 2 17 29 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c100 L roots)) lb).elim

theorem case_17_31_37 {t : ℕ} (Pt : Nat.Prime t) (lo : 37≤t) (hyp : feasible 17 31 t) : candidate 17 31 t := by
  have h : Covers 17 31 37 2 17 31 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c101 L roots)) lb).elim

theorem case_17_37_41 {t : ℕ} (Pt : Nat.Prime t) (lo : 41≤t) (hyp : feasible 17 37 t) : candidate 17 37 t := by
  have h : Covers 17 37 41 2 17 37 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c102 L roots)) lb).elim

theorem case_17_41_43 {t : ℕ} (Pt : Nat.Prime t) (lo : 43≤t) (hyp : feasible 17 41 t) : candidate 17 41 t := by
  have h : Covers 17 41 43 2 17 41 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c103 L roots)) lb).elim

theorem case_17_43_47 {t : ℕ} (Pt : Nat.Prime t) (lo : 47≤t) (hyp : feasible 17 43 t) : candidate 17 43 t := by
  have h : Covers 17 43 47 2 17 43 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c104 L roots)) lb).elim

theorem case_17_47 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 47≤z) (hyp : feasible 17 z t) : candidate 17 z t := by
  have lot := gap_47 Pt (by omega)
  have h : Covers 17 47 53 1 17 z t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c105 L roots)) lb).elim

theorem case_17_43 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 43≤z) (hyp : feasible 17 z t) : candidate 17 z t := by
  by_cases eq : z=43
  · subst z
    exact case_17_43_47 Pt (gap_43 Pt (by omega)) hyp
  · exact case_17_47 Pz Pt ltt (gap_43 Pz (by omega)) hyp

theorem case_17_41 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 41≤z) (hyp : feasible 17 z t) : candidate 17 z t := by
  by_cases eq : z=41
  · subst z
    exact case_17_41_43 Pt (gap_41 Pt (by omega)) hyp
  · exact case_17_43 Pz Pt ltt (gap_41 Pz (by omega)) hyp

theorem case_17_37 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 37≤z) (hyp : feasible 17 z t) : candidate 17 z t := by
  by_cases eq : z=37
  · subst z
    exact case_17_37_41 Pt (gap_37 Pt (by omega)) hyp
  · exact case_17_41 Pz Pt ltt (gap_37 Pz (by omega)) hyp

theorem case_17_31 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 31≤z) (hyp : feasible 17 z t) : candidate 17 z t := by
  by_cases eq : z=31
  · subst z
    exact case_17_31_37 Pt (gap_31 Pt (by omega)) hyp
  · exact case_17_37 Pz Pt ltt (gap_31 Pz (by omega)) hyp

theorem case_17_29 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 29≤z) (hyp : feasible 17 z t) : candidate 17 z t := by
  by_cases eq : z=29
  · subst z
    exact case_17_29_31 Pt (gap_29 Pt (by omega)) hyp
  · exact case_17_31 Pz Pt ltt (gap_29 Pz (by omega)) hyp

theorem case_17_23 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 23≤z) (hyp : feasible 17 z t) : candidate 17 z t := by
  by_cases eq : z=23
  · subst z
    exact case_17_23_29 Pt (gap_23 Pt (by omega)) hyp
  · exact case_17_29 Pz Pt ltt (gap_23 Pz (by omega)) hyp

theorem case_17_19 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 19≤z) (hyp : feasible 17 z t) : candidate 17 z t := by
  by_cases eq : z=19
  · subst z
    exact case_17_19_23 Pt (gap_19 Pt (by omega)) hyp
  · exact case_17_23 Pz Pt ltt (gap_19 Pz (by omega)) hyp

theorem case_19_23_29_31  (hyp : feasible 19 23 29) : candidate 19 23 29 := by
  have h : Covers 19 23 29 3 19 23 29 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c106 L roots)) lb).elim

theorem case_19_23_31_37  (hyp : feasible 19 23 31) : candidate 19 23 31 := by
  have h : Covers 19 23 31 3 19 23 31 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c107 L roots)) lb).elim

theorem case_19_23_37_41  (hyp : feasible 19 23 37) : candidate 19 23 37 := by
  have h : Covers 19 23 37 3 19 23 37 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c108 L roots)) lb).elim

theorem case_19_23_41_43  (hyp : feasible 19 23 41) : candidate 19 23 41 := by
  have h : Covers 19 23 41 3 19 23 41 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c109 L roots)) lb).elim

theorem case_19_23_43 {t : ℕ} (Pt : Nat.Prime t) (lo : 43≤t) (hyp : feasible 19 23 t) : candidate 19 23 t := by
  have h : Covers 19 23 43 2 19 23 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c110 L roots)) lb).elim

theorem case_19_23_41 {t : ℕ} (Pt : Nat.Prime t) (lo : 41≤t) (hyp : feasible 19 23 t) : candidate 19 23 t := by
  by_cases eq : t=41
  · subst t
    exact case_19_23_41_43 hyp
  · exact case_19_23_43 Pt (gap_41 Pt (by omega)) hyp

theorem case_19_23_37 {t : ℕ} (Pt : Nat.Prime t) (lo : 37≤t) (hyp : feasible 19 23 t) : candidate 19 23 t := by
  by_cases eq : t=37
  · subst t
    exact case_19_23_37_41 hyp
  · exact case_19_23_41 Pt (gap_37 Pt (by omega)) hyp

theorem case_19_23_31 {t : ℕ} (Pt : Nat.Prime t) (lo : 31≤t) (hyp : feasible 19 23 t) : candidate 19 23 t := by
  by_cases eq : t=31
  · subst t
    exact case_19_23_31_37 hyp
  · exact case_19_23_37 Pt (gap_31 Pt (by omega)) hyp

theorem case_19_23_29 {t : ℕ} (Pt : Nat.Prime t) (lo : 29≤t) (hyp : feasible 19 23 t) : candidate 19 23 t := by
  by_cases eq : t=29
  · subst t
    exact case_19_23_29_31 hyp
  · exact case_19_23_31 Pt (gap_29 Pt (by omega)) hyp

theorem case_19_29_31_37  (hyp : feasible 19 29 31) : candidate 19 29 31 := by
  have h : Covers 19 29 31 3 19 29 31 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c111 L roots)) lb).elim

theorem case_19_29_37_41  (hyp : feasible 19 29 37) : candidate 19 29 37 := by
  have h : Covers 19 29 37 3 19 29 37 := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c112 L roots)) lb).elim

theorem case_19_29_41 {t : ℕ} (Pt : Nat.Prime t) (lo : 41≤t) (hyp : feasible 19 29 t) : candidate 19 29 t := by
  have h : Covers 19 29 41 2 19 29 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c113 L roots)) lb).elim

theorem case_19_29_37 {t : ℕ} (Pt : Nat.Prime t) (lo : 37≤t) (hyp : feasible 19 29 t) : candidate 19 29 t := by
  by_cases eq : t=37
  · subst t
    exact case_19_29_37_41 hyp
  · exact case_19_29_41 Pt (gap_37 Pt (by omega)) hyp

theorem case_19_29_31 {t : ℕ} (Pt : Nat.Prime t) (lo : 31≤t) (hyp : feasible 19 29 t) : candidate 19 29 t := by
  by_cases eq : t=31
  · subst t
    exact case_19_29_31_37 hyp
  · exact case_19_29_37 Pt (gap_31 Pt (by omega)) hyp

theorem case_19_31_37 {t : ℕ} (Pt : Nat.Prime t) (lo : 37≤t) (hyp : feasible 19 31 t) : candidate 19 31 t := by
  have h : Covers 19 31 37 2 19 31 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c114 L roots)) lb).elim

theorem case_19_37_41 {t : ℕ} (Pt : Nat.Prime t) (lo : 41≤t) (hyp : feasible 19 37 t) : candidate 19 37 t := by
  have h : Covers 19 37 41 2 19 37 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c115 L roots)) lb).elim

theorem case_19_41_43 {t : ℕ} (Pt : Nat.Prime t) (lo : 43≤t) (hyp : feasible 19 41 t) : candidate 19 41 t := by
  have h : Covers 19 41 43 2 19 41 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c116 L roots)) lb).elim

theorem case_19_43_47 {t : ℕ} (Pt : Nat.Prime t) (lo : 47≤t) (hyp : feasible 19 43 t) : candidate 19 43 t := by
  have h : Covers 19 43 47 2 19 43 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c117 L roots)) lb).elim

theorem case_19_47_53 {t : ℕ} (Pt : Nat.Prime t) (lo : 53≤t) (hyp : feasible 19 47 t) : candidate 19 47 t := by
  have h : Covers 19 47 53 2 19 47 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c118 L roots)) lb).elim

theorem case_19_53_59 {t : ℕ} (Pt : Nat.Prime t) (lo : 59≤t) (hyp : feasible 19 53 t) : candidate 19 53 t := by
  have h : Covers 19 53 59 2 19 53 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c119 L roots)) lb).elim

theorem case_19_59_61 {t : ℕ} (Pt : Nat.Prime t) (lo : 61≤t) (hyp : feasible 19 59 t) : candidate 19 59 t := by
  have h : Covers 19 59 61 2 19 59 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c120 L roots)) lb).elim

theorem case_19_61_67 {t : ℕ} (Pt : Nat.Prime t) (lo : 67≤t) (hyp : feasible 19 61 t) : candidate 19 61 t := by
  have h : Covers 19 61 67 2 19 61 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c121 L roots)) lb).elim

theorem case_19_67 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 67≤z) (hyp : feasible 19 z t) : candidate 19 z t := by
  have lot := gap_67 Pt (by omega)
  have h : Covers 19 67 71 1 19 z t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c122 L roots)) lb).elim

theorem case_19_61 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 61≤z) (hyp : feasible 19 z t) : candidate 19 z t := by
  by_cases eq : z=61
  · subst z
    exact case_19_61_67 Pt (gap_61 Pt (by omega)) hyp
  · exact case_19_67 Pz Pt ltt (gap_61 Pz (by omega)) hyp

theorem case_19_59 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 59≤z) (hyp : feasible 19 z t) : candidate 19 z t := by
  by_cases eq : z=59
  · subst z
    exact case_19_59_61 Pt (gap_59 Pt (by omega)) hyp
  · exact case_19_61 Pz Pt ltt (gap_59 Pz (by omega)) hyp

theorem case_19_53 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 53≤z) (hyp : feasible 19 z t) : candidate 19 z t := by
  by_cases eq : z=53
  · subst z
    exact case_19_53_59 Pt (gap_53 Pt (by omega)) hyp
  · exact case_19_59 Pz Pt ltt (gap_53 Pz (by omega)) hyp

theorem case_19_47 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 47≤z) (hyp : feasible 19 z t) : candidate 19 z t := by
  by_cases eq : z=47
  · subst z
    exact case_19_47_53 Pt (gap_47 Pt (by omega)) hyp
  · exact case_19_53 Pz Pt ltt (gap_47 Pz (by omega)) hyp

theorem case_19_43 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 43≤z) (hyp : feasible 19 z t) : candidate 19 z t := by
  by_cases eq : z=43
  · subst z
    exact case_19_43_47 Pt (gap_43 Pt (by omega)) hyp
  · exact case_19_47 Pz Pt ltt (gap_43 Pz (by omega)) hyp

theorem case_19_41 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 41≤z) (hyp : feasible 19 z t) : candidate 19 z t := by
  by_cases eq : z=41
  · subst z
    exact case_19_41_43 Pt (gap_41 Pt (by omega)) hyp
  · exact case_19_43 Pz Pt ltt (gap_41 Pz (by omega)) hyp

theorem case_19_37 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 37≤z) (hyp : feasible 19 z t) : candidate 19 z t := by
  by_cases eq : z=37
  · subst z
    exact case_19_37_41 Pt (gap_37 Pt (by omega)) hyp
  · exact case_19_41 Pz Pt ltt (gap_37 Pz (by omega)) hyp

theorem case_19_31 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 31≤z) (hyp : feasible 19 z t) : candidate 19 z t := by
  by_cases eq : z=31
  · subst z
    exact case_19_31_37 Pt (gap_31 Pt (by omega)) hyp
  · exact case_19_37 Pz Pt ltt (gap_31 Pz (by omega)) hyp

theorem case_19_29 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 29≤z) (hyp : feasible 19 z t) : candidate 19 z t := by
  by_cases eq : z=29
  · subst z
    exact case_19_29_31 Pt (gap_29 Pt (by omega)) hyp
  · exact case_19_31 Pz Pt ltt (gap_29 Pz (by omega)) hyp

theorem case_19_23 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 23≤z) (hyp : feasible 19 z t) : candidate 19 z t := by
  by_cases eq : z=23
  · subst z
    exact case_19_23_29 Pt (gap_23 Pt (by omega)) hyp
  · exact case_19_29 Pz Pt ltt (gap_23 Pz (by omega)) hyp

theorem case_23_29_31 {t : ℕ} (Pt : Nat.Prime t) (lo : 31≤t) (hyp : feasible 23 29 t) : candidate 23 29 t := by
  have h : Covers 23 29 31 2 23 29 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c123 L roots)) lb).elim

theorem case_23_31_37 {t : ℕ} (Pt : Nat.Prime t) (lo : 37≤t) (hyp : feasible 23 31 t) : candidate 23 31 t := by
  have h : Covers 23 31 37 2 23 31 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c124 L roots)) lb).elim

theorem case_23_37 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 37≤z) (hyp : feasible 23 z t) : candidate 23 z t := by
  have lot := gap_37 Pt (by omega)
  have h : Covers 23 37 41 1 23 z t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c125 L roots)) lb).elim

theorem case_23_31 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 31≤z) (hyp : feasible 23 z t) : candidate 23 z t := by
  by_cases eq : z=31
  · subst z
    exact case_23_31_37 Pt (gap_31 Pt (by omega)) hyp
  · exact case_23_37 Pz Pt ltt (gap_31 Pz (by omega)) hyp

theorem case_23_29 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 29≤z) (hyp : feasible 23 z t) : candidate 23 z t := by
  by_cases eq : z=29
  · subst z
    exact case_23_29_31 Pt (gap_29 Pt (by omega)) hyp
  · exact case_23_31 Pz Pt ltt (gap_29 Pz (by omega)) hyp

theorem case_29_31_37 {t : ℕ} (Pt : Nat.Prime t) (lo : 37≤t) (hyp : feasible 29 31 t) : candidate 29 31 t := by
  have h : Covers 29 31 37 2 29 31 t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c126 L roots)) lb).elim

theorem case_29_37 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 37≤z) (hyp : feasible 29 z t) : candidate 29 z t := by
  have lot := gap_37 Pt (by omega)
  have h : Covers 29 37 41 1 29 z t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c127 L roots)) lb).elim

theorem case_29_31 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 31≤z) (hyp : feasible 29 z t) : candidate 29 z t := by
  by_cases eq : z=31
  · subst z
    exact case_29_31_37 Pt (gap_31 Pt (by omega)) hyp
  · exact case_29_37 Pz Pt ltt (gap_31 Pz (by omega)) hyp

theorem case_31_37 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 37≤z) (hyp : feasible 31 z t) : candidate 31 z t := by
  have lot := gap_37 Pt (by omega)
  have h : Covers 31 37 41 1 31 z t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c128 L roots)) lb).elim

theorem case_37_41 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 41≤z) (hyp : feasible 37 z t) : candidate 37 z t := by
  have lot := gap_41 Pt (by omega)
  have h : Covers 37 41 43 1 37 z t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c129 L roots)) lb).elim

theorem case_41_43 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 43≤z) (hyp : feasible 41 z t) : candidate 41 z t := by
  have lot := gap_43 Pt (by omega)
  have h : Covers 41 43 47 1 41 z t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c130 L roots)) lb).elim

theorem case_43_47 {z t : ℕ} (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltt : z<t) (lo : 47≤z) (hyp : feasible 43 z t) : candidate 43 z t := by
  have lot := gap_47 Pt (by omega)
  have h : Covers 43 47 53 1 43 z t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c131 L roots)) lb).elim

theorem case_47 {r z t : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltz : r<z) (ltt : z<t) (lo : 47≤r) (hyp : feasible r z t) : candidate r z t := by
  have loz := gap_47 Pz (by omega)
  have lot := gap_53 Pt (by omega)
  have h : Covers 47 53 59 0 r z t := by constructor <;> omega
  obtain ⟨L,lb,roots⟩ := hyp
  exact ((not_le_of_gt (interval_product h c132 L roots)) lb).elim

theorem case_43 {r z t : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltz : r<z) (ltt : z<t) (lo : 43≤r) (hyp : feasible r z t) : candidate r z t := by
  by_cases eq : r=43
  · subst r
    exact case_43_47 Pz Pt ltt (gap_43 Pz (by omega)) hyp
  · exact case_47 Pr Pz Pt ltz ltt (gap_43 Pr (by omega)) hyp

theorem case_41 {r z t : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltz : r<z) (ltt : z<t) (lo : 41≤r) (hyp : feasible r z t) : candidate r z t := by
  by_cases eq : r=41
  · subst r
    exact case_41_43 Pz Pt ltt (gap_41 Pz (by omega)) hyp
  · exact case_43 Pr Pz Pt ltz ltt (gap_41 Pr (by omega)) hyp

theorem case_37 {r z t : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltz : r<z) (ltt : z<t) (lo : 37≤r) (hyp : feasible r z t) : candidate r z t := by
  by_cases eq : r=37
  · subst r
    exact case_37_41 Pz Pt ltt (gap_37 Pz (by omega)) hyp
  · exact case_41 Pr Pz Pt ltz ltt (gap_37 Pr (by omega)) hyp

theorem case_31 {r z t : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltz : r<z) (ltt : z<t) (lo : 31≤r) (hyp : feasible r z t) : candidate r z t := by
  by_cases eq : r=31
  · subst r
    exact case_31_37 Pz Pt ltt (gap_31 Pz (by omega)) hyp
  · exact case_37 Pr Pz Pt ltz ltt (gap_31 Pr (by omega)) hyp

theorem case_29 {r z t : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltz : r<z) (ltt : z<t) (lo : 29≤r) (hyp : feasible r z t) : candidate r z t := by
  by_cases eq : r=29
  · subst r
    exact case_29_31 Pz Pt ltt (gap_29 Pz (by omega)) hyp
  · exact case_31 Pr Pz Pt ltz ltt (gap_29 Pr (by omega)) hyp

theorem case_23 {r z t : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltz : r<z) (ltt : z<t) (lo : 23≤r) (hyp : feasible r z t) : candidate r z t := by
  by_cases eq : r=23
  · subst r
    exact case_23_29 Pz Pt ltt (gap_23 Pz (by omega)) hyp
  · exact case_29 Pr Pz Pt ltz ltt (gap_23 Pr (by omega)) hyp

theorem case_19 {r z t : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltz : r<z) (ltt : z<t) (lo : 19≤r) (hyp : feasible r z t) : candidate r z t := by
  by_cases eq : r=19
  · subst r
    exact case_19_23 Pz Pt ltt (gap_19 Pz (by omega)) hyp
  · exact case_23 Pr Pz Pt ltz ltt (gap_19 Pr (by omega)) hyp

theorem case_17 {r z t : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltz : r<z) (ltt : z<t) (lo : 17≤r) (hyp : feasible r z t) : candidate r z t := by
  by_cases eq : r=17
  · subst r
    exact case_17_19 Pz Pt ltt (gap_17 Pz (by omega)) hyp
  · exact case_19 Pr Pz Pt ltz ltt (gap_17 Pr (by omega)) hyp

theorem case_13 {r z t : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltz : r<z) (ltt : z<t) (lo : 13≤r) (hyp : feasible r z t) : candidate r z t := by
  by_cases eq : r=13
  · subst r
    exact case_13_17 Pz Pt ltt (gap_13 Pz (by omega)) hyp
  · exact case_17 Pr Pz Pt ltz ltt (gap_13 Pr (by omega)) hyp

theorem case_11 {r z t : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltz : r<z) (ltt : z<t) (lo : 11≤r) (hyp : feasible r z t) : candidate r z t := by
  by_cases eq : r=11
  · subst r
    exact case_11_13 Pz Pt ltt (gap_11 Pz (by omega)) hyp
  · exact case_13 Pr Pz Pt ltz ltt (gap_11 Pr (by omega)) hyp

theorem case_7 {r z t : ℕ} (Pr : Nat.Prime r) (Pz : Nat.Prime z) (Pt : Nat.Prime t) (ltz : r<z) (ltt : z<t) (lo : 7≤r) (hyp : feasible r z t) : candidate r z t := by
  by_cases eq : r=7
  · subst r
    exact case_7_11 Pz Pt ltt (gap_7 Pz (by omega)) hyp
  · exact case_11 Pr Pz Pt ltz ltt (gap_7 Pr (by omega)) hyp

end NoFiveGrid

/- Exponent restrictions for the last candidate set of three repeated primes. -/

namespace NoFiveLastTriple
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_odd fact_pos two_src le_fact_of_sq)

set_option maxRecDepth 8192 in
theorem exponents {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3=1)
    (odd : padicValNat 2 n%2=1) (nf : ¬5∣n)
    (sqrs : ∀ p, p∈({11,17,19}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) :
    (n.factorization 11=2 ∨ 4≤n.factorization 11) ∧
      4≤n.factorization 17 ∧ 4≤n.factorization 19 := by
  have even := (branch_odd hn sqrs h3 odd).2.2.1
  have repdata {q : ℕ} (hq : q∈({11,17,19}:Finset ℕ)) : q∣n ∧ 2≤n.factorization q := by
    obtain ⟨pr,_,dd⟩ := (sqrs q).mp hq
    exact ⟨dvd_trans (dvd_pow_self q (by decide : 2≠0)) dd,(pr.pow_dvd_iff_le_factorization hn.2.ne').mp dd⟩
  have simple {q : ℕ} (qp : q.Prime) (q2 : q≠2) (out : q∉({11,17,19}:Finset ℕ))
      (dq : q∣n) : n.factorization q=1 := by
    have pos := fact_pos (Nat.mem_primeFactors.mpr ⟨qp,dq,hn.2.ne'⟩)
    by_contra hh
    exact out ((sqrs q).mpr ⟨qp,q2,(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have r11 := repdata (q:=11) (by decide)
  have r17 := repdata (q:=17) (by decide)
  have r19 := repdata (q:=19) (by decide)
  have e11 := even 11 (by decide) (by decide)
  have e17 := even 17 (by decide) (by decide)
  have n17 : n.factorization 17≠2 := by
    intro eq
    exact nf (Erdos1052H2R3.factor_dvd_n (d:=2) hn (by decide : Nat.Prime 17) r17.1
      (by decide : Nat.Prime 5) (by decide) (by rw [eq]) (by decide))
  refine ⟨by omega,by omega,?_⟩
  by_contra small
  have eq : n.factorization 19=2 ∨ n.factorization 19=3 := by omega
  cases eq with
  | inr e =>
    exact nf (Erdos1052H2R3.factor_dvd_n (d:=1) hn (by decide : Nat.Prime 19) r19.1
      (by decide : Nat.Prime 5) (by decide) (by rw [e]) (by decide))
  | inl e =>
    have d181 := Erdos1052H2R3.factor_dvd_n (d:=2) hn (by decide : Nat.Prime 19) r19.1
      (by decide : Nat.Prime 181) (by decide) (by rw [e]) (by decide)
    have s181 := simple (by decide : Nat.Prime 181) (by decide) (by decide) d181
    have d13 := Erdos1052H2R3.factor_dvd_n (d:=1) hn (by decide : Nat.Prime 181) d181
      (by decide : Nat.Prime 13) (by decide) (by rw [s181]) (by decide)
    have s13 := simple (by decide : Nat.Prime 13) (by decide) (by decide) d13
    have twice := two_src (c:=7) hn (Nat.mem_primeFactors.mpr ⟨by decide,d181,hn.2.ne'⟩)
      (Nat.mem_primeFactors.mpr ⟨by decide,d13,hn.2.ne'⟩) (by decide)
      (by rw [s181] <;> decide) (by rw [s13] <;> decide)
    have le := le_fact_of_sq hn.2.ne' (by decide : Nat.Prime 7) (by decide) twice
    have inS := (sqrs 7).mpr ⟨by decide,by decide,((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization hn.2.ne').mpr le⟩
    exact (by decide : 7∉({11,17,19}:Finset ℕ)) inS

end NoFiveLastTriple

/- Exact path weights for the two residual triples. -/

namespace NoFiveLocal
open NoFive (eligible_of_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B B_step B_anti two_mul_le)

def D (z : ℕ) := if z=13 then 100 else 800
def H (z : ℕ) := if z=13 then 500 else 10000

def ok (z p : ℕ) : Bool :=
  NoFive.eligible p && decide (p≠11 ∧ p≠z ∧ p≠19) &&
    [59,61,67,71,73,79,83,89,97].all (fun d => decide (p=d ∨ p%d≠0))

theorem ok_of_prime {z p : ℕ} (pr : p.Prime) (hb : 7≤p) (hm : p%6=1) (hf : p%5≠4)
    (h11 : p≠11) (hz : p≠z) (h19 : p≠19) : ok z p := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨eligible_of_prime pr hb hm hf,h11,hz,h19⟩,?_⟩
  intro d hd
  have big : 1<d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    omega
  by_cases e : p=d
  · exact Or.inl e
  · right
    intro h
    have := (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero h)
    omega

def env (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

def weights13 (p : ℕ) : ℚ :=
  match p with
  | 97 => 49/48
  | 73 => 9287/9125
  | 67 => 8534/8375
  | 61 => 248/243
  | 43 => 5522/5375
  | 37 => 9538/9125
  | 31 => 256/243
  | 7 => 7/6
  | q => env q

def weights17 (p : ℕ) : ℚ :=
  match p with
  | 787 => 985197/983750
  | 757 => 1895379/1892500
  | 751 => 3008/3003
  | 733 => 1835367/1832500
  | 727 => 364/363
  | 691 => 346/345
  | 673 => 2359/2355
  | 661 => 331/330
  | 643 => 1127/1125
  | 631 => 395079/394375
  | 613 => 2456/2451
  | 607 => 304/303
  | 601 => 301/300
  | 577 => 289/288
  | 571 => 2288/2283
  | 547 => 274/273
  | 541 => 2168/2163
  | 523 => 917/915
  | 487 => 305061/304375
  | 463 => 406/405
  | 457 => 1603/1599
  | 433 => 1736/1731
  | 421 => 1055211/1052500
  | 397 => 1393/1389
  | 373 => 2431/2424
  | 367 => 460092/458125
  | 337 => 2366/2355
  | 331 => 166/165
  | 313 => 1256/1251
  | 307 => 2464/2451
  | 283 => 355071/353750
  | 277 => 973/969
  | 271 => 2176/2163
  | 241 => 847/843
  | 223 => 896/891
  | 211 => 265053/263125
  | 193 => 776/771
  | 181 => 728/723
  | 163 => 656/651
  | 157 => 1264/1251
  | 151 => 133/132
  | 127 => 112/111
  | 103 => 416/411
  | 97 => 784/771
  | 73 => 259/255
  | 67 => 119/117
  | 61 => 217/213
  | 43 => 77/75
  | 37 => 266/255
  | 31 => 224/213
  | 13 => 448/411
  | 7 => 512/411
  | q => env q

def w (z p : ℕ) : ℚ :=
  if D z<p then env p else if z=13 then weights13 p else weights17 p

def Small (z : ℕ) : Prop := ∀ c : Fin (D z+1), ok z c.val →
  1+1/(c.val:ℚ) ≤ w z c.val ∧ w z c.val ≤ env c.val ∧
  (1+1/(c.val:ℚ))*(((H z:ℚ)+2)/(H z:ℚ)) ≤ w z c.val

def Edges (z : ℕ) : Prop := ∀ c : Fin (D z+1), ok z c.val → ∀ u : Fin (H z/42+1),
  let p := (6*u.val+2)*c.val-1
  p≤H z → ok z p → (1+1/(c.val:ℚ))*w z p ≤ w z c.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem small_13 : Small 13 := by unfold Small; decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem small_17 : Small 17 := by unfold Small; decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem edges_13 : Edges 13 := by unfold Edges; decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem edges_17 : Edges 17 := by unfold Edges; decide +kernel

theorem bounds {z p : ℕ} (zz : z=13 ∨ z=17) (hb : 7≤p) (hp : ok z p) :
    1+1/(p:ℚ)≤w z p ∧ w z p≤env p := by
  by_cases h : D z<p
  · rw [w,if_pos h]
    exact ⟨one_add_le_B (by omega),le_rfl⟩
  have sm : Small z := zz.elim (fun e => e ▸ small_13) (fun e => e ▸ small_17)
  have ret := sm ⟨p,by omega⟩ hp
  exact ⟨ret.1,ret.2.1⟩

theorem step {z c p : ℕ} (zz : z=13 ∨ z=17) (cp : c.Prime) (cb : 7≤c) (cm : c%6=1)
    (pp : p.Prime) (pb : 7≤p) (pm : p%6=1) (div : c∣p+1) (oc : ok z c) (op : ok z p) :
    (1+1/(c:ℚ))*w z p≤w z c := by
  have le := two_mul_le cp (by omega) pp (by omega) div
  by_cases bc : D z<c
  · rw [w,if_pos (by omega : D z<p),w,if_pos bc]
    exact B_step (by omega) le
  have sm : Small z := zz.elim (fun e => e ▸ small_13) (fun e => e ▸ small_17)
  have hb : 1≤H z ∧ D z≤H z := by rcases zz with rfl|rfl <;> decide
  by_cases bp : H z<p
  · rw [w,if_pos (by omega : D z<p)]
    have Hbig : 7≤H z := by rcases zz with rfl|rfl <;> decide
    have anti := B_anti (a:=H z+1) (b:=p) (by omega) (by omega)
    have eq : env (H z+1)=((H z:ℚ)+2)/(H z:ℚ) := by
      simp only [env,Nat.cast_add,Nat.cast_one]
      congr 1 <;> ring
    change env p≤env (H z+1) at anti
    rw [eq] at anti
    exact (mul_le_mul_of_nonneg_left anti (by positivity)).trans (sm ⟨c,by omega⟩ oc).2.2
  obtain ⟨u,hu⟩ := div
  have um : u%6=2 := by
    have eq := congrArg (fun x : ℕ => x%6) hu
    change (p+1)%6=(c*u)%6 at eq
    rw [Nat.add_mod,Nat.mul_mod,cm,pm] at eq
    simpa using eq.symm
  have m7 := Nat.mul_le_mul_right u cb
  let t : Fin (H z/42+1) := ⟨u/6,by omega⟩
  have et : 6*t.val+2=u := by dsimp [t]; omega
  have pe : (6*t.val+2)*c-1=p := by rw [et,mul_comm,←hu]; omega
  have E : Edges z := zz.elim (fun e => e ▸ edges_13) (fun e => e ▸ edges_17)
  have tab := E ⟨c,by omega⟩ oc t
  dsimp only at tab
  rw [pe] at tab
  exact tab (by omega) op

end NoFiveLocal

/- Final path products, including a multiplicative bound for the valuation budget. -/

namespace NoFiveLocal
open Finset NoFiveGrid

def adjusted (z : ℕ) (scale : ℚ) (v : Index) : ℚ :=
  max 1 (w z (cell 11 z 19 v-1)/scale^v.1.2)

def cap (z : ℕ) (scale : ℚ) (v : Index) : ℚ :=
  if ok z (cell 11 z 19 v-1) then adjusted z scale v else 1

def lead (z e f g : ℕ) : ℚ :=
  (1+(1:ℚ)/2^23)*(4/3)*(1+1/(11:ℚ)^e)*(1+1/(z:ℚ)^f)*(1+1/(19:ℚ)^g)

def checkedLocal (z e f g K B : ℕ) (x : ℚ) : Bool :=
  let U := cells 11 z 19 K
  let d := delta 11 z 19 U
  decide (d<1 ∧ lead z e f g*x^B*(∏ v∈U,cap z x v)<2*(1-d))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
theorem final_13 : checkedLocal 13 2 2 2 10000 0 1 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
theorem final_17_large : checkedLocal 17 4 4 4 100000 0 1 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
theorem final_17_two : checkedLocal 17 2 4 4 100000 2 (1003/1000) := by decide +kernel

theorem local_bound {z e f g K B : ℕ} {x : ℚ} (zz : z=13 ∨ z=17)
    (xx : 1≤x) (chk : checkedLocal z e f g K B x) (L : Finset ℕ)
    (roots : ∀ p∈L, ok z p ∧ 7≤p ∧ ∃ v : Index,p+1=cell 11 z 19 v)
    (budget : x=1 ∨ ∑ p∈L,(p+1).factorization 11 ≤ B) :
    lead z e f g*(∏ p∈L,w z p)<2 := by
  classical
  let U := cells 11 z 19 K
  let d := delta 11 z 19 U
  have chk' : d<1 ∧ lead z e f g*x^B*(∏ v∈U,cap z x v)<2*(1-d) := by
    simpa only [checkedLocal,U,d,decide_eq_true_eq] using chk
  have ex : ∀ p, ∃ v : Index,p∈L → p+1=cell 11 z 19 v := by
    intro p
    by_cases hp : p∈L
    · obtain ⟨v,fv⟩ := (roots p hp).2.2
      exact ⟨v,fun _ => fv⟩
    · exact ⟨((0,0),(0,0)),fun hh => (hp hh).elim⟩
  choose idx form using ex
  let F := L.image idx
  have inj : Set.InjOn idx L := by
    intro p hp q hq eq
    have left := form p hp
    rw [eq,←form q hq] at left
    omega
  have eqp {p} (hp:p∈L) : cell 11 z 19 (idx p)-1=p := by have := form p hp; omega
  have xp : 0<x := by linarith
  have adj {p} (hp:p∈L) : adjusted z x (idx p) ≤ w z p := by
    have pb := (roots p hp).2.1
    have low := (bounds zz pb (roots p hp).1).1
    have one : 1≤w z p := (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/p)).trans low
    simp only [adjusted,eqp hp,max_le_iff]
    exact ⟨one,div_le_self (zero_le_one.trans one) (one_le_pow₀ xx)⟩
  have ub := grid_bound F U (adjusted z x) (cap z x) (fun v => (1:ℚ)/cell 11 z 19 v)
    (mass 11 z 19) (fun A => total A (by decide) (by omega) (by decide))
    (fun _ _ => le_max_left ..)
    (fun v hv => by unfold cap; split <;> first | exact le_max_left .. | exact le_rfl)
    (by intro v hv _; obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
        simp only [cap,eqp hp,if_pos (roots p hp).1]; exact le_rfl)
    (by
      intro v hv _
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      have pb := (roots p hp).2.1
      have pq : (7:ℚ)≤p := by exact_mod_cast pb
      have hi := (bounds zz pb (roots p hp).1).2
      have b : env p ≤ 1+4/((p:ℚ)+1) := by
        unfold env
        field_simp [(show (0:ℚ)<p-1 by linarith),(show (0:ℚ)<p+1 by linarith)]
        nlinarith
      rw [←form p hp,Nat.cast_add,Nat.cast_one,mul_one_div]
      linarith [adj hp])
    chk'.1
  change (∏ v∈F,adjusted z x v) ≤ (∏ v∈U,cap z x v)/(1-d) at ub
  dsimp only [F] at ub
  rw [prod_image inj] at ub
  have bp : (∏ p∈L,x^(idx p).1.2)≤x^B := by
    rw [prod_pow_eq_pow_sum]
    rcases budget with rfl|hb
    · simp
    apply pow_le_pow_right₀ xx
    apply le_trans _ hb
    apply sum_le_sum
    intro p hp
    apply ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
    rw [form p hp]
    unfold cell
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
  have lb : (∏ p∈L,w z p) ≤ (∏ p∈L,x^(idx p).1.2)*(∏ p∈L,adjusted z x (idx p)) := by
    rw [←prod_mul_distrib]
    apply prod_le_prod
    · intro p hp
      exact le_trans (by positivity : 0≤1+1/(p:ℚ)) (bounds zz (roots p hp).2.1 (roots p hp).1).1
    · intro p hp
      have bound : w z p/x^(idx p).1.2 ≤ adjusted z x (idx p) := by
        simp only [adjusted,eqp hp]
        exact le_max_right .. 
      simpa only [mul_comm] using (div_le_iff₀ (pow_pos xp _)).mp bound
  have est := lb.trans (mul_le_mul bp ub (prod_nonneg fun _ _ => zero_le_one.trans (le_max_left ..)) (by positivity))
  have step := mul_le_mul_of_nonneg_left est (by unfold lead; positivity : 0≤lead z e f g)
  apply lt_of_le_of_lt step
  rw [←mul_assoc,←mul_div_assoc]
  exact (div_lt_iff₀ (by linarith [chk'.1])).mpr chk'.2

end NoFiveLocal

/- Exactly three repeated odd primes are impossible in the odd-exponent no-five branch. -/

namespace NoFiveThree
open Finset
open NoFiveGrid (Index cell)
open NoFiveLocal (ok w lead ok_of_prime checkedLocal)

theorem finish_case {n z e f g K B : ℕ} {x : ℚ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3=1)
    (nf : ¬5∣n) (odd : padicValNat 2 n%2=1) (zz : z=13 ∨ z=17)
    (sqrs : ∀ q,q∈({11,z,19}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (ee : e≤n.factorization 11) (ef : f≤n.factorization z) (eg : g≤n.factorization 19)
    (chk : checkedLocal z e f g K B x) (xx : 1≤x) (budget : x=1 ∨ n.factorization 11≤B) : False := by
  classical
  let S : Finset ℕ := {11,z,19}
  have hs : ∀ q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n := sqrs
  have hz : 11<z := by omega
  have ht : z<19 := by omega
  have ro := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_odd hn hs h3 odd
  have hc : 2≤S.card := by rcases zz with rfl|rfl <;> decide
  have ha := Erdos1052H2R3.a_ge_23_of_not_five hn hs hc h3 odd ro.1 ro.2.1 nf
  let E := fun q : ℕ => if q=11 then e else if q=z then f else g
  have hE : ∀ q∈S,E q≤n.factorization q := by
    intro q hq
    simp only [S,mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    · simpa [E] using ee
    · simpa [E,hz.ne'] using ef
    · simpa [E,ht.ne'] using eg
  have low := NoFiveArbitrary.general_abundance (b:=23) hn h3 (by decide) ha hs E hE
  let good := fun p : ℕ => p≠11 ∧ p≠z ∧ p≠19
  have good_iff {p} : good p ↔ p∉S := by simp [good,S,not_or]
  obtain ⟨L,sub,roots,forestBound⟩ := NoFiveArbitrary.forest hn hs nf ro.2.1 good
    (fun _ _ _ _ ho => good_iff.mpr ho) (w z)
    (fun p pp pb pm pf gg => (NoFiveLocal.bounds zz pb (ok_of_prime pp pb pm pf gg.1 gg.2.1 gg.2.2)).1)
    (fun c p cp cb cm cf pp pb pm pf div cg pg => NoFiveLocal.step zz cp cb cm pp pb pm div
      (ok_of_prime cp cb cm cf cg.1 cg.2.1 cg.2.2) (ok_of_prime pp pb pm pf pg.1 pg.2.1 pg.2.2))
  have upper := NoFiveLocal.local_bound zz xx chk L (by
    intro p hp
    obtain ⟨pp,pb,pm,pf,_,gp,sup⟩ := roots p hp
    obtain ⟨i,j,k,h,form⟩ := NoFiveThirdActual.four_form (pp.odd_of_ne_two (by omega)) (by decide : 7≤11) hz ht sup
    exact ⟨ok_of_prime pp pb pm pf gp.1 gp.2.1 gp.2.2,pb,((i,j),(k,h)),form⟩) (by
    rcases budget with h|h
    · exact Or.inl h
    right
    apply le_trans _ h
    apply NoFiveArbitrary.root_budget hn (by decide : Nat.Prime 11) (by decide) L
    · exact fun p hp => mem_of_mem_erase (mem_filter.mp (sub hp)).1
    · intro p hp
      obtain ⟨pp,pb,_,_,out,_⟩ := roots p hp
      have mem := mem_of_mem_erase (mem_filter.mp (sub hp)).1
      have pos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos mem
      by_contra bad
      exact out ((hs p).mpr ⟨pp,by omega,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩))
  apply not_le_of_gt upper
  have big := low.trans (mul_le_mul_of_nonneg_left forestBound (by positivity))
  simpa [lead,S,E,hz.ne,hz.ne',ht.ne,ht.ne',mul_assoc] using big

theorem no_three {n r z t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (nf : ¬5∣n) (odd : padicValNat 2 n%2=1)
    (hr : 7≤r) (hz : r<z) (ht : z<t)
    (sqrs : ∀ q,q∈({r,z,t}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n) : False := by
  have feasible := NoFiveGrid.feasible_of_perfect hn h3 nf odd hr hz ht sqrs
  have prime (q) (mem : q∈({r,z,t}:Finset ℕ)) := ((sqrs q).mp mem).1
  obtain ⟨rfl,hz',rfl⟩ := NoFiveGrid.case_7 (prime r (by simp)) (prime z (by simp))
    (prime t (by simp)) hz ht hr feasible
  have sq (q) (mem : q∈({11,z,19}:Finset ℕ)) : 2≤n.factorization q := by
    obtain ⟨pr,_,dd⟩ := (sqrs q).mp mem
    exact (pr.pow_dvd_iff_le_factorization hn.2.ne').mp dd
  rcases hz' with rfl|rfl
  · exact finish_case hn h3 nf odd (Or.inl rfl) sqrs (sq 11 (by decide)) (sq 13 (by decide))
      (sq 19 (by decide)) NoFiveLocal.final_13 (by norm_num) (Or.inl rfl)
  · obtain ⟨e11,e17,e19⟩ := NoFiveLastTriple.exponents hn h3 odd nf sqrs
    rcases e11 with e|e
    · exact finish_case hn h3 nf odd (Or.inr rfl) sqrs e.ge e17 e19
        NoFiveLocal.final_17_two (by norm_num) (Or.inr e.le)
    · exact finish_case hn h3 nf odd (Or.inr rfl) sqrs e e17 e19
        NoFiveLocal.final_17_large (by norm_num) (Or.inl rfl)

theorem card_ne_three {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (nf : ¬5∣n) (odd : padicValNat 2 n%2=1)
    (sqrs : ∀ q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) : S.card≠3 := by
  intro card
  let v := S.orderIsoOfFin card
  let r := (v 0).val
  let z := (v 1).val
  let t := (v 2).val
  have hz : r<z := v.strictMono (by decide : (0:Fin 3)<1)
  have ht : z<t := v.strictMono (by decide : (1:Fin 3)<2)
  have eq : S=({r,z,t}:Finset ℕ) := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi⟩ := v.surjective ⟨p,hp⟩
      have val := congrArg Subtype.val hi
      fin_cases i <;> simp_all [r,z,t]
    · intro hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl
      · exact (v 0).property
      · exact (v 1).property
      · exact (v 2).property
  have ⟨rp,r2,rd⟩ := (sqrs r).mp (v 0).property
  have hr : 7≤r := by
    by_contra hh
    have r5 : r≠5 := by intro e; rw [e] at rd; exact nf (dvd_trans (by decide : 5∣5^2) rd)
    have r3 : r≠3 := by
      intro e
      rw [e] at rd
      have := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp rd
      omega
    interval_cases r <;> first | omega | norm_num at rp
  exact no_three hn h3 nf odd hr hz ht (eq ▸ sqrs)

end NoFiveThree

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro n S hn h3 nf odd sqrs
  exact NoFiveThree.card_ne_three hn h3 nf odd sqrs
