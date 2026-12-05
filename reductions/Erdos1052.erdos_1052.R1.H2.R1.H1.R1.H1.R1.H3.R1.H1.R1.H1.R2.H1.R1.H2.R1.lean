import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1

/-! Remove the supplier paths above five and seven. The terminal forest and grid estimates are adapted from PR 45774 by zarnab222-dev, building on strantalis and adammcarter. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
lemma continuation_certificate (E : Finset ℕ) (em : E∈({{11,17,23},{11,17,31},{11,17,47,53},{11,23,31,47},{11,23,31,53},{17,23,31,47,53}}:Finset (Finset ℕ))) : ∃ continuation : ℕ → ℚ,
    (∀ {p : ℕ}, 3 < p → 1 ≤ continuation p) ∧ (∀ p : ℕ, continuation p ≤ (p:ℚ)/(p-1)) ∧
    (∀ {q p : ℕ}, 3 < q → p.Prime → q ∣ p+1 → 2*q ≤ p+1 → ((p:ℚ)+1)/p * continuation p ≤ continuation q) ∧
    (∏ x ∈ (range 10) ×ˢ (range 7), (fun x : ℕ × ℕ =>
      let p : ℕ := 2^(x.1+1)*3^x.2-1
      if 3 < p ∧ p∉E ∧ p.minFac = p then ((p:ℚ)+1)/p * continuation p else 1) x) < 19797/10000 := by
  let baseline (p : ℕ) : ℚ := (p:ℚ)/(p-1)

  let keys : List ℕ := [7,13,5, 11, 17, 19, 23, 31, 37, 43, 47, 53, 61, 67, 71, 73, 107, 127, 137, 191, 211, 257, 281, 283, 383, 421, 431, 487, 547, 647, 761, 863, 971, 1093, 1123, 1151, 1697]

  let continuation (p : ℕ) : ℚ :=
    min (baseline p) (if p ∈ keys then
      if p = 7 then 56/51 else
      if p = 13 then 52/51 else
      if p = 5 then 56/51 else
      if p = 11 then 1584/1541 else
      if p = 17 then 51/50 else
      if p = 19 then 266/255 else
      if p = 23 then 138023/136625 else
      if p = 31 then 2976/2921 else
      if p = 37 then 259/255 else
      if p = 43 then 1548/1541 else
      if p = 47 then 423/421 else
      if p = 53 then 2544/2525 else
      if p = 61 then 2928/2921 else
      if p = 67 then 201/200 else
      if p = 71 then 2556/2545 else
      if p = 73 then 511/510 else
      if p = 107 then 321/320 else
      if p = 127 then 762127/761000 else
      if p = 137 then 822137/819750 else
      if p = 191 then 2101/2100 else
      if p = 211 then 2532/2525 else
      if p = 257 then 1542/1541 else
      if p = 281 then 843/842 else
      if p = 283 then 2547/2545 else
      if p = 383 then 766/765 else
      if p = 421 then 2526/2525 else
      if p = 431 then 862/861 else
      if p = 487 then 2922/2921 else
      if p = 547 then 3282547/3279000 else
      if p = 647 then 1941/1940 else
      if p = 761 then 6001/6000 else
      if p = 863 then 4315/4314 else
      if p = 971 then 6001/6000 else
      if p = 1093 then 6001/6000 else
      if p = 1123 then 3369/3368 else
      if p = 1151 then 2302/2301 else
      if p = 1697 then 5091/5090 else
      baseline p else baseline p)


  have continuation_le (p : ℕ) : continuation p ≤ baseline p := min_le_left _ _

  have baseline_one {p : ℕ} (hp : 3 < p) : 1 ≤ baseline p := by
    have h : (3:ℚ) < p := by exact_mod_cast hp
    dsimp only [baseline]
    apply (le_div_iff₀ (by linarith)).mpr
    linarith

  let rowOK (q : ℕ) : Bool :=
    decide (1 ≤ continuation q ∧ (32*(q:ℚ))/(32*q-2) ≤ continuation q ∧
      ∀ k : Fin 32, 2 ≤ k.val → (q*k.val-1).minFac = q*k.val-1 →
        ((↑(q*k.val-1 : ℕ):ℚ)+1)/(↑(q*k.val-1 : ℕ):ℚ) * continuation (q*k.val-1) ≤ continuation q)

  have rows_ok : keys.all rowOK = true := by
    dsimp only [rowOK,keys,continuation,baseline]
    decide +kernel

  have valid {q : ℕ} (hq : q ∈ keys) :
      1 ≤ continuation q ∧ (32*(q:ℚ))/(32*q-2) ≤ continuation q ∧
      ∀ k : Fin 32, 2 ≤ k.val → (q*k.val-1).minFac = q*k.val-1 →
        ((↑(q*k.val-1 : ℕ):ℚ)+1)/(↑(q*k.val-1 : ℕ):ℚ) * continuation (q*k.val-1) ≤ continuation q := by
    have h := List.all_eq_true.mp rows_ok q hq
    exact of_decide_eq_true h

  have continuation_one {p : ℕ} (hp : 3 < p) : 1 ≤ continuation p := by
    by_cases h : p ∈ keys
    · exact (valid h).1
    · simpa only [continuation,if_neg h,min_self] using baseline_one hp

  have forest_edge {q p : ℕ} (hq : 3 < q) (hp : p.Prime)
      (hd : q ∣ p+1) (he : 2*q ≤ p+1) :
      ((p:ℚ)+1)/p * continuation p ≤ continuation q := by
    have pq : (1:ℚ) < p := by exact_mod_cast (show 1 < p by omega)
    have qq : (3:ℚ) < q := by exact_mod_cast hq
    have hle : ((p:ℚ)+1)/p * continuation p ≤ ((p:ℚ)+1)/(p-1) := by
      have := mul_le_mul_of_nonneg_left (continuation_le p) (by positivity : 0 ≤ ((p:ℚ)+1)/p)
      simpa only [baseline,div_mul_div_cancel₀ (by positivity : (p:ℚ) ≠ 0)] using this
    by_cases special : q ∈ keys
    · obtain ⟨k,hk⟩ := hd
      by_cases low : k < 32
      · have hk0 : 2 ≤ k := by by_contra! hh; interval_cases k <;> simp_all; omega
        have heq : q*k-1 = p := by omega
        have v := (valid special).2.2 ⟨k,low⟩ hk0
        simpa only [heq] using v (heq.symm ▸ hp.minFac_eq)
      · apply hle.trans (le_trans _ (valid special).2.1)
        have hh := Nat.mul_le_mul_left q (show 32 ≤ k by omega)
        rw [←hk] at hh
        have hr : (q:ℚ)*32 ≤ p+1 := by exact_mod_cast hh
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        nlinarith
    · have eq : continuation q = baseline q := by simp only [continuation,if_neg special,min_self]
      rw [eq]
      dsimp only [baseline]
      apply hle.trans
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      have hh : (2:ℚ)*q ≤ p+1 := by exact_mod_cast he
      nlinarith
  refine ⟨continuation,@continuation_one,continuation_le,@forest_edge,?_⟩
  simp only [mem_insert,mem_singleton] at em
  rcases em with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only [continuation,keys,baseline] <;> decide +kernel

set_option maxHeartbeats 12000000 in
-- A terminal ordinary prime r has r+1 = 2^(i+1)*3^j. The small box is
-- checked by ten exact rational products; the contribution of the two
-- remaining geometric strips is bounded uniformly over finite subsets.
lemma terminal_grid_upper (E : Finset ℕ) (continuation : ℕ → ℚ)
    (continuation_one : ∀ {p : ℕ}, 3 < p → 1 ≤ continuation p)
    (continuation_le : ∀ p : ℕ, continuation p ≤ (p:ℚ)/(p-1))
    (cert : (∏ x ∈ (range 10) ×ˢ (range 7), (fun x : ℕ × ℕ =>
      let p : ℕ := 2^(x.1+1)*3^x.2-1
      if 3 < p ∧ p∉E ∧ p.minFac = p then ((p:ℚ)+1)/p * continuation p else 1) x) < 19797/10000)
    (s : Finset (ℕ × ℕ)) :

  let gridWeight := fun x : ℕ × ℕ =>
      let p : ℕ := 2^(x.1+1)*3^x.2-1
      if 3 < p ∧ p∉E ∧ p.minFac = p then ((p:ℚ)+1)/p * continuation p else 1
  (∏ x∈s,(gridWeight x : ℝ)) < 999/500 := by
  classical
  let gridValue (x : (ℕ × ℕ)) : ℕ := 2^(x.1+1) * 3^x.2
  let box : Finset (ℕ × ℕ) := (range 10) ×ˢ (range 7)
  let gridWeight := fun x : ℕ × ℕ =>
      let p : ℕ := 2^(x.1+1)*3^x.2-1
      if 3 < p ∧ p∉E ∧ p.minFac = p then ((p:ℚ)+1)/p * continuation p else 1
  have weight_ge_one (x : (ℕ × ℕ)) : 1 ≤ gridWeight x := by
    dsimp only [gridWeight]
    split_ifs with h
    · apply one_le_mul_of_one_le_of_one_le _ (continuation_one h.1)
      have hp : 0 < (↑(2^(x.1+1)*3^x.2-1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < 2^(x.1+1)*3^x.2-1 by omega)
      apply (le_div_iff₀ hp).mpr
      linarith
    · rfl

  let tailWeight (x : (ℕ × ℕ)) : ℝ := 2*(1/2:ℝ)^x.1*(1/3:ℝ)^x.2

  have geom (c : ℝ) (pos : 0≤c) (small : c<1) (N : ℕ) :
      ∑ i∈range N,c^i ≤ (1-c)⁻¹ := by
    rw [←tsum_geometric_of_lt_one pos small]
    apply (summable_geometric_of_lt_one pos small).sum_le_tsum
    intro _ _; positivity

  have grid_sum (s : Finset (ℕ × ℕ)) : ∑ x∈s,tailWeight x ≤ 6 := by
    let M := s.sup Prod.fst + 1
    let N := s.sup Prod.snd + 1
    have sub : s⊆range M ×ˢ range N := by
      intro x hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.fst) hx)),
        mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.snd) hx))⟩
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (by intro i _ _; dsimp [tailWeight]; positivity))
    rw [sum_product]
    simp only [tailWeight,←mul_sum,←sum_mul]
    have h1 := geom (1/2) (by norm_num) (by norm_num) M
    have h2 := geom (1/3) (by norm_num) (by norm_num) N
    norm_num at h1 h2
    calc
      _ ≤ 2*2*(3/2:ℝ) := by gcongr
      _ = _ := by norm_num

  have shift_first (s : Finset (ℕ × ℕ)) (high : ∀ x∈s,10≤x.1) :
      ∑ x∈s,tailWeight x ≤ 6/2^10 := by
    let f (x : (ℕ × ℕ)) : (ℕ × ℕ) := (x.1-10,x.2)
    have inj : Set.InjOn f s := by
      intro x hx y hy eq
      have a := congrArg Prod.fst eq
      have b := congrArg Prod.snd eq
      dsimp [f] at a b
      exact Prod.ext (by have := high x hx; have := high y hy; omega) b
    have h := grid_sum (s.image f)
    rw [sum_image inj] at h
    have same (x : (ℕ × ℕ)) (mem : x∈s) : tailWeight x = (1/2:ℝ)^10*tailWeight (f x) := by
      have eq : x.1=10+(x.1-10) := by have := high x mem; omega
      dsimp [tailWeight,f]; nth_rw 1 [eq]; rw [pow_add]; ring
    rw [sum_congr rfl same,←mul_sum]
    norm_num
    linarith

  have shift_second (s : Finset (ℕ × ℕ)) (high : ∀ x∈s,7≤x.2) :
      ∑ x∈s,tailWeight x ≤ 6/3^7 := by
    let f (x : (ℕ × ℕ)) : (ℕ × ℕ) := (x.1,x.2-7)
    have inj : Set.InjOn f s := by
      intro x hx y hy eq
      have a := congrArg Prod.fst eq
      have b := congrArg Prod.snd eq
      dsimp [f] at a b
      exact Prod.ext a (by have := high x hx; have := high y hy; omega)
    have h := grid_sum (s.image f)
    rw [sum_image inj] at h
    have same (x : (ℕ × ℕ)) (mem : x∈s) : tailWeight x = (1/3:ℝ)^7*tailWeight (f x) := by
      have eq : x.2=7+(x.2-7) := by have := high x mem; omega
      dsimp [tailWeight,f]; nth_rw 1 [eq]; rw [pow_add]; ring
    rw [sum_congr rfl same,←mul_sum]
    norm_num
    linarith

  have tail_sum (s : Finset (ℕ × ℕ)) (out : ∀ x∈s,x∉box) :
      ∑ x∈s,tailWeight x < 9/1000 := by
    let t := s.filter (fun x => 10≤x.1)
    have sub : t⊆s := filter_subset ..
    have first := shift_first t (fun x h => (mem_filter.mp h).2)
    have second := shift_second (s\t) (by
      intro x hx
      obtain ⟨ms,mt⟩ := mem_sdiff.mp hx
      have low : x.1<10 := by by_contra! no; exact mt (mem_filter.mpr ⟨ms,no⟩)
      have outside := out x ms
      simp [box,low] at outside
      exact outside)
    rw [←sum_sdiff sub]
    linarith

  have box_checked : (∏ x∈box,gridWeight x) < 19797/10000 := by
    exact cert

  have weight_upper (x : (ℕ × ℕ)) : (gridWeight x : ℝ) ≤ 1+tailWeight x := by
    have x2 : 2 ≤ gridValue x := by
      simp [gridValue,pow_succ]
      have : 0<2^x.1*3^x.2 := by positivity
      nlinarith
    have reciprocal : tailWeight x=4/(gridValue x:ℝ) := by
      simp [tailWeight,gridValue,pow_succ]
      field_simp
      ring
    rw [reciprocal]
    let p := gridValue x - 1
    change (↑(if 3 < p ∧ p∉E ∧ p.minFac = p then ((p:ℚ)+1)/p * continuation p else 1 : ℚ) : ℝ) ≤ _
    split_ifs with ok
    · have pp : (p:ℝ) = (gridValue x:ℝ)-1 := by dsimp [p]; rw [Nat.cast_sub (by omega : 1≤gridValue x)]; norm_num
      have hp : (3:ℝ)<p := by exact_mod_cast ok.1
      have cp : (continuation p : ℝ) ≤ (p:ℝ)/(p-1) := by
        have h := (Rat.cast_le (K := ℝ)).mpr (continuation_le p)
        simpa using h
      push_cast
      have h := mul_le_mul_of_nonneg_left cp (by positivity : 0 ≤ ((p:ℝ)+1)/p)
      rw [div_mul_div_cancel₀ (by positivity : (p:ℝ)≠0)] at h
      apply h.trans
      have den : 0 < (p:ℝ)-1 := by linarith
      have pos : 0 < (gridValue x:ℝ) := by linarith
      field_simp
      nlinarith
    · push_cast; exact le_add_of_nonneg_right (by positivity)

  have product_aux (s : Finset (ℕ × ℕ)) (f : (ℕ × ℕ)→ℝ) (pos : ∀ x,0≤f x) :
      (∏ x∈s,(1+f x)) * (1-∑ x∈s,f x) ≤ 1 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [prod_insert hx,sum_insert hx]
      have ps : 0 ≤ ∏ y∈s,(1+f y) := prod_nonneg (fun y _ => by linarith [pos y])
      have ss : 0 ≤ ∑ y∈s,f y := sum_nonneg (fun y _ => pos y)
      have step : (1+f x)*(1-(f x+∑ y∈s,f y))≤1-∑ y∈s,f y := by
        nlinarith [mul_nonneg ss (pos x),sq_nonneg (f x)]
      calc
        _ = (∏ y∈s,(1+f y)) * ((1+f x)*(1-(f x+∑ y∈s,f y))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left step ps
        _ ≤ 1 := ih

  have grid_product_upper (cert : (∏ x∈box,gridWeight x) < 19797/10000)
      (s : Finset (ℕ × ℕ)) : ∏ x∈s,(gridWeight x:ℝ) < 999/500 := by
    let t := s ∩ box
    have st : t⊆s := inter_subset_left
    have tb : t⊆box := inter_subset_right
    have tail := tail_sum (s\t) (by intro x hx b; exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,b⟩))
    have pos (x : (ℕ × ℕ)) : 0≤tailWeight x := by unfold tailWeight; positivity
    have fpos (x : (ℕ × ℕ)) : 0 ≤ (gridWeight x : ℝ) := by exact_mod_cast (zero_le_one.trans (weight_ge_one x))
    have boxprod : ∏ x∈t,(gridWeight x : ℝ) < 19797/10000 := by
      have lim : ∏ x∈box,(gridWeight x:ℝ) < 19797/10000 := by
        have c := (Rat.cast_lt (K:=ℝ)).mpr cert
        push_cast at c
        exact c
      apply lt_of_le_of_lt _ lim
      exact prod_le_prod_of_subset_of_one_le tb (fun x _ => fpos x)
        (fun x _ _ => by exact_mod_cast weight_ge_one x)
    have prelim := product_aux (s\t) tailWeight pos
    have pp : 0 ≤ ∏ x∈s\t,(1+tailWeight x) := prod_nonneg (fun y _ => by linarith [pos y])
    have rem : ∏ x∈s\t,(1+tailWeight x) ≤ 1000/991 := by
      nlinarith [mul_nonneg pp (show 0≤9/1000-∑ x∈s\t,tailWeight x by linarith)]
    have tailprod : ∏ x∈s\t,(gridWeight x:ℝ) ≤ 1000/991 :=
      (prod_le_prod (fun x _ => fpos x) (fun x _ => weight_upper x)).trans rem
    rw [←prod_sdiff st]
    calc
      _ ≤ (1000/991)*(19797/10000:ℝ) := mul_le_mul tailprod boxprod.le (prod_nonneg (fun x _ => fpos x)) (by norm_num)
      _ < _ := by norm_num
  exact grid_product_upper box_checked s

-- Each nonterminal prime can charge one distinct smaller prime.
set_option maxHeartbeats 12000000 in
lemma small_terminal (E : Finset ℕ) (em : E∈({{11,17,23},{11,17,31},{11,17,47,53},{11,23,31,47},{11,23,31,53},{17,23,31,47,53}}:Finset (Finset ℕ))) {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (a : 12≤n.factorization 2) (b : 12≤n.factorization 3) : ∃z∈E,z∣n := by
  classical
  obtain ⟨continuation,hone,hle,hedge,hbox⟩ := continuation_certificate E em
  let gridValue (x : (ℕ × ℕ)) : ℕ := 2^(x.1+1) * 3^x.2

  let gridWeight := fun x : ℕ × ℕ =>
      let p : ℕ := 2^(x.1+1)*3^x.2-1
      if 3 < p ∧ p∉E ∧ p.minFac = p then ((p:ℚ)+1)/p * continuation p else 1

  have child_lt {p q : ℕ} (hp : p.Prime) (large : 3<p) (hq : q∈(p+1).primeFactors) : q<p := by
    have prime := Nat.prime_of_mem_primeFactors hq
    have div := Nat.dvd_of_mem_primeFactors hq
    have le := Nat.le_of_dvd (by omega : 0<p+1) div
    by_contra! hi
    by_cases eq : q=p
    · subst q
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right dvd_rfl).mpr div)
    · have ⟨j,odd⟩ := hp.odd_of_ne_two (by omega)
      have ⟨k,odd'⟩ := prime.odd_of_ne_two (by omega)
      omega


  have collision {n a b q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
      (ha : a∈n.primeFactors) (hb : b∈n.primeFactors) (ab : a≠b)
      (pq : q.Prime) (odd : q≠2)
      (da : q ∣ 1+a^n.factorization a) (db : q ∣ 1+b^n.factorization b) : q^2∣n := by
    let f := fun p => 1+p^n.factorization p
    have both := Finset.prod_dvd_prod_of_subset {a,b} n.primeFactors f
      (by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption)
    have div : q^2∣2*n := by
      rw [←prod_eq_two_mul unit,sq]
      apply (mul_dvd_mul da db).trans
      simpa [f,ab] using both
    have cop := ((Nat.coprime_primes pq Nat.prime_two).mpr odd).pow_left 2
    exact cop.dvd_of_dvd_mul_left div


  let potential (p : ℕ) : ℝ := (continuation p : ℝ)
  let gain (p : ℕ) : ℝ := ((p:ℝ)+1)/p
  have budget_edge {q p : ℕ} (qpos : 3<q) (hp : p.Prime) (hd : q∣p+1) (edge : 2*q≤p+1) :
      gain p * potential p ≤ potential q := by
    dsimp only [gain,potential]
    have hh := (Rat.cast_le (K := ℝ)).mpr (hedge qpos hp hd edge)
    push_cast at hh
    exact hh

  have abundance_le_terminal (S : Finset ℕ) (large : ∀ q∈S,3<q)
      (I : Finset ℕ) (sub : I⊆S) (child : ℕ→ℕ)
      (into : ∀ p∈I,child p∈S) (inj : Set.InjOn child I)
      (edgePrime : ∀ p∈I,p.Prime) (edgeDvd : ∀ p∈I,child p∣p+1)
      (edge : ∀ p∈I,2*child p≤p+1) :
      ∏ p∈S,gain p ≤ ∏ r∈S\I,(gain r * potential r) := by
    have pot (p : ℕ) (m : p∈S) : 1≤potential p := by
      have hh := (Rat.cast_le (K := ℝ)).mpr (hone (large p m))
      simpa only [Rat.cast_one,potential] using hh
    have nonneg {p : ℕ} (mem : p∈S) : 0 ≤ gain p * potential p := by
      apply mul_nonneg _ (by linarith [pot p mem])
      unfold gain; positivity
    have injectprod : (∏ p∈I,potential (child p)) ≤ ∏ q∈S,potential q := by
      rw [←Finset.prod_image inj]
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro q m; obtain ⟨p,mem,rfl⟩ := mem_image.mp m; exact into p mem
      · intro q m; obtain ⟨p,mem,rfl⟩ := mem_image.mp m; linarith [pot _ (into p mem)]
      · intro q m _; exact pot q m
    have bounded : (∏ p∈I,gain p * potential p) ≤ ∏ q∈S,potential q :=
      le_trans (Finset.prod_le_prod (fun i hi => nonneg (sub hi))
        (fun p hp => budget_edge (large _ (into p hp)) (edgePrime p hp) (edgeDvd p hp) (edge p hp))) injectprod
    have pp : 0 < ∏ q∈S,potential q :=
      Finset.prod_pos (fun p mem => by linarith [pot p mem])
    apply le_of_mul_le_mul_right _ pp
    rw [←Finset.prod_mul_distrib,←Finset.prod_sdiff sub]
    exact mul_le_mul_of_nonneg_left bounded
      (Finset.prod_nonneg (fun i hi => nonneg (mem_sdiff.mp hi).1))

  let ordinarySet (n : ℕ) := n.primeFactors.filter (3<·)
  let nonterminalSet (n : ℕ) := (ordinarySet n).filter (fun p => ∃ q∈(p+1).primeFactors,3<q)

  have unitary_terminal_bound {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
      (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) :
      ∏ p∈ordinarySet n,gain p ≤ ∏ r∈ordinarySet n\nonterminalSet n,(gain r * potential r) := by
    classical
    let S := ordinarySet n
    let I := nonterminalSet n
    have sub : I⊆S := filter_subset ..
    have large {p} (m : p∈S) : 3<p := (mem_filter.mp m).2
    have pf {p} (m : p∈S) : p∈n.primeFactors := (mem_filter.mp m).1
    have exp1 {p} (m : p∈S) : n.factorization p=1 := by
      have prime := Nat.prime_of_mem_primeFactors (pf m)
      have pos := prime.factorization_pos_of_dvd unit.2.ne' (Nat.dvd_of_mem_primeFactors (pf m))
      have gt := large m
      by_contra bad
      have sq := (prime.pow_dvd_iff_le_factorization unit.2.ne').mpr (show 2≤n.factorization p by omega)
      have := (rep p).mp ⟨prime,by omega,sq⟩
      omega
    have pick (p : ℕ) (hp : p∈I) : ∃ q∈(p+1).primeFactors,3<q := (mem_filter.mp hp).2
    let child (p : ℕ) := if hp : p∈I then (pick p hp).choose else 0
    have spec (p : ℕ) (hp : p∈I) : child p∈(p+1).primeFactors ∧ 3<child p := by
      simpa [child,hp] using (pick p hp).choose_spec
    have component {p} (hp : p∈I) : child p∣1+p^n.factorization p := by
      simpa [exp1 (sub hp),Nat.add_comm] using Nat.dvd_of_mem_primeFactors (spec p hp).1
    refine abundance_le_terminal S (fun _ m => large m) I sub child ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have prime := Nat.prime_of_mem_primeFactors (spec p hp).1
      have gt := (spec p hp).2
      have d := (component hp).trans (Finset.dvd_prod_of_mem (fun i => 1+i^n.factorization i) (pf (sub hp)))
      rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit] at d
      have nd : ¬child p∣2 := by intro div; have := Nat.le_of_dvd (by decide : 0<2) div; omega
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,(prime.dvd_mul.mp d).resolve_left nd,unit.2.ne'⟩,gt⟩
    · intro p hp r hr eq
      by_contra distinct
      have gt := (spec p hp).2
      have prime := Nat.prime_of_mem_primeFactors (spec p hp).1
      have dup := collision unit (pf (sub hp)) (pf (sub hr)) distinct prime (by omega)
        (component hp) (eq.symm ▸ component hr)
      have := (rep _).mp ⟨prime,by omega,dup⟩
      omega
    · exact fun p hp => Nat.prime_of_mem_primeFactors (pf (sub hp))
    · exact fun p hp => Nat.dvd_of_mem_primeFactors (spec p hp).1
    · intro p hp
      have smaller := child_lt (Nat.prime_of_mem_primeFactors (pf (sub hp))) (large (sub hp)) (spec p hp).1
      have ⟨k,mul⟩ := Nat.dvd_of_mem_primeFactors (spec p hp).1
      have hk : 2≤k := by
        by_contra! h
        interval_cases k <;> simp only [Nat.mul_zero,Nat.mul_one] at mul <;> omega
      simpa [Nat.mul_comm,mul] using Nat.mul_le_mul_left (child p) hk

  let encode (p : ℕ) : (ℕ × ℕ) := ((p+1).factorization 2-1,(p+1).factorization 3)

  have terminal_decode {p n : ℕ} (mem : p∈ordinarySet n\nonterminalSet n) :
      gridValue (encode p)=p+1 := by
    obtain ⟨ord,nt⟩ := mem_sdiff.mp mem
    have pf := Nat.prime_of_mem_primeFactors (mem_filter.mp ord).1
    have large : 3<p := (mem_filter.mp ord).2
    have only {q} (mq : q∈(p+1).primeFactors) : q=2 ∨ q=3 := by
      have lo := (Nat.prime_of_mem_primeFactors mq).two_le
      have hi : ¬3<q := fun big => nt (mem_filter.mpr ⟨ord,q,mq,big⟩)
      omega
    have two : 2∣p+1 := by
      have ⟨k,eq⟩ := pf.odd_of_ne_two (by omega)
      exact ⟨k+1,by omega⟩
    have pos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) two
    have e : (p+1).factorization 2-1+1 = (p+1).factorization 2 := by omega
    simp only [gridValue,encode,e]
    apply Nat.eq_of_factorization_eq (by positivity) (by omega)
    intro q
    rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_pow,
      Nat.factorization_pow,Nat.prime_two.factorization,Nat.prime_three.factorization]
    by_cases e2 : q=2
    · subst q; simp
    by_cases e3 : q=3
    · subst q; simp
    have absent : (p+1).factorization q=0 := by
      by_contra nz
      have memq : q∈(p+1).primeFactors := by
        rw [←Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr nz
      exact (only memq).elim e2 e3
    simp [Finsupp.smul_single,e2,e3,absent]

  have terminal_inj (n : ℕ) : Set.InjOn encode (ordinarySet n\nonterminalSet n : Finset ℕ) := by
    intro x hx y hy eq
    have e := congrArg gridValue eq
    rw [terminal_decode hx,terminal_decode hy] at e
    omega

  have smooth_product_bound
      {n : ℕ} (absent : ¬∃z∈E,z∣n) :
      ∏ r∈ordinarySet n\nonterminalSet n,(gain r*potential r) < 999/500 := by
    let T := ordinarySet n\nonterminalSet n
    have h := terminal_grid_upper E continuation (fun hh => hone hh) hle hbox (T.image encode)
    change (∏ x∈T.image encode,(gridWeight x : ℝ)) < 999/500 at h
    rw [prod_image (terminal_inj n)] at h
    have eq (r : ℕ) (m : r∈T) : (gridWeight (encode r) : ℝ)=gain r*potential r := by
      obtain ⟨pf,gt⟩ := mem_filter.mp (mem_sdiff.mp m).1
      have prime := Nat.prime_of_mem_primeFactors pf
      have dv := Nat.dvd_of_mem_primeFactors pf
      have missing : r∉E := fun m => absent ⟨r,m,dv⟩
      have v := terminal_decode m
      change (↑(if 3 < gridValue (encode r)-1 ∧ gridValue (encode r)-1∉E ∧ (gridValue (encode r)-1).minFac = gridValue (encode r)-1 then
        ((↑(gridValue (encode r)-1 : ℕ):ℚ)+1)/(↑(gridValue (encode r)-1 : ℕ):ℚ)*continuation (gridValue (encode r)-1) else 1 : ℚ) : ℝ) = _
      simp only [v,Nat.add_sub_cancel,if_pos (show 3<r ∧ r∉E ∧ r.minFac = r from ⟨gt,missing,prime.minFac_eq⟩)]
      push_cast
      rfl
    change (∏ r∈T,gain r*potential r)<_
    change (∏ r∈T,(gridWeight (encode r):ℝ))<_ at h
    rwa [prod_congr rfl eq] at h

  let component (p k : ℕ) : ℝ := (1+(p:ℝ)^k)/(p:ℝ)^k

  have unitary_ratio {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
      (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
      (apos : 0<n.factorization 2) (bpos : 0<n.factorization 3) :
      component 2 (n.factorization 2) * component 3 (n.factorization 3) *
        ∏ p∈ordinarySet n,gain p = 2 := by
    have nz := unit.2.ne'
    have pr : ∏ p∈n.primeFactors,(1+(p:ℝ)^n.factorization p) = 2*n := by
      exact_mod_cast prod_eq_two_mul unit
    have pd : ∏ p∈n.primeFactors,(p:ℝ)^n.factorization p = n := by
      exact_mod_cast prod_primeFactors_pow_self nz
    have val : ∏ p∈n.primeFactors,component p (n.factorization p)=2 := by
      simp only [component,prod_div_distrib,pr,pd]
      field_simp
    have mem2 : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
    have mem3 : 3∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
    have eq : n.primeFactors = insert 2 (insert 3 (ordinarySet n)) := by
      ext p
      by_cases m2 : p=2
      · subst p; simp [mem2]
      by_cases m3 : p=3
      · subst p; simp [mem3]
      simp only [ordinarySet,mem_insert,m2,m3,mem_filter,false_or,iff_self_and]
      intro m
      have := (Nat.prime_of_mem_primeFactors m).two_le
      omega
    have small2 : 2∉ordinarySet n := by simp [ordinarySet]
    have small3 : 3∉ordinarySet n := by simp [ordinarySet]
    rw [eq,prod_insert (by simp [small2]),prod_insert small3,←mul_assoc] at val
    have agree (p : ℕ) (mem : p∈ordinarySet n) : component p (n.factorization p)=gain p := by
      obtain ⟨m,big⟩ := mem_filter.mp mem
      have prime := Nat.prime_of_mem_primeFactors m
      have pos := prime.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors m)
      have one : n.factorization p=1 := by
        by_contra bad
        have div := (prime.pow_dvd_iff_le_factorization nz).mpr (by omega : 2≤n.factorization p)
        have := (rep p).mp ⟨prime,by omega,div⟩
        omega
      simp [one,component,gain,add_comm]
    rwa [prod_congr rfl agree] at val

  have component_upper {p a : ℕ} (prime : p.Prime) (big : 12≤a) :
      component p a ≤ component p 12 := by
    have pos : 0<(p:ℝ) := by exact_mod_cast prime.pos
    have one : 1≤(p:ℝ) := by exact_mod_cast prime.one_le
    have lb := pow_le_pow_right₀ one big
    unfold component
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  by_contra absent
  have bound := (unitary_terminal_bound unit rep).trans_lt (smooth_product_bound absent)
  have ratio := unitary_ratio unit rep (by omega) (by omega)
  have u := component_upper Nat.prime_two a
  have v := component_upper Nat.prime_three b
  norm_num [component] at u v
  have p2 : 0≤component 2 (n.factorization 2) := by unfold component; positivity
  have p3 : 0≤component 3 (n.factorization 3) := by unfold component; positivity
  have pg : 0≤∏ p∈ordinarySet n,gain p := prod_nonneg (fun p _ => by unfold gain; positivity)
  have c2 : component 2 (n.factorization 2) ≤ 4097/4096 := u
  have c3 : component 3 (n.factorization 3) ≤ 531442/531441 := v
  have total : component 2 (n.factorization 2) * component 3 (n.factorization 3) *
      ∏ p∈ordinarySet n,gain p ≤ 4097/4096*(531442/531441)*(999/500) := by
    apply mul_le_mul _ bound.le pg (by norm_num)
    exact mul_le_mul c2 c3 p3 (by norm_num)
  rw [ratio] at total
  norm_num at total



lemma right_depth (S : Finset ℕ) (hS : ∀ r∈S, r.Prime ∧ 3<r) (k b p : ℕ) :
    (2^k*3^b*∏ r∈S,r).factorization p =
      (if p=2 then k else 0)+(if p=3 then b else 0)+(if p∈S then 1 else 0) := by
  classical
  have nz : ∀ r∈S, r≠0 := fun r hr => (hS r hr).1.ne_zero
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr nz),
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_prod_apply nz,Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_three]
  have sum : (∑ r∈S,r.factorization p) = if p∈S then 1 else 0 := by
    calc _ = ∑ r∈S, (if r=p then 1 else 0) := Finset.sum_congr rfl (fun r hr => by
           rw [(hS r hr).1.factorization]; simp [Finsupp.single_apply])
         _ = _ := by simp
  simp [sum,Finsupp.single_apply,eq_comm]


/-- Follow the unique possible ancestry up to a seed and telescope the removed factors.
The endpoint estimates use the composite gaps above 5, 7 and 13. -/
lemma walk (T : Finset ℕ) (pr : ∀r∈T,r.Prime ∧ 3 < r) (x D N : ℕ)
    (xp : x.Prime) (xl : 3 < x) (off : x∉T)
    (eq : D*(∏r∈T,(r+1))=N*x*(∏r∈T,r)) :
    ∃ (q W : ℕ) (V : Finset ℕ), V⊆T ∧ q.Prime ∧ x ≤ q ∧ q∉V ∧ q∣D ∧ (q=x ∨ q∈T) ∧ ((q=x ∧ W=1) ∨ 2∣W) ∧ 0 < W ∧
      q ≤ x*W ∧ (x-1)*W ≤ q-1 ∧
      (x=5 → 9*W ≤ 2*q) ∧ (x=13 → 51*W ≤ 4*q) ∧
      (x=7 → (q=7 ∧ W=1) ∨ (51*W ≤ 8*q ∧ 2*q ≤ 13*W) ∨ (20*W ≤ 3*q ∧ q < 7*W)) ∧
      (∀z∈T,(z < x ∨ ∀p : ℕ,p.Prime → 3 < p → ¬p∣z+1) → z∈V) ∧
      (∃ L : List ℕ, L.prod=W ∧ L.foldl (fun x t : ℕ => x*t-1) x=q ∧
        (∀t∈L,2 ≤ t ∧ 2∣t) ∧
        ∀r∈L.scanl (fun x t : ℕ => x*t-1) x, r.Prime ∧ r∉V ∧ (r=x ∨ r∈T)) ∧
      D*W*(∏r∈V,(r+1))=N*q*(∏r∈V,r) := by
  classical
  induction T using Finset.strongInductionOn generalizing x D with
  | _ T ih =>
    by_cases stop : x∣D
    · refine ⟨x,1,T,Finset.Subset.refl T,xp,le_rfl,off,stop,Or.inl rfl,Or.inl ⟨rfl,rfl⟩,by decide,by simp,by simp,?_,?_,?_,fun _ h _ => h,?_,by simpa only [mul_one] using eq⟩
      · rintro rfl; decide
      · rintro rfl; decide
      · rintro rfl; exact Or.inl ⟨rfl,rfl⟩
      · refine ⟨[],rfl,rfl,by simp,?_⟩
        simpa only [List.scanl_nil,List.mem_singleton,forall_eq] using And.intro xp (And.intro off (Or.inl rfl : x=x ∨ x∈T))
    have supplied : x∣D*(∏r∈T,(r+1)) := eq ▸ (dvd_mul_left x N).mul_right _
    obtain ⟨y,hy,div⟩ := (xp.prime.dvd_finsetProd_iff (fun r : ℕ => r+1)).mp ((xp.dvd_mul.mp supplied).resolve_left stop)
    obtain ⟨t,ht⟩ := div
    have yp := (pr y hy).1
    have gap := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le xp (by omega) yp (by have := (pr y hy).2; omega) (show x∣y+1 from ⟨t,ht⟩)
    have t2 : 2 ≤ t := by by_contra! bad; interval_cases t <;> simp_all; omega
    have evenY : 2∣y+1 := by
      obtain ⟨s,hs⟩ := yp.odd_of_ne_two (by have := (pr y hy).2; omega)
      exact ⟨s+1,by omega⟩
    rw [ht] at evenY
    have evenT := (Nat.prime_two.dvd_mul.mp evenY).resolve_left (fun h =>
      (show 2≠x by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two xp).mp h))
    have ty : t < y := by nlinarith [Nat.mul_le_mul_right t (show 3 ≤ x by omega)]
    let S := T.erase y
    have sub : S⊆T := Finset.erase_subset _ _
    have up := (Finset.mul_prod_erase T (fun r : ℕ => r+1) hy).symm
    have down := (Finset.mul_prod_erase T id hy).symm
    dsimp only [id] at down
    have next : (D*t)*(∏r∈S,(r+1))=N*y*(∏r∈S,r) := by
      rw [up,down,ht] at eq
      apply Nat.eq_of_mul_eq_mul_left xp.pos
      change x*((D*t)*(∏r∈T.erase y,(r+1)))=x*(N*y*(∏r∈T.erase y,r))
      linear_combination eq
    obtain ⟨q,w,V,vs,qp,yq,qo,qd,origin,_,wp,upper,lower,_,sharp,_,keep,cert,bal⟩ :=
      ih S (Finset.erase_ssubset hy) (fun r hr => pr r (sub hr)) y (D*t) yp (pr y hy).2
        (Finset.notMem_erase _ _) next
    have root : q∣D := (qp.dvd_mul.mp qd).resolve_right (fun h => by have := Nat.le_of_dvd (by omega : 0 < t) h; omega)
    have y1 : y-1+2=x*t := by omega
    have scaled := Nat.mul_le_mul_right w (show (x-1)*t ≤ y-1 by
      rw [Nat.sub_mul]; omega)
    have upper' : q < x*(t*w) := by
      have h := Nat.mul_lt_mul_of_pos_right (show y < x*t by omega) wp
      simpa only [mul_assoc] using upper.trans_lt h
    refine ⟨q,t*w,V,vs.trans sub,qp,by omega,qo,root,Or.inr (origin.elim (fun e => e ▸ hy) (fun h => sub h)),Or.inr (evenT.mul_right w),Nat.mul_pos (by omega) wp,upper'.le,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [mul_assoc] using scaled.trans lower
    · rintro rfl
      have t4 : 4 ≤ t := by
        by_contra! low
        have tab : ∀ i : Fin 4, 2 ≤ i.val → ¬(5*i.val-1).Prime := by decide
        exact tab ⟨t,low⟩ t2 (by simpa only [show 5*t-1=y by omega] using yp)
      have v := Nat.mul_le_mul_right w (show 9*t ≤ 2*(y-1) by omega)
      nlinarith only [v,lower,Nat.sub_le q 1]
    · rintro rfl
      have t8 : 8 ≤ t := by
        by_contra! low
        have tab : ∀ i : Fin 8, 2 ≤ i.val → ¬(13*i.val-1).Prime := by decide
        exact tab ⟨t,low⟩ t2 (by simpa only [show 13*t-1=y by omega] using yp)
      have v := Nat.mul_le_mul_right w (show 51*t ≤ 4*(y-1) by omega)
      nlinarith only [v,lower,Nat.sub_le q 1]
    · rintro rfl
      by_cases two : t=2
      · have y13 : y=13 := by omega
        have a := sharp y13
        right; left; subst t; rw [y13] at upper
        constructor <;> omega
      · have t6 : 6 ≤ t := by
          by_contra! low
          have tab : ∀ i : Fin 6, 3 ≤ i.val → ¬(7*i.val-1).Prime := by decide
          exact tab ⟨t,low⟩ (show 3 ≤ t by omega) (by simpa only [show 7*t-1=y by omega] using yp)
        have v := Nat.mul_le_mul_right w (show 20*t ≤ 3*(y-1) by omega)
        exact Or.inr (Or.inr ⟨by nlinarith only [v,lower,Nat.sub_le q 1],upper'⟩)
    · intro z hz good
      have ne : z≠y := by
        rintro rfl
        rcases good with low|terminal
        · omega
        · exact terminal x xp xl ⟨t,ht⟩
      exact keep z (Finset.mem_erase.mpr ⟨ne,hz⟩) (good.imp (fun h => by omega) id)
    · obtain ⟨L,prod,endpoint,edges,vertices⟩ := cert
      have step : x*t-1=y := by omega
      refine ⟨t::L,by simp only [List.prod_cons,prod],by simpa only [List.foldl_cons,step] using endpoint,?_,?_⟩
      · intro k m
        rcases List.mem_cons.mp m with rfl|rest
        · exact ⟨t2,evenT⟩
        · exact edges k rest
      · intro r m
        rw [List.scanl_cons] at m
        change r∈x::L.scanl (fun x t : ℕ => x*t-1) (x*t-1) at m
        rw [step] at m
        rcases List.mem_cons.mp m with rfl|rest
        · exact ⟨xp,fun m => off (sub (vs m)),Or.inl rfl⟩
        · obtain ⟨rp,rv,old⟩ := vertices r rest
          exact ⟨rp,rv,Or.inr (old.elim (fun e => e ▸ hy) (fun h => sub h))⟩
    · simpa only [mul_assoc] using bal

/-- Remove a terminal and all its ancestors up to the first prime in the seed. -/
lemma peel_path (T : Finset ℕ) (pr : ∀r∈T,r.Prime ∧ 3 < r) (c D N : ℕ)
    (mem : c∈T) (smooth : ∀p : ℕ,p.Prime → 3 < p → ¬p∣c+1)
    (eq : D*(∏r∈T,(r+1))=N*(∏r∈T,r)) :
    ∃ (q W F : ℕ) (V : Finset ℕ), V⊆T.erase c ∧ q∈T ∧ q.Prime ∧ c ≤ q ∧ q∉V ∧
      D=q*F ∧ ((q=c ∧ W=1) ∨ 2∣W) ∧ 0 < W ∧
      (c=5 → 9*W ≤ 2*q ∧ q ≤ 5*W) ∧
      (c=7 → (q=7 ∧ W=1) ∨ (51*W ≤ 8*q ∧ 2*q ≤ 13*W) ∨ (20*W ≤ 3*q ∧ q < 7*W)) ∧
      (∀z∈T,z≠c → (z < c ∨ ∀p : ℕ,p.Prime → 3 < p → ¬p∣z+1) → z∈V) ∧
      (∃ L : List ℕ, L.prod=W ∧ L.foldl (fun x t : ℕ => x*t-1) c=q ∧
        (∀t∈L,2 ≤ t ∧ 2∣t) ∧
        ∀r∈L.scanl (fun x t : ℕ => x*t-1) c, r.Prime ∧ r∉V ∧ r∈T) ∧
      ((c+1)*W*F)*(∏r∈V,(r+1))=N*(∏r∈V,r) := by
  classical
  let S := T.erase c
  have er : S⊆T := Finset.erase_subset _ _
  have ls := (Finset.mul_prod_erase T (fun r : ℕ => r+1) mem).symm
  have rs := (Finset.mul_prod_erase T (fun r : ℕ => r) mem).symm
  rw [ls,rs] at eq
  have eq' : (D*(c+1))*(∏r∈S,(r+1))=N*c*(∏r∈S,r) := by simpa only [S,mul_assoc] using eq
  obtain ⟨q,W,V,sub,qp,cq,qo,qd,origin,par,wp,upper,_,five,_,seven,keep,cert,bal⟩ :=
    walk S (fun r hr => pr r (er hr)) c (D*(c+1)) N (pr c mem).1 (pr c mem).2 (Finset.notMem_erase _ _) eq'
  have qbig := (pr c mem).2.trans_le cq
  obtain ⟨F,hF⟩ := (qp.dvd_mul.mp qd).resolve_right (smooth q qp qbig)
  refine ⟨q,W,F,V,sub,origin.elim (fun e => e ▸ mem) (fun h => er h),qp,cq,qo,hF,par,wp,?_,seven,
    fun z hz ne good => keep z (Finset.mem_erase.mpr ⟨ne,hz⟩) good,?_,?_⟩
  · rintro rfl; exact ⟨five rfl,upper⟩
  · obtain ⟨L,prod,tip,edges,vertices⟩ := cert
    refine ⟨L,prod,tip,edges,?_⟩
    intro r m
    obtain ⟨rp,rv,origin⟩ := vertices r m
    exact ⟨rp,rv,origin.elim (fun e => e ▸ mem) (fun h => er h)⟩
  · rw [hF] at bal
    apply Nat.eq_of_mul_eq_mul_left qp.pos
    linear_combination bal

lemma smooth_six {p : ℕ} (pp : p.Prime) (gt : 3 < p) : ¬p∣5+1 := by
  rw [show 5+1=2*3 by decide]
  rintro h
  rcases pp.dvd_mul.mp h with h|h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h; omega

lemma smooth_eight {p : ℕ} (pp : p.Prime) (gt : 3 < p) : ¬p∣7+1 := by
  rw [show 7+1=2^3 by decide]
  intro h
  have := Nat.le_of_dvd (by decide : 0 < 2) (pp.dvd_of_dvd_pow h)
  omega

lemma terminal_data {E : Finset ℕ} (em : E∈({{11,17,23},{11,17,31},{11,17,47,53},{11,23,31,47},{11,23,31,53},{17,23,31,47,53}}:Finset (Finset ℕ))) {z : ℕ} (mem : z∈E) :
    z.Prime ∧ 7 < z ∧ ∀p : ℕ,p.Prime → 3 < p → ¬p∣z+1 := by
  have sub : ∀S∈({{11,17,23},{11,17,31},{11,17,47,53},{11,23,31,47},{11,23,31,53},{17,23,31,47,53}}:Finset (Finset ℕ)),S⊆({11,17,23,31,47,53}:Finset ℕ) := by decide
  have m := sub E em mem
  have tab : ∀r∈({11,17,23,31,47,53}:Finset ℕ), r.Prime ∧ 7 < r ∧ r < 54 ∧
      ∀i : Fin 55,i.val.Prime → 3 < i.val → ¬i.val∣r+1 := by decide
  obtain ⟨zp,lo,hi,ft⟩ := tab z m
  refine ⟨zp,lo,?_⟩
  intro p pp gt d
  have := Nat.le_of_dvd (Nat.succ_pos z) d
  exact ft ⟨p,by omega⟩ pp gt d

/-- The second path either ends at a second seed factor, or enters the first path
through one of its edge quotients. Both paths disappear from the final balance. -/
lemma double_path {D N : ℕ} (T : Finset ℕ) (pr : ∀r∈T,r.Prime ∧ 3 < r)
    (five : 5∈T) (seven : 7∈T) (anchor : ∀E∈({{11,17,23},{11,17,31},{11,17,47,53},{11,23,31,47},{11,23,31,53},{17,23,31,47,53}}:Finset (Finset ℕ)),∃z∈E,z∈T)
    (off : ¬7∣D) (eq : D*(∏r∈T,(r+1))=N*(∏r∈T,r)) :
    ∃ (q h u v F C : ℕ) (V : Finset ℕ), q.Prime ∧ h.Prime ∧ q≠h ∧ 7 < q ∧ 5 ≤ h ∧
      0 < u ∧ 0 < v ∧ 2∣C ∧ ((h=5 ∧ v=1) ∨ 2∣v) ∧ ((51*u ≤ 8*q ∧ 2*q ≤ 13*u) ∨ (20*u ≤ 3*q ∧ q < 7*u)) ∧
      9*v ≤ 2*h ∧ h ≤ 5*v ∧
      ((D=q*h*F ∧ C=u) ∨ (D=q*F ∧ u=h*C)) ∧
      (∀r∈V,r.Prime ∧ 3 < r) ∧ (∀r∈({5,7,q,h}:Finset ℕ),r∉V) ∧
      (∀E∈({{11,17,23},{11,17,31},{11,17,47,53},{11,23,31,47},{11,23,31,53},{17,23,31,47,53}}:Finset (Finset ℕ)),∃z∈E,z∈V) ∧
      (∃ L K : List ℕ, L.prod=u ∧ K.prod=v ∧
      L.foldl (fun x t : ℕ => x*t-1) 7=q ∧ K.foldl (fun x t : ℕ => x*t-1) 5=h ∧
      (∀t∈L++K,2 ≤ t ∧ 2∣t) ∧
      let X := L.scanl (fun x t : ℕ => x*t-1) 7
      let Y := K.scanl (fun x t : ℕ => x*t-1) 5
      (∀p∈X++Y,p.Prime ∧ p∉V) ∧ ∀p∈X,p∉Y) ∧
      (48*C*v*F)*(∏r∈V,(r+1))=N*(∏r∈V,r) := by
  classical
  obtain ⟨q,u,G,U,sub,qT,qp,ge,qo,seed,evenU,up,_,shape,keep,cert7,left⟩ :=
    peel_path T pr 7 D N seven (fun _ => smooth_eight) eq
  have ne : q≠7 := by rintro rfl; exact off ⟨G,seed⟩
  have eu := evenU.resolve_left (fun e => ne e.1)
  have sevenShape := (shape rfl).resolve_left (fun e => ne e.1)
  have prU (r : ℕ) (hr : r∈U) := pr r (Finset.mem_of_mem_erase (sub hr))
  have fU := keep 5 five (by decide) (Or.inl (by decide))
  obtain ⟨h,v,J,V,vu,hU,hp,gh,ho,seed',fiveParity,vp,shape',_,keep',cert5,right⟩ :=
    peel_path U prU 5 (8*u*G) N fU (fun _ => smooth_six) left
  have anchors (E : Finset ℕ) (em : E∈({{11,17,23},{11,17,31},{11,17,47,53},{11,23,31,47},{11,23,31,53},{17,23,31,47,53}}:Finset (Finset ℕ))) : ∃z∈E,z∈V := by
    obtain ⟨z,zm,zT⟩ := anchor E em
    obtain ⟨_,gt,smooth⟩ := terminal_data em zm
    have zU := keep z zT (by omega) (Or.inr smooth)
    exact ⟨z,zm,keep' z zU (by omega) (Or.inr smooth)⟩
  have subV : V⊆U := vu.trans (Finset.erase_subset _ _)
  have lists : (∃ L K : List ℕ, L.prod=u ∧ K.prod=v ∧
      L.foldl (fun x t : ℕ => x*t-1) 7=q ∧ K.foldl (fun x t : ℕ => x*t-1) 5=h ∧
      (∀t∈L++K,2 ≤ t ∧ 2∣t) ∧
      let X := L.scanl (fun x t : ℕ => x*t-1) 7
      let Y := K.scanl (fun x t : ℕ => x*t-1) 5
      (∀p∈X++Y,p.Prime ∧ p∉V) ∧ ∀p∈X,p∉Y) := by
    obtain ⟨L,pl,tl,el,vl⟩ := cert7
    obtain ⟨K,pk,tk,ek,vk⟩ := cert5
    refine ⟨L,K,pl,pk,tl,tk,?_,?_,?_⟩
    · intro t m
      exact (List.mem_append.mp m).elim (el t) (ek t)
    · intro r m
      rcases List.mem_append.mp m with left|right
      · exact ⟨(vl r left).1,fun h => (vl r left).2.1 (subV h)⟩
      · exact ⟨(vk r right).1,(vk r right).2.1⟩
    · intro r left right
      exact (vl r left).2.1 (vk r right).2.2
  have qh : q≠h := fun e => qo (e ▸ hU)
  have holes (r : ℕ) (hr : r∈({5,7,q,h}:Finset ℕ)) : r∉V := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact fun h => Finset.notMem_erase _ _ (vu h)
    · exact fun h => Finset.notMem_erase _ _ (sub (subV h))
    · exact fun h => qo (subV h)
    · exact ho
  have lift (F C : ℕ) (val : J=8*C*F) :
      (48*C*v*F)*(∏r∈V,(r+1))=N*(∏r∈V,r) := by
    rw [val] at right
    linear_combination right
  by_cases inSeed : h∣G
  · obtain ⟨F,hF⟩ := inSeed
    have branch : D=q*h*F ∧ u=u := ⟨by rw [seed,hF,mul_assoc],rfl⟩
    have val : J=8*u*F := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [hF] at seed'; linear_combination -seed'
    exact ⟨q,h,u,v,F,u,V,qp,hp,qh,by omega,gh,up,vp,eu,fiveParity,sevenShape,(shape' rfl).1,(shape' rfl).2,
      Or.inl branch,fun r hr => prU r (subV hr),holes,anchors,lists,lift F u val⟩
  · have fac := (hp.dvd_mul.mp (show h∣8*u*G from ⟨J,seed'⟩)).resolve_right inSeed
    have no8 : ¬h∣8 := smooth_eight hp (by omega)
    obtain ⟨C,hC⟩ := (hp.dvd_mul.mp fac).resolve_left no8
    have ec := (Nat.prime_two.dvd_mul.mp (hC ▸ eu : 2∣h*C)).resolve_left (fun dv =>
      (show 2≠h by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp dv))
    have branch : D=q*G ∧ u=h*C := ⟨seed,hC⟩
    have val : J=8*C*G := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [hC] at seed'; linear_combination -seed'
    exact ⟨q,h,u,v,G,C,V,qp,hp,qh,by omega,gh,up,vp,ec,fiveParity,sevenShape,(shape' rfl).1,(shape' rfl).2,
      Or.inr branch,fun r hr => prU r (subV hr),holes,anchors,lists,lift G C val⟩

lemma seed_coprime {a e : ℕ} {T : Finset ℕ} (apos : 0 < a) (epos : 0 < e)
    (pr : ∀r∈T,r.Prime ∧ 3 < r)
    (eq : (2^a+1)*(1+3^e)*(∏r∈T,(r+1))=2^(a+1)*3^e*(∏r∈T,r)) :
    (2^a+1).Coprime (1+3^e) := by
  apply Nat.coprime_of_dvd
  intro p pp d1 d2
  have n2 : p≠2 := by
    rintro rfl
    have pw := dvd_pow_self 2 (show a≠0 by omega)
    exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_right pw).mpr d1)
  have n3 : p≠3 := by
    rintro rfl
    have pw := dvd_pow_self 3 (show e≠0 by omega)
    exact (by decide : ¬3∣1) ((Nat.dvd_add_iff_left pw).mpr d2)
  have sqd : p^2∣2^(a+1)*3^e*(∏r∈T,r) := by
    rw [←eq,sq]
    exact (Nat.mul_dvd_mul d1 d2).mul_right _
  have nz : 2^(a+1)*3^e*(∏r∈T,r)≠0 := Nat.mul_ne_zero (by positivity)
    (Finset.prod_ne_zero_iff.mpr (fun r hr => (pr r hr).1.ne_zero))
  have val := (pp.pow_dvd_iff_le_factorization nz).mp sqd
  rw [right_depth T pr] at val
  simp only [n2,n3,if_false,zero_add] at val
  split at val <;> omega

lemma binary_seven (a : ℕ) : ¬7∣2^a+1 := by
  have cycle (k : ℕ) : 2^k%7=1 ∨ 2^k%7=2 ∨ 2^k%7=4 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h|h|h <;> rw [h] <;> decide
  rcases cycle a with h|h|h <;> omega

lemma original_support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (d5 : 5∣n) (d7 : 7∣n)
    (anchor : ∀E∈({{11,17,23},{11,17,31},{11,17,47,53},{11,23,31,47},{11,23,31,53},{17,23,31,47,53}}:Finset (Finset ℕ)),∃z∈E,z∣n) :
    ∃ T : Finset ℕ, (∀r∈T,r.Prime ∧ 3 < r) ∧ 5∈T ∧ 7∈T ∧ (∀E∈({{11,17,23},{11,17,31},{11,17,47,53},{11,23,31,47},{11,23,31,53},{17,23,31,47,53}}:Finset (Finset ℕ)),∃z∈E,z∈T) ∧
      (2^n.factorization 2+1)*(1+3^n.factorization 3)*(∏r∈T,(r+1))=
        2^(n.factorization 2+1)*3^n.factorization 3*(∏r∈T,r) := by
  classical
  let T := (n.primeFactors.erase 2).filter (fun p => ¬p∈({3}:Finset ℕ))
  have nz := hn.2.ne'
  have d := (dvd_pow_self 3 two_ne_zero).trans ((rep 3).mpr rfl).2.2
  have simple (p : ℕ) (mem : p∈n.primeFactors) (h2 : p≠2) (h3 : p≠3) : n.factorization p=1 := by
    have pp := Nat.prime_of_mem_primeFactors mem
    have pos := pp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors mem)
    have cap : ¬2 ≤ n.factorization p := fun h => h3 ((rep p).mp ⟨pp,h2,(pp.pow_dvd_iff_le_factorization nz).mpr h⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge cap)) pos
  obtain ⟨pr,eq⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d,nz⟩) (by decide) simple
  have into (p : ℕ) (hp : p.Prime) (d : p∣n) (gt : 3 < p) : p∈T :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr ⟨hp,d,nz⟩⟩,by simpa only [Finset.mem_singleton] using (show p≠3 by omega)⟩
  refine ⟨T,?_,into 5 (by decide) d5 (by decide),into 7 (by decide) d7 (by decide),?_,eq⟩
  · intro p mem
    obtain ⟨hp,ne⟩ := pr p mem
    have h3 : p≠3 := by simpa only [Finset.mem_singleton] using (Finset.mem_filter.mp mem).2
    exact ⟨hp,by have := hp.two_le; omega⟩
  · intro E em
    obtain ⟨z,zm,dv⟩ := anchor E em
    obtain ⟨zp,gt,_⟩ := terminal_data em zm
    exact ⟨z,zm,into z zp dv (by omega)⟩

/-- Cancel the five binary and one ternary factors guaranteed by the two paths. -/
lemma normalize_paths {a e C m v F : ℕ} {V : Finset ℕ} (large : 4 ≤ a) (epos : 1 ≤ e)
    (even : C=2*m)
    (eq : 48*C*v*F*(∏r∈V,(r+1))=2^(a+1)*3^e*(∏r∈V,r)) :
    m*v*F*(∏r∈V,(r+1))=2^(a-4)*3^(e-1)*(∏r∈V,r) := by
  have two : (2:ℕ)^(a+1)=2^(a-4)*32 := by rw [show a+1=(a-4)+5 by omega,pow_add]; norm_num
  have tri : (3:ℕ)^e=3^(e-1)*3 := by conv_lhs => rw [show e=(e-1)+1 by omega,pow_succ]
  rw [two,tri,even] at eq
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 96)
  linear_combination eq

lemma no_removed_source {a e L : ℕ} {V : Finset ℕ} (pr : ∀r∈V,r.Prime ∧ 3 < r)
    (eq : L*(∏r∈V,(r+1))=2^a*3^e*(∏r∈V,r))
    {p : ℕ} (pp : p.Prime) (gt : 3 < p) (off : p∉V) : ¬p∣L*(∏r∈V,(r+1)) := by
  intro dv
  rw [eq] at dv
  have cop := (((Nat.coprime_primes pp Nat.prime_two).mpr (by omega)).pow_right a).mul_right
    (((Nat.coprime_primes pp Nat.prime_three).mpr (by omega)).pow_right e)
  obtain ⟨r,mem,div⟩ := (pp.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp (cop.dvd_of_dvd_mul_left dv)
  exact off (((Nat.prime_dvd_prime_iff_eq pp (pr r mem).1).mp div) ▸ mem)

/-- The two paths end at distinct factors of the original seed. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ a e q h m v F : ℕ, 12 ≤ a → 800 < e →
    (∀d∈({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797}:Finset ℕ),e%(2*d)≠d) →
    (∀d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157}:Finset ℕ),a%(2*d)≠d) →
    (2^a+1).Coprime (1+3^e) → q.Prime → h.Prime → q≠h → 7 < q → 5 ≤ h → 0 < m → 0 < v →
    ((h=5 ∧ v=1) ∨ 2∣v) → 9*v ≤ 2*h → h ≤ 5*v →
    ((51*m ≤ 4*q ∧ q ≤ 13*m) ∨ (40*m ≤ 3*q ∧ q < 14*m)) →
    (2^a+1)*(1+3^e)=q*h*F →
    ∀V : Finset ℕ, (∀r∈V,r.Prime ∧ 3 < r) → (∀E∈({{11,17,23},{11,17,31},{11,17,47,53},{11,23,31,47},{11,23,31,53},{17,23,31,47,53}}:Finset (Finset ℕ)),∃z∈E,z∈V) →
    (∀r∈({5,7,q,h}:Finset ℕ),r∉V ∧ ¬r∣m*v*F*(∏p∈V,(p+1))) →
    (∃ L K : List ℕ, L.prod=2*m ∧ K.prod=v ∧
      L.foldl (fun x t : ℕ => x*t-1) 7=q ∧ K.foldl (fun x t : ℕ => x*t-1) 5=h ∧
      (∀t∈L++K,2 ≤ t ∧ 2∣t) ∧
      let X := L.scanl (fun x t : ℕ => x*t-1) 7
      let Y := K.scanl (fun x t : ℕ => x*t-1) 5
      (∀p∈X++Y,p.Prime ∧ p∉V) ∧ ∀p∈X,p∉Y) →
    m*v*F*(∏p∈V,(p+1))=2^(a-4)*3^(e-1)*(∏p∈V,p) → a ≤ A

/-- The path above five enters an edge quotient of the path above seven. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ a e q h m v F : ℕ, 12 ≤ a → 800 < e →
    (∀d∈({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797}:Finset ℕ),e%(2*d)≠d) →
    (∀d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157}:Finset ℕ),a%(2*d)≠d) →
    (2^a+1).Coprime (1+3^e) → q.Prime → h.Prime → q≠h → 7 < q → 5 ≤ h → 0 < m → 0 < v →
    ((h=5 ∧ v=1) ∨ 2∣v) → 9*v ≤ 2*h → h ≤ 5*v →
    ((51*(h*m) ≤ 4*q ∧ q ≤ 13*(h*m)) ∨ (40*(h*m) ≤ 3*q ∧ q < 14*(h*m))) →
    ¬h∣(2^a+1)*(1+3^e) → (2^a+1)*(1+3^e)=q*F →
    ∀V : Finset ℕ, (∀r∈V,r.Prime ∧ 3 < r) → (∀E∈({{11,17,23},{11,17,31},{11,17,47,53},{11,23,31,47},{11,23,31,53},{17,23,31,47,53}}:Finset (Finset ℕ)),∃z∈E,z∈V) →
    (∀r∈({5,7,q,h}:Finset ℕ),r∉V ∧ ¬r∣m*v*F*(∏p∈V,(p+1))) →
    (∃ L K : List ℕ, L.prod=2*(h*m) ∧ K.prod=v ∧
      L.foldl (fun x t : ℕ => x*t-1) 7=q ∧ K.foldl (fun x t : ℕ => x*t-1) 5=h ∧
      (∀t∈L++K,2 ≤ t ∧ 2∣t) ∧
      let X := L.scanl (fun x t : ℕ => x*t-1) 7
      let Y := K.scanl (fun x t : ℕ => x*t-1) 5
      (∀p∈X++Y,p.Prime ∧ p∉V) ∧ ∀p∈X,p∉Y) →
    m*v*F*(∏p∈V,(p+1))=2^(a-4)*3^(e-1)*(∏p∈V,p) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1.H2 := by
  classical
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨max 11 (max A B),?_⟩
  intro n hn rep d5 bigE ssE ssA d7 n7 _
  let a := n.factorization 2
  let e := n.factorization 3
  have pad : padicValNat 2 n=a := (Nat.factorization_def n Nat.prime_two).symm
  rw [pad] at ssA ⊢
  change 800 < e at bigE
  by_cases large : 12 ≤ a
  · have anc := fun E em => small_terminal E em hn rep large (show 12 ≤ e by omega)
    obtain ⟨T,pr,five,seven,anchor,eq⟩ := original_support hn rep d5 d7 anc
    let D := (2^a+1)*(1+3^e)
    have off : ¬7∣D := fun dv => ((by decide : Nat.Prime 7).dvd_mul.mp dv).elim (binary_seven a) n7
    have cp := seed_coprime (show 0 < a by omega) (show 0 < e by omega) pr eq
    obtain ⟨q,h,u,v,F,C,V,qp,hp,diff,qbig,hbig,up,vp,ec,parity,shape,low,high,branch,pv,holes,z,lists,bal⟩ :=
      double_path (D:=D) T pr five seven anchor off eq
    obtain ⟨m,cm⟩ := ec
    have residual := normalize_paths (show 4 ≤ a by omega) (show 1 ≤ e by omega) cm bal
    have avoid (p : ℕ) (mem : p∈({5,7,q,h}:Finset ℕ)) : p∉V ∧ ¬p∣m*v*F*(∏r∈V,(r+1)) := by
      refine ⟨holes p mem,?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl
      · exact no_removed_source pv residual (by decide) (by decide) (holes _ (by simp))
      · exact no_removed_source pv residual (by decide) (by decide) (holes _ (by simp))
      · exact no_removed_source pv residual qp (by omega) (holes _ (by simp))
      · exact no_removed_source pv residual hp (by omega) (holes _ (by simp))
    have slopes (k : ℕ) (uk : u=2*k) :
        (51*k ≤ 4*q ∧ q ≤ 13*k) ∨ (40*k ≤ 3*q ∧ q < 14*k) := by
      rw [uk] at shape
      rcases shape with lo|hi
      · left; omega
      · right; omega
    rcases branch with ⟨seed,eqC⟩|⟨seed,attach⟩
    · have um : u=2*m := eqC ▸ cm
      have ans := ha a e q h m v F large bigE ssE ssA cp qp hp diff qbig hbig (by omega)
        vp parity low high (slopes m um) seed V pv z avoid (by rw [←um]; exact lists) residual
      exact ans.trans ((le_max_left A B).trans (le_max_right 11 _))
    · have um : u=2*(h*m) := by rw [attach,cm]; ring
      have mp : 0 < m := by
        apply Nat.pos_of_ne_zero
        intro zero
        rw [zero,mul_zero,mul_zero] at um
        exact up.ne' um
      have nh : ¬h∣D := by
        rw [seed]
        intro dv
        rcases hp.dvd_mul.mp dv with hq|hF
        · exact diff ((Nat.prime_dvd_prime_iff_eq hp qp).mp hq).symm
        · exact (avoid h (by simp)).2 ((hF.mul_left (m*v)).mul_right _)
      have ans := hb a e q h m v F large bigE ssE ssA cp qp hp diff qbig hbig mp
        vp parity low high (slopes (h*m) um) nh seed V pv z avoid (by rw [←um]; exact lists) residual
      exact ans.trans ((le_max_right A B).trans (le_max_right 11 _))
  · exact (show a ≤ 11 by omega).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H2_R1
