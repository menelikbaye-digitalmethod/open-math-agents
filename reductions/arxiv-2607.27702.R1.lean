import OMAStatements.S_arxiv_2607_27702

-- Credit: @JohannesDav
namespace OMA.R_arxiv_2607_27702_R1
open OMA.S_arxiv_2607_27702
open PowerSeries Filter Finset

private theorem coeff_first_mac (n : ℕ) :
    coeff n (macMahon 1) = ∑ d ∈ n.divisors, (d:ℚ) := by
  classical
  simp only [macMahon,coeff_mk,Finset.powersetCard_one,Finset.sum_map,Function.Embedding.coeFn_mk,
    Finset.prod_singleton,map_sum,macMahonVariable]
  rw [← Finset.sum_filter]
  have hs : (Finset.Icc 1 n).filter (fun i => i ∣ n) = n.divisors := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h,h'⟩,hd⟩
      exact ⟨hd,by omega⟩
    · rintro ⟨hd,hn⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),Nat.le_of_dvd (by omega) hd⟩,hd⟩
  rw [hs,Nat.sum_div_divisors]

private theorem mac_one_eisen : C (24:ℚ)*macMahon 1 = 1-eisenstein 1 (-24) := by
  ext n
  rw [coeff_C_mul,coeff_first_mac,map_sub]
  by_cases hn : n=0
  · subst n
    simp [eisenstein]
  · simp [eisenstein,hn,coeff_one]

private theorem mac_one_quasi : macMahon 1 ∈
    Algebra.adjoin ℚ {eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)} := by
  let M := Algebra.adjoin ℚ {eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)}
  have he : eisenstein 1 (-24) ∈ M := Algebra.subset_adjoin (by simp)
  have h := M.smul_mem (M.sub_mem M.one_mem he) (1/24:ℚ)
  change (1/24:ℚ) • (1-eisenstein 1 (-24)) ∈ M at h
  rw [← mac_one_eisen] at h
  convert h using 1
  rw [Algebra.smul_def]
  change macMahon 1 = C (1/24:ℚ)*(C (24:ℚ)*macMahon 1)
  rw [← mul_assoc,← map_mul]
  norm_num

private theorem first_euler_derivative :
    let U := pentagonalSeries ℤ
    PowerSeries.map (Int.castRingHom ℚ)
      (U.invOfUnit 1 * PowerSeries.mk (fun m => (m.choose 1 : ℤ) * coeff m U)) = -macMahon 1 := by
  let D (f : PowerSeries ℤ) := X * derivative ℤ f
  let divided (k : ℕ) (f : PowerSeries ℤ) : PowerSeries ℤ :=
    PowerSeries.mk fun n => (n.choose k : ℤ) * coeff n f
  let Y (k : ℕ) : PowerSeries ℤ :=
    (pentagonalSeries ℤ).invOfUnit 1 * divided k (pentagonalSeries ℤ)
  have coeff_D (n : ℕ) (f : PowerSeries ℤ) :
      coeff n (D f) = (n:ℤ) * coeff n f := by
    cases n with
    | zero => simp [D]
    | succ n =>
      dsimp only [D]
      rw [coeff_succ_X_mul,coeff_derivative]
      push_cast
      ring
  have D_mul (f g : PowerSeries ℤ) : D (f*g) = D f*g + f*D g := by
    dsimp only [D]
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  have constant_euler : constantCoeff (pentagonalSeries ℤ) = (1:ℤˣ) := by
    rw [← coeff_zero_eq_constantCoeff]
    have h0 : pentagonal 0 = 0 := by decide
    rw [← h0,coeff_pentagonalSeries_pentagonal]
    norm_num
  let geom (i : ℕ) : PowerSeries ℤ :=
    expand (i+1) (by omega) (PowerSeries.mk fun _ => (1:ℤ))
  let lambert (i : ℕ) : PowerSeries ℤ :=
    C (i+1:ℤ) * (geom i - 1)
  let factorE (i : ℕ) : PowerSeries ℤ := 1-X^(i+1)
  have geom_inverse (i : ℕ) : geom i * factorE i = 1 := by
    have hg : (PowerSeries.mk fun _ => (1:ℤ)) * (1 - X) = 1 := by
      simpa using mk_add_choose_mul_one_sub_pow_eq_one ℤ 0
    simpa [geom,factorE] using congrArg (expand (i+1) (by omega)) hg
  have factor_deriv (i : ℕ) : D (factorE i) = -(factorE i * lambert i) := by
    have hg := geom_inverse i
    have hd : D (factorE i) = - (C (i+1:ℤ)*X^(i+1)) := by
      ext n
      rw [coeff_D]
      dsimp only [factorE]
      rw [map_sub,map_neg,coeff_C_mul]
      by_cases he : n=i+1
      · subst n
        simp [coeff_X_pow,coeff_one]
      · by_cases hn : n=0
        · subst n
          simp [coeff_X_pow]
        · simp [coeff_X_pow,he,coeff_one,hn]
    rw [hd]
    dsimp only [lambert]
    have h : factorE i*(geom i-1) = X^(i+1) := by
      rw [mul_sub,mul_comm (factorE i) (geom i),hg,mul_one]
      dsimp only [factorE]
      ring
    rw [← h]
    ring
  have product_deriv (s : Finset ℕ) :
      D (∏ i ∈ s, factorE i) = -((∏ i ∈ s, factorE i)*(∑ i ∈ s,lambert i)) := by
    induction s using Finset.induction_on with
    | empty => simp [D]
    | @insert i s hi ih =>
      rw [prod_insert hi,sum_insert hi,D_mul,factor_deriv,ih]
      ring
  have coeff_lambert (n i : ℕ) :
      coeff n (lambert i) = if n≠0 ∧ i+1 ∣ n then (i+1:ℤ) else 0 := by
    simp only [lambert,coeff_C_mul,map_sub,geom,coeff_expand,coeff_mk]
    by_cases hn : n=0
    · subst n
      simp
    · simp [hn,coeff_one]
  let sigma : PowerSeries ℤ :=
    PowerSeries.mk fun n => ∑ d ∈ n.divisors, (d:ℤ)
  have sigma_event (n : ℕ) : ∀ᶠ s : Finset ℕ in atTop,
      coeff n (∑ i ∈ s,lambert i) = coeff n sigma := by
    filter_upwards [eventually_ge_atTop (range n)] with s hs
    rw [map_sum]
    dsimp only [sigma]
    rw [coeff_mk]
    simp_rw [coeff_lambert]
    by_cases hn : n=0
    · simp [hn]
    · simp only [hn,ne_eq,not_false_eq_true,true_and]
      rw [← Finset.sum_filter]
      change (∑ i ∈ s.filter (fun i => i+1 ∣ n), (i+1:ℤ)) = ∑ j ∈ n.divisors, (j:ℤ)
      refine Finset.sum_nbij' (fun i => i+1) (fun j => j-1) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2,hn⟩
      · intro j hj
        have hd := (Nat.mem_divisors.mp hj).1
        have hjpos := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
        have hjle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
        exact mem_filter.mpr ⟨hs (mem_range.mpr (by omega)), by simpa [Nat.sub_add_cancel hjpos] using hd⟩
      · simp
      · intro j hj
        exact Nat.sub_add_cancel (Nat.pos_of_mem_divisors hj)
      · intro i _
        push_cast
        rfl
  have euler_log_derivative : D (pentagonalSeries ℤ) = -(pentagonalSeries ℤ * sigma) := by
    ext n
    have hP : ∀ᶠ s : Finset ℕ in atTop, ∀ j ∈ range (n+1),
        coeff j (∏ i ∈ s, factorE i) = coeff j (pentagonalSeries ℤ) :=
      (eventually_all_finset _).mpr (fun j _ => coeff_prod_one_sub_X_pow_eventually_eq ℤ j)
    have hL : ∀ᶠ s : Finset ℕ in atTop, ∀ j ∈ range (n+1),
        coeff j (∑ i ∈ s, lambert i) = coeff j sigma :=
      (eventually_all_finset _).mpr (fun j _ => sigma_event j)
    obtain ⟨s,hp,hl⟩ := (hP.and hL).exists
    have hc := congrArg (coeff n) (product_deriv s)
    rw [coeff_D,hp n (mem_range.mpr (by omega)),map_neg,coeff_mul] at hc
    rw [coeff_D,map_neg,coeff_mul, hc]
    congr 1
    apply sum_congr rfl
    intro p h
    have ht := Finset.HasAntidiagonal.mem_antidiagonal.mp h
    rw [hp _ (mem_range.mpr (by omega)),hl _ (mem_range.mpr (by omega))]
  change PowerSeries.map (Int.castRingHom ℚ) (Y 1) = -macMahon 1
  have h : divided 1 (pentagonalSeries ℤ) = D (pentagonalSeries ℤ) := by
    ext n
    simp [divided,coeff_D]
  dsimp only [Y]
  rw [h,euler_log_derivative,mul_neg,← mul_assoc,invOfUnit_mul _ _ constant_euler,one_mul,map_neg]
  congr 1
  ext n
  simp [sigma,coeff_first_mac]

private theorem integral_iff_range (f : PowerSeries ℚ) :
    (∀ n : ℕ, ∃ z : ℤ, coeff n f = (z : ℚ)) ↔ f ∈ (PowerSeries.map (Int.castRingHom ℚ)).range := by
  classical
  constructor
  · intro h
    choose z hz using h
    refine ⟨PowerSeries.mk z,?_⟩
    ext n
    simpa using (hz n).symm
  · rintro ⟨g,rfl⟩ n
    exact ⟨coeff n g, by simp⟩

private theorem integral_variable (m : ℕ) :
    macMahonVariable m ∈ (PowerSeries.map (Int.castRingHom ℚ)).range := by
  apply (integral_iff_range _).mp
  intro n
  refine ⟨((if m ∣ n then n/m else 0 : ℕ) : ℤ),?_⟩
  simp only [macMahonVariable,coeff_mk]
  split_ifs <;> simp only [Int.cast_natCast, Nat.cast_zero,Int.cast_zero]

private theorem integral_mac (k : ℕ) :
    macMahon k ∈ (PowerSeries.map (Int.castRingHom ℚ)).range := by
  apply (integral_iff_range _).mp
  intro n
  let I := (PowerSeries.map (Int.castRingHom ℚ)).range
  have h : (∑ s ∈ (Finset.Icc 1 n).powersetCard k, ∏ m ∈ s, macMahonVariable m) ∈ I :=
    I.sum_mem (fun s _ => I.prod_mem (fun m _ => integral_variable m))
  simpa only [macMahon,coeff_mk] using (integral_iff_range _).mpr h n

private theorem small_generators :
    let G := Subring.closure (Set.range fun r : ℕ => macMahon (r+1))
    let M := Algebra.adjoin ℚ {eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)}
    ({eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)} : Set (PowerSeries ℚ)) ⊆ G ∧
      macMahon 2 ∈ M ∧ macMahon 3 ∈ M := by
  let v : PowerSeries ℚ := X * (invOneSubPow ℚ 2).val

  have coeff_v (n : ℕ) : coeff n v = n := by
    cases n with
    | zero => simp [v]
    | succ n =>
      dsimp only [v]
      rw [coeff_succ_X_mul,invOneSubPow_val_succ_eq_mk_add_choose]
      simp [Nat.add_comm]

  have var_expand (m : ℕ) (hm : m≠0) : macMahonVariable m = expand m hm v := by
    ext n
    simp only [macMahonVariable,coeff_mk,coeff_expand,coeff_v]

  have v_pow (k : ℕ) : v^k = X^k * (invOneSubPow ℚ (2*k)).val := by
    induction k with
    | zero => simp [invOneSubPow_zero]
    | succ k ih =>
      rw [pow_succ,ih,Nat.mul_succ,invOneSubPow_add,Units.val_mul,pow_succ]
      dsimp only [v]
      ring

  have coeff_pow_generic (r n : ℕ) :
      coeff n (v^(r+1)) = ((n+r).choose (2*r+1):ℚ) := by
    rw [v_pow,coeff_X_pow_mul']
    have he : 2*(r+1) = (2*r+1)+1 := by omega
    rw [he,invOneSubPow_val_succ_eq_mk_add_choose]
    split_ifs with h
    · rw [coeff_mk]
      congr 2
      omega
    · simp [Nat.choose_eq_zero_of_lt (show n+r < 2*r+1 by omega)]

  have binom_three (n : ℕ) : (n:ℚ)^3 = n+6*((n+1).choose 3:ℚ) := by
    cases n with
    | zero => norm_num [Nat.choose]
    | succ n =>
      have h := Nat.descFactorial_eq_factorial_mul_choose (n+2) 3
      norm_num [Nat.descFactorial_succ,Nat.factorial_succ] at h
      have hh : (n:ℚ)*((n+1)*(n+2)) = 6*((n+2).choose 3:ℚ) := by exact_mod_cast h
      push_cast
      linear_combination hh

  have binom_five (n : ℕ) : (n:ℚ)^5 = n+30*((n+1).choose 3:ℚ)+120*((n+2).choose 5:ℚ) := by
    have hc := binom_three n
    cases n with
    | zero => norm_num [Nat.choose]
    | succ n =>
      cases n with
      | zero => norm_num [Nat.choose]
      | succ n =>
        have h := Nat.descFactorial_eq_factorial_mul_choose (n+4) 5
        norm_num [Nat.descFactorial_succ,Nat.factorial_succ] at h
        rw [show n+4-3=n+1 by omega,show n+4-2=n+2 by omega] at h
        have hh : (n:ℚ)*((n+1)*((n+2)*((n+3)*(n+4)))) = 120*((n+4).choose 5:ℚ) := by exact_mod_cast h
        push_cast at hc ⊢
        linear_combination 5*hc + hh

  have var_kernel (m n : ℕ) (hm : m≠0) :
      (if m ∣ n then ((n/m:ℕ):ℚ)^3 else 0) =
        coeff n (macMahonVariable m) + 6*coeff n ((macMahonVariable m)^2) ∧
      (if m ∣ n then ((n/m:ℕ):ℚ)^5 else 0) =
        coeff n (macMahonVariable m) + 30*coeff n ((macMahonVariable m)^2) +
          120*coeff n ((macMahonVariable m)^3) := by
    rw [var_expand m hm,← map_pow,← map_pow]
    simp only [coeff_expand,coeff_v,coeff_pow_generic 1,coeff_pow_generic 2]
    split_ifs <;> simp [binom_three,binom_five]
  let elem (s : Finset ℕ) (r : ℕ) : PowerSeries ℚ :=
    ∑ t ∈ s.powersetCard r, ∏ i ∈ t, macMahonVariable i

  have elem_zero (s : Finset ℕ) : elem s 0 = 1 := by simp [elem]

  have elem_ins {i : ℕ} {s : Finset ℕ} (hi : i ∉ s) (r : ℕ) :
      elem (insert i s) (r+1) = elem s (r+1)+macMahonVariable i * elem s r := by
    simp only [elem,powersetCard_succ_insert hi,Finset.mul_sum]
    rw [sum_union, sum_image]
    · congr 1
      apply sum_congr rfl
      intro t ht
      exact prod_insert (fun hj => hi ((mem_powersetCard.mp ht).1 hj))
    · intro a ha b hb h
      have h₁ : i∉a := fun hj => hi ((mem_powersetCard.mp ha).1 hj)
      have h₂ : i∉b := fun hj => hi ((mem_powersetCard.mp hb).1 hj)
      simpa [h₁,h₂] using congrArg (fun z : Finset ℕ => z.erase i) h
    · rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨b,_,rfl⟩ := mem_image.mp hb
      exact hi ((mem_powersetCard.mp ha).1 (mem_insert_self ..))

  have elem_newton (s : Finset ℕ) :
      (∑ i ∈ s, macMahonVariable i) = elem s 1 ∧
      (∑ i ∈ s, (macMahonVariable i)^2) = (elem s 1)^2 - 2*elem s 2 ∧
      (∑ i ∈ s, (macMahonVariable i)^3) =
        (elem s 1)^3 - 3*elem s 1*elem s 2 + 3*elem s 3 := by
    induction s using Finset.induction_on with
    | empty => simp [elem,(powersetCard_eq_empty.mpr (show (∅ : Finset ℕ).card < 1 by decide)),(powersetCard_eq_empty.mpr (show (∅ : Finset ℕ).card < 2 by decide)),(powersetCard_eq_empty.mpr (show (∅ : Finset ℕ).card < 3 by decide))]
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,sum_insert hi,ih.1,ih.2.1,ih.2.2,
        elem_ins hi 0,elem_ins hi 1,elem_ins hi 2,elem_zero]
      constructor
      · ring
      · constructor <;> ring

  have prod_high {j i : ℕ} {t : Finset ℕ} (hi : i∈t) (hj : j < i) :
      coeff j (∏ m ∈ t, macMahonVariable m) = 0 := by
    rw [← mul_prod_erase _ _ hi,coeff_mul]
    apply sum_eq_zero
    intro p hp
    have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hlt : p.1 < i := by omega
    simp [macMahonVariable,Nat.div_eq_of_lt hlt]

  have trunc_elem {j n : ℕ} (h : j≤n) (r : ℕ) :
      coeff j (elem (Icc 1 n) r) = coeff j (macMahon r) := by
    simp only [elem,macMahon,coeff_mk,map_sum]
    symm
    refine sum_subset ?_ ?_
    · intro t ht
      obtain ⟨hs,hr⟩ := mem_powersetCard.mp ht
      exact mem_powersetCard.mpr ⟨fun x hx => Icc_subset_Icc_right h (hs hx),hr⟩
    · intro t ht hj
      have ⟨hs,hr⟩ := mem_powersetCard.mp ht
      have hns : ¬ t ⊆ Icc 1 j := fun h' => hj (mem_powersetCard.mpr ⟨h',hr⟩)
      obtain ⟨i,hit,hij⟩ := Finset.not_subset.mp hns
      have hi := mem_Icc.mp (hs hit)
      exact prod_high hit (by simp only [mem_Icc,not_and] at hij; exact lt_of_not_ge (hij hi.1))

  let same (n : ℕ) (a b : PowerSeries ℚ) : Prop := ∀ j≤n, coeff j a = coeff j b
  have same_mul {n} {a b c d : PowerSeries ℚ} (ha : same n a b) (hc : same n c d) :
      same n (a*c) (b*d) := by
    intro j hj
    simp only [coeff_mul]
    apply sum_congr rfl
    intro p hp
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [ha _ (by omega),hc _ (by omega)]

  have same_pow {n} {a b : PowerSeries ℚ} (ha : same n a b) (k : ℕ) :
      same n (a^k) (b^k) := by
    induction k with
    | zero => simp [same]
    | succ k ih => simpa [pow_succ] using same_mul ih ha


  let ps (k : ℕ) : PowerSeries ℚ :=
    PowerSeries.mk fun n => coeff n (∑ i ∈ Icc 1 n, (macMahonVariable i)^k)

  have coeff_nat_mul (n k : ℕ) (f : PowerSeries ℚ) :
      coeff n ((k:PowerSeries ℚ)*f) = (k:ℚ)*coeff n f := by
    rw [← map_natCast C k,coeff_C_mul]

  have coeff_num_mul (n k : ℕ) [k.AtLeastTwo] (f : PowerSeries ℚ) :
      coeff n (ofNat(k)*f) = (ofNat(k):ℚ)*coeff n f := by
    simpa only [Nat.cast_ofNat] using coeff_nat_mul n (ofNat(k)) f

  have powersum_eqs : ps 2 = (macMahon 1)^2-2*macMahon 2 ∧
      ps 3 = (macMahon 1)^3-3*macMahon 1*macMahon 2+3*macMahon 3 := by
    constructor <;> ext n
    · have e := elem_newton (Icc 1 n)
      have h (k) : same n (elem (Icc 1 n) k) (macMahon k) := fun _ j => trunc_elem j k
      dsimp only [ps]
      rw [coeff_mk,e.2.1,map_sub,map_sub]
      rw [coeff_num_mul n 2,coeff_num_mul n 2, h 2 n le_rfl, same_pow (h 1) 2 n le_rfl]
    · have e := elem_newton (Icc 1 n)
      have h (k) : same n (elem (Icc 1 n) k) (macMahon k) := fun _ j => trunc_elem j k
      dsimp only [ps]
      rw [coeff_mk,e.2.2]
      simp only [map_add,map_sub]
      rw [mul_assoc,mul_assoc (3:PowerSeries ℚ) (macMahon 1)]
      simp only [coeff_num_mul n 3]
      rw [h 3 n le_rfl,same_mul (h 1) (h 2) n le_rfl,same_pow (h 1) 3 n le_rfl]

  have div_reindex (n j : ℕ) :
      (∑ d ∈ n.divisors, (d:ℚ)^j) = ∑ m ∈ Icc 1 n, if m∣n then ((n/m:ℕ):ℚ)^j else 0 := by
    rw [← sum_filter]
    have h : (Icc 1 n).filter (fun m => m∣n) = n.divisors := by
      ext m
      simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      constructor
      · rintro ⟨⟨h,h'⟩,hd⟩
        exact ⟨hd,by omega⟩
      · rintro ⟨hd,hn⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),Nat.le_of_dvd (by omega) hd⟩,hd⟩
    rw [h]
    exact (Nat.sum_div_divisors n (fun d => (d:ℚ)^j)).symm

  have sigma35 (n : ℕ) :
      (∑ d ∈ n.divisors, (d:ℚ)^3) = coeff n (macMahon 1) + 6*coeff n (ps 2) ∧
      (∑ d ∈ n.divisors, (d:ℚ)^5) = coeff n (macMahon 1) + 30*coeff n (ps 2) + 120*coeff n (ps 3) := by
    have he : coeff n (macMahon 1) = ∑ m ∈ Icc 1 n, coeff n (macMahonVariable m) := by
      rw [← trunc_elem (le_refl n) 1,← (elem_newton (Icc 1 n)).1,map_sum]
    simp only [div_reindex,ps,coeff_mk,map_sum,he,Finset.mul_sum,← Finset.sum_add_distrib]
    constructor
    · exact sum_congr rfl (fun m hm => (var_kernel m n (by have := (mem_Icc.mp hm).1; omega)).1)
    · exact sum_congr rfl (fun m hm => (var_kernel m n (by have := (mem_Icc.mp hm).1; omega)).2)

  have eisen_four : eisenstein 3 240 = 1+240*(macMahon 1+6*ps 2) := by
    ext n
    rw [map_add,coeff_num_mul n 240,map_add,coeff_num_mul n 6,← (sigma35 n).1,eisenstein,coeff_mk]
    by_cases hn : n=0 <;> simp [hn,coeff_one]

  have eisen_six : eisenstein 5 (-504) = 1-504*(macMahon 1+30*ps 2+120*ps 3) := by
    ext n
    rw [map_sub,coeff_num_mul n 504,map_add,map_add,coeff_num_mul n 30,coeff_num_mul n 120,← (sigma35 n).2,eisenstein,coeff_mk]
    by_cases hn : n=0 <;> simp [hn,coeff_one]
  let G := Subring.closure (Set.range fun r : ℕ => macMahon (r+1))
  let M := Algebra.adjoin ℚ {eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)}
  change (({eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)} : Set (PowerSeries ℚ)) ⊆ ↑G) ∧ macMahon 2 ∈ M ∧ macMahon 3 ∈ M
  have g1 : macMahon 1 ∈ G := Subring.subset_closure ⟨0,rfl⟩
  have g2 : macMahon 2 ∈ G := Subring.subset_closure ⟨1,rfl⟩
  have g3 : macMahon 3 ∈ G := Subring.subset_closure ⟨2,rfl⟩
  have gP2 : ps 2 ∈ G := powersum_eqs.1 ▸ G.sub_mem (G.pow_mem g1 _) (G.mul_mem (ofNat_mem ..) g2)
  have gP3 : ps 3 ∈ G := by
    rw [powersum_eqs.2]
    exact G.add_mem (G.sub_mem (G.pow_mem g1 _) (G.mul_mem (G.mul_mem (ofNat_mem ..) g1) g2))
      (G.mul_mem (ofNat_mem ..) g3)
  have h24 : (C (24:ℚ) : PowerSeries ℚ)=24 := by norm_cast
  have hE2 : eisenstein 1 (-24) = 1-24*macMahon 1 := by rw [← h24,mac_one_eisen]; ring
  have mem4 : eisenstein 3 240 ∈ M := Algebra.subset_adjoin (by simp)
  have mem6 : eisenstein 5 (-504) ∈ M := Algebra.subset_adjoin (by simp)
  have a1 : macMahon 1 ∈ M := mac_one_quasi
  have divide (n : ℕ) (hn : n≠0) (f : PowerSeries ℚ) (hf : (n:PowerSeries ℚ)*f ∈ M) : f ∈ M := by
    have h := M.smul_mem hf ((n:ℚ)⁻¹)
    rw [Algebra.smul_def,← mul_assoc,← map_natCast (algebraMap ℚ (PowerSeries ℚ)) n,← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),map_one,one_mul] at h
    exact h
  have qP2 : ps 2 ∈ M := by
    apply divide 1440 (by decide)
    have h := M.sub_mem (M.sub_mem mem4 M.one_mem) (M.mul_mem (ofNat_mem M 240) a1)
    convert h using 1
    rw [eisen_four]
    norm_num
    ring
  have qA2 : macMahon 2 ∈ M := by
    apply divide 2 (by decide)
    have h := M.sub_mem (M.pow_mem a1 2) qP2
    convert h using 1
    rw [powersum_eqs.1]
    norm_num
  have qP3 : ps 3 ∈ M := by
    apply divide 60480 (by decide)
    have h := M.sub_mem (M.sub_mem M.one_mem mem6) (M.mul_mem (ofNat_mem M 504)
      (M.add_mem a1 (M.mul_mem (ofNat_mem M 30) qP2)))
    convert h using 1
    rw [eisen_six]
    norm_num
    ring
  have qA3 : macMahon 3 ∈ M := by
    apply divide 3 (by decide)
    have h := M.sub_mem qP3 (M.sub_mem (M.pow_mem a1 3) (M.mul_mem (M.mul_mem (ofNat_mem M 3) a1) qA2))
    convert h using 1
    rw [powersum_eqs.2]
    norm_num
  refine ⟨?_,qA2,qA3⟩
  rintro f (rfl|rfl|rfl)
  · rw [hE2]
    exact G.sub_mem G.one_mem (G.mul_mem (ofNat_mem ..) g1)
  · rw [eisen_four]
    exact G.add_mem G.one_mem (G.mul_mem (ofNat_mem ..) (G.add_mem g1 (G.mul_mem (ofNat_mem ..) gP2)))
  · rw [eisen_six]
    exact G.sub_mem G.one_mem (G.mul_mem (ofNat_mem ..)
      (G.add_mem (G.add_mem g1 (G.mul_mem (ofNat_mem ..) gP2)) (G.mul_mem (ofNat_mem ..) gP3)))



private theorem clear_adjoin {S : Set (PowerSeries ℚ)} {G : Subring (PowerSeries ℚ)}
    (hs : S ⊆ G) {f : PowerSeries ℚ} (hf : f ∈ Algebra.adjoin ℚ S) :
    ∃ n : ℕ, 0<n ∧ (n:PowerSeries ℚ)*f ∈ G := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1,by decide, by simpa using hs hx⟩
  | algebraMap q =>
    refine ⟨q.den,q.den_pos,?_⟩
    have he : (q.den : ℚ)*q=q.num := by
      rw [mul_comm,Rat.mul_den_eq_num]
    have he' := congrArg (algebraMap ℚ (PowerSeries ℚ)) he
    rw [map_mul,map_natCast,map_intCast] at he'
    rw [he']
    exact intCast_mem G _
  | add x y hx hy ix iy =>
    obtain ⟨m,hm,hd⟩ := ix
    obtain ⟨n,hn,he⟩ := iy
    refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
    convert G.add_mem (G.mul_mem (natCast_mem G n) hd) (G.mul_mem (natCast_mem G m) he) using 1
    push_cast
    ring
  | mul x y hx hy ix iy =>
    obtain ⟨m,hm,hd⟩ := ix
    obtain ⟨n,hn,he⟩ := iy
    refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
    convert G.mul_mem hd he using 1
    push_cast
    ring

private theorem integral_of_prime_saturation {S : Set (PowerSeries ℚ)} {G : Subring (PowerSeries ℚ)}
    (hs : S ⊆ G)
    (sat : ∀ p : ℕ, p.Prime → ∀ h : PowerSeries ℤ,
      (p:PowerSeries ℚ)*PowerSeries.map (Int.castRingHom ℚ) h ∈ G → PowerSeries.map (Int.castRingHom ℚ) h ∈ G)
    {g : PowerSeries ℤ} (hg : PowerSeries.map (Int.castRingHom ℚ) g ∈ Algebra.adjoin ℚ S) :
    PowerSeries.map (Int.castRingHom ℚ) g ∈ G := by
  obtain ⟨n,hn,hmem⟩ := clear_adjoin hs hg
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    by_cases h1 : n=1
    · simpa [h1] using hmem
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hlt := Nat.div_lt_self hn hp.one_lt
    have hd : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
    have hs' : (n/p:ℕ) * (PowerSeries.map (Int.castRingHom ℚ) ((p : PowerSeries ℤ)*g)) ∈ G := by
      rw [map_mul,map_natCast,← mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel hpn]
      exact hmem
    apply sat p hp g
    rw [← map_natCast (PowerSeries.map (Int.castRingHom ℚ)) p,← map_mul]
    apply ih (n/p) hlt (g:=(p:PowerSeries ℤ)*g)
    · rw [map_mul,map_natCast]
      exact (Algebra.adjoin ℚ S).mul_mem (natCast_mem _ p) hg
    · omega
    · exact hs'


/-- Rational quasimodularity of the MacMahon generators from the fourth onward. -/
def H1 : Prop :=
  ∀ k : ℕ, macMahon (k+4) ∈
    Algebra.adjoin ℚ {eisenstein 1 (-24), eisenstein 3 240, eisenstein 5 (-504)}

/-- MacMahon membership of the integral Euler derivatives with derivative order a power of three. -/
def H2 : Prop :=
  let U := pentagonalSeries ℤ
  let Y (k : ℕ) := (PowerSeries.map (Int.castRingHom ℚ))
    (U.invOfUnit 1 * PowerSeries.mk (fun m => (m.choose (3^k) : ℤ) * coeff m U))
  ∀ k : ℕ, Y (k+1) ∈ Subring.closure (Set.range fun r : ℕ => macMahon (r+1))

/-- Prime-by-prime divisibility after adjoining the three-power Euler derivatives. -/
def H3 : Prop :=
  let U := pentagonalSeries ℤ
  let Y (k : ℕ) := (PowerSeries.map (Int.castRingHom ℚ))
    (U.invOfUnit 1 * PowerSeries.mk (fun m => (m.choose (3^k) : ℤ) * coeff m U))
  let G := Subring.closure ((Set.range fun r : ℕ => macMahon (r+1)) ∪ Set.range Y)
  ∀ p : ℕ, p.Prime → ∀ h : PowerSeries ℤ,
    (p:PowerSeries ℚ)*PowerSeries.map (Int.castRingHom ℚ) h ∈ G →
      PowerSeries.map (Int.castRingHom ℚ) h ∈ G

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2607_27702.main := by
  intro h₁ h₂ h₃ f
  let G := Subring.closure (Set.range fun r : ℕ => macMahon (r+1))
  let M := Algebra.adjoin ℚ {eisenstein 1 (-24),eisenstein 3 240,eisenstein 5 (-504)}
  let I := (PowerSeries.map (Int.castRingHom ℚ)).range
  constructor
  · intro hf
    have hM : G ≤ M.toSubring := Subring.closure_le.mpr (by
      rintro _ ⟨r,rfl⟩
      cases r with
      | zero => exact mac_one_quasi
      | succ r =>
        cases r with
        | zero => exact small_generators.2.1
        | succ r =>
          cases r with
          | zero => exact small_generators.2.2
          | succ r => exact h₁ r)
    have hI : G ≤ I := Subring.closure_le.mpr (by
      rintro _ ⟨r,rfl⟩
      exact integral_mac (r+1))
    exact ⟨hM hf,(integral_iff_range _).mpr (hI hf)⟩
  · rintro ⟨hm,hi⟩
    obtain ⟨g,rfl⟩ := (integral_iff_range f).mp hi
    let U := pentagonalSeries ℤ
    let Y (k : ℕ) := (PowerSeries.map (Int.castRingHom ℚ))
      (U.invOfUnit 1 * PowerSeries.mk (fun m => (m.choose (3^k) : ℤ) * coeff m U))
    let A := Subring.closure ((Set.range fun r : ℕ => macMahon (r+1)) ∪ Set.range Y)
    have incl : G ≤ A := Subring.closure_mono Set.subset_union_left
    have gen := integral_of_prime_saturation
      (fun e he => incl (small_generators.1 he)) h₃ (g:=g) hm
    refine (Subring.closure_le.mpr ?_) gen
    rintro g (⟨r,rfl⟩ | ⟨k,rfl⟩)
    · exact Subring.subset_closure ⟨r,rfl⟩
    · cases k with
      | zero =>
        simp only [Y,U,pow_zero]
        rw [first_euler_derivative]
        exact G.neg_mem (Subring.subset_closure ⟨0,rfl⟩)
      | succ k => exact h₂ k

end OMA.R_arxiv_2607_27702_R1
