import OMAReductions.R_mse_4815847_R1_H2_R2_H1_R1

-- Credit: @YOHSUKE-TAKAHASHI
namespace OMA.R_mse_4815847_R1_H2_R2_H1_R1_H3_R1
open Finset OMA.S_mse_4815847

def H1 : Prop := ∀ n : ℕ, 300 < n → n % 2 = 0 → ∀ a b d : ℤ,
    0 < a → 0 < b → a ≤ 2*(n:ℤ) → b ≤ 2*(n:ℤ) → |d| ≤ 4*(n:ℤ)^2+1 →
    2*a ≠ 3*b → b < a → a^2 + 4*n*a*b < ((n:ℤ)*b)^2 →
    (∃ z : ℤ, 0 < z ∧ z%2=(n:ℤ)%2 ∧ a<z*b ∧ z^2+4*n*z < (n:ℤ)^2) →
    (8*b < 3*a) →
    7*a < (n:ℤ)*b →
    (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2

def H2 : Prop := ∀ n : ℕ, 300 < n → n % 2 = 0 → ∀ a b d : ℤ,
    0 < a → 0 < b → a ≤ 2*(n:ℤ) → b ≤ 2*(n:ℤ) → |d| ≤ 4*(n:ℤ)^2+1 →
    2*a ≠ 3*b → b < a → a^2 + 4*n*a*b < ((n:ℤ)*b)^2 →
    (∃ z : ℤ, 0 < z ∧ z%2=(n:ℤ)%2 ∧ a<z*b ∧ z^2+4*n*z < (n:ℤ)^2) →
    (8*b < 3*a) →
    (n:ℤ)*b < 5*a →
    (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2

open Finset

/- The new strip is uniform in N and in its parity. Reflection in the penultimate row distinguishes two possible prefix lengths. A column sum bounds all earlier rows. -/
set_option maxHeartbeats 8000000 in
theorem excluded_belt (n : ℕ) (hn : 301 ≤ n) (a b d : ℤ) (hb : 0 < b)
    (lower : (n:ℤ)*b ≤ 7*a) (upperSlope : 5*a ≤ (n:ℤ)*b) :
    (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
     ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2 := by
  let mass (n : ℕ) (u v d : ℤ) : ℕ :=
    ∑ p ∈ (entries n).filter (fun p => u*(p.1:ℤ)+v*p.2 ≤ d), Nat.choose p.1 p.2

  let total (n : ℕ) := 2^(n+1) - 2*(n+1)

  let row (r : ℕ) (u v d : ℤ) : ℕ :=
    ∑ k ∈ Ioc 0 (r-1), if u*(r:ℤ)+v*k ≤ d then Nat.choose r k else 0

  have mass_rows (n : ℕ) (u v d : ℤ) :
      mass n u v d = ∑ r ∈ range (n+1), row r u v d := by
    unfold mass entries row
    rw [sum_filter, sum_filter, sum_product]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    have he : ((range (n+1)).filter (fun k => 1 ≤ k ∧ k+1 ≤ r)) = Ioc 0 (r-1) := by
      ext k
      simp only [mem_filter, mem_range, mem_Ioc]
      omega
    rw [← he, sum_filter]

  have mass_zero (u v d : ℤ) : mass 0 u v d = 0 := by simp [mass, entries]

  have mass_succ (n : ℕ) (u v d : ℤ) :
      mass (n+1) u v d = mass n u v d + row (n+1) u v d := by
    simp only [mass_rows, sum_range_succ _ (n+1)]

  let rowPrefix (r k : ℕ) := ∑ x ∈ Ioc 0 k, r.choose x

  have full_row (n : ℕ) : rowPrefix (n+1) n + 2 = 2^(n+1) := by
    have h := Nat.sum_range_choose (n+1)
    rw [sum_range_succ] at h
    have hh : ∑ x ∈ range (n+1), (n+1).choose x = 1 + rowPrefix (n+1) n := by
      have he : range (n+1) = insert 0 (Ioc 0 n) := by ext x; simp
      rw [he,
        sum_insert (by simp), Nat.choose_zero_right] <;> rfl
    rw [hh,Nat.choose_self] at h
    omega

  have total_eq (n : ℕ) : mass n 0 0 0 = total n := by
    induction n with
    | zero => simp [mass_zero,total]
    | succ n ih =>
      rw [mass_succ, ih]
      have h : row (n+1) 0 0 0 = rowPrefix (n+1) n := by simp [row,rowPrefix]
      rw [h]
      have h₁ := full_row n
      have h₂ : n+1 ≤ 2^n := Nat.lt_two_pow_self (n := n)
      unfold total
      rw [pow_succ 2 (n+1),pow_succ 2 n]
      omega

  have complement (n : ℕ) (u v d : ℤ) :
      mass n u v d + mass n (-u) (-v) (-d-1) = total n := by
    rw [← total_eq, mass_rows, mass_rows, mass_rows, ← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    unfold row
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    simp only [neg_mul, zero_mul, zero_add, le_refl, if_true]
    split_ifs <;> omega




  let wt (p : ℕ × ℕ) := p.1.choose p.2
  let weightOf (s : Finset (ℕ × ℕ)) := ∑ p ∈ s, wt p
  let tailCols (t J : ℕ) := (entries t).filter (fun p => J ≤ p.2)
  let upper (t : ℕ) (a b d : ℤ) := (entries t).filter (fun p => d < a*(p.1:ℤ)+b*p.2)

  have entry_iff {t : ℕ} {p : ℕ × ℕ} :
      p ∈ entries t ↔ p.1 ≤ t ∧ 1 ≤ p.2 ∧ p.2 < p.1 := by
    simp only [entries,mem_filter,mem_product,mem_range]
    omega

  have wt_mono {s t : Finset (ℕ × ℕ)} (h : s ⊆ t) : weightOf s ≤ weightOf t :=
    sum_le_sum_of_subset h

  have prefix_step (r k : ℕ) : rowPrefix r (k+1) = rowPrefix r k + r.choose (k+1) :=
    sum_Ioc_succ_top (by omega) _

  /- All interior entries are at least their row index. -/
  have column_total (t j : ℕ) (hj : 0 < j) (hjt : j ≤ t) :
      weightOf ((entries t).filter (fun p => p.2 = j)) + 1 = (t+1).choose (j+1) := by
    have he : weightOf ((entries t).filter (fun p => p.2 = j)) = ∑ r ∈ Ioc j t, r.choose j := by
      unfold weightOf
      apply sum_nbij' Prod.fst (fun r => (r,j))
      · intro p hp
        obtain ⟨he,hy⟩ := mem_filter.mp hp
        obtain ⟨_,_,_⟩ := entry_iff.mp he
        exact mem_Ioc.mpr ⟨by omega,by omega⟩
      · intro r hr
        obtain ⟨lo,hi⟩ := mem_Ioc.mp hr
        exact mem_filter.mpr ⟨entry_iff.mpr ⟨hi,hj,lo⟩,rfl⟩
      · intro p hp
        exact Prod.ext rfl (mem_filter.mp hp).2.symm
      · intro _ _; rfl
      · intro p hp; simp [wt,(mem_filter.mp hp).2]
    rw [he, ← Nat.sum_Icc_choose t j]
    have hset : Icc j t = insert j (Ioc j t) := by
      ext r; simp only [mem_Icc,mem_insert,mem_Ioc]; omega
    rw [hset,sum_insert (by simp),Nat.choose_self,add_comm]

  /- Hockey-stick identity for comparison with a fixed column in every earlier row. -/
  have tail_prefix (t k : ℕ) (hk : k < t) :
      weightOf (tailCols t (t-k)) + k = rowPrefix (t+1) k := by
    induction k with
    | zero =>
      have he : tailCols t (t-0) = ∅ := by
        ext p; simp only [tailCols,mem_filter,entry_iff,notMem_empty,iff_false]; omega
      rw [he]; simp [weightOf,rowPrefix]
    | succ k ih =>
      let j := t-(k+1)
      have he : weightOf (tailCols t j) = weightOf (tailCols t (t-k)) +
          weightOf ((entries t).filter (fun p => p.2=j)) := by
        unfold weightOf tailCols
        simp only [sum_filter,← sum_add_distrib]
        apply sum_congr rfl
        intro p _
        dsimp [j]
        split_ifs <;> omega
      have col := column_total t j (by dsimp [j]; omega) (by dsimp [j]; omega)
      have sym : (t+1).choose (j+1) = (t+1).choose (k+1) :=
        Nat.choose_symm_of_eq_add (by dsimp [j]; omega)
      specialize ih (by omega)
      rw [sym] at col
      rw [prefix_step]
      change weightOf (tailCols t j) + (k+1) = _
      omega

  have prefix_pascal (t k : ℕ) :
      rowPrefix (t+1) (k+1) = rowPrefix t (k+1) + rowPrefix t k + 1 := by
    induction k with
    | zero => simp [rowPrefix]
    | succ k ih =>
      rw [prefix_step (t+1),ih,prefix_step t (k+1),Nat.choose_succ_succ]
      have e := prefix_step t k
      simp only [Nat.succ_eq_add_one]
      omega

  have double_choose (t j : ℕ) (h : 3*j+2 ≤ t) :
      2*t.choose j ≤ t.choose (j+1) := by
    refine Nat.le_of_mul_le_mul_right (c := j+1) ?_ (by omega)
    rw [Nat.choose_succ_right_eq]
    have := Nat.mul_le_mul_left (t.choose j) (show 2*(j+1) ≤ t-j by omega)
    rwa [show 2*t.choose j*(j+1) = t.choose j*(2*(j+1)) by ring]

  have prefix_bound (t k : ℕ) (h : 3*k ≤ t) :
      rowPrefix t k + 1 ≤ 2*t.choose k := by
    induction k with
    | zero => simp [rowPrefix]
    | succ k ih =>
      rw [prefix_step]
      specialize ih (by omega)
      have := double_choose t k (by omega)
      omega

  have two_rows_bound (t k : ℕ) (hk : 3*k ≤ t) :
      rowPrefix (t+1) k ≤ rowPrefix t (k+1) := by
    cases k with
    | zero => simp [rowPrefix]
    | succ k =>
      rw [prefix_pascal,prefix_step t (k+1)]
      have h₁ := prefix_bound t k (by omega)
      have h₂ := double_choose t k (by omega)
      have h₃ : t.choose (k+1) ≤ t.choose (k+1+1) := by
        refine Nat.le_of_mul_le_mul_right (c := k+1+1) ?_ (by omega)
        rw [Nat.choose_succ_right_eq]
        exact Nat.mul_le_mul_left _ (by omega)
      omega




  have upper_eq (n : ℕ) (a b d : ℤ) :
      weightOf (upper n a b d) = mass n (-a) (-b) (-d-1) := by
    unfold weightOf upper mass wt
    congr 1
    apply filter_congr
    intro p _
    simp only [neg_mul]
    omega

  have cut_prefix (t : ℕ) (a b d : ℤ) (hb : 0 < b) :
      ∃ k ≤ t, row (t+1) a b d = rowPrefix (t+1) k ∧
        (0 < k → a*((t:ℤ)+1)+b*k ≤ d) ∧
        (k<t → d < a*((t:ℤ)+1)+b*(k+1)) := by
    let s := (Ioc 0 t).filter (fun j : ℕ => a*((t:ℤ)+1)+b*j ≤ d)
    have hr : row (t+1) a b d = ∑ j ∈ s, (t+1).choose j := by
      simp [row,s,sum_filter]
    by_cases hs : s.Nonempty
    · let k := s.max' hs
      have hkm : k ∈ s := max'_mem .. 
      obtain ⟨hi,hd⟩ := mem_filter.mp hkm
      obtain ⟨_,hkt⟩ := mem_Ioc.mp hi
      have es : s = Ioc 0 k := by
        ext j
        constructor
        · intro hj
          exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hj).1).1, le_max' _ _ hj⟩
        · intro hj
          have hp := mem_Ioc.mp hj
          have hm : b*(j:ℤ) ≤ b*k := mul_le_mul_of_nonneg_left (by exact_mod_cast hp.2) hb.le
          exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.1,hp.2.trans hkt⟩,by omega⟩
      refine ⟨k,hkt,by simpa only [es,rowPrefix] using hr,fun _ => hd,?_⟩
      intro h
      by_contra! g
      have hj : k+1 ∈ s := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by push_cast; exact g⟩
      have := le_max' s (k+1) hj
      change k+1 ≤ k at this
      omega
    · have e := not_nonempty_iff_eq_empty.mp hs
      refine ⟨0,Nat.zero_le _,by simp [hr,e,rowPrefix],by omega,?_⟩
      intro h
      by_contra! g
      apply hs
      exact ⟨1,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by simpa using g⟩⟩

  have balance_gap {t k : ℕ} (a b d : ℤ) (hr : row (t+1) a b d = rowPrefix (t+1) k)
      (eq : mass (t+1) a b d = weightOf (upper (t+1) a b d)) :
      rowPrefix (t+1) k = weightOf (upper t a b d) + t := by
    have gap : total (t+1) = 2*total t + 2*t := by
      have h : t+1 ≤ 2^t := Nat.lt_two_pow_self
      unfold total
      rw [pow_succ 2 (t+1),pow_succ 2 t]
      omega
    have cn := complement (t+1) a b d
    have ct := complement t a b d
    rw [upper_eq] at eq ⊢
    rw [← eq,mass_succ,hr,gap] at cn
    omega

  have earlier_anchor {t k : ℕ} (hk : k < t) (a b d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (bal : rowPrefix (t+1) k = weightOf (upper t a b d) + t) :
      d < a*(t:ℤ)+b*((t:ℤ)-k-1) := by
    by_contra! hd
    let U := upper t a b d
    let C := tailCols t (t-k)
    have hsub : U ⊆ C := by
      intro p hp
      obtain ⟨he,hu⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨he,?_⟩
      obtain ⟨hr,_,_⟩ := entry_iff.mp he
      by_contra! he'
      have h₁ : a*(p.1:ℤ) ≤ a*t := mul_le_mul_of_nonneg_left (by exact_mod_cast hr) ha
      have h₂ : b*(p.2:ℤ) ≤ b*((t:ℤ)-k-1) := mul_le_mul_of_nonneg_left (by omega) hb
      omega
    have gap := tail_prefix t k hk
    change weightOf C + k = _ at gap
    change _ = weightOf U + t at bal
    by_cases hrev : C ⊆ U
    · have := wt_mono hrev
      omega
    · obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp hrev
      have ins : insert p U ⊆ C := insert_subset hp hsub
      have hi := wt_mono ins
      have hsum : weightOf (insert p U) = wt p + weightOf U := by
        unfold weightOf; rw [sum_insert hp']
      rw [hsum] at hi
      obtain ⟨he,hj⟩ := mem_filter.mp hp
      obtain ⟨hr,hj',hjlt⟩ := entry_iff.mp he
      have hwt : p.1 ≤ wt p := OMA.R_mse_4815847_R1_H2_R2.entry_lower _ _ hj' hjlt
      omega

  have penultimate_bound {t k : ℕ} (hk : k+1 < t) (a b d : ℤ) (hb : 0 ≤ b)
      (hcut : d < a*(t:ℤ)+b*((t:ℤ)-k-1)) :
      rowPrefix t (k+1) ≤ weightOf (upper t a b d) := by
    let f (j : ℕ) : ℕ × ℕ := (t,t-j)
    have sub : (Ioc 0 (k+1)).image f ⊆ upper t a b d := by
      intro p hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      obtain ⟨hjpos,hjle⟩ := mem_Ioc.mp hj
      have hle : b*((t:ℤ)-k-1) ≤ b*((t-j:ℕ):ℤ) :=
        mul_le_mul_of_nonneg_left (by omega) hb
      exact mem_filter.mpr ⟨entry_iff.mpr ⟨le_rfl,by dsimp [f]; omega,by dsimp [f]; omega⟩,
        by dsimp [f]; omega⟩
    have e : weightOf ((Ioc 0 (k+1)).image f) = rowPrefix t (k+1) := by
      unfold weightOf rowPrefix
      rw [sum_image]
      · apply sum_congr rfl
        intro j hj
        change t.choose (t-j) = t.choose j
        exact Nat.choose_symm (by have := mem_Ioc.mp hj; omega)
      · intro j hj l hl hh
        have eq : t-j = t-l := congrArg Prod.snd hh
        have := mem_Ioc.mp hj
        have := mem_Ioc.mp hl
        omega
    exact e ▸ wt_mono sub




  /- A hypothetical balanced positive cut must satisfy both bounds on its last-row prefix. -/
  have balanced_locus (t : ℕ) (ht : 3 ≤ t) (a b d : ℤ) (ha : 0 < a) (hb : 0 < b)
      (bal : mass (t+1) a b d = weightOf (upper (t+1) a b d)) :
      ∃ k : ℕ, t < 3*k ∧ k < t ∧ a*((t:ℤ)+1)+b*k ≤ d ∧
        d < a*(t:ℤ)+b*((t:ℤ)-k-1) ∧ rowPrefix (t+1) k = weightOf (upper t a b d)+t ∧
        d < a*((t:ℤ)+1)+b*(k+1) := by
    obtain ⟨k,hkt,hr,hd,hnxt⟩ := cut_prefix t a b d hb
    have gap := balance_gap a b d hr bal
    have hk0 : 0 < k := by
      by_contra! hz
      have : k=0 := by omega
      simp [this,rowPrefix] at gap
      omega
    have hk : k < t := by
      by_contra! he
      have eqk : k=t := by omega
      have hprev := complement t a b d
      have htot : total t + 2*(t+1) = 2^(t+1) := by
        have h : t+1 ≤ 2^t := Nat.lt_two_pow_self
        unfold total; rw [pow_succ]; omega
      rw [eqk,upper_eq] at gap
      have hrow := full_row t
      omega
    have hc := earlier_anchor hk a b d ha.le hb.le gap
    refine ⟨k,?_,hk,hd hk0,hc,gap,hnxt hk⟩
    by_contra! hsmall
    have h₁ := two_rows_bound t k hsmall
    have h₂ := penultimate_bound (show k+1<t by omega) a b d hb.le hc
    omega




  /- Telescoping adjacent ratios bound a whole prefix using its last coefficient. -/
  have prefix_row_identity (t k : ℕ) (hk : 0 < k) :
      rowPrefix (t+1) k = rowPrefix t k + ∑ j ∈ range k, t.choose j := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have he : range (j+1) = insert 0 (Ioc 0 j) := by ext i; simp
    rw [prefix_pascal,he,sum_insert (by simp),Nat.choose_zero_right]
    simp only [rowPrefix,Nat.succ_eq_add_one]
    omega





  -- Translate bounds on the adjacent ratio into integer inequalities on weights.
  have ratio_up (t j u v : ℕ) (hj : j ≤ t) (h : u*(j+1) ≤ v*(t-j)) :
      u*t.choose j ≤ v*t.choose (j+1) := by
    have eq := Nat.choose_succ_right_eq t j
    apply (Nat.mul_le_mul_right_iff (show 0 < j+1 by omega)).mp
    calc
      _ = (u*(j+1))*t.choose j := by ring
      _ ≤ (v*(t-j))*t.choose j := Nat.mul_le_mul_right _ h
      _ = _ := by nlinarith only [congrArg (v * ·) eq]

  have ratio_down (t j u v : ℕ) (hj : j ≤ t) (h : u*(t-j) ≤ v*(j+1)) :
      u*t.choose (j+1) ≤ v*t.choose j := by
    have eq := Nat.choose_succ_right_eq t j
    apply (Nat.mul_le_mul_right_iff (show 0 < j+1 by omega)).mp
    calc
      _ = (u*(t-j))*t.choose j := by nlinarith only [congrArg (u * ·) eq]
      _ ≤ (v*(j+1))*t.choose j := Nat.mul_le_mul_right _ h
      _ = _ := by ring

  have small_prefix (t k : ℕ) (ht : 300 ≤ t) (hk : 7*k+4 ≤ 3*t) :
      (∑ j ∈ range k, t.choose j) ≤ t.choose (k+1)+t.choose (k+2) := by
    have aux (i : ℕ) (hi : i ≤ k) : (∑ j ∈ range i, t.choose j) ≤ 3*t.choose i := by
      induction i with
      | zero => simp
      | succ i ih =>
        have a := ratio_up t i 4 3 (by omega) (by omega)
        rw [sum_range_succ]
        have := ih (by omega)
        omega
    have a := ratio_up t k 21 16 (by omega) (by omega)
    have b := ratio_up t (k+1) 21 16 (by omega) (by omega)
    have c := aux k le_rfl
    simp only [Nat.add_assoc,Nat.reduceAdd] at b
    omega

  -- Delete the earlier prefix and retain six explicit coefficients below k.
  have large_prefix (t x : ℕ) (ht : 300 ≤ t) (hk : 4*t ≤ 10*(x+7)+15)
      (hlt : x+8 < t) :
      rowPrefix t x + t.choose (x+8) + t < ∑ j ∈ range (x+7), t.choose j := by
    have a := ratio_down t (x+7) 119 182 (by omega) (by omega)
    have b := ratio_down t (x+6) 118 183 (by omega) (by omega)
    have c := ratio_down t (x+5) 117 184 (by omega) (by omega)
    have d := ratio_down t (x+4) 116 185 (by omega) (by omega)
    have e := ratio_down t (x+3) 115 186 (by omega) (by omega)
    have f := ratio_down t (x+2) 114 187 (by omega) (by omega)
    have pos := Nat.choose_pos (show x+8 ≤ t by omega)
    have reserve := OMA.R_mse_4815847_R1_H2_R2.entry_lower t (x+1) (by omega) (by omega)
    have hx : (∑ j ∈ range (x+1), t.choose j) = 1 + rowPrefix t x := by
      have sets : range (x+1) = insert 0 (Ioc 0 x) := by ext i; simp
      rw [sets,sum_insert (by simp),Nat.choose_zero_right] <;> rfl
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, hx]
    simp only [Nat.add_assoc,Nat.reduceAdd] at a b c d e f ⊢
    omega

  -- When exactly k+1 reflected entries of row t are above the line, the
  -- earlier rows are contained in a single set of columns.
  have cap_strip (t x : ℕ) (ht : 300 ≤ t) (hx : x+8 < t) (a b d : ℤ)
      (hb : 0 < b) (ha : 8*b ≤ a)
      (hd : a*(t:ℤ)+b*((t:ℤ)-(x+7)-2) ≤ d) :
      weightOf (upper t a b d) ≤ rowPrefix t (x+8) + rowPrefix t x := by
    let f (j : ℕ) : ℕ × ℕ := (t,t-j)
    let last := (Ioc 0 (x+8)).image f
    let early := tailCols (t-1) ((t-1)-x)
    have incl : upper t a b d ⊆ last ∪ early := by
      intro p hp
      obtain ⟨hent,hu⟩ := mem_filter.mp hp
      obtain ⟨hr,hk,hk'⟩ := entry_iff.mp hent
      by_cases eq : p.1=t
      · apply mem_union_left
        apply mem_image.mpr
        have gr : (t:ℤ)-(x+7)-2 < p.2 := by
          by_contra! h
          have g := mul_le_mul_of_nonneg_left h hb.le
          rw [eq] at hu
          omega
        exact ⟨t-p.2,mem_Ioc.mpr ⟨by omega,by omega⟩,Prod.ext eq.symm (by dsimp [f]; omega)⟩
      · apply mem_union_right
        apply mem_filter.mpr
        refine ⟨entry_iff.mpr ⟨by omega,hk,hk'⟩,?_⟩
        by_contra! h
        have g1 := mul_le_mul_of_nonneg_left (show (p.1:ℤ) ≤ (t:ℤ)-1 by omega) (show 0 ≤ a by omega)
        have g2 := mul_le_mul_of_nonneg_left (show (p.2:ℤ) ≤ (t:ℤ)-x-2 by omega) hb.le
        linarith only [hu,hd,g1,g2,ha,hb]
    have we : weightOf early ≤ rowPrefix t x := by
      have c := tail_prefix (t-1) x (by omega)
      rw [show t-1+1=t by omega] at c
      change weightOf early + x = _ at c
      omega
    have wl : weightOf last = rowPrefix t (x+8) := by
      dsimp [last,weightOf,rowPrefix]
      rw [sum_image]
      · apply sum_congr rfl
        intro j hj
        change t.choose (t-j) = t.choose j
        exact Nat.choose_symm (by have := mem_Ioc.mp hj; omega)
      · intro j hj l hl eq
        have g := congrArg Prod.snd eq
        dsimp [f] at g
        have := mem_Ioc.mp hj; have := mem_Ioc.mp hl; omega
    have un : weightOf (last ∪ early) ≤ weightOf last + weightOf early := by
      have u : weightOf (last ∪ early) + weightOf (last ∩ early) = weightOf last + weightOf early := Finset.sum_union_inter
      omega
    have := wt_mono incl
    omega
  intro eq
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  push_cast at lower upperSlope
  have eight : 8*b ≤ a := by
    have g := mul_le_mul_of_nonneg_right (show (56:ℤ) ≤ (t:ℤ)+1 by omega) hb.le
    linarith
  obtain ⟨k,large,hkt,lo,hi,gap,nextCut⟩ := balanced_locus t (by omega) a b d (by omega) hb eq.symm
  have small : 7*k+4 ≤ 3*t := by
    by_contra! h
    have g := mul_le_mul_of_nonneg_right (show (7:ℤ)*((t:ℤ)-2*k-1) ≤ t+1 by omega) hb.le
    linarith only [g,lo,hi,lower]
  rw [prefix_row_identity _ _ (by omega)] at gap
  by_cases far : d < a*(t:ℤ)+b*((t:ℤ)-k-2)
  · have cut : d < a*(t:ℤ)+b*((t:ℤ)-(k+1:ℕ)-1) := by push_cast; linarith only [far]
    have m := penultimate_bound (k:=k+1) (show k+1+1<t by omega) a b d hb.le cut
    rw [prefix_step,prefix_step] at m
    have := small_prefix t k (by omega) small
    simp only [Nat.add_assoc,Nat.reduceAdd] at m
    omega
  · have big : 4*t ≤ 10*k+15 := by
      push_neg at far
      by_contra! h
      have g := mul_le_mul_of_nonneg_right (show (t:ℤ)+1 ≤ 5*((t:ℤ)-2*k-3) by omega) hb.le
      linarith only [far,nextCut,upperSlope,g]
    obtain ⟨x,hx⟩ : ∃ x, k=x+7 := ⟨k-7,by omega⟩
    subst k
    push_cast at far
    have g := cap_strip t x (by omega) (by omega) a b d hb eight (le_of_not_gt far)
    rw [show x+8=x+7+1 by omega,prefix_step] at g
    simp only [Nat.add_assoc,Nat.reduceAdd] at g
    have := large_prefix t x (by omega) big (by omega)
    omega
theorem main : H1 → H2 → OMA.R_mse_4815847_R1_H2_R2_H1_R1.H3 := by
  intro below above n hn hp a b d ha hb hau hbu hd hr hab hq hz hs
  by_cases low : 7*a < (n:ℤ)*b
  · exact below n hn hp a b d ha hb hau hbu hd hr hab hq hz hs low
  by_cases high : (n:ℤ)*b < 5*a
  · exact above n hn hp a b d ha hb hau hbu hd hr hab hq hz hs high
  exact excluded_belt n (by omega) a b d hb (le_of_not_gt low) (le_of_not_gt high)
end OMA.R_mse_4815847_R1_H2_R2_H1_R1_H3_R1
