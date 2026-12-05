import OMAStatements.S_oeis_a358048

namespace DigitSharingSpiral

open Finset OMA.S_oeis_a358048

private instance (u v : ℤ × ℤ) : Decidable (Adjacent u v) := by
  unfold Adjacent
  infer_instance

private def ringCell (r k : ℕ) : ℤ × ℤ :=
  if k < 2*r then (r,1-(r : ℤ)+k)
  else if k < 4*r then (3*(r : ℤ)-1-k,r)
  else if k < 6*r then (-(r : ℤ),5*(r : ℤ)-1-k)
  else (1-7*(r : ℤ)+k,-(r : ℤ))

private theorem ring_bounds {n : ℕ} (hn : 0 < n) :
    let r := spiralRadius n
    0 < r ∧ (2*r-1)^2 ≤ n ∧ n < (2*r-1)^2+8*r := by
  let r := spiralRadius n
  have hs : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa using (show 1 ≤ n by omega))
  have hr : 0 < r := by dsimp [r,spiralRadius]; omega
  have hlow : 2*r-1 ≤ n.sqrt := by dsimp [r,spiralRadius]; omega
  have hhigh : n.sqrt < 2*r+1 := by dsimp [r,spiralRadius]; omega
  refine ⟨hr, Nat.le_sqrt'.mp hlow, ?_⟩
  have ht := Nat.sqrt_lt'.mp hhigh
  have he : (2*r+1)^2 = (2*r-1)^2+8*r := by
    have hsub : 2*r-1+1 = 2*r := by omega
    nlinarith
  exact he ▸ ht

private theorem ringCell_radius {r k : ℕ} (hk : k < 8*r) :
    max |(ringCell r k).1| |(ringCell r k).2| = (r : ℤ) := by
  unfold ringCell
  split_ifs with h₂ h₄ h₆
  · simp only [abs_of_nonneg (Int.natCast_nonneg r), max_eq_left_iff, abs_le]
    omega
  · simp only [abs_of_nonneg (Int.natCast_nonneg r), max_eq_right_iff, abs_le]
    omega
  · simp only [abs_neg, abs_of_nonneg (Int.natCast_nonneg r), max_eq_left_iff, abs_le]
    omega
  · simp only [abs_neg, abs_of_nonneg (Int.natCast_nonneg r), max_eq_right_iff, abs_le]
    omega

private theorem ringCell_injective {r k l : ℕ} (_hk : k < 8*r) (hl : l < 8*r)
    (h : ringCell r k = ringCell r l) : k = l := by
  unfold ringCell at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

private theorem spiral_pos_eq {n : ℕ} (hn : 0 < n) :
    spiralCell n = ringCell (spiralRadius n) (n-(2*spiralRadius n-1)^2) := by
  simp [spiralCell,hn.ne',ringCell]

private theorem spiralCell_injective : Function.Injective spiralCell := by
  intro n m he
  have normRadius (i : ℕ) :
      max |(spiralCell i).1| |(spiralCell i).2| = (spiralRadius i : ℤ) := by
    by_cases h : i = 0
    · subst i
      decide
    · obtain ⟨_,hlo,hhi⟩ := ring_bounds (Nat.pos_of_ne_zero h)
      rw [spiral_pos_eq (Nat.pos_of_ne_zero h)]
      exact ringCell_radius (by omega)
  have hr : spiralRadius n = spiralRadius m := by
    have hn := normRadius n
    rw [he,normRadius] at hn
    exact_mod_cast hn.symm
  by_cases hn : n = 0
  · by_contra he
    have hm : m ≠ 0 := by omega
    obtain ⟨hp,_,_⟩ := ring_bounds (Nat.pos_of_ne_zero hm)
    rw [← hr,hn] at hp
    contradiction
  by_cases hm : m = 0
  · obtain ⟨hp,_,_⟩ := ring_bounds (Nat.pos_of_ne_zero hn)
    rw [hr,hm] at hp
    contradiction
  obtain ⟨_,hnlo,hnhi⟩ := ring_bounds (Nat.pos_of_ne_zero hn)
  obtain ⟨_,hmlo,hmhi⟩ := ring_bounds (Nat.pos_of_ne_zero hm)
  rw [spiral_pos_eq (Nat.pos_of_ne_zero hn),spiral_pos_eq (Nat.pos_of_ne_zero hm),hr] at he
  rw [hr] at hnlo hnhi
  have hk := ringCell_injective (by omega) (by omega) he
  omega

private theorem neighbors_card (i N : ℕ) :
    #((range N).filter fun j => Adjacent (spiralCell i) (spiralCell j)) ≤ 9 := by
  let dx := fun j => (spiralCell j).1-(spiralCell i).1
  let dy := fun j => (spiralCell j).2-(spiralCell i).2
  have h := card_le_card_of_injOn (fun j => (dx j,dy j))
    (t := (Icc (-1 : ℤ) 1) ×ˢ (Icc (-1 : ℤ) 1)) (s := (range N).filter
      fun j => Adjacent (spiralCell i) (spiralCell j)) (by
        intro j hj
        obtain ⟨_,hx,hy⟩ := (mem_filter.mp hj).2
        rw [abs_le] at hx hy
        exact mem_product.mpr ⟨mem_Icc.mpr (by dsimp [dx]; omega),
          mem_Icc.mpr (by dsimp [dy]; omega)⟩) (by
        intro j _ k _ he
        apply spiralCell_injective
        apply Prod.ext
        · have h := congrArg Prod.fst he
          dsimp [dx] at h
          omega
        · have h := congrArg Prod.snd he
          dsimp [dy] at h
          omega)
  refine h.trans_eq ?_
  simp only [card_product,Int.card_Icc]
  decide

private theorem digit_bound {x d : ℕ} (hd : d ∈ digits x) : d < 10 := by
  by_cases h : x = 0
  · simp [digits,h] at hd
    omega
  · rw [digits, if_neg h,List.mem_toFinset] at hd
    exact Nat.digits_lt_base (by decide) hd

private theorem has_digit (x : ℕ) : (digits x).Nonempty := by
  by_cases h : x = 0
  · simp [digits,h]
  · have hne := (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr h
    exact ⟨_, by rw [digits,if_neg h,List.mem_toFinset]; exact List.getLast_mem hne⟩

private def Universal (x : ℕ) : Prop := ∀ d < 10, d ∈ digits x

private theorem universal_prefix (k x : ℕ) (hx : x < 10^k) :
    Universal (1023456789 * 10^k+x) := by
  let h : ℕ := 1023456789
  let ds := Nat.digits 10 x
  have hl : ds.length ≤ k := (Nat.digits_length_le_iff (by decide) x).mpr hx
  have hd := Nat.digits_append_zeroes_append_digits (k := k-ds.length)
    (b := 10) (m := h) (n := x) (by decide) (by decide : 0 < h)
  change ds ++ List.replicate (k-ds.length) 0 ++ Nat.digits 10 h =
    Nat.digits 10 (x+10^(ds.length+(k-ds.length))*h) at hd
  rw [show ds.length+(k-ds.length)=k by omega] at hd
  have he : h*10^k+x = x+10^k*h := by ring
  intro d hlt
  change d ∈ digits (h*10^k+x)
  rw [digits,if_neg (by positivity),List.mem_toFinset,he,← hd]
  apply List.mem_append_right
  interval_cases d <;> decide

private theorem universal_eligible {a : ℕ → ℕ} {n x : ℕ}
    (hu : Universal x) (hf : ∀ i < n, a i ≠ x) : Eligible a n x := by
  intro i hi
  refine ⟨hf i hi, fun _ => ?_⟩
  obtain ⟨d,hd⟩ := has_digit (a i)
  exact ⟨d,mem_inter.mpr ⟨hd,hu d (digit_bound hd)⟩⟩

private theorem eligible_exists (a : ℕ → ℕ) (n : ℕ) :
    ∃ x, Eligible a n x := by
  let used := (range n).image a
  let k := used.sup id + 1
  let x := 1023456789 * 10^k
  have hpow := Nat.lt_two_pow_self (n := k)
  have hcomp : 2^k ≤ 10^k := Nat.pow_le_pow_left (by decide) _
  have hscale : 10^k ≤ x := by
    dsimp [x]
    calc
      10^k = 1 * 10^k := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right (10^k) (by decide)
  refine ⟨x,universal_eligible ?_ ?_⟩
  · have hh := universal_prefix k 0 (pow_pos (by decide : (0 : ℕ) < 10) k)
    simp only [Nat.add_zero,x] at hh ⊢
    exact hh
  · intro i hi he
    have hm : x ∈ used := mem_image.mpr ⟨i,mem_range.mpr hi,he⟩
    have hh := Finset.le_sup (f := id) hm
    exact (Nat.lt_succ_self (used.sup id) |>.trans hpow |>.trans_le (hcomp.trans hscale)).not_ge hh

private noncomputable def prior : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | n+1 =>
    let a := prior n
    Function.update a n (sInf {x | Eligible a n x})

private noncomputable def seq (n : ℕ) := prior (n+1) n

private theorem prior_agrees {i n : ℕ} (hi : i < n) : prior n i = seq i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i = n
    · subst i
      rfl
    · rw [prior,Function.update_of_ne he]
      exact ih (by omega)

private theorem seq_greedy (n : ℕ) : IsLeast {x | Eligible seq n x} (seq n) := by
  have e : {x | Eligible (prior n) n x} = {x | Eligible seq n x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Eligible]
    exact ⟨fun h i hi => prior_agrees hi ▸ h i hi,
      fun h i hi => (prior_agrees hi).symm ▸ h i hi⟩
  have h : seq n = sInf {x | Eligible seq n x} := by
    change prior (n+1) n = _
    rw [prior,Function.update_self,e]
  rw [h]
  exact isLeast_csInf (eligible_exists seq n)

private theorem seq_injective : Function.Injective seq :=
  Function.Injective.of_lt_imp_ne fun i j h => ((seq_greedy j).1 i h).1

private theorem lack_divmod {x d : ℕ} (hd : d ≠ 0) (h : d ∉ digits x) :
    d ∉ digits (x/10) ∧ x%10 ≠ d := by
  by_cases hx : x=0
  · simp [hx,digits,hd,Ne.symm hd]
  rw [digits,if_neg hx,List.mem_toFinset,Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)] at h
  constructor
  · intro hz
    by_cases he : x/10=0
    · exact hd (by simpa [digits,he] using hz)
    · rw [digits,if_neg he,List.mem_toFinset] at hz
      exact h (List.mem_cons_of_mem _ hz)
  · intro he
    exact h (he ▸ List.mem_cons_self)

private def Without (d k : ℕ) : Finset ℕ :=
  (range (10^k)).filter fun x => d ∉ digits x

private theorem without_card {d : ℕ} (hpos : d ≠ 0) (hd : d < 10) (k : ℕ) :
    #(Without d k) ≤ 9^k := by
  induction k with
  | zero =>
    simpa only [Without,pow_zero,card_range] using
      (card_filter_le (s := range 1) (fun x => d ∉ digits x))
  | succ k ih =>
    let alphabet := (range 10).erase d
    have hα : #alphabet = 9 := by
      simp [alphabet,card_erase_of_mem (mem_range.mpr hd)]
    have h := card_le_card_of_injOn (fun x : ℕ => (x/10,x%10))
      (s := Without d (k+1)) (t := Without d k ×ˢ alphabet) (by
        intro x hx
        obtain ⟨hn,hm⟩ := mem_filter.mp hx
        have hlt := mem_range.mp hn
        rw [pow_succ'] at hlt
        obtain ⟨h₁,h₂⟩ := lack_divmod hpos hm
        exact mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.div_lt_of_lt_mul hlt),h₁⟩,
            mem_erase.mpr ⟨h₂,mem_range.mpr (Nat.mod_lt _ (by decide))⟩⟩) (by
        intro x _ y _ he
        have hdiv := congrArg Prod.fst he
        have hmod := congrArg Prod.snd he
        simp only at hdiv hmod
        have hx := Nat.div_add_mod x 10
        rw [hdiv,hmod] at hx
        exact hx.symm.trans (Nat.div_add_mod y 10))
    rw [card_product,hα] at h
    rw [pow_succ]
    exact h.trans (Nat.mul_le_mul_right 9 ih)

-- The fixed leading block supplies 10^k candidates below 10^(k+10).
private theorem seq_bound {n k : ℕ} (hn : n < 10^k) : seq n < 10^(k+10) := by
  let f := fun x : ℕ => 1023456789 * 10^k+x
  let pool := (range (10^k)).image f
  let used := (range n).image seq
  have hpool : #pool = 10^k := by
    rw [card_image_of_injective _ (by intro a b h; dsimp [f] at h; omega),card_range]
  have hused : #used ≤ n := card_image_le.trans_eq (card_range _)
  have hsub : ¬ pool ⊆ used := fun h => by
    have hcard := card_le_card h
    omega
  obtain ⟨v,hv,hfresh⟩ := Finset.not_subset.mp hsub
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  have hbound := (seq_greedy n).2 (universal_eligible (universal_prefix k x (mem_range.mp hx))
    (fun i hi he => hfresh (mem_image.mpr ⟨i,mem_range.mpr hi,he⟩)))
  have hfw : f x < 10^(k+10) := by
    have hsmall := mem_range.mp hx
    dsimp [f]
    rw [pow_add]
    norm_num
    omega
  exact hbound.trans_lt hfw

private theorem small_exception_set (m : ℕ) :
    ∃ k, 9*9^(k+10)+(m+1)<10^k := by
  have hb (k : ℕ) : (9+k)*9^k ≤ 9*10^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      have hk : (9+(k+1))*9 ≤ 10*(9+k) := by omega
      calc
        (9+(k+1))*9^(k+1) = ((9+(k+1))*9)*9^k := by rw [pow_succ]; ring
        _ ≤ (10*(9+k))*9^k := Nat.mul_le_mul_right _ hk
        _ = 10*((9+k)*9^k) := by ring
        _ ≤ 10*(9*10^k) := Nat.mul_le_mul_left _ ih
        _ = 9*10^(k+1) := by rw [pow_succ]; ring
  let c := 9*9^10+(m+1)
  let k := 9*c
  refine ⟨k,?_⟩
  have large : (c+1)*9^k ≤ 10^k := by
    have h := hb k
    rw [show 9+k=9*(c+1) by dsimp [k]; ring, Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)
  have hone : 1 ≤ (9:ℕ)^k := Nat.succ_le_of_lt (pow_pos (by decide : (0 : ℕ)<9) k)
  calc
    _ ≤ c*9^k := by
      rw [pow_add]
      dsimp [c]
      have h := Nat.mul_le_mul_left (m+1) hone
      simp only [Nat.mul_one] at h
      calc
        9*(9^k*9^10)+(m+1) ≤ 9*(9^k*9^10)+(m+1)*9^k := Nat.add_le_add_left h _
        _ = _ := by
          clear_value k
          ring
    _ < (c+1)*9^k := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ ≤ _ := large

private theorem all_values (m : ℕ) : m ∈ Set.range seq := by
  classical
  by_cases h0 : m=0
  · subst m
    exact ⟨0,Nat.le_zero.mp ((seq_greedy 0).2 (fun i h => False.elim (by omega)))⟩
  by_contra! hmissing
  let ds := Nat.digits 10 m
  have hds : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h0
  let d := ds.getLast hds
  have hd0 : d ≠ 0 := Nat.getLast_digit_ne_zero 10 h0
  have hdm : d ∈ digits m := by
    rw [digits,if_neg h0,List.mem_toFinset]
    exact List.getLast_mem hds
  obtain ⟨k,hk⟩ := small_exception_set m
  let N := 10^k
  let bad := (range N).filter fun i => d ∉ digits (seq i)
  let hit := fun i => (range N).filter fun j => Adjacent (spiralCell i) (spiralCell j)
  let blocked := bad.biUnion hit
  let low := (range N).filter fun i => seq i ≤ m
  have hbad : #bad ≤ 9^(k+10) := by
    refine le_trans (card_le_card_of_injOn seq (t := Without d (k+10)) ?_ ?_)
      (without_card hd0 (digit_bound hdm) _)
    · intro i hi
      obtain ⟨hi,hb⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (seq_bound (mem_range.mp hi)),hb⟩
    · exact seq_injective.injOn
  have hblocked : #blocked ≤ 9*9^(k+10) := by
    calc
      _ ≤ ∑ i ∈ bad, #(hit i) := card_biUnion_le
      _ ≤ ∑ _i ∈ bad, 9 := sum_le_sum fun i _ => neighbors_card i N
      _ = 9*#bad := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left 9 hbad
  have hlow : #low ≤ m+1 := by
    have h := card_le_card_of_injOn seq (s := low) (t := range (m+1)) (by
      intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)) seq_injective.injOn
    simpa using h
  have hcover : range N ⊆ blocked ∪ low := by
    intro j hj
    by_cases hjb : j ∈ blocked
    · exact mem_union_left _ hjb
    · have hele : Eligible seq j m := by
        intro i hi
        refine ⟨fun he => hmissing ⟨i,he⟩, fun hadj => ?_⟩
        refine ⟨d,mem_inter.mpr ⟨?_,hdm⟩⟩
        by_contra hno
        have hib : i ∈ bad := mem_filter.mpr
          ⟨mem_range.mpr (hi.trans (mem_range.mp hj)), hno⟩
        exact hjb (mem_biUnion.mpr ⟨i,hib,mem_filter.mpr ⟨hj,hadj⟩⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hj,(seq_greedy j).2 hele⟩)
  have hcard := (card_le_card hcover).trans (card_union_le blocked low)
  rw [card_range] at hcard
  dsimp [N] at hcard
  omega

end DigitSharingSpiral

theorem OMA.solution : type_of% @OMA.S_oeis_a358048.main :=
  ⟨_,DigitSharingSpiral.seq_greedy,DigitSharingSpiral.all_values⟩
