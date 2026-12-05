import OMAStatements.S_mo_71011

open scoped BigOperators

open OMA.S_mo_71011

namespace Walk71011

theorem before_irrefl {n : ℕ} (w : Path n) (t : Fin n) : ¬comesBefore w t t := by
  simp [comesBefore]

theorem before_trans {n : ℕ} (w : Path n) {i j k : Fin n}
    (h : comesBefore w i j) (h' : comesBefore w j k) : comesBefore w i k := by
  unfold comesBefore at *
  rcases h with lt|⟨he,hij⟩ <;> rcases h' with lt'|⟨he',hjk⟩
  · exact Or.inl (lt.trans lt')
  · exact Or.inl (lt.trans_eq he')
  · exact Or.inl (he.trans_lt lt')
  · exact Or.inr ⟨he.trans he',hij.trans hjk⟩

theorem before_total {n : ℕ} (w : Path n) {i j : Fin n} (h : i ≠ j) :
    comesBefore w i j ∨ comesBefore w j i := by
  rcases lt_trichotomy (location 0 w i.val) (location 0 w j.val) with hl | he | hg
  · exact Or.inl (Or.inl hl)
  · rcases lt_or_gt_of_ne h with hw|hw
    · exact Or.inl (Or.inr ⟨he,hw⟩)
    · exact Or.inr (Or.inr ⟨he.symm,hw⟩)
  · exact Or.inr (Or.inl hg)

theorem rank_lt {n : ℕ} (w : Path n) (t : Fin n) : rank w t < n := by
  classical
  have h1 : (Finset.univ.filter (fun i ↦ comesBefore w i t)) ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ before_irrefl w t ?_⟩
    have : t ∈ Finset.univ.filter (fun i ↦ comesBefore w i t) := by
      rw [h]; exact Finset.mem_univ t
    exact (Finset.mem_filter.mp this).2
  have := Finset.card_lt_card h1
  simpa [rank] using this

theorem rank_mono {n : ℕ} (w : Path n) {i j : Fin n} (h : comesBefore w i j) :
    rank w i < rank w j := by
  classical
  unfold rank
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro t ht
    obtain ⟨hU,hB⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hU,before_trans w hB h⟩
  · intro H
    have : i ∈ Finset.univ.filter (fun x ↦ comesBefore w x j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
    rw [← H] at this
    exact before_irrefl w i (Finset.mem_filter.mp this).2

noncomputable def rankEquiv {n : ℕ} (w : Path n) : Fin n ≃ Fin n := by
  classical
  apply Equiv.ofBijective (fun t ↦ ⟨rank w t,rank_lt w t⟩)
  apply Finite.injective_iff_bijective.mp
  intro i j h
  by_contra hn
  have E := congrArg Fin.val h
  exact (before_total w hn).elim (fun hlt ↦ (rank_mono w hlt).ne E)
    (fun hlt ↦ (rank_mono w hlt).ne E.symm)

theorem ranked_at {n : ℕ} (w : Path n) (j : Fin n) :
    rankedStep w j = step (w ((rankEquiv w).symm j)) := by
  classical
  unfold rankedStep
  rw [Finset.sum_eq_single ((rankEquiv w).symm j)]
  · intro t ht hne
    exfalso
    apply hne
    apply (rankEquiv w).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    exact (Finset.mem_filter.mp ht).2
  · intro h
    exfalso
    apply h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      congrArg Fin.val ((rankEquiv w).apply_symm_apply j)⟩

theorem path_count (n : ℕ) : Fintype.card (Path n) = 2^n := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

theorem variance_eq {n : ℕ} (j : Fin n) : variance j = 1-(mean j)^2 := by
  classical
  let m := mean j
  let S := ∑ w : Path n, (rankedStep w j : ℝ)
  let N := (2:ℝ)^n
  have hN : N ≠ 0 := by positivity
  have hS : S=m*N := by
    exact (div_eq_iff hN).mp (rfl : S/N=m)
  have H (w : Path n) : ((rankedStep w j : ℝ)-m)^2 =
      (1+m^2)-2*m*(rankedStep w j : ℝ) := by
    rw [ranked_at]
    cases (w ((rankEquiv w).symm j)) <;> simp [step] <;> ring
  change (∑ w : Path n, ((rankedStep w j : ℝ)-m)^2)/N=_
  simp_rw [H]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,path_count,nsmul_eq_mul,
    ← Finset.mul_sum]
  change ((↑(2^n : ℕ):ℝ)*(1+m^2)-2*m*S)/N=_
  rw [show (↑(2^n : ℕ):ℝ)=N by norm_num [N],hS]
  rw [div_eq_iff hN]
  ring

theorem flip_sum {n : ℕ} {w w' : Path n} (t : Fin n) (hw : w t=false) (hw' : w' t=true)
    (h : ∀ i, i≠t → w' i=w i) (j : ℕ) :
    location 0 w' j = location 0 w j + if t.val < j then 2 else 0 := by
  classical
  unfold location
  rw [zero_add,zero_add]
  have F (i : Fin n) : step (w' i) = step (w i) + if i=t then 2 else 0 := by
    by_cases H : i=t
    · subst i
      simp [hw,hw',step]
    · simp [H,h i H]
  simp_rw [F]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq']
  simp

theorem rank_plus_le {n : ℕ} {w w' : Path n} (t : Fin n) (hw : w t=false) (hw' : w' t=true)
    (h : ∀ i, i≠t → w' i=w i) : rank w' t ≤ rank w t := by
  classical
  unfold rank
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_,H⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have ht := flip_sum t hw hw' h t.val
  simp only [lt_irrefl,if_false,add_zero] at ht
  have hi := flip_sum t hw hw' h i.val
  have hl : location 0 w i.val ≤ location 0 w' i.val := by rw [hi]; split <;> omega
  rcases H with H|⟨H,Hit⟩
  · exact Or.inl (hl.trans_lt (H.trans_le ht.le))
  · have hi' : location 0 w' i.val = location 0 w i.val := by
      rw [hi,if_neg (Nat.not_lt.mpr Hit.le),add_zero]
    exact Or.inr ⟨hi'.symm.trans (H.trans ht),Hit⟩

theorem sum_cons {M : Type} [AddCommMonoid M] (n : ℕ) (f : Path (n+1) → M) :
    ∑ w, f w = ∑ b : Bool, ∑ w : Path n, f (Fin.cons b w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem location_zero {n : ℕ} (x : ℤ) (w : Path n) : location x w 0 = x := by
  simp [location]

theorem location_cons {n : ℕ} (x : ℤ) (b : Bool) (w : Path n) (i : ℕ) :
    location x (Fin.cons b w : Path (n+1)) (i+1) = location (x + step b) w i := by
  classical
  unfold location
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
    Nat.zero_lt_succ, if_true, Nat.add_lt_add_iff_right]
  ring

theorem occupation_cons {n : ℕ} (score : ℤ → Bool) (x : ℤ) (b : Bool) (w : Path n) :
    occupation score x (Fin.cons b w : Path (n+1)) =
      (if score x then 1 else 0) + occupation score (x + step b) w := by
  unfold occupation
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, location_zero, location_cons]

theorem acceptsBool_iff (goal : Option ℤ) (x : ℤ) :
    acceptsBool goal x = true ↔ accepts goal x := by
  cases goal <;> simp [acceptsBool, accepts]

open Classical in
theorem massTable_card (score : ℤ → Bool) (goal : Option ℤ) (n : ℕ) : ∀ (x : ℤ) (k : ℕ),
    massTable score goal n x k =
      (Finset.univ.filter (fun w : Path n ↦ accepts goal (location x w n) ∧
        occupation score x w = k)).card := by
  induction n with
  | zero =>
    intro x k
    have hloc (w : Path 0) : location x w 0 = x := location_zero x w
    have hocc (w : Path 0) : occupation score x w = 0 := by simp [occupation]
    have hm : massTable score goal 0 x k = if accepts goal x ∧ 0 = k then 1 else 0 := by
      by_cases hp : accepts goal x ∧ 0 = k
      · have h1 : acceptsBool goal x = true := (acceptsBool_iff goal x).mpr hp.1
        simp [massTable, h1, ← hp.2, hp.1]
      · rw [if_neg hp]
        by_cases ha : accepts goal x
        · have h1 : acceptsBool goal x = true := (acceptsBool_iff goal x).mpr ha
          have hk : k ≠ 0 := fun h => hp ⟨ha, h.symm⟩
          simp [massTable, h1, hk]
        · have h1 : acceptsBool goal x = false := by
            cases h : acceptsBool goal x
            · rfl
            · exact absurd ((acceptsBool_iff goal x).mp h) ha
          simp [massTable, h1]
    rw [hm]
    simp only [hloc, hocc]
    by_cases hp : accepts goal x ∧ 0 = k
    · rw [if_pos hp, Finset.filter_true_of_mem (fun w _ => hp)]
      simp
    · rw [if_neg hp, Finset.filter_false_of_mem (fun w _ => hp)]
      simp
  | succ n ih =>
    intro x k
    rw [Finset.card_filter, sum_cons, Fintype.sum_bool]
    simp only [location_cons, occupation_cons]
    simp only [massTable]
    by_cases hk : (if score x then 1 else 0) ≤ k
    · rw [if_pos hk, ih (x + 1), ih (x - 1), Finset.card_filter, Finset.card_filter]
      have e1 : x + step true = x + 1 := by simp [step]
      have e2 : x + step false = x - 1 := by simp [step]; ring
      rw [e1, e2]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro w _ <;> congr 1 <;>
        apply propext <;> constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    · rw [if_neg hk]
      symm
      have hz (y : ℤ) : (∑ w : Path n, if accepts goal (location y w n) ∧
          (if score x = true then 1 else 0) + occupation score y w = k then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro w _
        rw [if_neg]
        rintro ⟨_, h2⟩
        omega
      rw [hz, hz]

theorem loc_append_left {a m : ℕ} (x : ℤ) (u : Path a) (v : Path m) (i : ℕ) (hi : i ≤ a) :
    location x (Fin.append u v : Path (a+m)) i = location x u i := by
  classical
  unfold location
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  have h0 : ∀ t : Fin m, ¬ (a + t.val < i) := fun t => by omega
  simp [h0]

theorem loc_append_right {a m : ℕ} (x : ℤ) (u : Path a) (v : Path m) (i : ℕ) :
    location x (Fin.append u v : Path (a+m)) (a + i) = location (location x u a) v i := by
  classical
  unfold location
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd,
    Nat.add_lt_add_iff_left]
  have h1 : ∀ t : Fin a, t.val < a + i := fun t => by omega
  have h2 : ∀ t : Fin a, t.val < a := fun t => t.isLt
  simp only [h1, h2, if_true]
  ring

theorem rank_split (a b : ℕ) (pre : Path a) (s : Bool) (rest : Path b) :
    rank (Fin.append pre (Fin.cons s rest : Path (b+1)) : Path (a+(b+1))) ⟨a, by omega⟩ =
      occupation (fun x ↦ decide (x ≤ location 0 pre a)) 0 pre +
      occupation (fun x ↦ decide (x < location 0 pre a)) (location 0 pre a + step s) rest := by
  classical
  set w : Path (a+(b+1)) := Fin.append pre (Fin.cons s rest : Path (b+1)) with hw
  set h := location 0 pre a with hh
  have hA : location 0 w a = h := by
    rw [hw, loc_append_left 0 pre _ a le_rfl]
  have T1 (i : Fin a) : (if comesBefore w (Fin.castAdd (b+1) i) ⟨a, by omega⟩ then 1 else 0) =
      (if decide (location 0 pre i ≤ h) = true then 1 else 0) := by
    have hl : location 0 w (Fin.castAdd (b+1) i).val = location 0 pre i := by
      rw [Fin.val_castAdd, hw, loc_append_left 0 pre _ i.val i.isLt.le]
    have hlt : Fin.castAdd (b+1) i < (⟨a, by omega⟩ : Fin (a+(b+1))) := by
      rw [Fin.lt_iff_val_lt_val, Fin.val_castAdd]; exact i.isLt
    unfold comesBefore
    simp only [hl, hA, hlt, and_true, decide_eq_true_eq]
    by_cases H : location 0 pre i ≤ h
    · rw [if_pos (lt_or_eq_of_le H), if_pos H]
    · rw [if_neg (fun K => H (K.elim le_of_lt le_of_eq)), if_neg H]
  have T0 : (if comesBefore w (Fin.natAdd a (0 : Fin (b+1))) ⟨a, by omega⟩ then 1 else 0) = 0 := by
    have : Fin.natAdd a (0 : Fin (b+1)) = (⟨a, by omega⟩ : Fin (a+(b+1))) := by
      apply Fin.ext; simp
    rw [this, if_neg (before_irrefl w _)]
  have T2 (i : Fin b) : (if comesBefore w (Fin.natAdd a i.succ) ⟨a, by omega⟩ then 1 else 0) =
      (if decide (location (h + step s) rest i < h) = true then 1 else 0) := by
    have hl : location 0 w (Fin.natAdd a i.succ).val = location (h + step s) rest i := by
      rw [Fin.val_natAdd, Fin.val_succ, hw, loc_append_right, ← hh, location_cons]
    have hlt : ¬ (Fin.natAdd a i.succ < (⟨a, by omega⟩ : Fin (a+(b+1)))) := by
      rw [Fin.lt_iff_val_lt_val, Fin.val_natAdd]; simp
    unfold comesBefore
    simp only [hl, hA, hlt, and_false, or_false, decide_eq_true_eq]
  unfold rank
  rw [Finset.card_filter, Fin.sum_univ_add, Fin.sum_univ_succ]
  simp only [T1, T0, T2, zero_add]
  rfl

theorem sum_append {M : Type} [AddCommMonoid M] (a m : ℕ) (f : Path (a+m) → M) :
    ∑ w, f w = ∑ u : Path a, ∑ v : Path m, f (Fin.append u v) := by
  rw [← (Fin.appendEquiv a m).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum4 {α β γ δ M : Type} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (u : Finset γ) (v : Finset δ) (F : α → β → γ → δ → M) :
    ∑ x ∈ s, ∑ y ∈ t, ∑ z ∈ u, ∑ w ∈ v, F x y z w =
      ∑ z ∈ u, ∑ w ∈ v, ∑ x ∈ s, ∑ y ∈ t, F x y z w := by
  calc _ = ∑ x ∈ s, ∑ z ∈ u, ∑ y ∈ t, ∑ w ∈ v, F x y z w :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ x ∈ s, ∑ z ∈ u, ∑ w ∈ v, ∑ y ∈ t, F x y z w :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => Finset.sum_comm))
    _ = ∑ z ∈ u, ∑ x ∈ s, ∑ w ∈ v, ∑ y ∈ t, F x y z w := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun z _ => Finset.sum_comm)

theorem loc_bound {n : ℕ} (w : Path n) : |location 0 w n| ≤ n := by
  unfold location
  rw [zero_add]
  calc |∑ t : Fin n with t.val < n, step (w t)| ≤ ∑ t : Fin n with t.val < n, |step (w t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t : Fin n with t.val < n, (1:ℤ) := by
        apply Finset.sum_congr rfl; intro t _; cases w t <;> simp [step]
    _ ≤ n := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)

theorem height_exists (a : ℕ) (L : ℤ) (hL : |L| ≤ a) : ∃ h : Fin (2*a+1), height a h = L := by
  have h1 := abs_le.mp hL
  refine ⟨⟨(L + a).toNat, by omega⟩, ?_⟩
  simp only [height]
  omega

theorem height_inj (a : ℕ) {h h' : Fin (2*a+1)} (e : height a h = height a h') : h = h' := by
  simp only [height] at e
  exact Fin.ext (by omega)

theorem conv_sum (j o1 o2 : ℕ) :
    (∑ k ∈ Finset.range (j+1), (if o1 = k then 1 else 0) * (if o2 = j - k then 1 else 0)) =
      (if o1 + o2 = j then 1 else 0) := by
  by_cases hj : o1 ≤ j
  · rw [Finset.sum_eq_single o1]
    · simp only [if_true, one_mul]
      by_cases h : o2 = j - o1
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    · intro k _ hk; rw [if_neg (Ne.symm hk), zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg (by omega)]
    apply Finset.sum_eq_zero
    intro k hk
    have : o1 ≠ k := by have := Finset.mem_range.mp hk; omega
    rw [if_neg this, zero_mul]

open Classical in
theorem countSign_eq (a b j : ℕ) (s : Bool) :
    countSign a b j s = countFromTable a b j s := by
  have L : countSign a b j s = ∑ pre : Path a, ∑ rest : Path b,
      (if occupation (fun x ↦ decide (x ≤ location 0 pre a)) 0 pre +
        occupation (fun x ↦ decide (x < location 0 pre a)) (location 0 pre a + step s) rest = j
        then 1 else 0) := by
    unfold countSign
    rw [Finset.card_filter, sum_append]
    apply Finset.sum_congr rfl
    intro pre _
    rw [sum_cons, Fintype.sum_bool]
    have hwa (s' : Bool) (rest : Path b) :
        (Fin.append pre (Fin.cons s' rest : Path (b+1)) : Path (a+(b+1))) ⟨a, by omega⟩ = s' := by
      have : (⟨a, by omega⟩ : Fin (a+(b+1))) = Fin.natAdd a (0 : Fin (b+1)) := by
        apply Fin.ext; simp
      rw [this, Fin.append_right]; rfl
    simp only [rank_split, hwa]
    cases s <;> simp
  have R : countFromTable a b j s = ∑ pre : Path a, ∑ rest : Path b,
      (if occupation (fun x ↦ decide (x ≤ location 0 pre a)) 0 pre +
        occupation (fun x ↦ decide (x < location 0 pre a)) (location 0 pre a + step s) rest = j
        then 1 else 0) := by
    unfold countFromTable
    simp only [massTable_card, Finset.card_filter, Finset.sum_mul_sum]
    rw [sum4]
    apply Finset.sum_congr rfl
    intro pre _
    apply Finset.sum_congr rfl
    intro rest _
    obtain ⟨h0, hh0⟩ := height_exists a (location 0 pre a) (loc_bound pre)
    rw [Finset.sum_eq_single h0]
    · rw [hh0]
      simp only [accepts, true_and]
      simpa using conv_sum j _ _
    · intro h _ hne
      apply Finset.sum_eq_zero
      intro k _
      have : location 0 pre a ≠ height a h := fun e => hne (height_inj a (e.symm.trans hh0.symm))
      simp [accepts, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [L, R]

theorem count_cast (n a b : ℕ) (hn : n = a + (b+1)) (t : Fin n) (ht : t.val = a)
    (j : ℕ) (s : Bool) :
    (Finset.univ.filter (fun w : Path n ↦ rank w t = j ∧ w t = s)).card = countSign a b j s := by
  subst hn
  cases t with
  | mk tv htv =>
    simp only at ht
    subst ht
    unfold countSign
    rfl

theorem rankedStep_sum {n : ℕ} (j : Fin n) :
    (∑ w : Path n, (rankedStep w j : ℝ)) =
      ∑ t : Fin n, (((Finset.univ.filter (fun w : Path n ↦ rank w t = j.val ∧ w t = true)).card : ℝ) -
        ((Finset.univ.filter (fun w : Path n ↦ rank w t = j.val ∧ w t = false)).card : ℝ)) := by
  classical
  have hpt (w : Path n) : (rankedStep w j : ℝ) = ∑ t : Fin n,
      ((if rank w t = j.val ∧ w t = true then (1:ℝ) else 0) -
        (if rank w t = j.val ∧ w t = false then (1:ℝ) else 0)) := by
    unfold rankedStep
    rw [Finset.sum_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro t _
    by_cases hr : rank w t = j.val <;> cases w t <;> simp [hr, step]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]

theorem mean_eq {n : ℕ} (j : Fin n) :
    mean j = (∑ t : Fin n, ((countFromTable t.val (n-t.val-1) j.val true : ℝ) -
      (countFromTable t.val (n-t.val-1) j.val false : ℝ)))/(2:ℝ)^n := by
  unfold mean
  rw [rankedStep_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [count_cast n t.val (n-t.val-1) (by omega) t rfl,
    count_cast n t.val (n-t.val-1) (by omega) t rfl, countSign_eq, countSign_eq]

theorem drift_t {n : ℕ} (t : Fin n) (j : ℕ) :
    0 ≤ ∑ w : Path n, (if rank w t ≤ j then step (w t) else 0) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Path n ↦ w t = true)]
  have hbij : (∑ w ∈ Finset.univ.filter (fun w : Path n ↦ w t = true),
        (if rank w t ≤ j then step (w t) else 0)) =
      ∑ w ∈ Finset.univ.filter (fun w : Path n ↦ ¬ w t = true),
        (if rank (Function.update w t true) t ≤ j then
          step ((Function.update w t true) t) else 0) := by
    apply Finset.sum_nbij' (fun w ↦ Function.update w t false) (fun w ↦ Function.update w t true)
    · intro w _; simp
    · intro w _; simp
    · intro w hw
      have hwt : w t = true := by simpa using hw
      simp only [Function.update_idem]
      rw [← hwt, Function.update_eq_self]
    · intro w hw
      have hwt : w t = false := by simpa using hw
      simp only [Function.update_idem]
      rw [← hwt, Function.update_eq_self]
    · intro w hw
      have hwt : w t = true := by simpa using hw
      simp only [Function.update_idem]
      rw [← hwt, Function.update_eq_self]
  rw [hbij, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro w hw
  have hwf : w t = false := by simpa using hw
  have hle := rank_plus_le (w := w) (w' := Function.update w t true) t hwf (by simp)
    (fun i hi => Function.update_of_ne hi _ _)
  simp only [Function.update_self, hwf, step]
  split_ifs <;> omega

theorem drift {n : ℕ} (j : Fin n) : 0 ≤ ∑ k : Fin n with k ≤ j, mean k := by
  classical
  have hw (w : Path n) : (∑ k : Fin n with k ≤ j, rankedStep w k) =
      ∑ t : Fin n, (if rank w t ≤ j.val then step (w t) else 0) := by
    have hE (t : Fin n) : ((rankEquiv w) t).val = rank w t := rfl
    calc (∑ k : Fin n with k ≤ j, rankedStep w k)
        = ∑ k : Fin n, ∑ t : Fin n with rankEquiv w t = k,
            (if rank w t ≤ j.val then step (w t) else 0) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro k _
          unfold rankedStep
          rw [Finset.sum_filter, Finset.sum_filter]
          by_cases hk : k ≤ j
          · rw [if_pos hk]
            apply Finset.sum_congr rfl
            intro t _
            by_cases ht : rankEquiv w t = k
            · have h1 : rank w t = k.val := by rw [← hE, ht]
              have h2 : rank w t ≤ j.val := by rw [h1]; exact Fin.le_iff_val_le_val.mp hk
              rw [if_pos h1, if_pos ht, if_pos h2]
            · have h1 : rank w t ≠ k.val := fun e => ht (Fin.ext (by rw [hE, e]))
              rw [if_neg h1, if_neg ht]
          · rw [if_neg hk]
            symm
            apply Finset.sum_eq_zero
            intro t _
            by_cases ht : rankEquiv w t = k
            · have h1 : ¬ rank w t ≤ j.val := by
                rw [← hE, ht]; exact fun e => hk (Fin.le_iff_val_le_val.mpr e)
              rw [if_pos ht, if_neg h1]
            · rw [if_neg ht]
      _ = _ := Finset.sum_fiberwise _ _ _
  unfold mean
  rw [← Finset.sum_div]
  apply div_nonneg _ (by positivity)
  have hR : (∑ k : Fin n with k ≤ j, ∑ w : Path n, (rankedStep w k : ℝ)) =
      ((∑ w : Path n, ∑ t : Fin n, (if rank w t ≤ j.val then step (w t) else 0) : ℤ) : ℝ) := by
    rw [Finset.sum_comm]
    push_cast
    apply Finset.sum_congr rfl
    intro w _
    have h := congrArg (fun z : ℤ => (z : ℝ)) (hw w)
    push_cast at h
    exact h
  rw [hR]
  have h0 : (0:ℤ) ≤ ∑ w : Path n, ∑ t : Fin n, (if rank w t ≤ j.val then step (w t) else 0) := by
    rw [Finset.sum_comm]; exact Finset.sum_nonneg (fun t _ => drift_t t j.val)
  exact_mod_cast h0

end Walk71011

open Walk71011

theorem OMA.solution : type_of% @OMA.S_mo_71011.main := by
  refine ⟨fun n w => ⟨rankEquiv w, fun t => rfl⟩, fun n j => ⟨variance_eq j, mean_eq j⟩,
    fun n j => drift j, fun score goal n x k => massTable_card score goal n x k,
    fun a b j s => countSign_eq a b j s⟩
