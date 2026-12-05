import OMAStatements.S_arxiv_1909_04281

open OMA.S_arxiv_1909_04281

private theorem value_bounds {k R : ℕ} (r : Fin k → ℕ)
    (h : ∀ i, 0 < r i ∧ r i ≤ R) (l : List (Fin k)) :
    l.length ≤ value r l ∧ value r l ≤ R * l.length := by
  induction l with
  | nil => simp [value]
  | cons a l ih =>
    have ha := h a
    change l.length + 1 ≤ r a + value r l ∧ r a + value r l ≤ R * (l.length + 1)
    rw [Nat.mul_succ]
    omega

private theorem weighted_bound {k : ℕ} (r : Fin k → ℕ) (w : Fin k → ℚ)
    (pos : ∀ i, 0 < r i) (i : Fin k)
    (best : ∀ j, w j / (r j : ℚ) ≤ w i / (r i : ℚ)) (l : List (Fin k)) :
    weightedLength w l ≤ (w i / (r i : ℚ)) * (value r l : ℚ) := by
  induction l with
  | nil => simp [weightedLength, value]
  | cons a l ih =>
    have ha : w a ≤ (w i / (r i : ℚ)) * (r a : ℚ) :=
      (div_le_iff₀ (by exact_mod_cast pos a)).mp (best a)
    change w a + weightedLength w l ≤ (w i / (r i : ℚ)) * (↑(r a + value r l) : ℚ)
    rw [Nat.cast_add, mul_add]
    exact add_le_add ha ih

private theorem shift_factorization {k R n : ℕ} (r : Fin k → ℕ) (w : Fin k → ℚ)
    (h : ∀ i, 0 < r i ∧ r i ≤ R) (hn : R ^ 2 < n) (i : Fin k)
    (best : ∀ j, w j / (r j : ℚ) ≤ w i / (r i : ℚ))
    (l : List (Fin k)) (hl : value r l = n) :
    ∃ p : List (Fin k), value r p = n - r i ∧ weightedLength w l ≤ weightedLength w p + w i := by
  have hlen : r i ≤ l.length := by
    by_contra! hsmall
    have hle := (value_bounds r h l).2
    have hmul := Nat.mul_le_mul_left R (show l.length ≤ R from (Nat.le_of_lt hsmall).trans (h i).2)
    rw [hl] at hle
    rw [pow_two] at hn
    omega
  let residues (t : Fin (r i + 1)) : Fin (r i) :=
    ⟨value r (l.take t.val) % r i, Nat.mod_lt _ (h i).1⟩
  have collides := Fintype.exists_ne_map_eq_of_card_lt residues (by simp)
  have ordered : ∃ a b : Fin (r i + 1), a < b ∧ residues a = residues b := by
    obtain ⟨a, b, hab, he⟩ := collides
    rcases lt_or_gt_of_ne hab with hh | hh
    · exact ⟨a, b, hh, he⟩
    · exact ⟨b, a, hh, he.symm⟩
  obtain ⟨a, b, hab, he⟩ := ordered
  let before := l.take a.val
  let middle := (l.take b.val).drop a.val
  let after := l.drop b.val
  have hab' : a.val < b.val := hab
  have hbl : b.val ≤ l.length := by have := b.isLt; omega
  have split : before ++ middle = l.take b.val := by
    simpa [before, middle, List.take_take, min_eq_left hab'.le] using
      List.take_append_drop a.val (l.take b.val)
  have whole : before ++ middle ++ after = l := by
    rw [split]
    exact List.take_append_drop _ _
  have hm : value r (l.take b.val) ≡ value r before [MOD r i] :=
    congrArg Fin.val he.symm
  rw [← split] at hm
  change value r (before ++ middle) ≡ value r before [MOD r i] at hm
  have hs : value r (before ++ middle) = value r before + value r middle := by simp [value]
  rw [hs, ← add_zero (value r before)] at hm
  have hdiv : r i ∣ value r middle := by
    have hmod := (Nat.ModEq.refl (value r before)).add_left_cancel hm
    exact Nat.dvd_iff_mod_eq_zero.mpr (by simpa [Nat.ModEq] using hmod)
  obtain ⟨q, hq⟩ := hdiv
  have midLen : 0 < middle.length := by
    simp only [middle, List.length_drop, List.length_take, min_eq_left hbl]
    omega
  have hqpos : 0 < q := by
    have hmid := (value_bounds r h middle).1
    by_contra! hzero
    have : q = 0 := by omega
    rw [hq, this, Nat.mul_zero] at hmid
    exact midLen.not_ge hmid
  let p := before ++ List.replicate (q - 1) i ++ after
  have count : value r l = value r before + q * r i + value r after := by
    calc
      _ = value r (before ++ middle ++ after) := congrArg (value r) whole.symm
      _ = _ := by
        simp only [value, List.map_append, List.sum_append]
        change value r before + value r middle + value r after = _
        rw [hq, Nat.mul_comm (r i) q]
        rfl
  have hpred : q - 1 + 1 = q := by omega
  have hpcount : value r p = value r before + (q - 1) * r i + value r after := by
    simp [p, value, add_assoc]
  have hfix : (q - 1) * r i + r i = q * r i := by
    calc
      _ = (q - 1 + 1) * r i := by rw [Nat.add_mul, one_mul]
      _ = _ := by rw [hpred]
  have weightSplit : weightedLength w l =
      weightedLength w before + weightedLength w middle + weightedLength w after := by
    rw [← whole]
    simp [weightedLength, add_assoc]
  have weightedPred : weightedLength w p =
      weightedLength w before + ((q - 1 : ℕ) : ℚ) * w i + weightedLength w after := by
    simp [p, weightedLength, nsmul_eq_mul, add_assoc]
  have bound : weightedLength w middle ≤ (q : ℚ) * w i := by
    have hh := weighted_bound r w (fun j => (h j).1) i best middle
    rw [hq, Nat.cast_mul] at hh
    have hr : (r i : ℚ) ≠ 0 := by exact_mod_cast (h i).1.ne'
    have heq : (w i / (r i : ℚ)) * ((r i : ℚ) * q) = q * w i := by field_simp
    simpa [heq] using hh
  have hpredQ : ((q - 1 : ℕ) : ℚ) + 1 = q := by exact_mod_cast hpred
  have hweight : ((q - 1 : ℕ) : ℚ) * w i + w i = (q : ℚ) * w i := by
    calc
      _ = (((q - 1 : ℕ) : ℚ) + 1) * w i := by ring
      _ = _ := by rw [hpredQ]
  exact ⟨p, by omega, by rw [weightSplit, weightedPred]; linarith only [bound, hweight]⟩

private theorem exists_largest_weight {k R n : ℕ} (r : Fin k → ℕ) (w : Fin k → ℚ)
    (h : ∀ i, 0 < r i ∧ r i ≤ R) (hn : (weights r w n).Nonempty) :
    ∃ a, IsGreatest (weights r w n) a := by
  have hf : (weights r w n).Finite :=
    ((List.finite_length_le (Fin k) n).image (weightedLength w)).subset (by
      rintro a ⟨l, hl, rfl⟩
      exact ⟨l, by simpa [hl] using (value_bounds r h l).1, rfl⟩)
  exact Set.exists_max_image _ id hf hn

private theorem recurrence_max {k R n : ℕ} (r : Fin k → ℕ) (w : Fin k → ℚ)
    (h : ∀ i, 0 < r i ∧ r i ≤ R) (hn : R ^ 2 < n) (mem : (weights r w n).Nonempty)
    (i : Fin k) (best : ∀ j, w j / (r j : ℚ) ≤ w i / (r i : ℚ)) :
    ∃ M, IsGreatest (weights r w (n - r i)) M ∧ IsGreatest (weights r w n) (M + w i) := by
  obtain ⟨_, l, hl, _⟩ := mem
  obtain ⟨p, hp, _⟩ := shift_factorization r w h hn i best l hl
  obtain ⟨M, hM⟩ := exists_largest_weight r w h ⟨weightedLength w p, p, hp, rfl⟩
  have hi : r i ≤ n := by
    have hR : R ≤ R ^ 2 := by cases R <;> nlinarith
    exact (h i).2.trans (hR.trans hn.le)
  obtain ⟨q, hq, hqw⟩ := hM.1
  refine ⟨M, hM, ⟨i :: q, ?_, ?_⟩, ?_⟩
  · change r i + value r q = n
    omega
  · change w i + weightedLength w q = M + w i
    rw [hqw, add_comm]
  · rintro z ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hst⟩ := shift_factorization r w h hn i best s hs
    exact hst.trans (add_le_add (hM.2 ⟨t, ht, rfl⟩) le_rfl)

private theorem neg_weight {k : ℕ} (w : Fin k → ℚ) (l : List (Fin k)) :
    weightedLength (fun j => -w j) l = -weightedLength w l := by
  simpa [weightedLength, List.map_map, Function.comp_def] using (List.sum_neg (l.map w)).symm

private theorem least_of_neg {k n : ℕ} (r : Fin k → ℕ) (w : Fin k → ℚ)
    {m : ℚ} (hm : IsGreatest (weights r (fun j => -w j) n) m) :
    IsLeast (weights r w n) (-m) := by
  obtain ⟨l, hl, hwl⟩ := hm.1
  rw [neg_weight] at hwl
  refine ⟨⟨l, hl, by linarith⟩, ?_⟩
  rintro z ⟨p, hp, rfl⟩
  have hz := hm.2 (show -weightedLength w p ∈ weights r (fun j => -w j) n from
    ⟨p, hp, neg_weight w p⟩)
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_04281.main := by
  intro k R n r w h hn mem
  refine ⟨fun i best => recurrence_max r w h hn mem i best, ?_⟩
  intro i best
  let negW (j : Fin k) := -w j
  obtain ⟨_, p, hp, _⟩ := mem
  obtain ⟨M, hM, hMn⟩ := recurrence_max r negW h hn
    ⟨weightedLength negW p, p, hp, rfl⟩ i (fun j => by
      change -w j / (r j : ℚ) ≤ -w i / (r i : ℚ)
      simpa only [neg_div] using neg_le_neg (best j))
  refine ⟨-M, least_of_neg r w hM, ?_⟩
  have hh := least_of_neg r w hMn
  change IsLeast (weights r w n) (-(M + -w i)) at hh
  convert hh using 1 <;> ring
