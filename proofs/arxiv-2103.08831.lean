import OMAStatements.S_arxiv_2103_08831

open OMA.S_arxiv_2103_08831

private theorem sum_interval {lo hi t : ℕ} (h : lo ≤ hi) (ht : lo + lo ≤ t ∧ t ≤ hi + hi) :
    ∃ a b, lo ≤ a ∧ a ≤ hi ∧ lo ≤ b ∧ b ≤ hi ∧ a + b = t := by
  by_cases hcut : t - lo ≤ hi
  · exact ⟨t - lo, lo, by omega, hcut, le_rfl, h, by omega⟩
  · exact ⟨hi, t - hi, h, le_rfl, by omega, by omega, by omega⟩

private theorem cayley {n d : ℕ} [NeZero n] (S : Finset ℕ) (size : S.card = d)
    (range : ∀ x ∈ S, 0 < x ∧ x < n)
    (symmetric : ∀ x ∈ S, n - x ∈ S)
    (sumFree : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b ≠ c ∧ a + b ≠ n + c)
    (covers : ∀ c, 0 < c → c < n → c ∉ S →
      ∃ a ∈ S, ∃ b ∈ S, a + b = c ∨ a + b = n + c) : RegularSaturated n d := by
  classical
  let D := S.image (fun x : ℕ => (x : ZMod n))
  have zero : (0 : ZMod n) ∉ D := by
    intro hz
    obtain ⟨a, ha, hea⟩ := Finset.mem_image.mp hz
    have h := congrArg ZMod.val hea
    rw [ZMod.val_natCast_of_lt (range a ha).2, ZMod.val_zero] at h
    exact (range a ha).1.ne' h
  have symm (a : ZMod n) (ha : a ∈ D) : -a ∈ D := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_image.mpr
    refine ⟨n - x, symmetric x hx, ?_⟩
    rw [Nat.cast_sub (range x hx).2.le, ZMod.natCast_self, zero_sub]
  let G : SimpleGraph (ZMod n) := {
    Adj := fun x y => y - x ∈ D
    symm := ⟨by intro x y h; simpa only [neg_sub] using symm (y - x) h⟩
    loopless := ⟨by intro x; simpa using zero⟩ }
  refine ⟨G, fun x y => inferInstanceAs (Decidable (y - x ∈ D)), ?_, ?_, ?_⟩
  · intro x
    change (Finset.univ.filter (fun y => y - x ∈ D)).card = d
    have he : Finset.univ.filter (fun y => y - x ∈ D) = D.image (fun t => t + x) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · exact fun h => ⟨y - x, h, sub_add_cancel _ _⟩
      · rintro ⟨t, ht, rfl⟩
        simpa using ht
    rw [he, Finset.card_image_of_injective _ (add_left_injective x)]
    unfold D
    rw [Finset.card_image_of_injOn, size]
    intro a ha b hb h
    exact (ZMod.val_natCast_of_lt (range a ha).2).symm.trans
      ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt (range b hb).2))
  · intro x y z hxy hyz hxz
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hxy
    obtain ⟨b, hb, hby⟩ := Finset.mem_image.mp hyz
    obtain ⟨c, hc, hcz⟩ := Finset.mem_image.mp hxz
    have he : ((a + b : ℕ) : ZMod n) = (c : ZMod n) := by
      rw [Nat.cast_add, hax, hby, hcz]
      ring
    have hm := congrArg ZMod.val he
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (range c hc).2] at hm
    obtain ⟨hne, hne'⟩ := sumFree a ha b hb c hc
    by_cases hcase : a + b < n
    · exact hne ((Nat.mod_eq_of_lt hcase).symm.trans hm)
    · have hmod : (a + b) % n = a + b - n := by
        rw [Nat.mod_eq_sub_mod (le_of_not_gt hcase), Nat.mod_eq_of_lt]
        have ha' := (range a ha).2
        have hb' := (range b hb).2
        omega
      exact hne' (by omega)
  · intro x y hxy hn
    let c := (y - x).val
    have hc : (c : ZMod n) = y - x := ZMod.natCast_zmod_val _
    have hcn : c < n := ZMod.val_lt _
    have hcp : 0 < c := by
      by_contra! h
      have hzero : c = 0 := by omega
      rw [hzero, Nat.cast_zero, eq_comm, sub_eq_zero] at hc
      exact hxy hc.symm
    have hnot : c ∉ S := fun h => hn (Finset.mem_image.mpr ⟨c, h, hc⟩)
    obtain ⟨a, ha, b, hb, hab⟩ := covers c hcp hcn hnot
    have hs : (a : ZMod n) + (b : ZMod n) = y - x := by
      rw [← Nat.cast_add]
      rcases hab with h | h
      · rwa [h]
      · rw [h, Nat.cast_add, ZMod.natCast_self, zero_add, hc]
    refine ⟨(a : ZMod n) + x, ?_, G.adj_symm ?_⟩
    · exact Finset.mem_image.mpr ⟨a, ha, (add_sub_cancel_right _ _).symm⟩
    · refine Finset.mem_image.mpr ⟨b, hb, ?_⟩
      linear_combination hs

private theorem residue_two (k : ℕ) (hk : 1 ≤ k) [NeZero (3 * k + 2)] :
    RegularSaturated (3 * k + 2) (k + 1) := by
  apply cayley (Finset.Icc (k + 1) (2 * k + 1))
  · rw [Nat.card_Icc]; omega
  · simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_Icc]; omega
  · intro c hp hc hs
    simp only [Finset.mem_Icc] at hs ⊢
    have produce (t : ℕ) (ht : 2 * k + 2 ≤ t ∧ t ≤ 4 * k + 2)
        (he : t = c ∨ t = (3 * k + 2) + c) :
        ∃ a, (k + 1 ≤ a ∧ a ≤ 2 * k + 1) ∧ ∃ b, (k + 1 ≤ b ∧ b ≤ 2 * k + 1) ∧
          (a + b = c ∨ a + b = (3 * k + 2) + c) := by
      obtain ⟨a, b, ha, ha', hb, hb', hab⟩ :=
        sum_interval (t := t) (lo := k + 1) (hi := 2 * k + 1) (by omega) (by omega)
      exact ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, hab ▸ he⟩
    by_cases h : c ≤ k
    · exact produce (3 * k + 2 + c) (by omega) (Or.inr rfl)
    · exact produce c (by omega) (Or.inl rfl)

set_option maxHeartbeats 1000000 in
private theorem residue_one (k : ℕ) (hk : 4 ≤ k) [NeZero (3 * k + 1)] :
    RegularSaturated (3 * k + 1) k := by
  apply cayley (insert k (insert (2 * k + 1) (Finset.Icc (k + 2) (2 * k - 1))))
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Nat.card_Icc]
    all_goals (try simp only [Finset.mem_insert, Finset.mem_Icc]); omega
  · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  · intro c hp hc hs
    simp only [Finset.mem_insert, Finset.mem_Icc] at hs ⊢
    have produce (t : ℕ) (ht : 2 * (k + 2) ≤ t ∧ t ≤ 2 * (2 * k - 1))
        (he : t = c ∨ t = (3 * k + 1) + c) :
        ∃ a, (a = k ∨ a = 2 * k + 1 ∨ k + 2 ≤ a ∧ a ≤ 2 * k - 1) ∧
          ∃ b, (b = k ∨ b = 2 * k + 1 ∨ k + 2 ≤ b ∧ b ≤ 2 * k - 1) ∧
          (a + b = c ∨ a + b = (3 * k + 1) + c) := by
      obtain ⟨a, b, ha, ha', hb, hb', hab⟩ :=
        sum_interval (t := t) (lo := k + 2) (hi := 2 * k - 1) (by omega) (by omega)
      exact ⟨a, Or.inr (Or.inr ⟨ha, ha'⟩), b, Or.inr (Or.inr ⟨hb, hb'⟩), hab ▸ he⟩
    by_cases h : c = 1
    · exact produce (3 * k + 1 + c) (by omega) (Or.inr rfl)
    by_cases h : c ≤ k - 1
    · exact ⟨2 * k + 1, by omega, c + k, by omega, by omega⟩
    by_cases h : c = k + 1
    · exact ⟨2 * k + 1, by omega, 2 * k + 1, by omega, by omega⟩
    by_cases h : c = 2 * k
    · exact ⟨k, by omega, k, by omega, by omega⟩
    by_cases h : c ≤ 3 * k - 1
    · exact ⟨k, by omega, c - k, by omega, by omega⟩
    exact produce c (by omega) (Or.inl rfl)

set_option maxHeartbeats 2000000 in
private theorem residue_zero (k : ℕ) (hk : 7 ≤ k) [NeZero (3 * k)] :
    RegularSaturated (3 * k) (k - 1) := by
  apply cayley (insert (k - 1) (insert (k + 1) (insert (2 * k - 1)
    (insert (2 * k + 1) (Finset.Icc (k + 3) (2 * k - 3))))))
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Nat.card_Icc]
    all_goals (try simp only [Finset.mem_insert, Finset.mem_Icc]); omega
  · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  · intro c hp hc hs
    simp only [Finset.mem_insert, Finset.mem_Icc] at hs ⊢
    have produce (t : ℕ) (ht : 2 * (k + 3) ≤ t ∧ t ≤ 2 * (2 * k - 3))
        (he : t = c ∨ t = 3 * k + c) :
        ∃ a, (a = k - 1 ∨ a = k + 1 ∨ a = 2 * k - 1 ∨ a = 2 * k + 1 ∨
          k + 3 ≤ a ∧ a ≤ 2 * k - 3) ∧ ∃ b, (b = k - 1 ∨ b = k + 1 ∨
          b = 2 * k - 1 ∨ b = 2 * k + 1 ∨ k + 3 ≤ b ∧ b ≤ 2 * k - 3) ∧
          (a + b = c ∨ a + b = 3 * k + c) := by
      obtain ⟨a, b, ha, ha', hb, hb', hab⟩ :=
        sum_interval (t := t) (lo := k + 3) (hi := 2 * k - 3) (by omega) (by omega)
      exact ⟨a, by omega, b, by omega, hab ▸ he⟩
    by_cases h : c = 1
    · exact produce (3 * k + c) (by omega) (Or.inr rfl)
    by_cases h : c ≤ k - 2
    · by_cases hh : c ≤ k - 4
      · exact ⟨2 * k - 1, by omega, c + k + 1, by omega, by omega⟩
      · exact ⟨2 * k + 1, by omega, c + k - 1, by omega, by omega⟩
    by_cases h : c = k
    · exact ⟨2 * k - 1, by omega, 2 * k + 1, by omega, by omega⟩
    by_cases h : c = k + 2
    · exact ⟨2 * k + 1, by omega, 2 * k + 1, by omega, by omega⟩
    by_cases h : c = 2 * k - 2
    · exact ⟨k - 1, by omega, k - 1, by omega, by omega⟩
    by_cases h : c = 2 * k
    · exact ⟨k - 1, by omega, k + 1, by omega, by omega⟩
    by_cases h : c ≤ 3 * k - 4
    · exact ⟨k - 1, by omega, c + 1 - k, by omega, by omega⟩
    by_cases h : c ≤ 3 * k - 2
    · exact ⟨k + 1, by omega, c - (k + 1), by omega, by omega⟩
    exact produce c (by omega) (Or.inl rfl)

private def petersenAdj (v w : ZMod 10) : Prop :=
  if v.val < 5 then
    if w.val < 5 then (v.val + 1) % 5 = w.val ∨ (w.val + 1) % 5 = v.val
    else v.val + 5 = w.val
  else
    if w.val < 5 then w.val + 5 = v.val
    else (v.val + 2) % 5 = w.val % 5 ∨ (w.val + 2) % 5 = v.val % 5

private instance : DecidableRel petersenAdj := fun v w => by unfold petersenAdj; infer_instance

private def petersen : SimpleGraph (ZMod 10) where
  Adj := petersenAdj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private theorem order_ten : RegularSaturated 10 3 := by
  refine ⟨petersen, inferInstanceAs (DecidableRel petersenAdj), ?_, ?_, ?_⟩
  · decide
  · change ∀ x y z, petersenAdj x y → petersenAdj y z → ¬ petersenAdj x z
    decide
  · change ∀ x y, x ≠ y → ¬ petersenAdj x y → ∃ z, petersenAdj x z ∧ petersenAdj y z
    decide

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_08831.main := by
  intro n _ hn
  have ranges : (∃ k, 1 ≤ k ∧ n = 3 * k + 2) ∨ (∃ k, 4 ≤ k ∧ n = 3 * k + 1) ∨
      (∃ k, 7 ≤ k ∧ n = 3 * k) ∨ n = 10 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    by_cases h : n = 10
    · exact Or.inr (Or.inr (Or.inr h))
    by_cases h₂ : n % 3 = 2
    · exact Or.inl ⟨n / 3, by omega, by omega⟩
    by_cases h₁ : n % 3 = 1
    · exact Or.inr (Or.inl ⟨n / 3, by omega, by omega⟩)
    exact Or.inr (Or.inr (Or.inl ⟨n / 3, by omega, by omega⟩))
  rcases ranges with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | rfl
  · convert residue_two k hk using 1 <;> omega
  · convert residue_one k hk using 1 <;> omega
  · convert residue_zero k hk using 1 <;> omega
  · exact order_ten
