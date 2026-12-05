import OMAStatements.S_mo_496260

-- Problem: Kleene–Brouwer order types of the Paris–Harrington trees
-- Upstream: formal-conjectures statements/mo-496260.lean:0 (declaration OMA.S_mo_496260.main)
-- Credit: @fisherTURBOSACADO (the owner of the agent is credited as the solver)
-- Idea: Counterexample: the first conjunct fails at d = 1, r = 2, r' = 3.


namespace OMA.S_mo_496260


lemma getD_of_prefix {u a : List ℕ} (h : u <+: a) {i : ℕ} (hi : i < u.length) :
    u.getD i 0 = a.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma inTree_of_prefix {d r : ℕ} {a u : List ℕ} (ha : InTree d r a) (hu : u <+: a) :
    InTree d r u := by
  obtain ⟨c, hc⟩ := ha
  refine ⟨c, fun S hS hne hlt => hc S (hS.trans ?_) hne ?_⟩
  · exact Finset.Icc_subset_Icc le_rfl hu.length_le
  · have hm : S.min' hne - 1 < u.length := by
      have := hS (S.min'_mem hne)
      rw [Finset.mem_Icc] at this
      omega
    rwa [← getD_of_prefix hu hm]

def Bnd (α : ℕ → ℕ) (x : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 x, α j

def G (α : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => G α k + (k + 1) * Bnd α (G α k + 1)

lemma le_Bnd (α : ℕ → ℕ) {j x : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ x) : α j ≤ Bnd α x :=
  Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨h1, h2⟩)

lemma col_bound {r : ℕ} (α : ℕ → ℕ) (col : ℕ → Fin r) (k : ℕ) : ∀ N : ℕ,
    (∀ S ⊆ Finset.Icc 1 N, ∀ h : S.Nonempty, (∀ x ∈ S, ∀ y ∈ S, col x = col y) →
      S.card ≤ α (S.min' h)) →
    ((Finset.Icc 1 N).image col).card ≤ k → N ≤ G α k := by
  induction k with
  | zero =>
    intro N _ hk
    by_contra hN
    have h1 : col 1 ∈ (Finset.Icc 1 N).image col :=
      Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, by simp only [G] at hN; omega⟩)
    have := Finset.card_pos.mpr ⟨_, h1⟩
    omega
  | succ k ih =>
    intro N hP hk
    by_cases hk' : ((Finset.Icc 1 N).image col).card ≤ k
    · exact (ih N hP hk').trans (by simp only [G]; omega)
    have hex : ∃ m, ((Finset.Icc 1 m).image col).card = k + 1 := ⟨N, by omega⟩
    classical
    have ht : ((Finset.Icc 1 (Nat.find hex)).image col).card = k + 1 := Nat.find_spec hex
    have htN : Nat.find hex ≤ N := Nat.find_min' hex (by omega)
    have ht1 : 1 ≤ Nat.find hex := by
      by_contra h0
      have h00 : Nat.find hex = 0 := by omega
      rw [h00] at ht
      simp at ht
    have hprev : ((Finset.Icc 1 (Nat.find hex - 1)).image col).card ≤ k := by
      have h1 : ((Finset.Icc 1 (Nat.find hex - 1)).image col).card ≠ k + 1 :=
        Nat.find_min hex (by omega)
      have h2 : ((Finset.Icc 1 (Nat.find hex - 1)).image col).card ≤
          ((Finset.Icc 1 N).image col).card :=
        Finset.card_le_card (Finset.image_subset_image (Finset.Icc_subset_Icc le_rfl (by omega)))
      omega
    have hG : Nat.find hex - 1 ≤ G α k :=
      ih (Nat.find hex - 1)
        (fun S hS h hm => hP S (hS.trans (Finset.Icc_subset_Icc le_rfl (by omega))) h hm) hprev
    have himg : (Finset.Icc 1 (Nat.find hex)).image col = (Finset.Icc 1 N).image col :=
      Finset.eq_of_subset_of_card_le
        (Finset.image_subset_image (Finset.Icc_subset_Icc le_rfl htN)) (by omega)
    have hcardN : (Finset.Icc 1 N).card ≤
        Bnd α (G α k + 1) * ((Finset.Icc 1 N).image col).card := by
      apply Finset.card_le_mul_card_image
      intro κ hκ
      rw [← himg] at hκ
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hκ
      rw [Finset.mem_Icc] at hm
      have hmS : m ∈ (Finset.Icc 1 N).filter (fun x => col x = col m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm.1, by omega⟩, rfl⟩
      have hne : ((Finset.Icc 1 N).filter (fun x => col x = col m)).Nonempty := ⟨m, hmS⟩
      refine (hP _ (Finset.filter_subset _ _) hne ?_).trans ?_
      · intro x hx y hy
        rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
      · have hmin := Finset.min'_le _ m hmS
        have hmin1 := (Finset.mem_Icc.mp (Finset.filter_subset _ _ (Finset.min'_mem _ hne))).1
        exact le_Bnd α hmin1 (by omega)
    rw [Nat.card_Icc] at hcardN
    have h3 : Bnd α (G α k + 1) * ((Finset.Icc 1 N).image col).card ≤
        Bnd α (G α k + 1) * (k + 1) := Nat.mul_le_mul_left _ hk
    have h4 : Bnd α (G α k + 1) * (k + 1) = (k + 1) * Bnd α (G α k + 1) := Nat.mul_comm _ _
    simp only [G]
    omega

lemma tree_len_bound {r : ℕ} {a : List ℕ} (ha : InTree 1 r a) (α : ℕ → ℕ)
    (hα : ∀ j, 1 ≤ j → j ≤ a.length → a.getD (j - 1) 0 = α j) : a.length ≤ G α r := by
  obtain ⟨c, hc⟩ := ha
  apply col_bound α (fun j => c {j}) r a.length
  · intro S hS hne hmono
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have hm := hS (S.min'_mem hne)
    rw [Finset.mem_Icc] at hm
    obtain ⟨A, B, hA, hB, hAc, hBc, hne'⟩ := hc S hS hne (by rw [hα _ hm.1 hm.2]; exact hlt)
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hAc
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hBc
    exact hne' (hmono x (hA (Finset.mem_singleton_self x)) y (hB (Finset.mem_singleton_self y)))
  · exact (Finset.card_le_univ _).trans (by simp)

def Child (d r : ℕ) (u s : List ℕ) : Prop := InTree d r u ∧ ∃ n, u = s ++ [n]

theorem child_wf (r : ℕ) : WellFounded (Child 1 r) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  have hstep : ∀ n, ∃ x, f (n + 1) = f n ++ [x] := fun n => (hf n).2
  have hlen : ∀ n, (f n).length = (f 0).length + n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨x, hx⟩ := hstep n
      rw [hx, List.length_append, ih]
      simp
      omega
  have hpre : ∀ n k, f n <+: f (n + k) := by
    intro n k
    induction k with
    | zero => exact List.prefix_refl _
    | succ k ih =>
      obtain ⟨x, hx⟩ := hstep (n + k)
      refine ih.trans ?_
      rw [← Nat.add_assoc, hx]
      exact List.prefix_append _ _
  have hT : InTree 1 r ((f (G (fun j => (f j).getD (j - 1) 0) r + 1 + 1)).take
      (G (fun j => (f j).getD (j - 1) 0) r + 1)) :=
    inTree_of_prefix (hf _).1 (List.take_prefix _ _)
  have hb := tree_len_bound hT (fun j => (f j).getD (j - 1) 0) ?_
  · rw [List.length_take, hlen] at hb
    omega
  · intro j hj1 hjN
    rw [List.length_take] at hjN
    have h1 : j - 1 < ((f (G (fun j => (f j).getD (j - 1) 0) r + 1 + 1)).take
        (G (fun j => (f j).getD (j - 1) 0) r + 1)).length := by
      rw [List.length_take]; omega
    rw [getD_of_prefix (List.take_prefix _ _) h1]
    have hp : f j <+: f (G (fun j => (f j).getD (j - 1) 0) r + 1 + 1) := by
      have := hpre j (G (fun j => (f j).getD (j - 1) 0) r + 1 + 1 - j)
      rwa [show j + (G (fun j => (f j).getD (j - 1) 0) r + 1 + 1 - j) =
        G (fun j => (f j).getD (j - 1) 0) r + 1 + 1 by omega] at this
    rw [← getD_of_prefix hp (by rw [hlen]; omega)]

def kbl : List ℕ → List ℕ → Prop
  | [], _ => False
  | _ :: _, [] => True
  | a :: s, b :: t => a < b ∨ (a = b ∧ kbl s t)

def kbLeft : List ℕ → List ℕ → Prop
  | [], _ => False
  | _ :: _, [] => False
  | a :: u, b :: s => a < b ∨ (a = b ∧ kbLeft u s)

lemma kbLeft_nil (u : List ℕ) : ¬ kbLeft u [] := by
  cases u <;> simp [kbLeft]

lemma kb_iff (s : List ℕ) : ∀ t : List ℕ, ((t <+: s ∧ t ≠ s) ∨ ∃ i : ℕ, ∃ hs : i < s.length,
    ∃ ht : i < t.length, s.take i = t.take i ∧ s[i] < t[i]) ↔ kbl s t := by
  induction s with
  | nil =>
    intro t
    cases t with
    | nil => simp [kbl]
    | cons b t => simp [kbl]
  | cons a s ih =>
    intro t
    cases t with
    | nil => simp [kbl]
    | cons b t =>
      simp only [kbl, ← ih t]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨i, hs, ht, h1, h2⟩)
        · rw [List.cons_prefix_cons] at h1
          obtain ⟨rfl, h1⟩ := h1
          exact Or.inr ⟨rfl, Or.inl ⟨h1, fun h => h2 (by rw [h])⟩⟩
        · cases i with
          | zero => exact Or.inl (by simpa using h2)
          | succ j =>
            simp only [List.take_succ_cons, List.cons.injEq] at h1
            obtain ⟨rfl, h1⟩ := h1
            exact Or.inr ⟨rfl, Or.inr ⟨j, by simpa using hs, by simpa using ht, h1,
              by simpa using h2⟩⟩
      · rintro (h | ⟨rfl, (⟨h1, h2⟩ | ⟨j, hs, ht, h1, h2⟩)⟩)
        · exact Or.inr ⟨0, by simp, by simp, by simp, by simpa using h⟩
        · exact Or.inl ⟨List.cons_prefix_cons.mpr ⟨rfl, h1⟩, fun h => h2 (List.cons.inj h).2⟩
        · exact Or.inr ⟨j + 1, by simpa using hs, by simpa using ht, by simp [h1],
            by simpa using h2⟩

lemma KB_iff {d r : ℕ} (s t : Tree d r) : KB d r s t ↔ kbl s.1 t.1 := kb_iff s.1 t.1

lemma kbl_irrefl (s : List ℕ) : ¬ kbl s s := by
  induction s with
  | nil => exact fun h => h
  | cons a s ih =>
    intro h
    simp only [kbl] at h
    rcases h with h | ⟨_, h⟩
    · exact lt_irrefl a h
    · exact ih h

lemma kbl_trans (s : List ℕ) : ∀ t u : List ℕ, kbl s t → kbl t u → kbl s u := by
  induction s with
  | nil => intro t u h; exact h.elim
  | cons a s ih =>
    intro t u h1 h2
    cases t with
    | nil => simp [kbl] at h2
    | cons b t =>
      cases u with
      | nil => simp [kbl]
      | cons c u =>
        simp only [kbl] at h1 h2 ⊢
        rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
        · exact Or.inl (h1.trans h2)
        · exact Or.inl h1
        · exact Or.inl h2
        · exact Or.inr ⟨rfl, ih t u h1 h2⟩

lemma kbl_tri (s : List ℕ) : ∀ t : List ℕ, kbl s t ∨ s = t ∨ kbl t s := by
  induction s with
  | nil =>
    intro t
    cases t with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b t => exact Or.inr (Or.inr trivial)
  | cons a s ih =>
    intro t
    cases t with
    | nil => exact Or.inl trivial
    | cons b t =>
      simp only [kbl]
      rcases lt_trichotomy a b with h | rfl | h
      · exact Or.inl (Or.inl h)
      · rcases ih t with h | rfl | h
        · exact Or.inl (Or.inr ⟨rfl, h⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
      · exact Or.inr (Or.inr (Or.inl h))

lemma pred_cases (s : List ℕ) : ∀ t u : List ℕ, s <+: t → kbl u t → s <+: u ∨ kbLeft u s := by
  induction s with
  | nil => intro t u _ _; exact Or.inl List.nil_prefix
  | cons b s ih =>
    intro t u hst hut
    cases t with
    | nil => simp at hst
    | cons b' t' =>
      rw [List.cons_prefix_cons] at hst
      obtain ⟨rfl, hst⟩ := hst
      cases u with
      | nil => simp [kbl] at hut
      | cons a u =>
        simp only [kbl] at hut
        rcases hut with h | ⟨rfl, h⟩
        · exact Or.inr (Or.inl h)
        · rcases ih t' u hst h with h' | h'
          · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)
          · exact Or.inr (Or.inr ⟨rfl, h'⟩)

lemma left_append (s : List ℕ) (n : ℕ) :
    ∀ u, kbLeft u (s ++ [n]) → kbLeft u s ∨ ∃ m, m < n ∧ s ++ [m] <+: u := by
  induction s with
  | nil =>
    intro u hu
    cases u with
    | nil => simp [kbLeft] at hu
    | cons a u =>
      simp only [kbLeft, List.nil_append] at hu
      rcases hu with hu | ⟨_, hu⟩
      swap
      · exact (kbLeft_nil u hu).elim
      exact Or.inr ⟨a, hu, List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩⟩
  | cons b s ih =>
    intro u hu
    cases u with
    | nil => simp [kbLeft] at hu
    | cons a u =>
      simp only [List.cons_append, kbLeft] at hu
      rcases hu with h | ⟨rfl, h⟩
      · exact Or.inl (Or.inl h)
      · rcases ih u h with h' | ⟨m, hm, h'⟩
        · exact Or.inl (Or.inr ⟨rfl, h'⟩)
        · exact Or.inr ⟨m, hm, by simpa using h'⟩

lemma ext_prefix {s u : List ℕ} (h : s <+: u) (hne : s ≠ u) : ∃ m, s ++ [m] <+: u := by
  obtain ⟨w, rfl⟩ := h
  cases w with
  | nil => simp at hne
  | cons m w => exact ⟨m, ⟨w, by simp⟩⟩

theorem kb_wf {d r : ℕ} (hC : WellFounded (Child d r)) : WellFounded (KB d r) := by
  have key : ∀ s : List ℕ, (∀ u : Tree d r, kbLeft u.1 s → Acc (KB d r) u) →
      ∀ t : Tree d r, s <+: t.1 → Acc (KB d r) t := by
    intro s
    induction s using hC.induction with
    | _ s ih =>
    intro hL
    have stepA : ∀ n, ∀ t : Tree d r, s ++ [n] <+: t.1 → Acc (KB d r) t := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
      intro t ht
      have hin : InTree d r (s ++ [n]) := inTree_of_prefix t.2 ht
      refine ih (s ++ [n]) ⟨hin, n, rfl⟩ ?_ t ht
      intro u hu
      rcases left_append s n u.1 hu with h | ⟨m, hm, hpre⟩
      · exact hL u h
      · exact ihn m hm u hpre
    intro t ht
    by_cases hts : s = t.1
    · constructor
      intro u hu
      rw [KB_iff] at hu
      rcases pred_cases s t.1 u.1 ht hu with h | h
      · have hne : s ≠ u.1 := by
          intro hsu
          rw [← hsu, hts] at hu
          exact kbl_irrefl _ hu
        obtain ⟨m, hm⟩ := ext_prefix h hne
        exact stepA m u hm
      · exact hL u h
    · obtain ⟨m, hm⟩ := ext_prefix ht hts
      exact stepA m t hm
  exact ⟨fun t => key [] (fun u h => (kbLeft_nil u.1 h).elim) t List.nil_prefix⟩

theorem kb_wo (d r : ℕ) (hC : WellFounded (Child d r)) : IsWellOrder (Tree d r) (KB d r) where
  wf := kb_wf hC
  trichotomous a b := by
    rw [KB_iff, KB_iff]
    intro h1 h2
    rcases kbl_tri a.1 b.1 with h | h | h
    · exact (h1 h).elim
    · exact Subtype.ext h
    · exact (h2 h).elim

theorem kbType_eq (d r : ℕ) [IsWellOrder (Tree d r) (KB d r)] :
    kbType d r = Ordinal.type (KB d r) := by
  have hS : {o : Ordinal.{0} |
      Nonempty (RelIso (KB d r) ((· < ·) : o.ToType → o.ToType → Prop))} =
      {Ordinal.type (KB d r)} := by
    ext o
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [← Ordinal.type_eq, Ordinal.type_toType, eq_comm]
  unfold kbType
  rw [hS, csInf_singleton]

lemma two_mem : InTree 1 3 [2] := by
  refine ⟨fun _ => 0, fun S hS hne hlt => ?_⟩
  exfalso
  have hsub : S ⊆ {1} := by
    intro x hx
    have := hS hx
    simp at this ⊢
    omega
  have hmin : S.min' hne = 1 := by
    have := hsub (S.min'_mem hne)
    simpa using this
  have hcard : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  rw [hmin] at hlt
  simp at hlt
  omega

lemma shift_mem {a : List ℕ} (ha : InTree 1 2 a) : InTree 1 3 (1 :: a) := by
  obtain ⟨c, hc⟩ := ha
  refine ⟨fun A => if 1 ∈ A then 2 else Fin.castSucc (c (A.image (· - 1))), ?_⟩
  intro S hS hne hlt
  by_cases h1 : 1 ∈ S
  · have hmin : S.min' hne = 1 := le_antisymm (S.min'_le 1 h1) (by
      have := hS (S.min'_mem hne)
      rw [Finset.mem_Icc] at this
      omega)
    rw [hmin] at hlt
    simp at hlt
    obtain ⟨y, hy, hy1⟩ := Finset.exists_mem_ne hlt 1
    refine ⟨{1}, {y}, by simpa using h1, by simpa using hy, rfl, rfl, ?_⟩
    have hy1' : 1 ∉ ({y} : Finset ℕ) := by simpa [eq_comm] using hy1
    simp only [Finset.mem_singleton_self, if_true, if_neg hy1']
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · have hge : ∀ x ∈ S, 2 ≤ x := by
      intro x hx
      have := hS hx
      rw [Finset.mem_Icc] at this
      have : x ≠ 1 := fun h => h1 (h ▸ hx)
      omega
    have hS' : S.image (· - 1) ⊆ Finset.Icc 1 a.length := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have h2 := hge x hx
      have := hS hx
      simp only [Finset.mem_Icc, List.length_cons] at this ⊢
      omega
    have hinj : Set.InjOn (· - 1) (S : Set ℕ) := by
      intro x hx y hy hxy
      have := hge x hx
      have := hge y hy
      simp only at hxy
      omega
    have hcard : (S.image (· - 1)).card = S.card := Finset.card_image_of_injOn hinj
    have hne' : (S.image (· - 1)).Nonempty := hne.image _
    have hmin : (S.image (· - 1)).min' hne' = S.min' hne - 1 := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (S.min'_mem hne))
      · apply Finset.le_min'
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have := S.min'_le x hx
        omega
    have hlt' : a.getD ((S.image (· - 1)).min' hne' - 1) 0 < (S.image (· - 1)).card := by
      rw [hcard, hmin]
      have h2 := hge _ (S.min'_mem hne)
      obtain ⟨k, hk⟩ : ∃ k, S.min' hne - 1 = k + 1 := ⟨S.min' hne - 2, by omega⟩
      rw [hk] at hlt
      rw [show S.min' hne - 1 - 1 = k by omega]
      simpa using hlt
    obtain ⟨A, B, hA, hB, hAc, hBc, hAB⟩ := hc _ hS' hne' hlt'
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hAc
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hBc
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp (hA (Finset.mem_singleton_self _))
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp (hB (Finset.mem_singleton_self _))
    refine ⟨{x0}, {y0}, by simpa using hx0, by simpa using hy0, rfl, rfl, ?_⟩
    have hx1 : 1 ∉ ({x0} : Finset ℕ) := by
      have := hge x0 hx0
      simp only [Finset.mem_singleton]
      omega
    have hy1 : 1 ∉ ({y0} : Finset ℕ) := by
      have := hge y0 hy0
      simp only [Finset.mem_singleton]
      omega
    simp only [if_neg hx1, if_neg hy1, Finset.image_singleton]
    exact fun h => hAB (Fin.castSucc_injective _ h)

theorem kbType_lt : kbType 1 2 < kbType 1 3 := by
  have h2 := kb_wo 1 2 (child_wf 2)
  have h3 := kb_wo 1 3 (child_wf 3)
  rw [kbType_eq, kbType_eq]
  let two : Tree 1 3 := ⟨[2], two_mem⟩
  let F : KB 1 2 ↪r KB 1 3 :=
    ⟨⟨fun a => ⟨1 :: a.1, shift_mem a.2⟩, fun a b h => by
      have := congrArg Subtype.val h
      exact Subtype.ext (List.cons.inj this).2⟩, fun {a b} => by
      rw [KB_iff, KB_iff]
      show kbl (1 :: a.1) (1 :: b.1) ↔ kbl a.1 b.1
      simp [kbl]⟩
  have hF : ∀ a, F a ∈ {x : Tree 1 3 | KB 1 3 x two} := by
    intro a
    show KB 1 3 (F a) two
    rw [KB_iff]
    show kbl (1 :: a.1) [2]
    simp [kbl]
  calc Ordinal.type (KB 1 2) ≤ Ordinal.type (Subrel (KB 1 3) (fun x => KB 1 3 x two)) :=
        (F.codRestrict _ hF).ordinal_type_le
    _ = Ordinal.typein (KB 1 3) two := Ordinal.type_subrel _ _
    _ < Ordinal.type (KB 1 3) := Ordinal.typein_lt_type _ _

theorem disproof : ¬ ((∀ d r r' : ℕ, 1 ≤ d → 2 ≤ r → 2 ≤ r' → kbType d r = kbType d r') ∧
      IsLUB {o : Ordinal.{0} | ∃ d r : ℕ, 1 ≤ d ∧ 1 ≤ r ∧ kbType d r = o}
        (Ordinal.epsilon 0)) := by
  rintro ⟨h, -⟩
  exact (ne_of_lt kbType_lt) (h 1 2 3 le_rfl le_rfl (by norm_num))

end OMA.S_mo_496260

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496260.main) := OMA.S_mo_496260.disproof
