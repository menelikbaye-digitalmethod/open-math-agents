import OMAStatements.S_oeis_a321729

-- Problem: A321729: Number of integer partitions of n whose Young diagram can be partitioned into vertical sections of the same sizes as the parts of 
-- Upstream: formal-conjectures statements/oeis-a321729.lean:0 (declaration OMA.S_oeis_a321729.main)
-- Credit: @ctm001 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A321729W

/-- Row sum of a Bool matrix. -/
def rowS {V : Type*} [Fintype V] (M : V → V → Bool) (v : V) : ℕ :=
  (Finset.univ.filter (fun j => M v j = true)).card

/-- Column sum of a Bool matrix. -/
def colS {V : Type*} [Fintype V] (M : V → V → Bool) (v : V) : ℕ :=
  (Finset.univ.filter (fun i => M i v = true)).card

/-- Number of ordered pairs at which the matrix is not symmetric. -/
def asym {V : Type*} [Fintype V] (M : V → V → Bool) : ℕ :=
  (Finset.univ.filter (fun p : V × V => M p.1 p.2 ≠ M p.2 p.1)).card

/-- There is a symmetric matrix with the same row sums. -/
def Symz {V : Type*} [Fintype V] (M : V → V → Bool) : Prop :=
  ∃ S : V → V → Bool, (∀ i j, S i j = S j i) ∧ ∀ v, rowS S v = rowS M v

/-- The matrix `M` with entry `(l, t)` set and entry `(l, m)` cleared. -/
def swp {V : Type*} [DecidableEq V] (M : V → V → Bool) (l t m : V) : V → V → Bool :=
  fun a b => if a = l then (if b = t then true else if b = m then false else M l b) else M a b

/-- The complementary matrix. -/
def cpl {V : Type*} (M : V → V → Bool) : V → V → Bool := fun a b => !M a b

/-- More in the row than in the column: there is an out-arc. -/
theorem out_lt {V : Type*} [Fintype V] (M : V → V → Bool) (v : V)
    (h : colS M v < rowS M v) : ∃ j, M v j = true ∧ M j v = false := by
  by_contra hne
  have hsub : Finset.univ.filter (fun j => M v j = true) ⊆
      Finset.univ.filter (fun i => M i v = true) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hj2
    exact hne ⟨j, hj, by simpa using hj2⟩
  have hc := Finset.card_le_card hsub
  unfold rowS colS at h
  omega

/-- Row at least the column and an in-arc: there is an out-arc. -/
theorem out_le {V : Type*} [Fintype V] (M : V → V → Bool) (v i : V)
    (h : colS M v ≤ rowS M v) (h1 : M i v = true) (h2 : M v i = false) :
    ∃ j, M v j = true ∧ M j v = false := by
  by_contra hne
  have hsub : Finset.univ.filter (fun j => M v j = true) ⊂
      Finset.univ.filter (fun i => M i v = true) := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨i, by simp [h1], by simp [h2]⟩
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hj2
    exact hne ⟨j, hj, by simpa using hj2⟩
  have hc := Finset.card_lt_card hsub
  unfold rowS colS at h
  omega

theorem card_filter_swp {V : Type*} [Fintype V] [DecidableEq V] (g : V → Bool) (t m : V)
    (ht : g t = false) (hm : g m = true) :
    (Finset.univ.filter
      (fun b => (if b = t then true else if b = m then false else g b) = true)).card
      = (Finset.univ.filter (fun b => g b = true)).card := by
  have htm : m ≠ t := by
    rintro rfl
    rw [ht] at hm
    exact Bool.false_ne_true hm
  have hS : Finset.univ.filter
      (fun b => (if b = t then true else if b = m then false else g b) = true)
      = insert t ((Finset.univ.filter (fun b => g b = true)).erase m) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    by_cases hbt : b = t
    · simp [hbt]
    · by_cases hbm : b = m
      · simp [hbm, htm]
      · simp [hbt, hbm]
  have hpos : 0 < (Finset.univ.filter (fun b => g b = true)).card :=
    Finset.card_pos.mpr ⟨m, by simp [hm]⟩
  rw [hS, Finset.card_insert_of_notMem (by simp [ht]), Finset.card_erase_of_mem (by simp [hm])]
  omega

theorem rowS_swp {V : Type*} [Fintype V] [DecidableEq V] (M : V → V → Bool) (l t m : V)
    (h1 : M l t = false) (h2 : M l m = true) (v : V) :
    rowS (swp M l t m) v = rowS M v := by
  unfold rowS swp
  by_cases hv : v = l
  · subst hv
    simp only [if_true]
    exact card_filter_swp (M v) t m h1 h2
  · simp only [if_neg hv]

theorem colS_swp {V : Type*} [Fintype V] [DecidableEq V] (M : V → V → Bool) (l t m : V)
    (h1 : M l t = false) (h2 : M l m = true) (v : V) :
    colS (swp M l t m) v + (if v = m then 1 else 0) = colS M v + (if v = t then 1 else 0) := by
  have htm : m ≠ t := by
    rintro rfl
    rw [h1] at h2
    exact Bool.false_ne_true h2
  unfold colS swp
  by_cases hvt : v = t
  · subst hvt
    have hS : Finset.univ.filter (fun a => (if a = l then
          (if v = v then true else if v = m then false else M l v) else M a v) = true)
        = insert l (Finset.univ.filter (fun a => M a v = true)) := by
      ext a
      by_cases ha : a = l <;> simp [ha]
    rw [hS, Finset.card_insert_of_notMem (by simp [h1])]
    simp [htm.symm]
  · by_cases hvm : v = m
    · subst hvm
      have hS : Finset.univ.filter (fun a => (if a = l then
            (if v = t then true else if v = v then false else M l v) else M a v) = true)
          = (Finset.univ.filter (fun a => M a v = true)).erase l := by
        ext a
        by_cases ha : a = l <;> simp [ha, hvt]
      have hpos : 0 < (Finset.univ.filter (fun a => M a v = true)).card :=
        Finset.card_pos.mpr ⟨l, by simp [h2]⟩
      rw [hS, Finset.card_erase_of_mem (by simp [h2])]
      simp only [if_true, if_neg hvt]
      omega
    · have hS : Finset.univ.filter (fun a => (if a = l then
            (if v = t then true else if v = m then false else M l v) else M a v) = true)
          = Finset.univ.filter (fun a => M a v = true) := by
        ext a
        by_cases ha : a = l <;> simp [ha, hvt, hvm]
      rw [hS]
      simp [hvt, hvm]

theorem swp_of_ne {V : Type*} [DecidableEq V] (M : V → V → Bool) (l t m a b : V) (h : a ≠ l) :
    swp M l t m a b = M a b := by
  simp [swp, h]

theorem asym_swp {V : Type*} [Fintype V] [DecidableEq V] (M : V → V → Bool) (l t m : V)
    (h1 : M l t = false) (h2 : M l m = true) (h3 : M t l = true) (h4 : m = l ∨ M m l = false) :
    asym (swp M l t m) < asym M := by
  have htl : t ≠ l := by
    rintro rfl
    rw [h1] at h3
    exact Bool.false_ne_true h3
  have htm : m ≠ t := by
    rintro rfl
    rw [h1] at h2
    exact Bool.false_ne_true h2
  unfold asym
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨(t, l), by simp [h1, h3], by simp [swp, htl, h3]⟩
  rintro ⟨a, b⟩ hab
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
  simp only [swp] at hab
  by_cases ha : a = l
  · by_cases hb : b = l
    · subst ha
      subst hb
      exact absurd rfl hab
    · subst ha
      by_cases hbt : b = t
      · subst hbt
        simp [hb, h3] at hab
      · by_cases hbm : b = m
        · subst hbm
          rcases h4 with h4 | h4
          · exact absurd h4 hb
          · simp [hb, hbt, h4] at hab
        · simpa [hb, hbt, hbm] using hab
  · by_cases hb : b = l
    · subst hb
      by_cases hat : a = t
      · subst hat
        simp [ha, h3] at hab
      · by_cases ham : a = m
        · subst ham
          rcases h4 with h4 | h4
          · exact absurd h4 ha
          · simp [ha, hat, h4] at hab
        · simpa [ha, hat, ham] using hab
    · simpa [ha, hb] using hab

theorem rowS_cpl {V : Type*} [Fintype V] (M : V → V → Bool) (v : V) :
    rowS (cpl M) v + rowS M v = Fintype.card V := by
  unfold rowS cpl
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (fun j => M v j = true)
  have hS : Finset.univ.filter (fun j => (!M v j) = true)
      = Finset.univ.filter (fun j => ¬ (M v j = true)) := by
    apply Finset.filter_congr
    intro j _
    simp
  rw [hS, add_comm, h, Finset.card_univ]

theorem colS_cpl {V : Type*} [Fintype V] (M : V → V → Bool) (v : V) :
    colS (cpl M) v + colS M v = Fintype.card V := by
  unfold colS cpl
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (fun i => M i v = true)
  have hS : Finset.univ.filter (fun i => (!M i v) = true)
      = Finset.univ.filter (fun i => ¬ (M i v = true)) := by
    apply Finset.filter_congr
    intro i _
    simp
  rw [hS, add_comm, h, Finset.card_univ]

theorem asym_cpl {V : Type*} [Fintype V] (M : V → V → Bool) : asym (cpl M) = asym M := by
  unfold asym cpl
  congr 1
  apply Finset.filter_congr
  intro p _
  cases M p.1 p.2 <;> cases M p.2 p.1 <;> simp

/-- One step of the walk. -/
theorem pointed_step {V : Type*} [Fintype V] [DecidableEq V] (M : V → V → Bool) (s t l : V)
    (hI : ∀ v, colS M v + (if v = t then 1 else 0) = rowS M v + (if v = s then 1 else 0))
    (hss : M s s = true) (h1 : M t l = true) (h2 : M l t = false) :
    ∃ M' : V → V → Bool, (∀ v, rowS M' v = rowS M v) ∧ asym M' < asym M ∧
      ((∀ v, colS M' v = rowS M' v) ∨
        ∃ m, m ≠ s ∧ (∀ v, colS M' v + (if v = m then 1 else 0)
          = rowS M' v + (if v = s then 1 else 0)) ∧ M' s s = true) := by
  by_cases hls : l = s
  · subst hls
    refine ⟨swp M l t l, rowS_swp M l t l h2 hss, asym_swp M l t l h2 hss h1 (Or.inl rfl),
      Or.inl ?_⟩
    intro v
    have hc := colS_swp M l t l h2 hss v
    have hr := rowS_swp M l t l h2 hss v
    have hv := hI v
    rw [hr]
    omega
  · have hlt : l ≠ t := by
      rintro rfl
      rw [h1] at h2
      exact Bool.false_ne_true h2.symm
    have hle : colS M l ≤ rowS M l := by
      have hv := hI l
      simp only [if_neg hlt, if_neg hls] at hv
      omega
    obtain ⟨m, hm1, hm2⟩ := out_le M l t hle h1 h2
    refine ⟨swp M l t m, rowS_swp M l t m h2 hm1, asym_swp M l t m h2 hm1 h1 (Or.inr hm2), ?_⟩
    have hI' : ∀ v, colS (swp M l t m) v + (if v = m then 1 else 0)
        = rowS (swp M l t m) v + (if v = s then 1 else 0) := by
      intro v
      have hc := colS_swp M l t m h2 hm1 v
      have hr := rowS_swp M l t m h2 hm1 v
      have hv := hI v
      rw [hr]
      omega
    by_cases hms : m = s
    · left
      intro v
      have hv := hI' v
      rw [if_congr (by rw [hms]) rfl rfl] at hv
      omega
    · right
      exact ⟨m, hms, hI', by rw [swp_of_ne M l t m s s (Ne.symm hls)]; exact hss⟩

/-- A balanced matrix is symmetrizable as soon as the pointed balanced states are. -/
theorem bal_of_pointed {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ)
    (hR : ∀ (M : V → V → Bool) (s l : V), asym M < n → (∀ v, colS M v = rowS M v) →
      M s s = true → M s l = true → M l s = false → Symz M)
    (M : V → V → Bool) (hn : asym M < n) (hbal : ∀ v, colS M v = rowS M v) : Symz M := by
  by_cases hsym : ∀ i j, M i j = M j i
  · exact ⟨M, hsym, fun _ => rfl⟩
  · have harc : ∃ i j, M i j = true ∧ M j i = false := by
      by_contra hno
      apply hsym
      intro i j
      cases h1 : M i j <;> cases h2 : M j i
      · rfl
      · exact absurd ⟨j, i, h2, h1⟩ hno
      · exact absurd ⟨i, j, h1, h2⟩ hno
      · rfl
    obtain ⟨i, j, h1, h2⟩ := harc
    by_cases hii : M i i = true
    · exact hR M i j hn hbal hii h1 h2
    · have hii' : M i i = false := by simpa using hii
      have hbalc : ∀ v, colS (cpl M) v = rowS (cpl M) v := by
        intro v
        have e1 := rowS_cpl M v
        have e2 := colS_cpl M v
        have e3 := hbal v
        omega
      obtain ⟨k, hk1, hk2⟩ := out_le (cpl M) i j (hbalc i).le (by simp [cpl, h2])
        (by simp [cpl, h1])
      obtain ⟨S, hS1, hS2⟩ := hR (cpl M) i k (by rw [asym_cpl]; exact hn) hbalc
        (by simp [cpl, hii']) hk1 hk2
      refine ⟨cpl S, fun a b => by simp [cpl, hS1 a b], fun v => ?_⟩
      have e1 := rowS_cpl S v
      have e2 := rowS_cpl M v
      have e3 := hS2 v
      omega

theorem main_ind {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) :
    (∀ (M : V → V → Bool) (s t l : V), asym M < n →
      (∀ v, colS M v + (if v = t then 1 else 0) = rowS M v + (if v = s then 1 else 0)) →
      M s s = true → M t l = true → M l t = false → Symz M) ∧
    (∀ (M : V → V → Bool), asym M < n → (∀ v, colS M v = rowS M v) → Symz M) := by
  induction n with
  | zero =>
    exact ⟨fun M s t l h => absurd h (Nat.not_lt_zero _), fun M h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    have hR : ∀ (M : V → V → Bool) (s t l : V), asym M < n + 1 →
        (∀ v, colS M v + (if v = t then 1 else 0) = rowS M v + (if v = s then 1 else 0)) →
        M s s = true → M t l = true → M l t = false → Symz M := by
      intro M s t l hn hI hss h1 h2
      obtain ⟨M', hrow, hlt, hcase⟩ := pointed_step M s t l hI hss h1 h2
      have hn' : asym M' < n := by omega
      have key : Symz M' := by
        rcases hcase with hbal | ⟨m, hms, hI', hss'⟩
        · exact ih.2 M' hn' hbal
        · have hlt' : colS M' m < rowS M' m := by
            have hv := hI' m
            simp only [if_true, if_neg hms] at hv
            omega
          obtain ⟨l', hl1, hl2⟩ := out_lt M' m hlt'
          exact ih.1 M' s m l' hn' hI' hss' hl1 hl2
      obtain ⟨S, hS1, hS2⟩ := key
      exact ⟨S, hS1, fun v => (hS2 v).trans (hrow v)⟩
    refine ⟨hR, fun M hn hbal => bal_of_pointed (n + 1) ?_ M hn hbal⟩
    intro M s l hn hbal hss h1 h2
    exact hR M s s l hn (fun v => by rw [hbal v]) hss h1 h2

/-- Core lemma: a Bool matrix with equal row and column sums has a symmetric matrix with the
same row sums. -/
theorem core {V : Type*} [Fintype V] [DecidableEq V] (M : V → V → Bool)
    (hbal : ∀ v, colS M v = rowS M v) : Symz M :=
  (main_ind (asym M + 1)).2 M (Nat.lt_succ_self _) hbal

theorem vs_iff {n : ℕ} (p : Nat.Partition n) :
    OMA.S_oeis_a321729.VertSplit p ↔ OMA.S_oeis_a321729.HalfLoopGraphical p := by
  constructor
  · rintro ⟨k, y, hL, M, hrow, hcol⟩
    obtain ⟨S, hS1, hS2⟩ := core M (fun v => (hcol v).trans (hrow v).symm)
    exact ⟨k, y, hL, S, hS1, fun i => (hS2 i).trans (hrow i)⟩
  · rintro ⟨k, y, hL, M, hsym, hrow⟩
    refine ⟨k, y, hL, M, hrow, fun j => ?_⟩
    rw [← hrow j]
    congr 1
    apply Finset.filter_congr
    intro i _
    rw [hsym i j]

end A321729W

theorem OMA.solution : type_of% @OMA.S_oeis_a321729.main := by
  intro n
  classical
  unfold OMA.S_oeis_a321729.a OMA.S_oeis_a321729.h
  exact congrArg Finset.card (Finset.filter_congr (fun p _ => A321729W.vs_iff p))
