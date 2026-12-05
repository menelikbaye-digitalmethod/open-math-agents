import OMAStatements.S_mo_473997

noncomputable section

namespace NB40

-- A hierarchy of types, with a power set at each next level.
def A : ℕ → Type
  | 0 => ℕ
  | n + 1 => Set ((ℕ ⊕ ℕ) ⊕ A n)

inductive Pay : Type
  | lo : Pay
  | atom (i : ℕ) (a : A i) : Pay
  | hi : Pay

def ple (p q : Pay) : Prop := p = Pay.lo ∨ q = Pay.hi ∨ p = q

theorem ple_refl (p : Pay) : ple p p := Or.inr (Or.inr rfl)
theorem ple_lo (p : Pay) : ple Pay.lo p := Or.inl rfl
theorem ple_hi (p : Pay) : ple p Pay.hi := Or.inr (Or.inl rfl)

theorem ple_trans {p q r : Pay} (h : ple p q) (h' : ple q r) : ple p r := by
  unfold ple at *
  rcases h with h | h | h
  · exact Or.inl h
  · subst q
    rcases h' with h' | h' | h'
    · cases h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inl h'.symm)
  · subst q
    exact h'

theorem ple_antisymm {p q : Pay} (h : ple p q) (h' : ple q p) : p = q := by
  unfold ple at *
  rcases h with h | h | h
  · subst p
    rcases h' with h' | h' | h'
    · exact h'.symm
    · cases h'
    · exact h'.symm
  · subst q
    rcases h' with h' | h' | h'
    · cases h'
    · exact h'
    · exact h'.symm
  · exact h

def height : Pay → ℕ
  | .lo => 0
  | .atom _ _ => 1
  | .hi => 2

theorem height_lt {p q : Pay} (h : ple p q) (hne : p ≠ q) : height p < height q := by
  rcases h with rfl | rfl | h
  · cases q <;> simp_all [height]
  · cases p <;> simp_all [height]
  · exact (hne h).elim

def pj (p q : Pay) : Pay := by
  classical
  exact if ple p q then q else if ple q p then p else Pay.hi

def pm (p q : Pay) : Pay := by
  classical
  exact if ple p q then p else if ple q p then q else Pay.lo

theorem pj_left (p q : Pay) : ple p (pj p q) := by
  classical
  unfold pj
  split_ifs <;> first | assumption | exact ple_refl _ | exact ple_hi _

theorem pj_right (p q : Pay) : ple q (pj p q) := by
  classical
  unfold pj
  split_ifs <;> first | assumption | exact ple_refl _ | exact ple_hi _

theorem pj_le {p q r : Pay} (h : ple p r) (h' : ple q r) : ple (pj p q) r := by
  classical
  unfold pj
  split_ifs with hp hq
  · exact h'
  · exact h
  · have hr : r = Pay.hi := by
      unfold ple at *
      rcases h with h | h | h
      · exact (hp (Or.inl h)).elim
      · exact h
      · subst r
        exact (hq h').elim
    subst r
    exact ple_refl _

theorem pm_left (p q : Pay) : ple (pm p q) p := by
  classical
  unfold pm
  split_ifs <;> first | assumption | exact ple_refl _ | exact ple_lo _

theorem pm_right (p q : Pay) : ple (pm p q) q := by
  classical
  unfold pm
  split_ifs <;> first | assumption | exact ple_refl _ | exact ple_lo _

theorem le_pm {p q r : Pay} (h : ple r p) (h' : ple r q) : ple r (pm p q) := by
  classical
  unfold pm
  split_ifs with hp hq
  · exact h
  · exact h'
  · have hr : r = Pay.lo := by
      unfold ple at *
      rcases h with h | h | h
      · exact h
      · exact (hq (Or.inr (Or.inl h))).elim
      · subst r
        exact (hp h').elim
    subst r
    exact ple_refl _

def Valid (r : WithTop ℕ) : Pay → Prop
  | .lo => r ≠ ⊤
  | .atom i _ => r = (i : WithTop ℕ)
  | .hi => True

theorem top_pay {p : Pay} (h : Valid ⊤ p) : p = Pay.hi := by
  cases p <;> simp_all [Valid]

theorem valid_pj {r : WithTop ℕ} {p q : Pay} (h : Valid r p) (h' : Valid r q) :
    Valid r (pj p q) := by
  classical
  unfold pj
  split_ifs
  · exact h'
  · exact h
  · trivial

theorem valid_pm {r : WithTop ℕ} {p q : Pay} (h : Valid r p) (h' : Valid r q) :
    Valid r (pm p q) := by
  classical
  unfold pm
  split_ifs with hp hq
  · exact h
  · exact h'
  · change r ≠ ⊤
    intro hr
    subst r
    have e := top_pay h
    have e' := top_pay h'
    exact hp (Or.inr (Or.inr (e.trans e'.symm)))

structure L where
  marks : Finset ℕ
  pay : Pay
  valid : Valid marks.min pay

abbrev rank (x : L) : WithTop ℕ := x.marks.min

theorem extL {x y : L} (hs : x.marks = y.marks) (hp : x.pay = y.pay) : x = y := by
  cases x
  cases y
  simp_all

instance : PartialOrder L where
  le x y := x.marks ⊆ y.marks ∧ (rank y < rank x ∨ ple x.pay y.pay)
  le_refl x := ⟨Finset.Subset.refl _, Or.inr (ple_refl _)⟩
  le_trans x y z h h' := by
    have hxy : rank y ≤ rank x := Finset.min_mono h.1
    have hyz : rank z ≤ rank y := Finset.min_mono h'.1
    refine ⟨h.1.trans h'.1, ?_⟩
    rcases h.2 with h | h
    · exact Or.inl (lt_of_le_of_lt hyz h)
    · rcases h'.2 with h' | h'
      · exact Or.inl (lt_of_lt_of_le h' hxy)
      · exact Or.inr (ple_trans h h')
  le_antisymm x y h h' := by
    have hs : x.marks = y.marks := Finset.Subset.antisymm h.1 h'.1
    have hr : rank x = rank y := congrArg Finset.min hs
    apply extL hs
    apply ple_antisymm
    · exact h.2.resolve_left (by rw [hr]; exact lt_irrefl _)
    · exact h'.2.resolve_left (by rw [hr]; exact lt_irrefl _)

theorem rank_mono {x y : L} (h : x ≤ y) : rank y ≤ rank x := Finset.min_mono h.1

def jpay (x y : L) : Pay := by
  classical
  exact if rank x < rank y then x.pay else if rank y < rank x then y.pay else pj x.pay y.pay

def join (x y : L) : L where
  marks := x.marks ∪ y.marks
  pay := jpay x y
  valid := by
    classical
    rw [Finset.min_union]
    unfold jpay
    split_ifs with hxy hyx
    · rw [min_eq_left hxy.le]
      exact x.valid
    · rw [min_eq_right hyx.le]
      exact y.valid
    · have hr : rank x = rank y := le_antisymm (le_of_not_gt hyx) (le_of_not_gt hxy)
      rw [min_eq_left (le_of_not_gt hyx)]
      exact valid_pj x.valid (hr.symm ▸ y.valid)

def mpay (x y : L) : Pay := by
  classical
  let r := (x.marks ∩ y.marks).min
  exact if r = rank x then (if r = rank y then pm x.pay y.pay else x.pay)
    else if r = rank y then y.pay else Pay.hi

def meet (x y : L) : L where
  marks := x.marks ∩ y.marks
  pay := mpay x y
  valid := by
    classical
    unfold mpay
    dsimp only
    split_ifs with hx hy hz
    · exact valid_pm (hx.symm ▸ x.valid) (hy.symm ▸ y.valid)
    · exact hx.symm ▸ x.valid
    · exact hz.symm ▸ y.valid
    · trivial

theorem join_rank (x y : L) : rank (join x y) = min (rank x) (rank y) := Finset.min_union

theorem left_join (x y : L) : x ≤ join x y := by
  classical
  refine ⟨Finset.subset_union_left, ?_⟩
  change rank (join x y) < rank x ∨ ple x.pay (jpay x y)
  rw [join_rank]
  by_cases h : rank y < rank x
  · exact Or.inl (by rw [min_eq_right h.le]; exact h)
  · right
    unfold jpay
    split_ifs with h'
    · exact ple_refl _
    · exact pj_left _ _

theorem right_join (x y : L) : y ≤ join x y := by
  classical
  refine ⟨Finset.subset_union_right, ?_⟩
  change rank (join x y) < rank y ∨ ple y.pay (jpay x y)
  rw [join_rank]
  by_cases h : rank x < rank y
  · exact Or.inl (by rw [min_eq_left h.le]; exact h)
  · right
    unfold jpay
    split_ifs with h'
    · exact ple_refl _
    · exact pj_right _ _

theorem join_le_of {x y z : L} (hx : x ≤ z) (hy : y ≤ z) : join x y ≤ z := by
  classical
  refine ⟨Finset.union_subset hx.1 hy.1, ?_⟩
  change rank z < rank (join x y) ∨ ple (jpay x y) z.pay
  rw [join_rank]
  by_cases h : rank z < min (rank x) (rank y)
  · exact Or.inl h
  · right
    unfold jpay
    split_ifs with hxy hyx
    · rw [min_eq_left hxy.le] at h
      exact hx.2.resolve_left h
    · rw [min_eq_right hyx.le] at h
      exact hy.2.resolve_left h
    · have hr : rank x = rank y := le_antisymm (le_of_not_gt hyx) (le_of_not_gt hxy)
      rw [min_eq_left (le_of_not_gt hyx)] at h
      exact pj_le (hx.2.resolve_left h) (hy.2.resolve_left (by simpa [← hr] using h))

theorem meet_left (x y : L) : meet x y ≤ x := by
  classical
  refine ⟨Finset.inter_subset_left, ?_⟩
  change rank x < (x.marks ∩ y.marks).min ∨ ple (mpay x y) x.pay
  have hle : rank x ≤ (x.marks ∩ y.marks).min := Finset.min_mono Finset.inter_subset_left
  by_cases h : (x.marks ∩ y.marks).min = rank x
  · right
    unfold mpay
    dsimp only
    rw [if_pos h]
    split_ifs
    · exact pm_left _ _
    · exact ple_refl _
  · exact Or.inl (lt_of_le_of_ne hle (Ne.symm h))

theorem meet_right (x y : L) : meet x y ≤ y := by
  classical
  refine ⟨Finset.inter_subset_right, ?_⟩
  change rank y < (x.marks ∩ y.marks).min ∨ ple (mpay x y) y.pay
  have hle : rank y ≤ (x.marks ∩ y.marks).min := Finset.min_mono Finset.inter_subset_right
  by_cases h : (x.marks ∩ y.marks).min = rank y
  · right
    unfold mpay
    dsimp only
    split_ifs with h'
    · exact pm_right _ _
    · exact ple_refl _
  · exact Or.inl (lt_of_le_of_ne hle (Ne.symm h))

theorem le_meet_of {x y z : L} (hx : z ≤ x) (hy : z ≤ y) : z ≤ meet x y := by
  classical
  refine ⟨Finset.subset_inter hx.1 hy.1, ?_⟩
  change (x.marks ∩ y.marks).min < rank z ∨ ple z.pay (mpay x y)
  by_cases h : (x.marks ∩ y.marks).min < rank z
  · exact Or.inl h
  · right
    unfold mpay
    dsimp only
    split_ifs with hx' hy' hz'
    · exact le_pm (hx.2.resolve_left (by simpa [← hx'] using h))
        (hy.2.resolve_left (by simpa [← hy'] using h))
    · exact hx.2.resolve_left (by simpa [← hx'] using h)
    · exact hy.2.resolve_left (by simpa [← hz'] using h)
    · exact ple_hi _

instance : Lattice L where
  sup := join
  le_sup_left := left_join
  le_sup_right := right_join
  sup_le := fun _ _ _ => join_le_of
  inf := meet
  inf_le_left := meet_left
  inf_le_right := meet_right
  le_inf := fun _ _ _ => le_meet_of

instance : OrderBot L where
  bot := ⟨∅, Pay.hi, trivial⟩
  bot_le x := by
    refine ⟨Finset.empty_subset _, ?_⟩
    change rank x < ⊤ ∨ ple Pay.hi x.pay
    by_cases h : rank x = ⊤
    · right
      exact Or.inr (Or.inr (top_pay (h ▸ x.valid)).symm)
    · exact Or.inl (lt_of_le_of_ne le_top h)

theorem empty_eq_bot {x : L} (h : x.marks = ∅) : x = ⊥ := by
  apply extL h
  change x.pay = Pay.hi
  have hr : rank x = ⊤ := by simp [rank, h]
  exact top_pay (hr ▸ x.valid)

def e (n : ℕ) : L := ⟨{n}, Pay.lo, by simp [Valid]⟩

def atomElt (n : ℕ) (a : A n) : L := ⟨{n}, Pay.atom n a, by simp [Valid]⟩

instance : Nontrivial L := ⟨⟨e 0, e 1, by
  intro h
  have hh := congrArg L.marks h
  simp [e] at hh⟩⟩

def measureL (x : L) : ℕ := 3 * x.marks.card + height x.pay

theorem height_bound (p : Pay) : height p ≤ 2 := by cases p <;> simp [height]

theorem measure_lt {x y : L} (h : x < y) : measureL x < measureL y := by
  have hle := h.le
  have hs := hle.1
  by_cases he : x.marks = y.marks
  · have hr : rank x = rank y := congrArg Finset.min he
    have hp : ple x.pay y.pay := hle.2.resolve_left (by rw [hr]; exact lt_irrefl _)
    have hn : x.pay ≠ y.pay := fun h' => h.ne (extL he h')
    have ht := height_lt hp hn
    unfold measureL
    rw [he]
    omega
  · have hc : x.marks.card < y.marks.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, he⟩)
    have hb := height_bound x.pay
    unfold measureL
    omega

instance : WellFoundedLT L := ⟨Subrelation.wf (fun h => measure_lt h) (measure measureL).wf⟩

theorem sup_marks (x y : L) : (x ⊔ y).marks = x.marks ∪ y.marks := rfl

theorem sup_rank (x y : L) : rank (x ⊔ y) = min (rank x) (rank y) := join_rank x y

theorem sup_pay_of_lt {x y : L} (h : rank x < rank y) : (x ⊔ y).pay = x.pay := by
  classical
  change jpay x y = x.pay
  simp [jpay, h]

theorem e_le_of_mem {n : ℕ} {x : L} (h : n ∈ x.marks) : e n ≤ x := by
  refine ⟨?_, Or.inr (ple_lo _)⟩
  simpa [e] using h

theorem e_mem_of_mark {I : Order.Ideal L} {x : L} (hx : x ∈ I) {n : ℕ}
    (hn : n ∈ x.marks) : e n ∈ I := I.lower (e_le_of_mem hn) hx

theorem cover (I : Order.Ideal L) (s : Finset ℕ) (h : ∀ n ∈ s, e n ∈ I) :
    ∃ y ∈ I, s ⊆ y.marks := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, I.bot_mem, by simp⟩
  | @insert n s hn ih =>
    obtain ⟨y, hy, hs⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    refine ⟨y ⊔ e n, Order.Ideal.sup_mem hy (h n (Finset.mem_insert_self n s)), ?_⟩
    intro k hk
    rw [sup_marks]
    simp only [e, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hk ⊢
    exact hk.elim Or.inr (fun hk' => Or.inl (hs hk'))

def extend (I : Order.Ideal L) (n : ℕ) : Order.Ideal L := I ⊔ Order.Ideal.principal (e n)

theorem extend_mem {I : Order.Ideal L} {n : ℕ} {x : L} (h : x ∈ extend I n) :
    ∃ y ∈ I, x ≤ y ⊔ e n := by
  rcases Order.Ideal.mem_sup.mp h with ⟨y, hy, z, hz, hx⟩
  exact ⟨y, hy, hx.trans (sup_le_sup le_rfl (Order.Ideal.mem_principal.mp hz))⟩

theorem marks_extend {I : Order.Ideal L} {n : ℕ} {x : L} (hx : x ∈ extend I n)
    {k : ℕ} (hk : k ∈ x.marks) : e k ∈ I ∨ k = n := by
  obtain ⟨y, hy, hxy⟩ := extend_mem hx
  have hm := hxy.1 hk
  rw [sup_marks] at hm
  simp only [e, Finset.mem_union, Finset.mem_singleton] at hm
  exact hm.imp (fun hh => e_mem_of_mark hy hh) id

theorem extend_strict {I : Order.Ideal L} {n : ℕ} (h : e n ∉ I) : I < extend I n :=
  Order.Ideal.lt_sup_principal_of_notMem h

theorem no_empty_irred (I : Order.Ideal L) (hI : InfIrred I) : ∃ n, e n ∈ I := by
  classical
  by_contra h
  push_neg at h
  have heq : extend I 0 ⊓ extend I 1 = I := by
    apply le_antisymm
    · intro x hx
      rcases Order.Ideal.mem_inf.mp hx with ⟨ha, hb⟩
      have hs : x.marks = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        have h0 := (marks_extend ha hk).resolve_left (h k)
        have h1 := (marks_extend hb hk).resolve_left (h k)
        omega
      rw [empty_eq_bot hs]
      exact I.bot_mem
    · exact le_inf le_sup_left le_sup_left
  rcases hI.2 heq with he | he
  · exact (ne_of_gt (extend_strict (h 0))) he
  · exact (ne_of_gt (extend_strict (h 1))) he

theorem not_two_missing (I : Order.Ideal L) (hI : InfIrred I) {t a b : ℕ}
    (ht : e t ∈ I) (hta : t < a) (htb : t < b) (hab : a ≠ b)
    (ha : e a ∉ I) (hb : e b ∉ I) : False := by
  classical
  have heq : extend I a ⊓ extend I b = I := by
    apply le_antisymm
    · intro x hx
      rcases Order.Ideal.mem_inf.mp hx with ⟨hxa, hxb⟩
      have hs : ∀ k ∈ x.marks, e k ∈ I := by
        intro k hk
        rcases marks_extend hxa hk with hi | hk'
        · exact hi
        · rcases marks_extend hxb hk with hi | hk''
          · exact hi
          · exact (hab (hk'.symm.trans hk'')).elim
      obtain ⟨u, hu, hxu⟩ := cover I x.marks hs
      obtain ⟨y, hy, hxy⟩ := extend_mem hxa
      let z := (y ⊔ u) ⊔ e t
      have hz : z ∈ I := Order.Ideal.sup_mem (Order.Ideal.sup_mem hy hu) ht
      have hyz : y ≤ z := le_trans le_sup_left le_sup_left
      have huz : u ≤ z := le_trans le_sup_right le_sup_left
      have hxe : x ≤ z ⊔ e a := hxy.trans (sup_le_sup hyz le_rfl)
      have hzt : rank z ≤ (t : WithTop ℕ) := by
        have h := rank_mono (show e t ≤ z from le_sup_right)
        simpa [e, rank] using h
      have hza : rank z < rank (e a) := by
        have h : (t : WithTop ℕ) < (a : WithTop ℕ) := by exact_mod_cast hta
        exact lt_of_le_of_lt hzt (by simpa [e, rank] using h)
      have hr : rank (z ⊔ e a) = rank z := by rw [sup_rank, min_eq_left hza.le]
      have hp : (z ⊔ e a).pay = z.pay := sup_pay_of_lt hza
      apply I.lower ?_ hz
      refine ⟨hxu.trans huz.1, ?_⟩
      have h := hxe.2
      rwa [hr, hp] at h
    · exact le_inf le_sup_left le_sup_left
  rcases hI.2 heq with h | h
  · exact (ne_of_gt (extend_strict ha)) h
  · exact (ne_of_gt (extend_strict hb)) h

theorem bounded_missing (I : Order.Ideal L) (hI : InfIrred I) :
    ∃ t N : ℕ, e t ∈ I ∧ t ≤ N ∧ ∀ n > N, e n ∈ I := by
  classical
  obtain ⟨t, ht⟩ := no_empty_irred I hI
  by_cases h : ∃ a : ℕ, t < a ∧ e a ∉ I
  · obtain ⟨a, hta, ha⟩ := h
    refine ⟨t, a, ht, hta.le, ?_⟩
    intro n hn
    by_contra hb
    exact not_two_missing I hI ht hta (hta.trans hn) (ne_of_lt hn) ha hb
  · refine ⟨t, t, ht, le_rfl, ?_⟩
    intro n hn
    by_contra hb
    exact h ⟨n, hn, hb⟩

theorem high_mem (I : Order.Ideal L) {t N : ℕ} (ht : e t ∈ I) (htN : t ≤ N)
    (hN : ∀ n > N, e n ∈ I) (x : L) (hx : (N : WithTop ℕ) < rank x) : x ∈ I := by
  have hs : ∀ k ∈ x.marks, e k ∈ I := by
    intro k hk
    apply hN
    have hh : (N : WithTop ℕ) < (k : WithTop ℕ) := lt_of_lt_of_le hx (Finset.min_le hk)
    exact_mod_cast hh
  obtain ⟨y, hy, hxy⟩ := cover I x.marks hs
  let z := y ⊔ e t
  have hz : z ∈ I := Order.Ideal.sup_mem hy ht
  have hzt : rank z ≤ (t : WithTop ℕ) := by
    have h := rank_mono (show e t ≤ z from le_sup_right)
    simpa [e, rank] using h
  have htn : (t : WithTop ℕ) ≤ (N : WithTop ℕ) := by exact_mod_cast htN
  exact I.lower ⟨hxy.trans (show y ≤ z from le_sup_left).1,
    Or.inl (lt_of_le_of_lt (hzt.trans htn) hx)⟩ hz

-- The coding and diagonal argument do not require cardinal arithmetic.
def step (n : ℕ) : A n ↪ A (n+1) where
  toFun a := ({Sum.inr a} : Set ((ℕ ⊕ ℕ) ⊕ A n))
  inj' := by
    intro a b h
    change ({Sum.inr a} : Set ((ℕ ⊕ ℕ) ⊕ A n)) = {Sum.inr b} at h
    have hm : Sum.inr a ∈ ({Sum.inr b} : Set ((ℕ ⊕ ℕ) ⊕ A n)) := by
      rw [← h]
      simp
    simpa using hm

theorem levelEmb (i j : ℕ) (h : i ≤ j) : Nonempty (A i ↪ A j) := by
  induction j generalizing i with
  | zero =>
    have he : i = 0 := by omega
    subst i
    exact ⟨Function.Embedding.refl _⟩
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      exact ⟨Function.Embedding.refl _⟩
    · obtain ⟨f⟩ := ih i (by omega)
      exact ⟨f.trans (step j)⟩

def up (i j : ℕ) (h : i ≤ j) : A i ↪ A j := Classical.choice (levelEmb i j h)

def tag : Pay → ℕ
  | .lo => 0
  | .atom _ _ => 1
  | .hi => 2

def code (N : ℕ) (x : L) : A (N+1) :=
  fun z => match z with
    | Sum.inl (Sum.inl k) => k ∈ x.marks
    | Sum.inl (Sum.inr k) => k = tag x.pay
    | Sum.inr u => match x.pay with
      | .lo => False
      | .hi => False
      | .atom i a => ∃ h : i ≤ N, u = up i N h a

theorem code_atom_mem {N i : ℕ} {x : L} {a : A i} (h : x.pay = Pay.atom i a) (u : A N) :
    Sum.inr u ∈ (@id (Set ((ℕ ⊕ ℕ) ⊕ A N)) (code N x)) ↔ ∃ h' : i ≤ N, u = up i N h' a := by
  change (match x.pay with
    | .lo => False
    | .hi => False
    | .atom j b => ∃ h' : j ≤ N, u = up j N h' b) ↔ _
  rw [h]

theorem code_inj {N : ℕ} {x y : L} (hx : rank x ≤ (N : WithTop ℕ))
    (h : code N x = code N y) : x = y := by
  have hm : x.marks = y.marks := by
    ext k
    have hk := congrArg (fun s : A (N+1) => (Sum.inl (Sum.inl k) : (ℕ ⊕ ℕ) ⊕ A N) ∈ (@id (Set ((ℕ ⊕ ℕ) ⊕ A N)) s)) h
    exact Iff.of_eq hk
  have ht : tag x.pay = tag y.pay := by
    have hh : (Sum.inl (Sum.inr (tag x.pay)) : (ℕ ⊕ ℕ) ⊕ A N) ∈ (@id (Set ((ℕ ⊕ ℕ) ⊕ A N)) (code N x)) := rfl
    rw [h] at hh
    exact hh
  apply extL hm
  cases ex : x.pay <;> cases ey : y.pay <;> simp [ex, ey, tag] at ht
  all_goals try rfl
  case atom.atom i a j b =>
    have hvx : rank x = (i : WithTop ℕ) := by simpa [Valid, ex] using x.valid
    have hvy : rank y = (j : WithTop ℕ) := by simpa [Valid, ey] using y.valid
    have hr : rank x = rank y := congrArg Finset.min hm
    have hij : (i : WithTop ℕ) = (j : WithTop ℕ) := hvx.symm.trans (hr.trans hvy)
    have hij' : i = j := by exact_mod_cast hij
    subst j
    have hiN : i ≤ N := by rw [hvx] at hx; exact_mod_cast hx
    have hh := (code_atom_mem (N := N) ex (up i N hiN a)).mpr ⟨hiN, rfl⟩
    rw [h] at hh
    obtain ⟨hjN, hab⟩ := (code_atom_mem ey _).mp hh
    have he : a = b := (up i N hiN).injective hab
    subst b
    rfl

theorem noSetInjection {α : Type} (f : Set α → α) (hf : Function.Injective f) : False := by
  classical
  let D : Set α := {a | ∃ s : Set α, f s = a ∧ a ∉ s}
  by_cases h : f D ∈ D
  · have h' := h
    rcases h' with ⟨s, hs, hns⟩
    have he : s = D := hf hs
    subst he
    exact hns h
  · exact h ⟨D, rfl, h⟩

def inLevel (N : ℕ) (s : Set (A (N+1))) : A (N+2) :=
  (Sum.inr : A (N+1) → (ℕ ⊕ ℕ) ⊕ A (N+1)) '' s

theorem inLevel_inj (N : ℕ) : Function.Injective (inLevel N) := by
  intro s t h
  ext a
  have hh := congrArg (fun u : A (N+2) => (Sum.inr a : (ℕ ⊕ ℕ) ⊕ A (N+1)) ∈ (@id (Set ((ℕ ⊕ ℕ) ⊕ A (N+1))) u)) h
  simpa [inLevel] using Iff.of_eq hh

set_option maxHeartbeats 2000000 in
theorem too_large (I : Order.Ideal L) (hI : InfIrred I) :
    ¬ Cardinal.mk (I : Set L) ≤ Cardinal.mk ((I : Set L)ᶜ : Set L) := by
  classical
  intro hc
  obtain ⟨g⟩ := (Cardinal.le_def _ _).mp hc
  obtain ⟨t, N, ht, htN, hN⟩ := bounded_missing I hI
  have hbound (x : L) (hx : x ∉ I) : rank x ≤ (N : WithTop ℕ) :=
    le_of_not_gt (fun hh => hx (high_mem I ht htN hN x hh))
  let v (s : Set (A (N+1))) : (I : Set L) :=
    ⟨atomElt (N+2) (inLevel N s), high_mem I ht htN hN _ (by simp only [rank, atomElt, Finset.min_singleton]; exact WithTop.coe_lt_coe.mpr (by simp))⟩
  let f (s : Set (A (N+1))) : A (N+1) := code N (g (v s)).val
  apply noSetInjection f
  intro s s' h
  have hxy : (g (v s)).val = (g (v s')).val := code_inj (hbound _ (g (v s)).property) h
  have hv : v s = v s' := g.injective (Subtype.ext hxy)
  have hp := congrArg (fun x : (I : Set L) => x.val.pay) hv
  have ha : inLevel N s = inLevel N s' := by
    simpa [v, atomElt] using hp
  exact inLevel_inj N ha

end NB40

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473997.main) := by
  intro h
  obtain ⟨I, hI, hc⟩ := h NB40.L
  exact NB40.too_large I hI hc

end
