import OMAStatements.S_oeis_a225553

-- Proof of OEIS A225553: for n > 10, a n = (n + 2) / 2.
-- Credit: @JMS1717

namespace OMA.S_oeis_a225553

section Helpers

lemma win_mono {n k1 k2 : ℕ} {wk q bk : ℤ × ℤ} (h : k1 ≤ k2) :
    Win n k1 wk q bk → Win n k2 wk q bk := by
  induction k1 generalizing k2 wk q bk with
  | zero => intro hw; exact False.elim hw
  | succ k ih =>
    cases k2 with
    | zero => omega
    | succ k2' =>
      intro ⟨wk', q', hm, hns, hrep⟩
      refine ⟨wk', q', hm, hns, fun b hb => ?_⟩
      obtain ⟨hne, hw⟩ := hrep b hb
      exact ⟨hne, ih (by omega) hw⟩

lemma slide_mono {blk1 blk2 : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (h : ∀ p, blk2 p → blk1 p) (hs : Slide blk1 q s) : Slide blk2 q s := by
  rcases hs with ⟨d, hd, k, hk, heq, hblk⟩
  exact ⟨d, hd, k, hk, heq, fun j hj1 hj2 hb => hblk j hj1 hj2 (h _ hb)⟩

lemma reach_mono {blk1 blk2 : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (h : ∀ p, blk2 p → blk1 p) (hr : Reach blk1 q s) : Reach blk2 q s := by
  rcases hr with hs | hj
  · exact Or.inl (slide_mono h hs)
  · exact Or.inr hj

lemma kadj_symm {a b : ℤ × ℤ} (h : KAdj a b) : KAdj b a := by
  rcases h with ⟨hne, hx, hy⟩
  rw [abs_le] at hx hy
  exact ⟨hne.symm, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

lemma slide_step1 {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (hne : q ≠ s) (hx : |s.1 - q.1| ≤ 1) (hy : |s.2 - q.2| ≤ 1) : Slide blk q s := by
  rw [abs_le] at hx hy
  refine ⟨(s.1 - q.1, s.2 - q.2), ?_, 1, le_rfl, ?_, ?_⟩
  · simp only [dirs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    have : q.1 ≠ s.1 ∨ q.2 ≠ s.2 := by
      by_contra hc
      have h1 : q.1 = s.1 := by by_contra h'; exact hc (Or.inl h')
      have h2 : q.2 = s.2 := by by_contra h'; exact hc (Or.inr h')
      exact hne (Prod.ext h1 h2)
    omega
  · ext <;> simp
  · intro j hj1 hj2; omega

lemma slide_step2 {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (dx dy : ℤ) (hd : (dx, dy) ∈ dirs)
    (hx : s.1 = q.1 + 2 * dx) (hy : s.2 = q.2 + 2 * dy)
    (hmid : ¬ blk (q.1 + dx, q.2 + dy)) : Slide blk q s := by
  refine ⟨(dx, dy), hd, 2, by omega, ?_, ?_⟩
  · ext <;> simp [hx, hy]
  · intro j hj1 hj2
    have hj : j = 1 := by omega
    subst hj
    simpa using hmid

lemma slide_vert {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (hx : s.1 = q.1) (hne : s.2 ≠ q.2)
    (hblk : ∀ y : ℤ, min q.2 s.2 < y → y < max q.2 s.2 → ¬ blk (q.1, y)) :
    Slide blk q s := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨(0, -1), by simp [dirs], (q.2 - s.2).toNat, by omega, ?_, ?_⟩
    · ext <;> simp <;> omega
    · intro j hj1 hj2
      have := hblk (q.2 - j) (by omega) (by omega)
      simpa [sub_eq_add_neg] using this
  · refine ⟨(0, 1), by simp [dirs], (s.2 - q.2).toNat, by omega, ?_, ?_⟩
    · ext <;> simp <;> omega
    · intro j hj1 hj2
      have := hblk (q.2 + j) (by omega) (by omega)
      simpa using this

lemma slide_horiz {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (hy : s.2 = q.2) (hne : s.1 ≠ q.1)
    (hblk : ∀ x : ℤ, min q.1 s.1 < x → x < max q.1 s.1 → ¬ blk (x, q.2)) :
    Slide blk q s := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨(-1, 0), by simp [dirs], (q.1 - s.1).toNat, by omega, ?_, ?_⟩
    · ext <;> simp <;> omega
    · intro j hj1 hj2
      have := hblk (q.1 - j) (by omega) (by omega)
      simpa [sub_eq_add_neg] using this
  · refine ⟨(1, 0), by simp [dirs], (s.1 - q.1).toNat, by omega, ?_, ?_⟩
    · ext <;> simp <;> omega
    · intro j hj1 hj2
      have := hblk (q.1 + j) (by omega) (by omega)
      simpa using this

lemma slide_diag {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (hdiff : s.1 - s.2 = q.1 - q.2) (hne : s.1 ≠ q.1)
    (hblk : ∀ x : ℤ, min q.1 s.1 < x → x < max q.1 s.1 → ¬ blk (x, x - (q.1 - q.2))) :
    Slide blk q s := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨(-1, -1), by simp [dirs], (q.1 - s.1).toNat, by omega, ?_, ?_⟩
    · ext <;> simp <;> omega
    · intro j hj1 hj2
      have := hblk (q.1 - j) (by omega) (by omega)
      have heq : (q.1 + (j : ℤ) * (-1), q.2 + (j : ℤ) * (-1)) = (q.1 - j, q.1 - j - (q.1 - q.2)) := by
        ext <;> omega
      rw [heq]; exact this
  · refine ⟨(1, 1), by simp [dirs], (s.1 - q.1).toNat, by omega, ?_, ?_⟩
    · ext <;> simp <;> omega
    · intro j hj1 hj2
      have := hblk (q.1 + j) (by omega) (by omega)
      have heq : (q.1 + (j : ℤ) * 1, q.2 + (j : ℤ) * 1) = (q.1 + j, q.1 + j - (q.1 - q.2)) := by
        ext <;> omega
      rw [heq]; exact this

lemma slide_anti {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (hsum : s.1 + s.2 = q.1 + q.2) (hne : s.1 ≠ q.1)
    (hblk : ∀ x : ℤ, min q.1 s.1 < x → x < max q.1 s.1 → ¬ blk (x, q.1 + q.2 - x)) :
    Slide blk q s := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨(-1, 1), by simp [dirs], (q.1 - s.1).toNat, by omega, ?_, ?_⟩
    · ext <;> simp <;> omega
    · intro j hj1 hj2
      have := hblk (q.1 - j) (by omega) (by omega)
      have heq : (q.1 + (j : ℤ) * (-1), q.2 + (j : ℤ) * 1) = (q.1 - j, q.1 + q.2 - (q.1 - j)) := by
        ext <;> omega
      rw [heq]; exact this
  · refine ⟨(1, -1), by simp [dirs], (s.1 - q.1).toNat, by omega, ?_, ?_⟩
    · ext <;> simp <;> omega
    · intro j hj1 hj2
      have := hblk (q.1 + j) (by omega) (by omega)
      have heq : (q.1 + (j : ℤ) * 1, q.2 + (j : ℤ) * (-1)) = (q.1 + j, q.1 + q.2 - (q.1 + j)) := by
        ext <;> omega
      rw [heq]; exact this

lemma slide_cases {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (hs : Slide blk q s) :
    s ≠ q ∧ (s.1 = q.1 ∨ s.2 = q.2 ∨ s.1 - s.2 = q.1 - q.2 ∨ s.1 + s.2 = q.1 + q.2) := by
  rcases hs with ⟨d, hd, k, hk, heq, _⟩
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (have h1 : s.1 = q.1 + k * _ := congrArg Prod.fst heq
     have h2 : s.2 = q.2 + k * _ := congrArg Prod.snd heq
     refine ⟨?_, ?_⟩
     · intro h; rw [h] at h1 h2; omega
     · omega)

lemma reach_cases {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (hr : Reach blk q s) :
    s ≠ q ∧ (s.1 = q.1 ∨ s.2 = q.2 ∨ s.1 - s.2 = q.1 - q.2 ∨ s.1 + s.2 = q.1 + q.2 ∨ Jump q s) := by
  rcases hr with hs | hj
  · obtain ⟨hne, hc⟩ := slide_cases hs
    exact ⟨hne, by tauto⟩
  · refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inr hj)))⟩
    intro h; subst h; simp [Jump] at hj

lemma reach_unblockable {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ}
    (h1 : |s.2 - q.2| = 1) (h2 : |s.1 - q.1| ≤ 2) : Reach blk q s := by
  by_cases hx : |s.1 - q.1| ≤ 1
  · exact Or.inl (slide_step1 (by intro h; rw [h] at h1; simp at h1) hx (by omega))
  · exact Or.inr (Or.inr ⟨by omega, h1⟩)

end Helpers

section Symmetries

structure BoardIso (n : ℕ) where
  f : ℤ × ℤ → ℤ × ℤ
  invol : ∀ s, f (f s) = s
  onBoard : ∀ s, OnBoard n s → OnBoard n (f s)
  kadj : ∀ a b, KAdj a b → KAdj (f a) (f b)
  slide : ∀ blk q s, Slide blk q s → Slide (fun p => blk (f p)) (f q) (f s)
  jump : ∀ q s, Jump q s → Jump (f q) (f s)

namespace BoardIso

lemma inj {n : ℕ} (I : BoardIso n) {a b : ℤ × ℤ} (h : I.f a = I.f b) : a = b := by
  have := congrArg I.f h
  simpa [I.invol] using this

lemma ne_iff {n : ℕ} (I : BoardIso n) {a b : ℤ × ℤ} : I.f a ≠ I.f b ↔ a ≠ b :=
  ⟨fun h hab => h (congrArg I.f hab), fun h hab => h (I.inj hab)⟩

lemma kadj_iff {n : ℕ} (I : BoardIso n) {a b : ℤ × ℤ} : KAdj (I.f a) (I.f b) ↔ KAdj a b :=
  ⟨fun h => by simpa [I.invol] using I.kadj _ _ h, I.kadj a b⟩

lemma reach_iff {n : ℕ} (I : BoardIso n) (blk : ℤ × ℤ → Prop) {q s : ℤ × ℤ} :
    Reach (fun p => blk (I.f p)) (I.f q) (I.f s) ↔ Reach blk q s := by
  constructor
  · rintro (hs | hj)
    · have hs' := I.slide _ _ _ hs
      simp only [I.invol] at hs'
      exact Or.inl hs'
    · have hj' := I.jump _ _ hj
      simp only [I.invol] at hj'
      exact Or.inr hj'
  · rintro (hs | hj)
    · exact Or.inl (I.slide blk q s hs)
    · exact Or.inr (I.jump q s hj)

lemma attacked_iff {n : ℕ} (I : BoardIso n) {wk q b : ℤ × ℤ} :
    Attacked (I.f wk) (I.f q) (I.f b) ↔ Attacked wk q b := by
  unfold Attacked
  have heq : (fun p => p = I.f wk) = (fun p => I.f p = wk) := by
    funext p; exact propext ⟨fun h => by rw [h, I.invol], fun h => by rw [← h, I.invol]⟩
  rw [heq]
  exact I.reach_iff (fun s => s = wk)

lemma bmove_iff {n : ℕ} (I : BoardIso n) {wk q bk b : ℤ × ℤ} :
    BMove n (I.f wk) (I.f q) (I.f bk) (I.f b) ↔ BMove n wk q bk b := by
  unfold BMove
  have hob : OnBoard n (I.f b) ↔ OnBoard n b :=
    ⟨fun h => by simpa [I.invol] using I.onBoard _ h, I.onBoard b⟩
  rw [hob, I.kadj_iff, I.ne_iff, I.kadj_iff, I.attacked_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5 | h5⟩
    · exact ⟨h1, h2, h3, h4, Or.inl (I.inj h5)⟩
    · exact ⟨h1, h2, h3, h4, Or.inr h5⟩
  · rintro ⟨h1, h2, h3, h4, h5 | h5⟩
    · exact ⟨h1, h2, h3, h4, Or.inl (congrArg I.f h5)⟩
    · exact ⟨h1, h2, h3, h4, Or.inr h5⟩

lemma wmove_iff {n : ℕ} (I : BoardIso n) {wk q bk wk' q' : ℤ × ℤ} :
    WMove n (I.f wk) (I.f q) (I.f bk) (I.f wk') (I.f q') ↔ WMove n wk q bk wk' q' := by
  unfold WMove
  have hobw : OnBoard n (I.f wk') ↔ OnBoard n wk' :=
    ⟨fun h => by simpa [I.invol] using I.onBoard _ h, I.onBoard wk'⟩
  have hobq : OnBoard n (I.f q') ↔ OnBoard n q' :=
    ⟨fun h => by simpa [I.invol] using I.onBoard _ h, I.onBoard q'⟩
  have hblk : (fun s => s = I.f wk ∨ s = I.f bk) = (fun s => I.f s = wk ∨ I.f s = bk) := by
    funext s; exact propext ⟨by rintro (rfl | rfl) <;> simp [I.invol], by rintro (h | h) <;> rw [← h, I.invol] <;> simp⟩
  have hr : Reach (fun s => I.f s = wk ∨ I.f s = bk) (I.f q) (I.f q') ↔ Reach (fun s => s = wk ∨ s = bk) q q' :=
    I.reach_iff (fun s => s = wk ∨ s = bk)
  rw [hobw, hobq, I.kadj_iff, I.ne_iff, I.ne_iff, I.ne_iff, I.ne_iff, I.kadj_iff, hblk, hr]
  constructor
  · rintro (⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨I.inj h1, h2, h3, h4, h5, h6⟩
    · exact Or.inr ⟨I.inj h1, h2, h3, h4, h5⟩
  · rintro (⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨congrArg I.f h1, h2, h3, h4, h5, h6⟩
    · exact Or.inr ⟨congrArg I.f h1, h2, h3, h4, h5⟩

lemma win {n : ℕ} (I : BoardIso n) : ∀ {k : ℕ} {wk q bk : ℤ × ℤ},
    Win n k wk q bk → Win n k (I.f wk) (I.f q) (I.f bk)
  | 0, _, _, _, h => False.elim h
  | k + 1, wk, q, bk, ⟨wk', q', hm, hns, hrep⟩ => by
    refine ⟨I.f wk', I.f q', I.wmove_iff.mpr hm, ?_, ?_⟩
    · rcases hns with ha | ⟨b, hb⟩
      · exact Or.inl (I.attacked_iff.mpr ha)
      · exact Or.inr ⟨I.f b, I.bmove_iff.mpr hb⟩
    · intro b hb
      have hb' : BMove n wk' q' bk (I.f b) := by
        rw [← I.bmove_iff, I.invol]; exact hb
      obtain ⟨hne, hw⟩ := hrep (I.f b) hb'
      refine ⟨fun heq => hne (by rw [heq, I.invol]), ?_⟩
      simpa [I.invol] using I.win hw

lemma start {n : ℕ} (I : BoardIso n) {wk q bk : ℤ × ℤ} (hs : Start n wk q bk) :
    Start n (I.f wk) (I.f q) (I.f bk) := by
  rcases hs with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨I.onBoard _ h1, I.onBoard _ h2, I.onBoard _ h3,
    I.ne_iff.mpr h4, I.ne_iff.mpr h5, I.ne_iff.mpr h6,
    mt I.kadj_iff.mp h7, mt I.attacked_iff.mp h8⟩

end BoardIso

def isoFlipX (n : ℕ) : BoardIso n where
  f s := ((n : ℤ) - 1 - s.1, s.2)
  invol s := by ext <;> simp <;> omega
  onBoard s h := by unfold OnBoard at *; omega
  kadj a b h := by
    rcases h with ⟨hne, hx, hy⟩
    rw [abs_le] at hx hy
    refine ⟨fun heq => hne (by ext <;> simp_all <;> omega), ?_, ?_⟩
    · simp only [abs_le]; omega
    · simp only [abs_le]; omega
  slide blk q s h := by
    rcases h with ⟨d, hd, k, hk, heq, hblk⟩
    refine ⟨(-d.1, d.2), ?_, k, hk, ?_, ?_⟩
    · simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      ext <;> simp at h1 h2 ⊢ <;> omega
    · intro j hj1 hj2
      have := hblk j hj1 hj2
      convert this using 2
      ext <;> simp <;> omega
  jump q s h := by
    unfold Jump at *
    have h1 : |((n : ℤ) - 1 - s.1) - ((n : ℤ) - 1 - q.1)| = |s.1 - q.1| := by
      rw [show ((n : ℤ) - 1 - s.1) - ((n : ℤ) - 1 - q.1) = -(s.1 - q.1) by ring, abs_neg]
    simp only [h1]
    exact h

def isoFlipY (n : ℕ) : BoardIso n where
  f s := (s.1, (n : ℤ) - 1 - s.2)
  invol s := by ext <;> simp <;> omega
  onBoard s h := by unfold OnBoard at *; omega
  kadj a b h := by
    rcases h with ⟨hne, hx, hy⟩
    rw [abs_le] at hx hy
    refine ⟨fun heq => hne (by ext <;> simp_all <;> omega), ?_, ?_⟩
    · simp only [abs_le]; omega
    · simp only [abs_le]; omega
  slide blk q s h := by
    rcases h with ⟨d, hd, k, hk, heq, hblk⟩
    refine ⟨(d.1, -d.2), ?_, k, hk, ?_, ?_⟩
    · simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      ext <;> simp at h1 h2 ⊢ <;> omega
    · intro j hj1 hj2
      have := hblk j hj1 hj2
      convert this using 2
      ext <;> simp <;> omega
  jump q s h := by
    unfold Jump at *
    have h2 : |((n : ℤ) - 1 - s.2) - ((n : ℤ) - 1 - q.2)| = |s.2 - q.2| := by
      rw [show ((n : ℤ) - 1 - s.2) - ((n : ℤ) - 1 - q.2) = -(s.2 - q.2) by ring, abs_neg]
    simp only [h2]
    exact h

def isoSwap (n : ℕ) : BoardIso n where
  f s := (s.2, s.1)
  invol s := by ext <;> simp
  onBoard s h := by unfold OnBoard at *; omega
  kadj a b h := by
    rcases h with ⟨hne, hx, hy⟩
    exact ⟨fun heq => hne (by ext <;> simp_all), hy, hx⟩
  slide blk q s h := by
    rcases h with ⟨d, hd, k, hk, heq, hblk⟩
    refine ⟨(d.2, d.1), ?_, k, hk, ?_, ?_⟩
    · simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      ext <;> simp at h1 h2 ⊢ <;> omega
    · intro j hj1 hj2
      have := hblk j hj1 hj2
      convert this using 2
  jump q s h := by unfold Jump at *; simp; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [right; left] <;> exact ⟨h2, h1⟩

lemma wlog_octant {n k : ℕ}
    (H : ∀ wk q bk, Start n wk q bk → 0 ≤ bk.2 → bk.2 ≤ bk.1 → 2 * bk.1 ≤ (n : ℤ) - 1 → Win n k wk q bk) :
    ∀ wk q bk, Start n wk q bk → Win n k wk q bk := by
  have Hquad : ∀ wk q bk, Start n wk q bk → 2 * bk.1 ≤ (n : ℤ) - 1 → 2 * bk.2 ≤ (n : ℤ) - 1 → Win n k wk q bk := by
    intro wk q bk hs hx hy
    by_cases hle : bk.2 ≤ bk.1
    · exact H wk q bk hs hs.2.2.1.2.2.1 hle hx
    · have hw := H ((isoSwap n).f wk) ((isoSwap n).f q) ((isoSwap n).f bk) ((isoSwap n).start hs)
        hs.2.2.1.1 (by simp [isoSwap]; omega) (by simp [isoSwap]; omega)
      simpa [(isoSwap n).invol] using (isoSwap n).win hw
  have Hleft : ∀ wk q bk, Start n wk q bk → 2 * bk.1 ≤ (n : ℤ) - 1 → Win n k wk q bk := by
    intro wk q bk hs hx
    by_cases hy : 2 * bk.2 ≤ (n : ℤ) - 1
    · exact Hquad wk q bk hs hx hy
    · have hw := Hquad ((isoFlipY n).f wk) ((isoFlipY n).f q) ((isoFlipY n).f bk)
        ((isoFlipY n).start hs) (by simp [isoFlipY]; omega) (by simp [isoFlipY]; omega)
      simpa [(isoFlipY n).invol] using (isoFlipY n).win hw
  intro wk q bk hs
  by_cases hx : 2 * bk.1 ≤ (n : ℤ) - 1
  · exact Hleft wk q bk hs hx
  · have hw := Hleft ((isoFlipX n).f wk) ((isoFlipX n).f q) ((isoFlipX n).f bk)
      ((isoFlipX n).start hs) (by simp [isoFlipX]; omega)
    simpa [(isoFlipX n).invol] using (isoFlipX n).win hw

end Symmetries

section Chase

lemma forcing_down_check {wk q bk : ℤ × ℤ}
    (hnk : ¬ KAdj wk bk) (hqy : q.2 = bk.2 + 2) (hqx : |q.1 - bk.1| ≤ 1) :
    Attacked wk q bk := by
  rw [abs_le] at hqx
  by_cases h : q.1 = bk.1
  · refine Or.inl (slide_step2 0 (-1) (by simp [dirs]) (by omega) (by omega) ?_)
    intro hwk
    apply hnk
    have hw1 : wk.1 = q.1 := by have := congrArg Prod.fst hwk; simp at this; omega
    have hw2 : wk.2 = q.2 - 1 := by have := congrArg Prod.snd hwk; simp at this; omega
    exact ⟨fun heq => by rw [heq] at hw2; omega, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
  · refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega
    · rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)]; omega

lemma forcing_down_bmove {n : ℕ} {wk q bk b : ℤ × ℤ}
    (hnk : ¬ KAdj wk bk) (hqy : q.2 = bk.2 + 2) (hqx : |q.1 - bk.1| ≤ 1)
    (hb : BMove n wk q bk b) :
    b ≠ q ∧ b.2 = bk.2 - 1 := by
  rw [abs_le] at hqx
  rcases hb with ⟨_, hkad, _, _, hcap | hnatt⟩
  · exfalso; rcases hkad with ⟨_, _, hky⟩; rw [hcap, abs_le] at hky; omega
  · rcases hkad with ⟨hkne, hkx, hky⟩
    rw [abs_le] at hkx hky
    refine ⟨by intro heq; rw [heq] at hky; omega, ?_⟩
    by_contra hne
    apply hnatt
    have hby : b.2 = bk.2 + 1 ∨ b.2 = bk.2 := by omega
    rcases hby with h1 | h0
    · exact reach_unblockable (by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega)
        (abs_le.mpr ⟨by omega, by omega⟩)
    · have hbx : b.1 = bk.1 - 1 ∨ b.1 = bk.1 + 1 := by
        by_contra hc
        have : b = bk := Prod.ext (by omega) h0
        exact hkne this.symm
      by_cases hd : b.1 - q.1 = 1 ∨ b.1 - q.1 = -1
      · exact Or.inr (Or.inl ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega,
          by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)]; omega⟩)
      · by_cases hd0 : b.1 = q.1
        · refine Or.inl (slide_step2 0 (-1) (by simp [dirs]) (by omega) (by omega) ?_)
          intro hwk; apply hnk
          have hw1 : wk.1 = q.1 := by have := congrArg Prod.fst hwk; simp at this; omega
          have hw2 : wk.2 = q.2 - 1 := by have := congrArg Prod.snd hwk; simp at this; omega
          exact ⟨fun heq => by rw [heq] at hw2; omega, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
        · have hd2 : b.1 - q.1 = 2 ∨ b.1 - q.1 = -2 := by omega
          rcases hd2 with hp | hm
          · refine Or.inl (slide_step2 1 (-1) (by simp [dirs]) (by omega) (by omega) ?_)
            intro hwk; apply hnk
            have hw1 : wk.1 = q.1 + 1 := by have := congrArg Prod.fst hwk; simp at this; omega
            have hw2 : wk.2 = q.2 - 1 := by have := congrArg Prod.snd hwk; simp at this; omega
            exact ⟨fun heq => by rw [heq] at hw2; omega, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
          · refine Or.inl (slide_step2 (-1) (-1) (by simp [dirs]) (by omega) (by omega) ?_)
            intro hwk; apply hnk
            have hw1 : wk.1 = q.1 - 1 := by have := congrArg Prod.fst hwk; simp at this; omega
            have hw2 : wk.2 = q.2 - 1 := by have := congrArg Prod.snd hwk; simp at this; omega
            exact ⟨fun heq => by rw [heq] at hw2; omega, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

lemma exists_forcing_down_next {n : ℕ} (hn : 2 ≤ n) {wk q bk b : ℤ × ℤ}
    (hoq : OnBoard n q) (hob : OnBoard n b)
    (hqy : q.2 = bk.2 + 2) (hqx : |q.1 - bk.1| ≤ 1)
    (hkad : KAdj bk b) (hby : b.2 = bk.2 - 1) :
    ∃ q', WMove n wk q b wk q' ∧ OnBoard n q' ∧ q'.2 = b.2 + 2 ∧ |q'.1 - b.1| ≤ 1 := by
  rw [abs_le] at hqx
  have hkx := hkad.2.1; rw [abs_le] at hkx
  have h2x : ∃ x1 x2 : ℤ, x1 ≠ x2 ∧
      (0 ≤ x1 ∧ x1 < n ∧ |x1 - b.1| ≤ 1 ∧ |x1 - q.1| ≤ 2) ∧
      (0 ≤ x2 ∧ x2 < n ∧ |x2 - b.1| ≤ 1 ∧ |x2 - q.1| ≤ 2) := by
    unfold OnBoard at hoq hob
    by_cases h0 : b.1 = 0
    · exact ⟨0, 1, by omega,
        ⟨by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩,
        ⟨by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩⟩
    · by_cases htop : b.1 = (n : ℤ) - 1
      · exact ⟨(n : ℤ) - 2, (n : ℤ) - 1, by omega,
          ⟨by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩,
          ⟨by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩⟩
      · by_cases hle : b.1 ≤ q.1
        · exact ⟨b.1, b.1 + 1, by omega,
            ⟨by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩,
            ⟨by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩⟩
        · exact ⟨b.1 - 1, b.1, by omega,
            ⟨by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩,
            ⟨by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩⟩
  rcases h2x with ⟨x1, x2, hne, ⟨h1a, h1b, h1c, h1d⟩, ⟨h2a, h2b, h2c, h2d⟩⟩
  have pick : ∃ x : ℤ, 0 ≤ x ∧ x < n ∧ |x - b.1| ≤ 1 ∧ |x - q.1| ≤ 2 ∧ (x, b.2 + 2) ≠ wk := by
    by_cases hw : (x1, b.2 + 2) = wk
    · exact ⟨x2, h2a, h2b, h2c, h2d, fun h => hne (by rw [← hw] at h; exact (Prod.mk.inj h).1.symm)⟩
    · exact ⟨x1, h1a, h1b, h1c, h1d, hw⟩
  rcases pick with ⟨x, hxa, hxb, hxc, hxd, hne_wk⟩
  have hoq' : OnBoard n (x, b.2 + 2) := by unfold OnBoard at hoq hob ⊢; omega
  refine ⟨(x, b.2 + 2), Or.inr ⟨rfl, hoq', hne_wk, ?_, ?_⟩, hoq', rfl, hxc⟩
  · intro heq; have := congrArg Prod.snd heq; simp at this
  · exact reach_unblockable (by simp; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega) (by simpa using hxd)

lemma win_chase_down {n : ℕ} (hn : 2 ≤ n) :
    ∀ (d : ℕ) (wk q q' bk : ℤ × ℤ),
      bk.2 = (d : ℤ) → ¬ KAdj wk bk →
      WMove n wk q bk wk q' → OnBoard n q' → q'.2 = bk.2 + 2 → |q'.1 - bk.1| ≤ 1 →
      Win n (d + 1) wk q bk
  | 0, wk, q, q', bk, hd, hnk, hm, _, hqy, hqx => by
    refine ⟨wk, q', hm, Or.inl (forcing_down_check hnk hqy hqx), fun b hb => ?_⟩
    obtain ⟨_, hby⟩ := forcing_down_bmove hnk hqy hqx hb
    have := hb.1.2.2.1
    omega
  | d + 1, wk, q, q', bk, hd, hnk, hm, hoq', hqy, hqx => by
    refine ⟨wk, q', hm, Or.inl (forcing_down_check hnk hqy hqx), fun b hb => ?_⟩
    obtain ⟨hne, hby⟩ := forcing_down_bmove hnk hqy hqx hb
    refine ⟨hne, ?_⟩
    obtain ⟨q'', hm'', hoq'', hqy'', hqx''⟩ :=
      exists_forcing_down_next hn hoq' hb.1 hqy hqx hb.2.1 hby
    exact win_chase_down hn d wk q' q'' b (by omega) (fun h => hb.2.2.2.1 (kadj_symm h)) hm'' hoq'' hqy'' hqx''

def CanForceDir (n : ℕ) (wk q bk : ℤ × ℤ) (dmax : ℕ) : Prop :=
  ∃ q', WMove n wk q bk wk q' ∧
    ((bk.2 ≤ (dmax : ℤ) ∧ q'.2 = bk.2 + 2 ∧ |q'.1 - bk.1| ≤ 1) ∨
     ((n : ℤ) - 1 - bk.2 ≤ (dmax : ℤ) ∧ q'.2 = bk.2 - 2 ∧ |q'.1 - bk.1| ≤ 1) ∨
     (bk.1 ≤ (dmax : ℤ) ∧ q'.1 = bk.1 + 2 ∧ |q'.2 - bk.2| ≤ 1) ∨
     ((n : ℤ) - 1 - bk.1 ≤ (dmax : ℤ) ∧ q'.1 = bk.1 - 2 ∧ |q'.2 - bk.2| ≤ 1))

lemma wmove_amazon_onBoard {n : ℕ} {wk q bk q' : ℤ × ℤ} (hm : WMove n wk q bk wk q') :
    OnBoard n q' := by
  rcases hm with ⟨_, _, hka, _, _, _⟩ | ⟨_, ho, _, _, _⟩
  · exact False.elim (hka.1 rfl)
  · exact ho

lemma win_of_can_force {n : ℕ} (hn : 2 ≤ n) {wk q bk : ℤ × ℤ} {dmax : ℕ}
    (hob : OnBoard n bk) (hnk : ¬ KAdj wk bk) (hf : CanForceDir n wk q bk dmax) :
    Win n (dmax + 1) wk q bk := by
  unfold OnBoard at hob
  rcases hf with ⟨q', hm, h1 | h2 | h3 | h4⟩
  · exact win_mono (by omega : bk.2.toNat + 1 ≤ dmax + 1)
      (win_chase_down hn bk.2.toNat wk q q' bk (by omega) hnk hm
        (wmove_amazon_onBoard hm) h1.2.1 h1.2.2)
  · let I := isoFlipY n
    have hm' : WMove n (I.f wk) (I.f q) (I.f bk) (I.f wk) (I.f q') := I.wmove_iff.mpr hm
    have hw := win_mono (by simp [I, isoFlipY]; omega : ((I.f bk).2).toNat + 1 ≤ dmax + 1)
      (win_chase_down hn ((I.f bk).2).toNat (I.f wk) (I.f q) (I.f q') (I.f bk)
        (by simp [I, isoFlipY]; omega)
        (mt I.kadj_iff.mp hnk) hm' (wmove_amazon_onBoard hm')
        (by simp [I, isoFlipY]; omega) (by simpa [I, isoFlipY] using h2.2.2))
    simpa [I.invol] using I.win hw
  · let I := isoSwap n
    have hm' : WMove n (I.f wk) (I.f q) (I.f bk) (I.f wk) (I.f q') := I.wmove_iff.mpr hm
    have hw := win_mono (by simp [I, isoSwap]; omega : ((I.f bk).2).toNat + 1 ≤ dmax + 1)
      (win_chase_down hn ((I.f bk).2).toNat (I.f wk) (I.f q) (I.f q') (I.f bk)
        (by simp [I, isoSwap]; omega)
        (mt I.kadj_iff.mp hnk) hm' (wmove_amazon_onBoard hm')
        (by simp [I, isoSwap]; omega) (by simpa [I, isoSwap] using h3.2.2))
    simpa [I.invol] using I.win hw
  · let I1 := isoSwap n
    let I2 := isoFlipY n
    have hm1 := I1.wmove_iff.mpr hm
    have hm2 := I2.wmove_iff.mpr hm1
    have hw := win_mono (by simp [I1, I2, isoSwap, isoFlipY]; omega : ((I2.f (I1.f bk)).2).toNat + 1 ≤ dmax + 1)
      (win_chase_down hn ((I2.f (I1.f bk)).2).toNat (I2.f (I1.f wk)) (I2.f (I1.f q)) (I2.f (I1.f q')) (I2.f (I1.f bk))
        (by simp [I1, I2, isoSwap, isoFlipY]; omega)
        (mt I2.kadj_iff.mp (mt I1.kadj_iff.mp hnk)) hm2 (wmove_amazon_onBoard hm2)
        (by simp [I1, I2, isoSwap, isoFlipY]; omega)
        (by simpa [I1, I2, isoSwap, isoFlipY] using h4.2.2))
    have hw1 := I2.win hw; simp only [I2.invol] at hw1
    simpa [I1.invol] using I1.win hw1

end Chase


section LowerBound

def DistEdge (n : ℕ) (s : ℤ × ℤ) (k : ℕ) : Prop :=
  (k : ℤ) ≤ s.1 ∧ s.1 + (k : ℤ) < (n : ℤ) ∧ (k : ℤ) ≤ s.2 ∧ s.2 + (k : ℤ) < (n : ℤ)

lemma distEdge_onBoard {n k : ℕ} {s : ℤ × ℤ} (h : DistEdge n s k) : OnBoard n s := by
  unfold DistEdge OnBoard at *; omega

lemma distEdge_step {n k : ℕ} {bk b : ℤ × ℤ}
    (hd : DistEdge n bk (k + 1)) (hk : KAdj bk b) : OnBoard n b ∧ DistEdge n b k := by
  unfold DistEdge OnBoard at *
  have hx := hk.2.1; have hy := hk.2.2
  rw [abs_le] at hx hy
  omega

def NoAtt (q s : ℤ × ℤ) : Prop :=
  s.1 ≠ q.1 ∧ s.2 ≠ q.2 ∧ s.1 - s.2 ≠ q.1 - q.2 ∧ s.1 + s.2 ≠ q.1 + q.2 ∧
  ¬ ((s.1 - q.1 = 1 ∨ s.1 - q.1 = -1) ∧ (s.2 - q.2 = 2 ∨ s.2 - q.2 = -2)) ∧
  ¬ ((s.1 - q.1 = 2 ∨ s.1 - q.1 = -2) ∧ (s.2 - q.2 = 1 ∨ s.2 - q.2 = -1))

lemma not_attacked_of_noAtt {wk q s : ℤ × ℤ} (h : NoAtt q s) : ¬ Attacked wk q s := by
  intro ha
  obtain ⟨_, hc⟩ := reach_cases ha
  rcases h with ⟨h1, h2, h3, h4, hj1, hj2⟩
  rcases hc with c | c | c | c | hj
  · exact h1 c
  · exact h2 c
  · exact h3 c
  · exact h4 c
  · rcases hj with ⟨a, b⟩ | ⟨a, b⟩
    · rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at a
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)] at b
      exact hj1 ⟨a, b⟩
    · rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)] at a
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at b
      exact hj2 ⟨a, b⟩

lemma not_reach_of_noAtt {blk : ℤ × ℤ → Prop} {q s : ℤ × ℤ} (h : NoAtt q s) : ¬ Reach blk q s := by
  intro hr
  obtain ⟨_, hc⟩ := reach_cases hr
  rcases h with ⟨h1, h2, h3, h4, hj1, hj2⟩
  rcases hc with c | c | c | c | hj
  · exact h1 c
  · exact h2 c
  · exact h3 c
  · exact h4 c
  · rcases hj with ⟨a, b⟩ | ⟨a, b⟩
    · rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at a
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)] at b
      exact hj1 ⟨a, b⟩
    · rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)] at a
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at b
      exact hj2 ⟨a, b⟩

lemma noAtt_sep {q b : ℤ × ℤ} (hna : NoAtt q b) : ¬ KAdj b q ∧ b ≠ q := by
  refine ⟨fun hk => not_attacked_of_noAtt (wk := b) hna (Or.inl (slide_step1 (kadj_symm hk).1 hk.2.1 hk.2.2)),
          fun h => hna.1 (congrArg Prod.fst h)⟩

lemma noAtt_negX {q s : ℤ × ℤ} (h : NoAtt (-q.1, q.2) (-s.1, s.2)) : NoAtt q s := by
  rcases h with ⟨h1, h2, h3, h4, hj1, hj2⟩
  simp only at h1 h2 h3 h4 hj1 hj2
  refine ⟨by omega, h2, by omega, by omega, ?_, ?_⟩ <;> omega

lemma noAtt_swap {q s : ℤ × ℤ} (h : NoAtt (q.2, q.1) (s.2, s.1)) : NoAtt q s := by
  rcases h with ⟨h1, h2, h3, h4, hj1, hj2⟩
  simp only at h1 h2 h3 h4 hj1 hj2
  refine ⟨h2, h1, by omega, by omega, ?_, ?_⟩ <;> omega

lemma kadj_of_delta {bk : ℤ × ℤ} {dx dy : ℤ}
    (hne : dx ≠ 0 ∨ dy ≠ 0) (hx : -1 ≤ dx ∧ dx ≤ 1) (hy : -1 ≤ dy ∧ dy ≤ 1) :
    KAdj bk (bk.1 + dx, bk.2 + dy) := by
  refine ⟨?_, abs_le.mpr ⟨by simp; omega, by simp; omega⟩, abs_le.mpr ⟨by simp; omega, by simp; omega⟩⟩
  intro heq
  have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
  simp at h1 h2; omega

lemma not_kadj_of_gap {a b : ℤ × ℤ}
    (h : a.1 - b.1 ≥ 2 ∨ b.1 - a.1 ≥ 2 ∨ a.2 - b.2 ≥ 2 ∨ b.2 - a.2 ≥ 2) :
    a ≠ b ∧ ¬ KAdj a b := by
  refine ⟨?_, ?_⟩
  · intro heq; subst heq; omega
  · intro hk; have hx := hk.2.1; have hy := hk.2.2; rw [abs_le] at hx hy; omega

def ThreatXp (q bk : ℤ × ℤ) : Prop := q.1 - bk.1 = 2 ∧ -1 ≤ q.2 - bk.2 ∧ q.2 - bk.2 ≤ 1
def ThreatXm (q bk : ℤ × ℤ) : Prop := bk.1 - q.1 = 2 ∧ -1 ≤ q.2 - bk.2 ∧ q.2 - bk.2 ≤ 1
def ThreatYp (q bk : ℤ × ℤ) : Prop := q.2 - bk.2 = 2 ∧ -1 ≤ q.1 - bk.1 ∧ q.1 - bk.1 ≤ 1
def ThreatYm (q bk : ℤ × ℤ) : Prop := bk.2 - q.2 = 2 ∧ -1 ≤ q.1 - bk.1 ∧ q.1 - bk.1 ≤ 1

lemma not_kadj_coords {a b : ℤ × ℤ} (h : ¬ KAdj a b) (hne : a ≠ b) :
    a.1 - b.1 ≥ 2 ∨ b.1 - a.1 ≥ 2 ∨ a.2 - b.2 ≥ 2 ∨ b.2 - a.2 ≥ 2 := by
  by_contra hc
  apply h
  exact ⟨hne, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

lemma escape_xp_ge0 {q bk : ℤ × ℤ} (hne : bk ≠ q) (hnk : ¬ KAdj bk q) (hnt : ¬ ThreatXp q bk) :
    ∃ dx dy : ℤ, ((dx = 1 ∧ (dy = 1 ∨ dy = 0 ∨ dy = -1)) ∨ (dx = 0 ∧ (dy = 1 ∨ dy = -1))) ∧
      NoAtt q (bk.1 + dx, bk.2 + dy) ∧ (dx = 1 ∨ ¬ ThreatXp q (bk.1 + dx, bk.2 + dy)) := by
  have hgap := not_kadj_coords hnk hne
  unfold ThreatXp at hnt
  by_cases h1 : q.1 - bk.1 = 1
  · by_cases hy : q.2 - bk.2 ≥ 2
    · exact ⟨0, -1, Or.inr ⟨rfl, Or.inr rfl⟩, by unfold NoAtt; simp; omega, Or.inr (by unfold ThreatXp; simp; omega)⟩
    · exact ⟨0, 1, Or.inr ⟨rfl, Or.inl rfl⟩, by unfold NoAtt; simp; omega, Or.inr (by unfold ThreatXp; simp; omega)⟩
  · by_cases h0 : q.1 - bk.1 = 0
    · by_cases hy2 : q.2 - bk.2 = 2
      · exact ⟨1, -1, Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩, by unfold NoAtt; simp; omega, Or.inl rfl⟩
      · by_cases hym2 : q.2 - bk.2 = -2
        · exact ⟨1, 1, Or.inl ⟨rfl, Or.inl rfl⟩, by unfold NoAtt; simp; omega, Or.inl rfl⟩
        · exact ⟨1, 0, Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩, by unfold NoAtt; simp; omega, Or.inl rfl⟩
    · by_cases h2 : q.1 - bk.1 = 2
      · by_cases hy : q.2 - bk.2 ≥ 2
        · exact ⟨1, -1, Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩, by unfold NoAtt; simp; omega, Or.inl rfl⟩
        · exact ⟨1, 1, Or.inl ⟨rfl, Or.inl rfl⟩, by unfold NoAtt; simp; omega, Or.inl rfl⟩
      · by_cases h3 : q.1 - bk.1 = 3
        · by_cases hy0 : q.2 - bk.2 = 0
          · exact ⟨0, 1, Or.inr ⟨rfl, Or.inl rfl⟩, by unfold NoAtt; simp; omega, Or.inr (by unfold ThreatXp; simp; omega)⟩
          · by_cases hy1 : q.2 - bk.2 = 1
            · exact ⟨0, -1, Or.inr ⟨rfl, Or.inr rfl⟩, by unfold NoAtt; simp; omega, Or.inr (by unfold ThreatXp; simp; omega)⟩
            · by_cases hym1 : q.2 - bk.2 = -1
              · exact ⟨0, 1, Or.inr ⟨rfl, Or.inl rfl⟩, by unfold NoAtt; simp; omega, Or.inr (by unfold ThreatXp; simp; omega)⟩
              · by_cases hy2 : q.2 - bk.2 ≥ 2
                · exact ⟨1, -1, Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩, by unfold NoAtt; simp; omega, Or.inl rfl⟩
                · exact ⟨1, 1, Or.inl ⟨rfl, Or.inl rfl⟩, by unfold NoAtt; simp; omega, Or.inl rfl⟩
        · by_cases hm1 : q.1 - bk.1 = -1
          · by_cases hy : q.2 - bk.2 ≥ 2
            · exact ⟨1, -1, Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩, by unfold NoAtt; simp; omega, Or.inl rfl⟩
            · exact ⟨1, 1, Or.inl ⟨rfl, Or.inl rfl⟩, by unfold NoAtt; simp; omega, Or.inl rfl⟩
          · by_cases ha : NoAtt q (bk.1 + 1, bk.2 + 1)
            · exact ⟨1, 1, Or.inl ⟨rfl, Or.inl rfl⟩, ha, Or.inl rfl⟩
            · by_cases hb : NoAtt q (bk.1 + 1, bk.2)
              · exact ⟨1, 0, Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩, by simpa using hb, Or.inl rfl⟩
              · refine ⟨1, -1, Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩, ?_, Or.inl rfl⟩
                unfold NoAtt at ha hb ⊢; simp at ha hb ⊢; omega

lemma escape_xp_neg {q bk : ℤ × ℤ} (ht : ThreatXp q bk) :
    ∃ dy : ℤ, (dy = 1 ∨ dy = 0) ∧ NoAtt q (bk.1 - 1, bk.2 + dy) ∧ ¬ ThreatXp q (bk.1 - 1, bk.2 + dy) := by
  unfold ThreatXp at ht
  by_cases h0 : q.2 - bk.2 = 0
  · exact ⟨1, Or.inl rfl, by unfold NoAtt; simp; omega, by unfold ThreatXp; simp; omega⟩
  · exact ⟨0, Or.inr rfl, by unfold NoAtt; simp; omega, by unfold ThreatXp; simp; omega⟩

lemma escape_xm_le0 {q bk : ℤ × ℤ} (hne : bk ≠ q) (hnk : ¬ KAdj bk q) (hnt : ¬ ThreatXm q bk) :
    ∃ dx dy : ℤ, ((dx = -1 ∧ (dy = 1 ∨ dy = 0 ∨ dy = -1)) ∨ (dx = 0 ∧ (dy = 1 ∨ dy = -1))) ∧
      NoAtt q (bk.1 + dx, bk.2 + dy) ∧ (dx = -1 ∨ ¬ ThreatXm q (bk.1 + dx, bk.2 + dy)) := by
  have hne' : (-bk.1, bk.2) ≠ (-q.1, q.2) := by intro h; apply hne; ext <;> simp_all
  have hnk' : ¬ KAdj (-bk.1, bk.2) (-q.1, q.2) := by
    intro ⟨_, hx, hy⟩; apply hnk; rw [abs_le] at hx hy
    exact ⟨hne, abs_le.mpr ⟨by simp at hx; omega, by simp at hx; omega⟩, abs_le.mpr ⟨by simp at hy; omega, by simp at hy; omega⟩⟩
  have hnt' : ¬ ThreatXp (-q.1, q.2) (-bk.1, bk.2) := by
    intro h; apply hnt; unfold ThreatXp at h; unfold ThreatXm; simp at h; omega
  obtain ⟨dx, dy, hdir, hna, hok⟩ := escape_xp_ge0 hne' hnk' hnt'
  refine ⟨-dx, dy, ?_, ?_, ?_⟩
  · rcases hdir with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨by omega, h⟩
  · apply noAtt_negX; convert hna using 2 <;> ring
  · rcases hok with rfl | h
    · exact Or.inl rfl
    · refine Or.inr (fun ht => h ?_); unfold ThreatXm at ht; unfold ThreatXp; simp at ht ⊢; omega

lemma escape_xm_pos {q bk : ℤ × ℤ} (ht : ThreatXm q bk) :
    ∃ dy : ℤ, (dy = 1 ∨ dy = 0) ∧ NoAtt q (bk.1 + 1, bk.2 + dy) ∧ ¬ ThreatXm q (bk.1 + 1, bk.2 + dy) := by
  unfold ThreatXm at ht
  by_cases h0 : q.2 - bk.2 = 0
  · exact ⟨1, Or.inl rfl, by unfold NoAtt; simp; omega, by unfold ThreatXm; simp; omega⟩
  · exact ⟨0, Or.inr rfl, by unfold NoAtt; simp; omega, by unfold ThreatXm; simp; omega⟩

lemma escape_yp_ge0 {q bk : ℤ × ℤ} (hne : bk ≠ q) (hnk : ¬ KAdj bk q) (hnt : ¬ ThreatYp q bk) :
    ∃ dx dy : ℤ, ((dy = 1 ∧ (dx = 1 ∨ dx = 0 ∨ dx = -1)) ∨ (dy = 0 ∧ (dx = 1 ∨ dx = -1))) ∧
      NoAtt q (bk.1 + dx, bk.2 + dy) ∧ (dy = 1 ∨ ¬ ThreatYp q (bk.1 + dx, bk.2 + dy)) := by
  have hne' : (bk.2, bk.1) ≠ (q.2, q.1) := by intro h; apply hne; ext <;> simp_all
  have hnk' : ¬ KAdj (bk.2, bk.1) (q.2, q.1) := by
    intro ⟨_, hx, hy⟩; exact hnk ⟨hne, hy, hx⟩
  have hnt' : ¬ ThreatXp (q.2, q.1) (bk.2, bk.1) := by
    intro h; apply hnt; unfold ThreatXp at h; unfold ThreatYp; simp at h; omega
  obtain ⟨dy, dx, hdir, hna, hok⟩ := escape_xp_ge0 hne' hnk' hnt'
  refine ⟨dx, dy, hdir, noAtt_swap (by simpa using hna), ?_⟩
  rcases hok with rfl | h
  · exact Or.inl rfl
  · refine Or.inr (fun ht => h ?_); unfold ThreatYp at ht; unfold ThreatXp; simp at ht ⊢; omega

lemma escape_yp_neg {q bk : ℤ × ℤ} (ht : ThreatYp q bk) :
    ∃ dx : ℤ, (dx = 1 ∨ dx = 0) ∧ NoAtt q (bk.1 + dx, bk.2 - 1) ∧ ¬ ThreatYp q (bk.1 + dx, bk.2 - 1) := by
  unfold ThreatYp at ht
  by_cases h0 : q.1 - bk.1 = 0
  · exact ⟨1, Or.inl rfl, by unfold NoAtt; simp; omega, by unfold ThreatYp; simp; omega⟩
  · exact ⟨0, Or.inr rfl, by unfold NoAtt; simp; omega, by unfold ThreatYp; simp; omega⟩

lemma escape_ym_le0 {q bk : ℤ × ℤ} (hne : bk ≠ q) (hnk : ¬ KAdj bk q) (hnt : ¬ ThreatYm q bk) :
    ∃ dx dy : ℤ, ((dy = -1 ∧ (dx = 1 ∨ dx = 0 ∨ dx = -1)) ∨ (dy = 0 ∧ (dx = 1 ∨ dx = -1))) ∧
      NoAtt q (bk.1 + dx, bk.2 + dy) ∧ (dy = -1 ∨ ¬ ThreatYm q (bk.1 + dx, bk.2 + dy)) := by
  have hne' : (bk.2, bk.1) ≠ (q.2, q.1) := by intro h; apply hne; ext <;> simp_all
  have hnk' : ¬ KAdj (bk.2, bk.1) (q.2, q.1) := by
    intro ⟨_, hx, hy⟩; exact hnk ⟨hne, hy, hx⟩
  have hnt' : ¬ ThreatXm (q.2, q.1) (bk.2, bk.1) := by
    intro h; apply hnt; unfold ThreatXm at h; unfold ThreatYm; simp at h; omega
  obtain ⟨dy, dx, hdir, hna, hok⟩ := escape_xm_le0 hne' hnk' hnt'
  refine ⟨dx, dy, hdir, noAtt_swap (by simpa using hna), ?_⟩
  rcases hok with rfl | h
  · exact Or.inl rfl
  · refine Or.inr (fun ht => h ?_); unfold ThreatYm at ht; unfold ThreatXm; simp at ht ⊢; omega

lemma escape_ym_pos {q bk : ℤ × ℤ} (ht : ThreatYm q bk) :
    ∃ dx : ℤ, (dx = 1 ∨ dx = 0) ∧ NoAtt q (bk.1 + dx, bk.2 + 1) ∧ ¬ ThreatYm q (bk.1 + dx, bk.2 + 1) := by
  unfold ThreatYm at ht
  by_cases h0 : q.1 - bk.1 = 0
  · exact ⟨1, Or.inl rfl, by unfold NoAtt; simp; omega, by unfold ThreatYm; simp; omega⟩
  · exact ⟨0, Or.inr rfl, by unfold NoAtt; simp; omega, by unfold ThreatYm; simp; omega⟩

def PhiXp (wk q bk : ℤ × ℤ) (t : ℤ) : Prop :=
  bk.1 - wk.1 ≥ t ∧ (ThreatXp q bk → bk.1 - wk.1 ≥ t + 1)

def PhiXm (wk q bk : ℤ × ℤ) (t : ℤ) : Prop :=
  wk.1 - bk.1 ≥ t ∧ (ThreatXm q bk → wk.1 - bk.1 ≥ t + 1)

def PhiYp (wk q bk : ℤ × ℤ) (t : ℤ) : Prop :=
  bk.2 - wk.2 ≥ t ∧ (ThreatYp q bk → bk.2 - wk.2 ≥ t + 1)

def PhiYm (wk q bk : ℤ × ℤ) (t : ℤ) : Prop :=
  wk.2 - bk.2 ≥ t ∧ (ThreatYm q bk → wk.2 - bk.2 ≥ t + 1)

def PhiGe (wk q bk : ℤ × ℤ) (t : ℤ) : Prop :=
  PhiXp wk q bk t ∨ PhiXm wk q bk t ∨ PhiYp wk q bk t ∨ PhiYm wk q bk t

lemma mk_bmove_delta {n k : ℕ} (wk' q' bk : ℤ × ℤ) (dx dy : ℤ)
    (hd : DistEdge n bk (k + 1)) (hne : dx ≠ 0 ∨ dy ≠ 0)
    (hx1 : -1 ≤ dx) (hx2 : dx ≤ 1) (hy1 : -1 ≤ dy) (hy2 : dy ≤ 1)
    (hna : NoAtt q' (bk.1 + dx, bk.2 + dy))
    (hgap : (bk.1 + dx) - wk'.1 ≥ 2 ∨ wk'.1 - (bk.1 + dx) ≥ 2 ∨ (bk.2 + dy) - wk'.2 ≥ 2 ∨ wk'.2 - (bk.2 + dy) ≥ 2) :
    BMove n wk' q' bk (bk.1 + dx, bk.2 + dy) ∧ (bk.1 + dx, bk.2 + dy) ≠ q' ∧
      DistEdge n (bk.1 + dx, bk.2 + dy) k ∧ ¬ KAdj (bk.1 + dx, bk.2 + dy) q' := by
  have hkad := kadj_of_delta (bk := bk) hne ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
  obtain ⟨hob, hde⟩ := distEdge_step hd hkad
  obtain ⟨hne_w, hnk_w⟩ := not_kadj_of_gap (a := (bk.1 + dx, bk.2 + dy)) (b := wk') hgap
  obtain ⟨hnk_q, hne_q⟩ := noAtt_sep hna
  exact ⟨⟨hob, hkad, hne_w, hnk_w, Or.inr (not_attacked_of_noAtt hna)⟩, hne_q, hde, hnk_q⟩

lemma phi_step_core {n k : ℕ} {wk q bk wk' q' : ℤ × ℤ}
    (hd : DistEdge n bk (k + 1)) (hnk_q : ¬ KAdj bk q) (hne_q : bk ≠ q)
    (hphi : PhiGe wk q bk ((k : ℤ) + 3))
    (hm : WMove n wk q bk wk' q') :
    (∃ b, BMove n wk' q' bk b ∧ b = q') ∨
    (∃ b, BMove n wk' q' bk b ∧ b ≠ q' ∧ DistEdge n b k ∧ ¬ KAdj b q' ∧ PhiGe wk' q' b ((k : ℤ) + 2)) := by
  rcases hm with ⟨hqe, _, hkw, _, _, _⟩ | ⟨hwe, hoq', hne_qw, hne_qb, _⟩
  · subst q'
    have hwx := hkw.2.1; have hwy := hkw.2.2; rw [abs_le] at hwx hwy
    rcases hphi with ⟨hge, hth⟩ | ⟨hge, hth⟩ | ⟨hge, hth⟩ | ⟨hge, hth⟩
    · by_cases ht : ThreatXp q bk
      · have hge' := hth ht
        obtain ⟨dy, hdy, hna, hnt'⟩ := escape_xp_neg ht
        obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk' q bk (-1) dy hd (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
          (by simpa [sub_eq_add_neg] using hna) (Or.inl (by omega))
        exact Or.inr ⟨(bk.1 + -1, bk.2 + dy), hbm, hneq, hde, hnk', Or.inl ⟨by simp; omega, fun h => False.elim (hnt' (by simpa [sub_eq_add_neg] using h))⟩⟩
      · obtain ⟨dx, dy, hdir, hna, hok⟩ := escape_xp_ge0 hne_q hnk_q ht
        have hb : (dx ≠ 0 ∨ dy ≠ 0) ∧ -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧ dx ≥ 0 := by
          rcases hdir with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ <;> omega
        obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk' q bk dx dy hd hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hna (Or.inl (by omega))
        refine Or.inr ⟨(bk.1 + dx, bk.2 + dy), hbm, hneq, hde, hnk', Or.inl ⟨by simp; omega, fun ht' => ?_⟩⟩
        rcases hok with rfl | hnt'
        · simp; omega
        · exact False.elim (hnt' ht')
    · by_cases ht : ThreatXm q bk
      · have hge' := hth ht
        obtain ⟨dy, hdy, hna, hnt'⟩ := escape_xm_pos ht
        obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk' q bk 1 dy hd (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
          hna (Or.inr (Or.inl (by omega)))
        exact Or.inr ⟨(bk.1 + 1, bk.2 + dy), hbm, hneq, hde, hnk', Or.inr (Or.inl ⟨by simp; omega, fun h => False.elim (hnt' h)⟩)⟩
      · obtain ⟨dx, dy, hdir, hna, hok⟩ := escape_xm_le0 hne_q hnk_q ht
        have hb : (dx ≠ 0 ∨ dy ≠ 0) ∧ -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧ dx ≤ 0 := by
          rcases hdir with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ <;> omega
        obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk' q bk dx dy hd hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hna (Or.inr (Or.inl (by omega)))
        refine Or.inr ⟨(bk.1 + dx, bk.2 + dy), hbm, hneq, hde, hnk', Or.inr (Or.inl ⟨by simp; omega, fun ht' => ?_⟩)⟩
        rcases hok with rfl | hnt'
        · simp; omega
        · exact False.elim (hnt' ht')
    · by_cases ht : ThreatYp q bk
      · have hge' := hth ht
        obtain ⟨dx, hdx, hna, hnt'⟩ := escape_yp_neg ht
        obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk' q bk dx (-1) hd (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
          (by simpa [sub_eq_add_neg] using hna) (Or.inr (Or.inr (Or.inl (by omega))))
        exact Or.inr ⟨(bk.1 + dx, bk.2 + -1), hbm, hneq, hde, hnk', Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun h => False.elim (hnt' (by simpa [sub_eq_add_neg] using h))⟩))⟩
      · obtain ⟨dx, dy, hdir, hna, hok⟩ := escape_yp_ge0 hne_q hnk_q ht
        have hb : (dx ≠ 0 ∨ dy ≠ 0) ∧ -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧ dy ≥ 0 := by
          rcases hdir with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ <;> omega
        obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk' q bk dx dy hd hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hna (Or.inr (Or.inr (Or.inl (by omega))))
        refine Or.inr ⟨(bk.1 + dx, bk.2 + dy), hbm, hneq, hde, hnk', Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht' => ?_⟩))⟩
        rcases hok with rfl | hnt'
        · simp; omega
        · exact False.elim (hnt' ht')
    · by_cases ht : ThreatYm q bk
      · have hge' := hth ht
        obtain ⟨dx, hdx, hna, hnt'⟩ := escape_ym_pos ht
        obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk' q bk dx 1 hd (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
          hna (Or.inr (Or.inr (Or.inr (by omega))))
        exact Or.inr ⟨(bk.1 + dx, bk.2 + 1), hbm, hneq, hde, hnk', Or.inr (Or.inr (Or.inr ⟨by simp; omega, fun h => False.elim (hnt' h)⟩))⟩
      · obtain ⟨dx, dy, hdir, hna, hok⟩ := escape_ym_le0 hne_q hnk_q ht
        have hb : (dx ≠ 0 ∨ dy ≠ 0) ∧ -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧ dy ≤ 0 := by
          rcases hdir with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ <;> omega
        obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk' q bk dx dy hd hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hna (Or.inr (Or.inr (Or.inr (by omega))))
        refine Or.inr ⟨(bk.1 + dx, bk.2 + dy), hbm, hneq, hde, hnk', Or.inr (Or.inr (Or.inr ⟨by simp; omega, fun ht' => ?_⟩))⟩
        rcases hok with rfl | hnt'
        · simp; omega
        · exact False.elim (hnt' ht')
  · subst wk'
    have hcheb : bk.1 - wk.1 ≥ (k : ℤ) + 3 ∨ wk.1 - bk.1 ≥ (k : ℤ) + 3 ∨ bk.2 - wk.2 ≥ (k : ℤ) + 3 ∨ wk.2 - bk.2 ≥ (k : ℤ) + 3 := by
      rcases hphi with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    by_cases hkq' : KAdj bk q'
    · refine Or.inl ⟨q', ⟨hoq', hkq', hne_qw, ?_, Or.inl rfl⟩, rfl⟩
      have hx := hkq'.2.1; have hy := hkq'.2.2; rw [abs_le] at hx hy
      exact (not_kadj_of_gap (a := q') (b := wk) (by rcases hcheb with h | h | h | h <;> omega)).2
    · rcases hcheb with hge | hge | hge | hge
      · by_cases ht : ThreatXp q' bk
        · obtain ⟨dy, hdy, hna, hnt'⟩ := escape_xp_neg ht
          obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk q' bk (-1) dy hd (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
            (by simpa [sub_eq_add_neg] using hna) (Or.inl (by omega))
          exact Or.inr ⟨(bk.1 + -1, bk.2 + dy), hbm, hneq, hde, hnk', Or.inl ⟨by simp; omega, fun h => False.elim (hnt' (by simpa [sub_eq_add_neg] using h))⟩⟩
        · obtain ⟨dx, dy, hdir, hna, _⟩ := escape_xp_ge0 hne_qb.symm hkq' ht
          have hb : (dx ≠ 0 ∨ dy ≠ 0) ∧ -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧ dx ≥ 0 := by
            rcases hdir with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ <;> omega
          obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk q' bk dx dy hd hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hna (Or.inl (by omega))
          exact Or.inr ⟨(bk.1 + dx, bk.2 + dy), hbm, hneq, hde, hnk', Or.inl ⟨by simp; omega, fun _ => by simp; omega⟩⟩
      · by_cases ht : ThreatXm q' bk
        · obtain ⟨dy, hdy, hna, hnt'⟩ := escape_xm_pos ht
          obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk q' bk 1 dy hd (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
            hna (Or.inr (Or.inl (by omega)))
          exact Or.inr ⟨(bk.1 + 1, bk.2 + dy), hbm, hneq, hde, hnk', Or.inr (Or.inl ⟨by simp; omega, fun h => False.elim (hnt' h)⟩)⟩
        · obtain ⟨dx, dy, hdir, hna, _⟩ := escape_xm_le0 hne_qb.symm hkq' ht
          have hb : (dx ≠ 0 ∨ dy ≠ 0) ∧ -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧ dx ≤ 0 := by
            rcases hdir with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ <;> omega
          obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk q' bk dx dy hd hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hna (Or.inr (Or.inl (by omega)))
          exact Or.inr ⟨(bk.1 + dx, bk.2 + dy), hbm, hneq, hde, hnk', Or.inr (Or.inl ⟨by simp; omega, fun _ => by simp; omega⟩)⟩
      · by_cases ht : ThreatYp q' bk
        · obtain ⟨dx, hdx, hna, hnt'⟩ := escape_yp_neg ht
          obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk q' bk dx (-1) hd (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
            (by simpa [sub_eq_add_neg] using hna) (Or.inr (Or.inr (Or.inl (by omega))))
          exact Or.inr ⟨(bk.1 + dx, bk.2 + -1), hbm, hneq, hde, hnk', Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun h => False.elim (hnt' (by simpa [sub_eq_add_neg] using h))⟩))⟩
        · obtain ⟨dx, dy, hdir, hna, _⟩ := escape_yp_ge0 hne_qb.symm hkq' ht
          have hb : (dx ≠ 0 ∨ dy ≠ 0) ∧ -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧ dy ≥ 0 := by
            rcases hdir with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ <;> omega
          obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk q' bk dx dy hd hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hna (Or.inr (Or.inr (Or.inl (by omega))))
          exact Or.inr ⟨(bk.1 + dx, bk.2 + dy), hbm, hneq, hde, hnk', Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun _ => by simp; omega⟩))⟩
      · by_cases ht : ThreatYm q' bk
        · obtain ⟨dx, hdx, hna, hnt'⟩ := escape_ym_pos ht
          obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk q' bk dx 1 hd (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
            hna (Or.inr (Or.inr (Or.inr (by omega))))
          exact Or.inr ⟨(bk.1 + dx, bk.2 + 1), hbm, hneq, hde, hnk', Or.inr (Or.inr (Or.inr ⟨by simp; omega, fun h => False.elim (hnt' h)⟩))⟩
        · obtain ⟨dx, dy, hdir, hna, _⟩ := escape_ym_le0 hne_qb.symm hkq' ht
          have hb : (dx ≠ 0 ∨ dy ≠ 0) ∧ -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧ dy ≤ 0 := by
            rcases hdir with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ <;> omega
          obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk q' bk dx dy hd hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hna (Or.inr (Or.inr (Or.inr (by omega))))
          exact Or.inr ⟨(bk.1 + dx, bk.2 + dy), hbm, hneq, hde, hnk', Or.inr (Or.inr (Or.inr ⟨by simp; omega, fun _ => by simp; omega⟩))⟩

lemma phi_not_win {n : ℕ} : ∀ (k : ℕ) (wk q bk : ℤ × ℤ),
    DistEdge n bk k → ¬ KAdj bk q → bk ≠ q → PhiGe wk q bk ((k : ℤ) + 2) → ¬ Win n k wk q bk
  | 0, _, _, _, _, _, _, _ => fun h => h
  | k + 1, wk, q, bk, hd, hnk, hne, hphi => by
    intro ⟨wk', q', hm, _, hrep⟩
    have hphi3 : PhiGe wk q bk ((k : ℤ) + 3) := by
      have : (((k + 1 : ℕ) : ℤ) + 2) = (k : ℤ) + 3 := by push_cast; omega
      rwa [this] at hphi
    rcases phi_step_core hd hnk hne hphi3 hm with
      ⟨b, hbm, hcap⟩ | ⟨b, hbm, hneq, hde, hnk', hphi'⟩
    · exact (hrep b hbm).1 hcap
    · exact phi_not_win k wk' q' b hde hnk' hneq hphi' (hrep b hbm).2

def SurvInv (k : ℕ) (wk q bk : ℤ × ℤ) : Prop :=
  ¬ KAdj bk q ∧ bk ≠ q ∧
  (PhiGe wk q bk ((k : ℤ) + 2) ∨
   (wk.1 - bk.1 ≥ (k : ℤ) + 1 ∧ bk.2 - wk.2 ≥ (k : ℤ) + 1 ∧ q.1 < bk.1 ∧ q.2 > bk.2 ∧ (bk.1 - q.1) + (q.2 - bk.2) ≥ 4) ∨
   (2 ≤ k ∧ wk.1 - bk.1 ≥ (k : ℤ) + 1 ∧ bk.2 - wk.2 ≥ (k : ℤ) ∧ q.1 ≤ bk.1 - 3 ∧ q.2 ≥ bk.2 + 2) ∨
   (2 ≤ k ∧ wk.1 - bk.1 ≥ (k : ℤ) ∧ bk.2 - wk.2 ≥ (k : ℤ) + 1 ∧ q.1 ≤ bk.1 - 2 ∧ q.2 ≥ bk.2 + 3) ∨
   (k = 1 ∧ wk.1 - bk.1 = 1 ∧ bk.2 - wk.2 = 2 ∧ q.1 ≤ bk.1 - 4 ∧ q.2 = bk.2 + 1) ∨
   (k = 1 ∧ wk.1 - bk.1 = 2 ∧ bk.2 - wk.2 = 1 ∧ q.1 = bk.1 - 1 ∧ q.2 ≥ bk.2 + 4) ∨
   (2 ≤ k ∧ wk.1 - bk.1 ≥ (k : ℤ) + 1 ∧ bk.2 - wk.2 ≥ (k : ℤ) + 1 ∧ q.1 < bk.1 ∧ q.2 < bk.2 ∧ (bk.1 - q.1) + (bk.2 - q.2) ≥ 4))

lemma no_reach_opp_corner {wk q bk : ℤ × ℤ} (hqx : q.1 < bk.1) (hqy : q.2 > bk.2) :
    ¬ Reach (fun s => s = wk ∨ s = bk) q (bk.1 + 1, bk.2 - 1) := by
  intro hr
  rcases hr with ⟨d, hd, k, hk, heq, hblk⟩ | hj
  · simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
    have h1 : bk.1 + 1 = q.1 + k * d.1 := congrArg Prod.fst heq
    have h2 : bk.2 - 1 = q.2 + k * d.2 := congrArg Prod.snd heq
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp at h1 h2; omega
    · simp at h1 h2; omega
    · simp at h1 h2; omega
    · simp at h1 h2; omega
    · simp at h1 h2; omega
    · simp at h1 h2
      have hk2 : 2 ≤ k := by omega
      have hjb := hblk (k - 1) (by omega) (by omega)
      apply hjb; right; ext <;> simp <;> omega
    · simp at h1 h2; omega
    · simp at h1 h2; omega
  · rcases hj with ⟨a, b⟩ | ⟨a, b⟩ <;> (simp at a b; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at *; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)] at *; omega)

lemma qmove_from_diag_to_phi {n k : ℕ} {wk bk q' : ℤ × ℤ}
    (hd : DistEdge n bk (k + 1)) (hu : wk.1 - bk.1 ≥ (k : ℤ) + 2) (hv : bk.2 - wk.2 ≥ (k : ℤ) + 2)
    (hoq' : OnBoard n q') (hne_qw : q' ≠ wk) (hne_qb : q' ≠ bk)
    (hno_k1_mate : k = 0 → q' ≠ (bk.1 + 1, bk.2 - 1)) :
    (∃ b, BMove n wk q' bk b ∧ b = q') ∨
    (∃ b, BMove n wk q' bk b ∧ b ≠ q' ∧ DistEdge n b k ∧ ¬ KAdj b q' ∧ PhiGe wk q' b ((k : ℤ) + 2)) := by
  by_cases hkq' : KAdj bk q'
  · refine Or.inl ⟨q', ⟨hoq', hkq', hne_qw, ?_, Or.inl rfl⟩, rfl⟩
    have hx := hkq'.2.1; have hy := hkq'.2.2; rw [abs_le] at hx hy
    by_cases hk0 : k = 0
    · have hne_c := hno_k1_mate hk0
      have hgap : q'.1 - wk.1 ≥ 2 ∨ wk.1 - q'.1 ≥ 2 ∨ q'.2 - wk.2 ≥ 2 ∨ wk.2 - q'.2 ≥ 2 := by
        by_contra hc
        have : q' = (bk.1 + 1, bk.2 - 1) := by ext <;> omega
        exact hne_c this
      exact (not_kadj_of_gap (a := q') (b := wk) hgap).2
    · exact (not_kadj_of_gap (a := q') (b := wk) (Or.inr (Or.inl (by omega)))).2
  · by_cases htx : ThreatXm q' bk
    · have hnty : ¬ ThreatYp q' bk := by unfold ThreatXm at htx; unfold ThreatYp; omega
      obtain ⟨dx, dy, hdir, hna, hok⟩ := escape_yp_ge0 hne_qb.symm hkq' hnty
      have hb : (dx ≠ 0 ∨ dy ≠ 0) ∧ -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧ dy ≥ 0 := by
        rcases hdir with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ <;> omega
      obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk q' bk dx dy hd hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hna (Or.inr (Or.inr (Or.inl (by omega))))
      refine Or.inr ⟨(bk.1 + dx, bk.2 + dy), hbm, hneq, hde, hnk', Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht' => ?_⟩))⟩
      rcases hok with rfl | hnt'
      · simp; omega
      · exact False.elim (hnt' ht')
    · obtain ⟨dx, dy, hdir, hna, hok⟩ := escape_xm_le0 hne_qb.symm hkq' htx
      have hb : (dx ≠ 0 ∨ dy ≠ 0) ∧ -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧ dx ≤ 0 := by
        rcases hdir with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ <;> omega
      obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk q' bk dx dy hd hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hna (Or.inr (Or.inl (by omega)))
      refine Or.inr ⟨(bk.1 + dx, bk.2 + dy), hbm, hneq, hde, hnk', Or.inr (Or.inl ⟨by simp; omega, fun ht' => ?_⟩)⟩
      rcases hok with rfl | hnt'
      · simp; omega
      · exact False.elim (hnt' ht')

lemma surv_not_win {n : ℕ} : ∀ (k : ℕ) (wk q bk : ℤ × ℤ),
    DistEdge n bk k → SurvInv k wk q bk → ¬ Win n k wk q bk
  | 0, _, _, _, _, _ => fun h => h
  | k + 1, wk, q, bk, hd, ⟨hnk_q, hne_q, hcl⟩ => by
    have try_step : ∀ (wk' q' : ℤ × ℤ) (dx dy : ℤ),
        (dx ≠ 0 ∨ dy ≠ 0) → -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        NoAtt q' (bk.1 + dx, bk.2 + dy) →
        ((bk.1 + dx) - wk'.1 ≥ 2 ∨ wk'.1 - (bk.1 + dx) ≥ 2 ∨ (bk.2 + dy) - wk'.2 ≥ 2 ∨ wk'.2 - (bk.2 + dy) ≥ 2) →
        (k = 0 ∨ SurvInv k wk' q' (bk.1 + dx, bk.2 + dy)) →
        ¬ (∀ b, BMove n wk' q' bk b → b ≠ q' ∧ Win n k wk' q' b) := by
      intro wk' q' dx dy hne hx1 hx2 hy1 hy2 hna hgap hnext hrep
      obtain ⟨hbm, _, hde, _⟩ := mk_bmove_delta wk' q' bk dx dy hd hne hx1 hx2 hy1 hy2 hna hgap
      have hw := (hrep _ hbm).2
      rcases hnext with rfl | hsi
      · exact hw
      · exact surv_not_win k wk' q' (bk.1 + dx, bk.2 + dy) hde hsi hw
    rcases hcl with hphi | hc1 | hc2 | hc3 | hc4a | hc4b | hc5
    · exact phi_not_win (k + 1) wk q bk hd hnk_q hne_q hphi
    · -- Clause 1
      rcases hc1 with ⟨hu, hv, hqx, hqy, hsum⟩
      intro ⟨wk', q', hm, _, hrep⟩
      rcases hm with ⟨hqe, _, hkw, _, hne_wb, hnk_wb⟩ | ⟨hwe, hoq', hne_qw, hne_qb, hrq⟩
      · subst q'
        have hwx := hkw.2.1; have hwy := hkw.2.2; rw [abs_le] at hwx hwy
        have hgap_w := not_kadj_coords hnk_wb hne_wb
        by_cases ha1 : NoAtt q (bk.1 - 1, bk.2 + 1)
        · have ha1' : NoAtt q (bk.1 + -1, bk.2 + 1) := by simpa [sub_eq_add_neg] using ha1
          refine try_step wk' q (-1) 1 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
            ha1' (Or.inr (Or.inl (by omega)))
            (Or.inr ⟨(noAtt_sep ha1').1, (noAtt_sep ha1').2, Or.inl ?_⟩) hrep
          by_cases ht : ThreatXm q (bk.1 + -1, bk.2 + 1)
          · exact Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht2 => by unfold ThreatXm at ht; unfold ThreatYp at ht2; simp at ht ht2; omega⟩))
          · exact Or.inr (Or.inl ⟨by simp; omega, fun ht2 => False.elim (ht ht2)⟩)
        · by_cases ha2 : NoAtt q (bk.1 - 1, bk.2) ∧ ¬ ThreatXm q (bk.1 - 1, bk.2)
          · have ha2' : NoAtt q (bk.1 + -1, bk.2 + 0) := by simpa [sub_eq_add_neg] using ha2.1
            exact try_step wk' q (-1) 0 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
              ha2' (Or.inr (Or.inl (by omega)))
              (Or.inr ⟨(noAtt_sep ha2').1, (noAtt_sep ha2').2,
                Or.inl (Or.inr (Or.inl ⟨by simp; omega, fun ht => False.elim (ha2.2 (by simpa [sub_eq_add_neg] using ht))⟩))⟩) hrep
          · by_cases ha3 : NoAtt q (bk.1, bk.2 + 1) ∧ ¬ ThreatYp q (bk.1, bk.2 + 1)
            · have ha3' : NoAtt q (bk.1 + 0, bk.2 + 1) := by simpa using ha3.1
              exact try_step wk' q 0 1 (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
                ha3' (Or.inr (Or.inr (Or.inl (by omega))))
                (Or.inr ⟨(noAtt_sep ha3').1, (noAtt_sep ha3').2,
                  Or.inl (Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht => False.elim (ha3.2 (by simpa using ht))⟩)))⟩) hrep
            · have hq_case : (q.1 = bk.1 - 3 ∧ q.2 = bk.2 + 1) ∨ (q.1 = bk.1 - 1 ∧ q.2 = bk.2 + 3) ∨
                  (q.1 = bk.1 - 2 ∧ q.2 = bk.2 + 2) := by
                simp only [NoAtt, ThreatXm, ThreatYp] at ha1 ha2 ha3; omega
              rcases hq_case with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
              · rcases k with _ | _ | k'
                · by_cases hw1 : wk'.1 - bk.1 ≥ 2
                  · exact try_step wk' q 0 (-1) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
                      (by unfold NoAtt; simp; omega) (Or.inr (Or.inl (by omega))) (Or.inl rfl) hrep
                  · exact try_step wk' q 1 0 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
                      (by unfold NoAtt; simp; omega) (Or.inr (Or.inr (Or.inl (by omega)))) (Or.inl rfl) hrep
                · by_cases hw3 : wk'.1 - bk.1 ≥ 3
                  · have hna : NoAtt q (bk.1 + 0, bk.2 + -1) := by unfold NoAtt; simp; omega
                    exact try_step wk' q 0 (-1) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
                      hna (Or.inr (Or.inl (by omega)))
                      (Or.inr ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                        Or.inl (Or.inr (Or.inl ⟨by simp; omega, fun ht => by unfold ThreatXm at ht; simp at ht; omega⟩))⟩) hrep
                  · by_cases hwv : bk.2 - wk'.2 ≥ 3
                    · have hna : NoAtt q (bk.1 + 1, bk.2 + 0) := by unfold NoAtt; simp; omega
                      exact try_step wk' q 1 0 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
                        hna (Or.inr (Or.inr (Or.inl (by omega))))
                        (Or.inr ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                          Or.inl (Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht => by unfold ThreatYp at ht; simp at ht; omega⟩)))⟩) hrep
                    · have hna : NoAtt q (bk.1 + 1, bk.2 + 0) := by unfold NoAtt; simp; omega
                      exact try_step wk' q 1 0 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
                        hna (Or.inr (Or.inr (Or.inl (by omega))))
                        (Or.inr ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩))))⟩) hrep
                · have hna : NoAtt q (bk.1 + 0, bk.2 + -1) := by unfold NoAtt; simp; omega
                  exact try_step wk' q 0 (-1) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
                    hna (Or.inr (Or.inl (by omega)))
                    (Or.inr ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                      Or.inr (Or.inr (Or.inl ⟨by omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩))⟩) hrep
              · rcases k with _ | _ | k'
                · by_cases hw1 : bk.2 - wk'.2 ≥ 2
                  · exact try_step wk' q 1 0 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
                      (by unfold NoAtt; simp; omega) (Or.inr (Or.inr (Or.inl (by omega)))) (Or.inl rfl) hrep
                  · exact try_step wk' q 0 (-1) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
                      (by unfold NoAtt; simp; omega) (Or.inr (Or.inl (by omega))) (Or.inl rfl) hrep
                · by_cases hw3 : bk.2 - wk'.2 ≥ 3
                  · have hna : NoAtt q (bk.1 + 1, bk.2 + 0) := by unfold NoAtt; simp; omega
                    exact try_step wk' q 1 0 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
                      hna (Or.inr (Or.inr (Or.inl (by omega))))
                      (Or.inr ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                        Or.inl (Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht => by unfold ThreatYp at ht; simp at ht; omega⟩)))⟩) hrep
                  · by_cases hwu : wk'.1 - bk.1 ≥ 3
                    · have hna : NoAtt q (bk.1 + 0, bk.2 + -1) := by unfold NoAtt; simp; omega
                      exact try_step wk' q 0 (-1) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
                        hna (Or.inr (Or.inl (by omega)))
                        (Or.inr ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                          Or.inl (Or.inr (Or.inl ⟨by simp; omega, fun ht => by unfold ThreatXm at ht; simp at ht; omega⟩))⟩) hrep
                    · have hna : NoAtt q (bk.1 + 0, bk.2 + -1) := by unfold NoAtt; simp; omega
                      exact try_step wk' q 0 (-1) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
                        hna (Or.inr (Or.inl (by omega)))
                        (Or.inr ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩)))))⟩) hrep
                · have hna : NoAtt q (bk.1 + 1, bk.2 + 0) := by unfold NoAtt; simp; omega
                  exact try_step wk' q 1 0 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
                    hna (Or.inr (Or.inr (Or.inl (by omega))))
                    (Or.inr ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                      Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩)))⟩) hrep
              · have hna : NoAtt q (bk.1 + -1, bk.2 + -1) := by unfold NoAtt; simp; omega
                exact try_step wk' q (-1) (-1) (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
                  hna (Or.inr (Or.inl (by omega)))
                  (Or.inr ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                    Or.inl (Or.inr (Or.inl ⟨by simp; omega, fun ht => by unfold ThreatXm at ht; simp at ht; omega⟩))⟩) hrep
      · subst wk'
        rcases qmove_from_diag_to_phi hd (by omega) (by omega) hoq' hne_qw hne_qb
          (fun _ heq => no_reach_opp_corner hqx hqy (heq ▸ hrq)) with
          ⟨b, hbm, hcap⟩ | ⟨b, hbm, hneq, hde, hnk', hphi'⟩
        · exact (hrep b hbm).1 hcap
        · exact phi_not_win k wk q' b hde hnk' hneq hphi' (hrep b hbm).2
    · -- Clause 2
      rcases hc2 with ⟨hk2, hu, hv, hqx, hqy⟩
      intro ⟨wk', q', hm, _, hrep⟩
      rcases hm with ⟨hqe, _, hkw, _, _, _⟩ | ⟨hwe, hoq', hne_qw, hne_qb, _⟩
      · subst q'
        have hwx := hkw.2.1; have hwy := hkw.2.2; rw [abs_le] at hwx hwy
        by_cases ha : NoAtt q (bk.1 - 1, bk.2) ∧ ¬ ThreatXm q (bk.1 - 1, bk.2)
        · have ha' : NoAtt q (bk.1 + -1, bk.2 + 0) := by simpa [sub_eq_add_neg] using ha.1
          exact try_step wk' q (-1) 0 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
            ha' (Or.inr (Or.inl (by omega)))
            (Or.inr ⟨(noAtt_sep ha').1, (noAtt_sep ha').2,
              Or.inl (Or.inr (Or.inl ⟨by simp; omega, fun ht => False.elim (ha.2 (by simpa [sub_eq_add_neg] using ht))⟩))⟩) hrep
        · by_cases ha2 : NoAtt q (bk.1 - 1, bk.2 - 1)
          · have ha2' : NoAtt q (bk.1 + -1, bk.2 + -1) := by simpa [sub_eq_add_neg] using ha2
            exact try_step wk' q (-1) (-1) (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
              ha2' (Or.inr (Or.inl (by omega)))
              (Or.inr ⟨(noAtt_sep ha2').1, (noAtt_sep ha2').2,
                Or.inl (Or.inr (Or.inl ⟨by simp; omega, fun ht => by unfold ThreatXm at ht; simp at ht; omega⟩))⟩) hrep
          · have ha3 : NoAtt q (bk.1 + -1, bk.2 + 1) := by simp only [NoAtt, ThreatXm] at ha ha2 ⊢; omega
            refine try_step wk' q (-1) 1 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
              ha3 (Or.inr (Or.inl (by omega)))
              (Or.inr ⟨(noAtt_sep ha3).1, (noAtt_sep ha3).2,
                Or.inl (Or.inr (Or.inl ⟨by simp; omega, fun ht => ?_⟩))⟩) hrep
            simp only [NoAtt, ThreatXm] at ha ha2 ht; omega
      · subst wk'
        by_cases hkq' : KAdj bk q'
        · have hx := hkq'.2.1; have hy := hkq'.2.2; rw [abs_le] at hx hy
          exact (hrep q' ⟨hoq', hkq', hne_qw, (not_kadj_of_gap (a := q') (b := wk) (Or.inr (Or.inl (by omega)))).2, Or.inl rfl⟩).1 rfl
        · by_cases htx : ThreatXm q' bk
          · unfold ThreatXm at htx
            by_cases hq1 : q'.2 = bk.2 + 1
            · have hna : NoAtt q' (bk.1 + 1, bk.2 + 0) := by unfold NoAtt; simp; omega
              exact try_step wk q' 1 0 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
                hna (Or.inr (Or.inl (by omega)))
                (Or.inr ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                  Or.inr (Or.inl ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩)⟩) hrep
            · have hna : NoAtt q' (bk.1 + 1, bk.2 + 1) := by unfold NoAtt; simp; omega
              exact try_step wk q' 1 1 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
                hna (Or.inr (Or.inr (Or.inl (by omega))))
                (Or.inr ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                  Or.inl (Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht => by unfold ThreatYp at ht; simp at ht; omega⟩)))⟩) hrep
          · obtain ⟨dx, dy, hdir, hna, hok⟩ := escape_xm_le0 hne_qb.symm hkq' htx
            have hb : (dx ≠ 0 ∨ dy ≠ 0) ∧ -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧ dx ≤ 0 := by
              rcases hdir with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ <;> omega
            refine try_step wk q' dx dy hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hna (Or.inr (Or.inl (by omega)))
              (Or.inr ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                Or.inl (Or.inr (Or.inl ⟨by simp; omega, fun ht => ?_⟩))⟩) hrep
            rcases hok with rfl | hnt'
            · simp; omega
            · exact False.elim (hnt' ht)
    · -- Clause 3
      rcases hc3 with ⟨hk2, hu, hv, hqx, hqy⟩
      intro ⟨wk', q', hm, _, hrep⟩
      rcases hm with ⟨hqe, _, hkw, _, _, _⟩ | ⟨hwe, hoq', hne_qw, hne_qb, _⟩
      · subst q'
        have hwx := hkw.2.1; have hwy := hkw.2.2; rw [abs_le] at hwx hwy
        by_cases ha : NoAtt q (bk.1, bk.2 + 1) ∧ ¬ ThreatYp q (bk.1, bk.2 + 1)
        · have ha' : NoAtt q (bk.1 + 0, bk.2 + 1) := by simpa using ha.1
          exact try_step wk' q 0 1 (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
            ha' (Or.inr (Or.inr (Or.inl (by omega))))
            (Or.inr ⟨(noAtt_sep ha').1, (noAtt_sep ha').2,
              Or.inl (Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht => False.elim (ha.2 (by simpa using ht))⟩)))⟩) hrep
        · by_cases ha2 : NoAtt q (bk.1 + 1, bk.2 + 1)
          · exact try_step wk' q 1 1 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
              ha2 (Or.inr (Or.inr (Or.inl (by omega))))
              (Or.inr ⟨(noAtt_sep ha2).1, (noAtt_sep ha2).2,
                Or.inl (Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht => by unfold ThreatYp at ht; simp at ht; omega⟩)))⟩) hrep
          · have ha3 : NoAtt q (bk.1 + -1, bk.2 + 1) := by simp only [NoAtt, ThreatYp] at ha ha2 ⊢; omega
            refine try_step wk' q (-1) 1 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
              ha3 (Or.inr (Or.inr (Or.inl (by omega))))
              (Or.inr ⟨(noAtt_sep ha3).1, (noAtt_sep ha3).2,
                Or.inl (Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht => ?_⟩)))⟩) hrep
            simp only [NoAtt, ThreatYp] at ha ha2 ht; omega
      · subst wk'
        by_cases hkq' : KAdj bk q'
        · have hx := hkq'.2.1; have hy := hkq'.2.2; rw [abs_le] at hx hy
          exact (hrep q' ⟨hoq', hkq', hne_qw, (not_kadj_of_gap (a := q') (b := wk) (Or.inr (Or.inr (Or.inl (by omega))))).2, Or.inl rfl⟩).1 rfl
        · by_cases hty : ThreatYp q' bk
          · unfold ThreatYp at hty
            by_cases hq1 : q'.1 = bk.1 - 1
            · have hna : NoAtt q' (bk.1 + 0, bk.2 + -1) := by unfold NoAtt; simp; omega
              exact try_step wk q' 0 (-1) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
                hna (Or.inr (Or.inr (Or.inl (by omega))))
                (Or.inr ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                  Or.inr (Or.inl ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩)⟩) hrep
            · have hna : NoAtt q' (bk.1 + -1, bk.2 + -1) := by unfold NoAtt; simp; omega
              exact try_step wk q' (-1) (-1) (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
                hna (Or.inr (Or.inl (by omega)))
                (Or.inr ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                  Or.inl (Or.inr (Or.inl ⟨by simp; omega, fun ht => by unfold ThreatXm at ht; simp at ht; omega⟩))⟩) hrep
          · obtain ⟨dx, dy, hdir, hna, hok⟩ := escape_yp_ge0 hne_qb.symm hkq' hty
            have hb : (dx ≠ 0 ∨ dy ≠ 0) ∧ -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧ dy ≥ 0 := by
              rcases hdir with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ <;> omega
            refine try_step wk q' dx dy hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hna (Or.inr (Or.inr (Or.inl (by omega))))
              (Or.inr ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                Or.inl (Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht => ?_⟩)))⟩) hrep
            rcases hok with rfl | hnt'
            · simp; omega
            · exact False.elim (hnt' ht)
    · -- Clause 4a
      rcases hc4a with ⟨hk1, hu, hv, hqx, hqy⟩
      have hk0 : k = 0 := by omega
      subst hk0
      intro ⟨wk', q', hm, _, hrep⟩
      rcases hm with ⟨hqe, _, hkw, _, hne_wb, hnk_wb⟩ | ⟨hwe, hoq', hne_qw, hne_qb, hrq⟩
      · subst q'
        have hwx := hkw.2.1; have hwy := hkw.2.2; rw [abs_le] at hwx hwy
        have hgap_w := not_kadj_coords hnk_wb hne_wb
        exact try_step wk' q (-1) 0 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
          (by unfold NoAtt; simp; omega) (by omega) (Or.inl rfl) hrep
      · subst wk'
        have hne_m1 : q' ≠ (bk.1 + 1, bk.2 - 1) := fun h => not_reach_of_noAtt (by unfold NoAtt; simp; omega) (h ▸ hrq)
        have hne_m2 : q' ≠ (bk.1, bk.2 - 1) := fun h => not_reach_of_noAtt (by unfold NoAtt; simp; omega) (h ▸ hrq)
        have hne_m3 : q' ≠ (bk.1 - 1, bk.2 + 2) := fun h => not_reach_of_noAtt (by unfold NoAtt; simp; omega) (h ▸ hrq)
        by_cases hkq' : KAdj bk q'
        · have hx := hkq'.2.1; have hy := hkq'.2.2; rw [abs_le] at hx hy
          have hgap : q'.1 - wk.1 ≥ 2 ∨ wk.1 - q'.1 ≥ 2 ∨ q'.2 - wk.2 ≥ 2 ∨ wk.2 - q'.2 ≥ 2 := by
            by_contra hc
            by_cases h1 : q'.1 = bk.1 + 1
            · exact hne_m1 (Prod.ext h1 (by omega))
            · exact hne_m2 (Prod.ext (by omega) (by omega))
          exact (hrep q' ⟨hoq', hkq', hne_qw, (not_kadj_of_gap (a := q') (b := wk) hgap).2, Or.inl rfl⟩).1 rfl
        · by_cases hty : ThreatYp q' bk
          · unfold ThreatYp at hty
            have hq1_ne : q'.1 ≠ bk.1 - 1 := fun h => hne_m3 (Prod.ext h (by omega))
            exact try_step wk q' (-1) (-1) (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
              (by unfold NoAtt; simp; omega) (Or.inr (Or.inl (by omega))) (Or.inl rfl) hrep
          · obtain ⟨dx, dy, hdir, hna, _⟩ := escape_yp_ge0 hne_qb.symm hkq' hty
            have hb : (dx ≠ 0 ∨ dy ≠ 0) ∧ -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧ dy ≥ 0 := by
              rcases hdir with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ <;> omega
            exact try_step wk q' dx dy hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hna
              (Or.inr (Or.inr (Or.inl (by omega)))) (Or.inl rfl) hrep
    · -- Clause 4b
      rcases hc4b with ⟨hk1, hu, hv, hqx, hqy⟩
      have hk0 : k = 0 := by omega
      subst hk0
      intro ⟨wk', q', hm, _, hrep⟩
      rcases hm with ⟨hqe, _, hkw, _, hne_wb, hnk_wb⟩ | ⟨hwe, hoq', hne_qw, hne_qb, hrq⟩
      · subst q'
        have hwx := hkw.2.1; have hwy := hkw.2.2; rw [abs_le] at hwx hwy
        have hgap_w := not_kadj_coords hnk_wb hne_wb
        exact try_step wk' q 0 1 (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
          (by unfold NoAtt; simp; omega) (by omega) (Or.inl rfl) hrep
      · subst wk'
        have hne_m1 : q' ≠ (bk.1 + 1, bk.2 - 1) := fun h => not_reach_of_noAtt (by unfold NoAtt; simp; omega) (h ▸ hrq)
        have hne_m2 : q' ≠ (bk.1 + 1, bk.2) := fun h => not_reach_of_noAtt (by unfold NoAtt; simp; omega) (h ▸ hrq)
        have hne_m3 : q' ≠ (bk.1 - 2, bk.2 + 1) := fun h => not_reach_of_noAtt (by unfold NoAtt; simp; omega) (h ▸ hrq)
        by_cases hkq' : KAdj bk q'
        · have hx := hkq'.2.1; have hy := hkq'.2.2; rw [abs_le] at hx hy
          have hgap : q'.1 - wk.1 ≥ 2 ∨ wk.1 - q'.1 ≥ 2 ∨ q'.2 - wk.2 ≥ 2 ∨ wk.2 - q'.2 ≥ 2 := by
            by_contra hc
            by_cases h2 : q'.2 = bk.2 - 1
            · exact hne_m1 (Prod.ext (by omega) h2)
            · exact hne_m2 (Prod.ext (by omega) (by omega))
          exact (hrep q' ⟨hoq', hkq', hne_qw, (not_kadj_of_gap (a := q') (b := wk) hgap).2, Or.inl rfl⟩).1 rfl
        · by_cases htx : ThreatXm q' bk
          · unfold ThreatXm at htx
            have hq2_ne : q'.2 ≠ bk.2 + 1 := fun h => hne_m3 (Prod.ext (by omega) h)
            exact try_step wk q' 1 1 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
              (by unfold NoAtt; simp; omega) (Or.inr (Or.inr (Or.inl (by omega)))) (Or.inl rfl) hrep
          · obtain ⟨dx, dy, hdir, hna, _⟩ := escape_xm_le0 hne_qb.symm hkq' htx
            have hb : (dx ≠ 0 ∨ dy ≠ 0) ∧ -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧ dx ≤ 0 := by
              rcases hdir with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ <;> omega
            exact try_step wk q' dx dy hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hna
              (Or.inr (Or.inl (by omega))) (Or.inl rfl) hrep
    · -- Clause 5: FarSW
      rcases hc5 with ⟨hk2, hu, hv, hqx, hqy, hsum⟩
      intro ⟨wk', q', hm, _, hrep⟩
      rcases hm with ⟨hqe, _, hkw, _, _, _⟩ | ⟨hwe, hoq', hne_qw, hne_qb, _⟩
      · subst q'
        have hwx := hkw.2.1; have hwy := hkw.2.2; rw [abs_le] at hwx hwy
        by_cases ha : NoAtt q (bk.1 - 1, bk.2 + 1)
        · have ha' : NoAtt q (bk.1 + -1, bk.2 + 1) := by simpa [sub_eq_add_neg] using ha
          exact try_step wk' q (-1) 1 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
            ha' (Or.inr (Or.inl (by omega)))
            (Or.inr ⟨(noAtt_sep ha').1, (noAtt_sep ha').2,
              Or.inl (Or.inr (Or.inl ⟨by simp; omega, fun ht => by unfold ThreatXm at ht; simp at ht; omega⟩))⟩) hrep
        · have ha2 : NoAtt q (bk.1 + 0, bk.2 + 1) := by simp only [NoAtt] at ha ⊢; omega
          exact try_step wk' q 0 1 (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
            ha2 (Or.inr (Or.inr (Or.inl (by omega))))
            (Or.inr ⟨(noAtt_sep ha2).1, (noAtt_sep ha2).2,
              Or.inl (Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht => by unfold ThreatYp at ht; simp at ht; omega⟩)))⟩) hrep
      · subst wk'
        rcases qmove_from_diag_to_phi hd (by omega) (by omega) hoq' hne_qw hne_qb (fun h0 => by omega) with
          ⟨b, hbm, hcap⟩ | ⟨b, hbm, hneq, hde, hnk', hphi'⟩
        · exact (hrep b hbm).1 hcap
        · exact phi_not_win k wk q' b hde hnk' hneq hphi' (hrep b hbm).2

lemma lower_bound_odd {m : ℕ} (hm : 5 ≤ m) :
    Start (2 * m + 1) ((2 * (m : ℤ), 0)) (1, 0) (m, m) ∧
    ¬ Win (2 * m + 1) m ((2 * (m : ℤ), 0)) (1, 0) (m, m) := by
  refine ⟨?_, ?_⟩
  · refine ⟨by unfold OnBoard; dsimp; omega, by unfold OnBoard; dsimp; omega, by unfold OnBoard; dsimp; omega,
      by intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; simp at h1 h2; omega,
      by intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; simp at h1 h2; omega,
      by intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; simp at h1 h2; omega,
      (not_kadj_of_gap (a := (2 * (m : ℤ), 0)) (b := ((m : ℤ), (m : ℤ))) (Or.inl (by simp; omega))).2,
      not_attacked_of_noAtt (by unfold NoAtt; simp; omega)⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    intro ⟨wk', q', hmv, _, hrep⟩
    have hd0 : DistEdge (2 * (m' + 1) + 1) ((m' + 1 : ℕ), (m' + 1 : ℕ)) (m' + 1) := by
      unfold DistEdge; simp; omega
    rcases hmv with ⟨hqe, _, hkw, _, _, _⟩ | ⟨hwe, hoq', hne_qw, hne_qb, hrq⟩
    · subst q'
      have hwx := hkw.2.1; have hwy := hkw.2.2; rw [abs_le] at hwx hwy
      have hna : NoAtt (1, 0) (((m' + 1 : ℕ) : ℤ) + -1, ((m' + 1 : ℕ) : ℤ) + 1) := by unfold NoAtt; simp; omega
      obtain ⟨hbm, _, hde, _⟩ := mk_bmove_delta wk' (1, 0) ((m' + 1 : ℕ), (m' + 1 : ℕ)) (-1) 1 hd0
        (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
        hna (Or.inr (Or.inl (by simp; omega)))
      have hsi : SurvInv m' wk' (1, 0) (((m' + 1 : ℕ) : ℤ) + -1, ((m' + 1 : ℕ) : ℤ) + 1) := by
        refine ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩)))))⟩
      exact surv_not_win m' wk' (1, 0) (((m' + 1 : ℕ) : ℤ) + -1, ((m' + 1 : ℕ) : ℤ) + 1) hde hsi (hrep _ hbm).2
    · subst wk'
      by_cases hkq' : KAdj (((m' + 1 : ℕ) : ℤ), ((m' + 1 : ℕ) : ℤ)) q'
      · have hx := hkq'.2.1; have hy := hkq'.2.2; rw [abs_le] at hx hy
        exact (hrep q' ⟨hoq', hkq', hne_qw, (not_kadj_of_gap (a := q') (b := (2 * ((m' + 1 : ℕ) : ℤ), 0)) (Or.inr (Or.inl (by simp; omega)))).2, Or.inl rfl⟩).1 rfl
      · have hb1 : q' ≠ (((m' + 1 : ℕ) : ℤ) - 1, ((m' + 1 : ℕ) : ℤ) + 2) := fun h => not_reach_of_noAtt (by unfold NoAtt; simp; omega) (h ▸ hrq)
        have hb2 : q' ≠ (((m' + 1 : ℕ) : ℤ) - 1, ((m' + 1 : ℕ) : ℤ) + 3) := fun h => not_reach_of_noAtt (by unfold NoAtt; simp; omega) (h ▸ hrq)
        have hb3 : q' ≠ (((m' + 1 : ℕ) : ℤ) - 2, ((m' + 1 : ℕ) : ℤ) + 1) := fun h => not_reach_of_noAtt (by unfold NoAtt; simp; omega) (h ▸ hrq)
        have hb4 : q' ≠ (((m' + 1 : ℕ) : ℤ) - 3, ((m' + 1 : ℕ) : ℤ) + 1) := fun h => not_reach_of_noAtt (by unfold NoAtt; simp; omega) (h ▸ hrq)
        have finish_odd : ∀ (dx dy : ℤ), (dx ≠ 0 ∨ dy ≠ 0) → -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
            NoAtt q' (((m' + 1 : ℕ) : ℤ) + dx, ((m' + 1 : ℕ) : ℤ) + dy) →
            PhiGe ((2 * ((m' + 1 : ℕ) : ℤ), 0)) q' (((m' + 1 : ℕ) : ℤ) + dx, ((m' + 1 : ℕ) : ℤ) + dy) ((m' : ℤ) + 2) → False := by
          intro dx dy hne hx1 hx2 hy1 hy2 hna hphi
          obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta (2 * ((m' + 1 : ℕ) : ℤ), 0) q' ((m' + 1 : ℕ), (m' + 1 : ℕ)) dx dy hd0
            hne hx1 hx2 hy1 hy2 hna (Or.inr (Or.inl (by simp; omega)))
          exact phi_not_win m' (2 * ((m' + 1 : ℕ) : ℤ), 0) q' (((m' + 1 : ℕ) : ℤ) + dx, ((m' + 1 : ℕ) : ℤ) + dy) hde hnk' hneq hphi (hrep _ hbm).2
        have hgap_q := not_kadj_coords hkq' hne_qb.symm
        by_cases c1 : NoAtt q' (((m' + 1 : ℕ) : ℤ) - 1, ((m' + 1 : ℕ) : ℤ) + 1)
        · refine finish_odd (-1) 1 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
            (by simpa [sub_eq_add_neg] using c1) ?_
          by_cases ht : ThreatXm q' (((m' + 1 : ℕ) : ℤ) + -1, ((m' + 1 : ℕ) : ℤ) + 1)
          · exact Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht2 => by unfold ThreatXm at ht; unfold ThreatYp at ht2; simp at ht ht2; omega⟩))
          · exact Or.inr (Or.inl ⟨by simp; omega, fun ht2 => False.elim (ht ht2)⟩)
        · by_cases c2 : NoAtt q' (((m' + 1 : ℕ) : ℤ) - 1, ((m' + 1 : ℕ) : ℤ)) ∧ ¬ ThreatXm q' (((m' + 1 : ℕ) : ℤ) - 1, ((m' + 1 : ℕ) : ℤ))
          · exact finish_odd (-1) 0 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
              (by simpa [sub_eq_add_neg] using c2.1)
              (Or.inr (Or.inl ⟨by simp; omega, fun ht => False.elim (c2.2 (by simpa [sub_eq_add_neg] using ht))⟩))
          · by_cases c3 : NoAtt q' (((m' + 1 : ℕ) : ℤ), ((m' + 1 : ℕ) : ℤ) + 1) ∧ ¬ ThreatYp q' (((m' + 1 : ℕ) : ℤ), ((m' + 1 : ℕ) : ℤ) + 1)
            · exact finish_odd 0 1 (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
                (by simpa using c3.1)
                (Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht => False.elim (c3.2 (by simpa using ht))⟩)))
            · by_cases c4 : NoAtt q' (((m' + 1 : ℕ) : ℤ) - 1, ((m' + 1 : ℕ) : ℤ) - 1) ∧ ¬ ThreatXm q' (((m' + 1 : ℕ) : ℤ) - 1, ((m' + 1 : ℕ) : ℤ) - 1)
              · exact finish_odd (-1) (-1) (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
                  (by simpa [sub_eq_add_neg] using c4.1)
                  (Or.inr (Or.inl ⟨by simp; omega, fun ht => False.elim (c4.2 (by simpa [sub_eq_add_neg] using ht))⟩))
              · have c5 : NoAtt q' (((m' + 1 : ℕ) : ℤ) + 1, ((m' + 1 : ℕ) : ℤ) + 1) ∧ ¬ ThreatYp q' (((m' + 1 : ℕ) : ℤ) + 1, ((m' + 1 : ℕ) : ℤ) + 1) := by
                  have h1 : q'.1 ≠ ((m' + 1 : ℕ) : ℤ) - 1 ∨ q'.2 ≠ ((m' + 1 : ℕ) : ℤ) + 2 := by by_contra hc; exact hb1 (Prod.ext (by omega) (by omega))
                  have h2 : q'.1 ≠ ((m' + 1 : ℕ) : ℤ) - 1 ∨ q'.2 ≠ ((m' + 1 : ℕ) : ℤ) + 3 := by by_contra hc; exact hb2 (Prod.ext (by omega) (by omega))
                  have h3 : q'.1 ≠ ((m' + 1 : ℕ) : ℤ) - 2 ∨ q'.2 ≠ ((m' + 1 : ℕ) : ℤ) + 1 := by by_contra hc; exact hb3 (Prod.ext (by omega) (by omega))
                  have h4 : q'.1 ≠ ((m' + 1 : ℕ) : ℤ) - 3 ∨ q'.2 ≠ ((m' + 1 : ℕ) : ℤ) + 1 := by by_contra hc; exact hb4 (Prod.ext (by omega) (by omega))
                  simp only [NoAtt, ThreatXm, ThreatYp] at c1 c2 c3 c4 hgap_q ⊢
                  omega
                exact finish_odd 1 1 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
                  c5.1 (Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht => False.elim (c5.2 ht)⟩)))

lemma even_qmove_dichotomy {M : ℤ} (hM : 6 ≤ M) {q : ℤ × ℤ}
    (hr : ¬ NoAtt (0, 2) q) (hnk : ¬ KAdj (M - 1, M) q) (hne : q ≠ (M - 1, M))
    (h00 : q ≠ (0, 0)) (h11 : q ≠ (1, 1)) (h22 : q ≠ (2, 2)) :
    (NoAtt q (M - 1, M - 1) ∧
      ((NoAtt q (M - 2, M) ∧ ¬ ThreatXm q (M - 2, M)) ∨
       (NoAtt q (M - 2, M - 1) ∧ ¬ ThreatXm q (M - 2, M - 1)) ∨
       (NoAtt q (M - 2, M - 2) ∧ ¬ ThreatXm q (M - 2, M - 2)))) ∨
    (NoAtt q (M, M) ∧
      ((NoAtt q (M - 1, M + 1) ∧ ¬ ThreatYp q (M - 1, M + 1)) ∨
       (NoAtt q (M, M + 1) ∧ ¬ ThreatYp q (M, M + 1)) ∨
       (NoAtt q (M + 1, M + 1) ∧ ¬ ThreatYp q (M + 1, M + 1)))) := by
  have hgap := not_kadj_coords hnk hne.symm
  have h0 : q.1 ≠ 0 ∨ q.2 ≠ 0 := by by_contra hc; exact h00 (Prod.ext (by omega) (by omega))
  have h1 : q.1 ≠ 1 ∨ q.2 ≠ 1 := by by_contra hc; exact h11 (Prod.ext (by omega) (by omega))
  have h2 : q.1 ≠ 2 ∨ q.2 ≠ 2 := by by_contra hc; exact h22 (Prod.ext (by omega) (by omega))
  simp only [NoAtt, ThreatXm, ThreatYp] at hr hgap ⊢
  omega

lemma qmove_from_diag_to_surv {n k : ℕ} {wk bk q' : ℤ × ℤ}
    (hd : DistEdge n bk (k + 1)) (hk2 : 2 ≤ k)
    (hu : wk.1 - bk.1 ≥ (k : ℤ) + 1) (hv : bk.2 - wk.2 ≥ (k : ℤ) + 1)
    (hoq' : OnBoard n q') (hne_qw : q' ≠ wk) (hne_qb : q' ≠ bk)
    (hbad : (wk.1 - bk.1 ≥ (k : ℤ) + 2) ∨ (bk.2 - wk.2 ≥ (k : ℤ) + 2) ∨
            (q' ≠ (bk.1 - 2, bk.2 + 1) ∧ q' ≠ (bk.1 - 1, bk.2 + 2))) :
    (∃ b, BMove n wk q' bk b ∧ b = q') ∨
    (∃ b, BMove n wk q' bk b ∧ b ≠ q' ∧ DistEdge n b k ∧ SurvInv k wk q' b) := by
  by_cases hkq' : KAdj bk q'
  · have hx := hkq'.2.1; have hy := hkq'.2.2; rw [abs_le] at hx hy
    exact Or.inl ⟨q', ⟨hoq', hkq', hne_qw, (not_kadj_of_gap (a := q') (b := wk) (Or.inr (Or.inl (by omega)))).2, Or.inl rfl⟩, rfl⟩
  · have mk_surv : ∀ (dx dy : ℤ), (dx ≠ 0 ∨ dy ≠ 0) → -1 ≤ dx → dx ≤ 1 → -1 ≤ dy → dy ≤ 1 →
        NoAtt q' (bk.1 + dx, bk.2 + dy) →
        SurvInv k wk q' (bk.1 + dx, bk.2 + dy) →
        (∃ b, BMove n wk q' bk b ∧ b = q') ∨
        (∃ b, BMove n wk q' bk b ∧ b ≠ q' ∧ DistEdge n b k ∧ SurvInv k wk q' b) := by
      intro dx dy hne hx1 hx2 hy1 hy2 hna hsi
      obtain ⟨hbm, hneq, hde, _⟩ := mk_bmove_delta wk q' bk dx dy hd hne hx1 hx2 hy1 hy2 hna (Or.inr (Or.inl (by omega)))
      exact Or.inr ⟨(bk.1 + dx, bk.2 + dy), hbm, hneq, hde, hsi⟩
    by_cases c1 : NoAtt q' (bk.1 + -1, bk.2 + 1)
    · refine mk_surv (-1) 1 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) c1
        ⟨(noAtt_sep c1).1, (noAtt_sep c1).2, Or.inl ?_⟩
      by_cases ht : ThreatXm q' (bk.1 + -1, bk.2 + 1)
      · exact Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht2 => by unfold ThreatXm at ht; unfold ThreatYp at ht2; simp at ht ht2; omega⟩))
      · exact Or.inr (Or.inl ⟨by simp; omega, fun ht2 => False.elim (ht ht2)⟩)
    · by_cases c2 : NoAtt q' (bk.1 + -1, bk.2 + 0) ∧ ¬ ThreatXm q' (bk.1 + -1, bk.2 + 0)
      · exact mk_surv (-1) 0 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) c2.1
          ⟨(noAtt_sep c2.1).1, (noAtt_sep c2.1).2, Or.inl (Or.inr (Or.inl ⟨by simp; omega, fun ht => False.elim (c2.2 ht)⟩))⟩
      · by_cases c3 : NoAtt q' (bk.1 + 0, bk.2 + 1) ∧ ¬ ThreatYp q' (bk.1 + 0, bk.2 + 1)
        · exact mk_surv 0 1 (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega) c3.1
            ⟨(noAtt_sep c3.1).1, (noAtt_sep c3.1).2, Or.inl (Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht => False.elim (c3.2 ht)⟩)))⟩
        · by_cases c4 : NoAtt q' (bk.1 + -1, bk.2 + -1) ∧ ¬ ThreatXm q' (bk.1 + -1, bk.2 + -1)
          · exact mk_surv (-1) (-1) (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) c4.1
              ⟨(noAtt_sep c4.1).1, (noAtt_sep c4.1).2, Or.inl (Or.inr (Or.inl ⟨by simp; omega, fun ht => False.elim (c4.2 ht)⟩))⟩
          · by_cases c5 : NoAtt q' (bk.1 + 1, bk.2 + 1) ∧ ¬ ThreatYp q' (bk.1 + 1, bk.2 + 1)
            · exact mk_surv 1 1 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) c5.1
                ⟨(noAtt_sep c5.1).1, (noAtt_sep c5.1).2, Or.inl (Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht => False.elim (c5.2 ht)⟩)))⟩
            · have hgap := not_kadj_coords hkq' hne_qb.symm
              have h4 : (q'.1 = bk.1 - 3 ∧ q'.2 = bk.2 + 1) ∨ (q'.1 = bk.1 - 1 ∧ q'.2 = bk.2 + 3) ∨
                        (q'.1 = bk.1 - 2 ∧ q'.2 = bk.2 + 1) ∨ (q'.1 = bk.1 - 1 ∧ q'.2 = bk.2 + 2) := by
                simp only [NoAtt, ThreatXm, ThreatYp] at c1 c2 c3 c4 c5 hgap
                omega
              rcases h4 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
              · have hna : NoAtt q' (bk.1 + 0, bk.2 + -1) := by unfold NoAtt; simp; omega
                exact mk_surv 0 (-1) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega) hna
                  ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                    Or.inr (Or.inr (Or.inl ⟨hk2, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩))⟩
              · have hna : NoAtt q' (bk.1 + 1, bk.2 + 0) := by unfold NoAtt; simp; omega
                exact mk_surv 1 0 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) hna
                  ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                    Or.inr (Or.inr (Or.inr (Or.inl ⟨hk2, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩)))⟩
              · rcases hbad with hu2 | hv2 | ⟨hnb1, _⟩
                · have hna : NoAtt q' (bk.1 + 1, bk.2 + -1) := by unfold NoAtt; simp; omega
                  exact mk_surv 1 (-1) (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) hna
                    ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                      Or.inr (Or.inr (Or.inl ⟨hk2, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩))⟩
                · have hna : NoAtt q' (bk.1 + 1, bk.2 + 0) := by unfold NoAtt; simp; omega
                  exact mk_surv 1 0 (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) hna
                    ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                      Or.inl (Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht => by unfold ThreatYp at ht; simp at ht; omega⟩)))⟩
                · exact False.elim (hnb1 (Prod.ext hx hy))
              · rcases hbad with hu2 | hv2 | ⟨_, hnb2⟩
                · have hna : NoAtt q' (bk.1 + 0, bk.2 + -1) := by unfold NoAtt; simp; omega
                  exact mk_surv 0 (-1) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega) hna
                    ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                      Or.inl (Or.inr (Or.inl ⟨by simp; omega, fun ht => by unfold ThreatXm at ht; simp at ht; omega⟩))⟩
                · have hna : NoAtt q' (bk.1 + 1, bk.2 + -1) := by unfold NoAtt; simp; omega
                  exact mk_surv 1 (-1) (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) hna
                    ⟨(noAtt_sep hna).1, (noAtt_sep hna).2,
                      Or.inr (Or.inr (Or.inr (Or.inl ⟨hk2, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩)))⟩
                · exact False.elim (hnb2 (Prod.ext hx hy))

lemma qmove_from_high_u_not_threat {n k : ℕ} {wk q' bk : ℤ × ℤ}
    (hd : DistEdge n bk (k + 1)) (hu : wk.1 - bk.1 ≥ (k : ℤ) + 2)
    (hoq' : OnBoard n q') (hne_qw : q' ≠ wk) (hne_qb : q' ≠ bk) (hk1 : k ≥ 1)
    (hnt : ¬ ThreatXm q' bk) :
    (∃ b, BMove n wk q' bk b ∧ b = q') ∨
    (∃ b, BMove n wk q' bk b ∧ b ≠ q' ∧ DistEdge n b k ∧ ¬ KAdj b q' ∧ PhiGe wk q' b ((k : ℤ) + 2)) := by
  by_cases hkq' : KAdj bk q'
  · have hx := hkq'.2.1; have hy := hkq'.2.2; rw [abs_le] at hx hy
    exact Or.inl ⟨q', ⟨hoq', hkq', hne_qw, (not_kadj_of_gap (a := q') (b := wk) (Or.inr (Or.inl (by omega)))).2, Or.inl rfl⟩, rfl⟩
  · obtain ⟨dx, dy, hdir, hna, hok⟩ := escape_xm_le0 hne_qb.symm hkq' hnt
    have hb : (dx ≠ 0 ∨ dy ≠ 0) ∧ -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 ∧ dx ≤ 0 := by
      rcases hdir with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h⟩ <;> omega
    obtain ⟨hbm, hneq, hde, hnk'⟩ := mk_bmove_delta wk q' bk dx dy hd
      hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hna (Or.inr (Or.inl (by omega)))
    refine Or.inr ⟨(bk.1 + dx, bk.2 + dy), hbm, hneq, hde, hnk', ?_⟩
    refine Or.inr (Or.inl ⟨by simp; omega, fun ht => ?_⟩)
    rcases hok with rfl | hnt'
    · simp; omega
    · exact False.elim (hnt' ht)

lemma lower_bound_even {m : ℕ} (hm : 6 ≤ m) :
    Start (2 * m) ((2 * (m : ℤ) - 1, 0)) (0, 2) ((m : ℤ) - 1, m) ∧
    ¬ Win (2 * m) m ((2 * (m : ℤ) - 1, 0)) (0, 2) ((m : ℤ) - 1, m) := by
  refine ⟨?_, ?_⟩
  · refine ⟨by unfold OnBoard; dsimp; omega, by unfold OnBoard; dsimp; omega, by unfold OnBoard; dsimp; omega,
      by intro h; have h1 := congrArg Prod.fst h; simp at h1; omega,
      by intro h; have h1 := congrArg Prod.fst h; simp at h1; omega,
      by intro h; have h1 := congrArg Prod.fst h; simp at h1; omega,
      (not_kadj_of_gap (a := (2 * (m : ℤ) - 1, 0)) (b := ((m : ℤ) - 1, (m : ℤ))) (Or.inl (by simp; omega))).2,
      not_attacked_of_noAtt (by unfold NoAtt; simp; omega)⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    have hk : 3 ≤ k := by omega
    set M : ℤ := ((k + 3 : ℕ) : ℤ)
    have hM : M = (k : ℤ) + 3 := by simp [M]
    intro ⟨wk1, q1, hmv1, _, hrep1⟩
    have hd0 : DistEdge (2 * (k + 3)) (M - 1, M) (k + 2) := by unfold DistEdge; dsimp; omega
    rcases hmv1 with ⟨hq1e, how1, hkw1, _, _, _⟩ | ⟨hw1e, hoq1, hne_q1w, hne_q1b, hrq1⟩
    · -- Case 2: Move 1 is wk-move, q1 = (0, 2)
      subst q1
      unfold OnBoard at how1
      have hw1x := hkw1.2.1; have hw1y := hkw1.2.2; rw [abs_le] at hw1x hw1y; simp only at hw1x hw1y
      have hna1 : NoAtt (0, 2) ((M - 1) + 0, M + -1) := by unfold NoAtt; simp; omega
      obtain ⟨hbm1, _, hd1, _⟩ := mk_bmove_delta wk1 (0, 2) (M - 1, M) 0 (-1) hd0
        (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
        hna1 (Or.inr (Or.inl (by simp; omega)))
      have hw2_win := (hrep1 _ hbm1).2
      have hbd1 : DistEdge (2 * (k + 3)) (M - 1, M - 1) (k + 2) := by unfold DistEdge; dsimp; omega
      have hw2_win' : Win (2 * (k + 3)) (k + 2) wk1 (0, 2) (M - 1, M - 1) := by
        simpa [sub_eq_add_neg] using hw2_win
      rcases hw2_win' with ⟨wk2, q2, hmv2, _, hrep2⟩
      rcases hmv2 with ⟨hq2e, how2, hkw2, _, _, _⟩ | ⟨hw2e, hoq2, hne_q2w, hne_q2b, hrq2⟩
      · -- Subcase 2a: Move 2 is wk-move, q2 = (0, 2)
        subst q2
        unfold OnBoard at how2
        have hw2x := hkw2.2.1; have hw2y := hkw2.2.2; rw [abs_le] at hw2x hw2y
        have hna2 : NoAtt (0, 2) ((M - 1) + -1, (M - 1) + 0) := by unfold NoAtt; simp; omega
        obtain ⟨hbm2, hneq2, hd2, hnk2⟩ := mk_bmove_delta wk2 (0, 2) (M - 1, M - 1) (-1) 0 hbd1
          (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
          hna2 (Or.inr (Or.inl (by simp; omega)))
        have hw3_win := (hrep2 _ hbm2).2
        by_cases hu2 : wk2.1 ≥ 2 * M - 2
        · exact phi_not_win (k + 1) wk2 (0, 2) _ hd2 hnk2 hneq2
            (Or.inr (Or.inl ⟨by simp; omega, fun ht => by unfold ThreatXm at ht; simp at ht; omega⟩)) hw3_win
        · by_cases hy2 : wk2.2 ≤ 0
          · have hsi2 : SurvInv (k + 1) wk2 (0, 2) ((M - 1) + -1, (M - 1) + 0) :=
              ⟨hnk2, hneq2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨by omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩)))))⟩
            exact surv_not_win (k + 1) wk2 (0, 2) _ hd2 hsi2 hw3_win
          · -- Cases A & B: wk2.1 = 2*M - 3 and wk2.2 ∈ {1, 2}, b2 = (M - 2, M - 1)
            have hw3_win' : Win (2 * (k + 3)) (k + 1) wk2 (0, 2) (M - 2, M - 1) := by
              have heq : ((M - 1) + -1, (M - 1) + 0) = (M - 2, M - 1) := Prod.ext (by omega) (by omega)
              rwa [heq] at hw3_win
            have hbd2 : DistEdge (2 * (k + 3)) (M - 2, M - 1) (k + 1) := by unfold DistEdge; dsimp; omega
            rcases hw3_win' with ⟨wk3, q3, hmv3, _, hrep3⟩
            rcases hmv3 with ⟨hq3e, _, hkw3, _, _, _⟩ | ⟨hw3e, hoq3, hne_q3w, hne_q3b, hrq3⟩
            · subst q3
              have hw3x := hkw3.2.1; have hw3y := hkw3.2.2; rw [abs_le] at hw3x hw3y
              have hna3 : NoAtt (0, 2) ((M - 2) + -1, (M - 1) + 1) := by unfold NoAtt; simp; omega
              obtain ⟨hbm3, hneq3, hd3, hnk3⟩ := mk_bmove_delta wk3 (0, 2) (M - 2, M - 1) (-1) 1 hbd2
                (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
                hna3 (Or.inr (Or.inl (by simp; omega)))
              exact phi_not_win k wk3 (0, 2) _ hd3 hnk3 hneq3
                (Or.inr (Or.inl ⟨by simp; omega, fun ht => by unfold ThreatXm at ht; simp at ht; omega⟩)) (hrep3 _ hbm3).2
            · subst wk3
              by_cases htx3 : ThreatXm q3 (M - 2, M - 1)
              · have hnr3 : ¬ NoAtt (0, 2) q3 := fun h => not_reach_of_noAtt h hrq3
                have hq3_eq : q3 = (M - 4, M - 2) := by
                  unfold ThreatXm at htx3; simp only [NoAtt] at hnr3; simp at htx3
                  exact Prod.ext (by omega) (by omega)
                subst q3
                have hna3 : NoAtt (M - 4, M - 2) ((M - 2) + 1, (M - 1) + 1) := by unfold NoAtt; simp; omega
                obtain ⟨hbm3, hneq3, hd3, hnk3⟩ := mk_bmove_delta wk2 (M - 4, M - 2) (M - 2, M - 1) 1 1 hbd2
                  (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
                  hna3 (Or.inr (Or.inl (by simp; omega)))
                have hsi3 : SurvInv k wk2 (M - 4, M - 2) ((M - 2) + 1, (M - 1) + 1) :=
                  ⟨hnk3, hneq3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨by omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)))))⟩
                exact surv_not_win k wk2 (M - 4, M - 2) _ hd3 hsi3 (hrep3 _ hbm3).2
              · rcases qmove_from_high_u_not_threat hbd2 (by simp; omega) hoq3 hne_q3w hne_q3b (by omega) htx3 with
                  ⟨b, hbm, hcap⟩ | ⟨b, hbm, hneq, hde, hnk', hphi'⟩
                · exact (hrep3 b hbm).1 hcap
                · exact phi_not_win k wk2 q3 b hde hnk' hneq hphi' (hrep3 b hbm).2
      · -- Subcase 2b: Move 2 is q-move (0, 2) → q2, wk2 = wk1
        subst wk2
        by_cases hy1 : wk1.2 ≤ 0
        · rcases qmove_from_diag_to_surv hbd1 (by omega) (by simp; omega) (by simp; omega) hoq2 hne_q2w hne_q2b
            (Or.inr (Or.inr ⟨fun h => not_reach_of_noAtt (by unfold NoAtt; simp; omega) (h ▸ hrq2),
                             fun h => not_reach_of_noAtt (by unfold NoAtt; simp; omega) (h ▸ hrq2)⟩)) with
            ⟨b, hbm, hcap⟩ | ⟨b, hbm, _, hde, hsi⟩
          · exact (hrep2 b hbm).1 hcap
          · exact surv_not_win (k + 1) wk1 q2 b hde hsi (hrep2 b hbm).2
        · by_cases hx1 : wk1.1 ≥ 2 * M - 1
          · by_cases htx2 : ThreatXm q2 (M - 1, M - 1)
            · have hnr2 : ¬ NoAtt (0, 2) q2 := fun h => not_reach_of_noAtt h hrq2
              have hq2_eq : q2 = (M - 3, M - 1) := by
                unfold ThreatXm at htx2; simp only [NoAtt] at hnr2; simp at htx2
                exact Prod.ext (by omega) (by omega)
              subst q2
              have hna2 : NoAtt (M - 3, M - 1) ((M - 1) + 1, (M - 1) + 1) := by unfold NoAtt; simp; omega
              obtain ⟨hbm2, hneq2, hd2, hnk2⟩ := mk_bmove_delta wk1 (M - 3, M - 1) (M - 1, M - 1) 1 1 hbd1
                (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
                hna2 (Or.inr (Or.inl (by simp; omega)))
              have hsi2 : SurvInv (k + 1) wk1 (M - 3, M - 1) ((M - 1) + 1, (M - 1) + 1) :=
                ⟨hnk2, hneq2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨by omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)))))⟩
              exact surv_not_win (k + 1) wk1 (M - 3, M - 1) _ hd2 hsi2 (hrep2 _ hbm2).2
            · rcases qmove_from_high_u_not_threat hbd1 (by simp; omega) hoq2 hne_q2w hne_q2b (by omega) htx2 with
                ⟨b, hbm, hcap⟩ | ⟨b, hbm, hneq, hde, hnk', hphi'⟩
              · exact (hrep2 b hbm).1 hcap
              · exact phi_not_win (k + 1) wk1 q2 b hde hnk' hneq hphi' (hrep2 b hbm).2
          · -- wk1 = (2*M - 2, 1)
            by_cases hkq2 : KAdj (M - 1, M - 1) q2
            · have hx := hkq2.2.1; have hy := hkq2.2.2; rw [abs_le] at hx hy; simp only at hx hy
              exact (hrep2 q2 ⟨hoq2, hkq2, hne_q2w, (not_kadj_of_gap (a := q2) (b := wk1) (Or.inr (Or.inl (by omega)))).2, Or.inl rfl⟩).1 rfl
            · have try_left : ∀ (dy : ℤ), -1 ≤ dy → dy ≤ 1 →
                  NoAtt q2 ((M - 1) + -1, (M - 1) + dy) →
                  ¬ ThreatXm q2 ((M - 1) + -1, (M - 1) + dy) → False := by
                intro dy hy1' hy2' hna hnt
                obtain ⟨hbm2, hneq2, hd2, hnk2⟩ := mk_bmove_delta wk1 q2 (M - 1, M - 1) (-1) dy hbd1
                  (Or.inl (by omega)) (by omega) (by omega) hy1' hy2' hna (Or.inr (Or.inl (by simp; omega)))
                exact phi_not_win (k + 1) wk1 q2 _ hd2 hnk2 hneq2
                  (Or.inr (Or.inl ⟨by simp; omega, fun ht => False.elim (hnt ht)⟩)) (hrep2 _ hbm2).2
              by_cases c1 : NoAtt q2 ((M - 1) + -1, (M - 1) + 1) ∧ ¬ ThreatXm q2 ((M - 1) + -1, (M - 1) + 1)
              · exact try_left 1 (by omega) (by omega) c1.1 c1.2
              · by_cases c2 : NoAtt q2 ((M - 1) + -1, (M - 1) + 0) ∧ ¬ ThreatXm q2 ((M - 1) + -1, (M - 1) + 0)
                · exact try_left 0 (by omega) (by omega) c2.1 c2.2
                · by_cases c3 : NoAtt q2 ((M - 1) + -1, (M - 1) + -1) ∧ ¬ ThreatXm q2 ((M - 1) + -1, (M - 1) + -1)
                  · exact try_left (-1) (by omega) (by omega) c3.1 c3.2
                  · by_cases c4 : NoAtt q2 ((M - 1) + 0, (M - 1) + 1) ∧ q2.1 < M - 1 ∧ q2.2 < M ∧ (M - 1 - q2.1) + (M - q2.2) ≥ 4
                    · obtain ⟨hbm2, hneq2, hd2, hnk2⟩ := mk_bmove_delta wk1 q2 (M - 1, M - 1) 0 1 hbd1
                        (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega) c4.1 (Or.inr (Or.inl (by simp; omega)))
                      have hsi2 : SurvInv (k + 1) wk1 q2 ((M - 1) + 0, (M - 1) + 1) :=
                        ⟨hnk2, hneq2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                          ⟨by omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)))))⟩
                      exact surv_not_win (k + 1) wk1 q2 _ hd2 hsi2 (hrep2 _ hbm2).2
                    · -- Must be Case C: q2 = (M - 3, M - 1)!
                      have hnr2 : ¬ NoAtt (0, 2) q2 := fun h => not_reach_of_noAtt h hrq2
                      have hgap2 := not_kadj_coords hkq2 hne_q2b.symm
                      have hq2_eq : q2 = (M - 3, M - 1) := by
                        simp only [NoAtt, ThreatXm] at c1 c2 c3 c4 hnr2 hgap2
                        exact Prod.ext (by omega) (by omega)
                      subst q2
                      have hna2 : NoAtt (M - 3, M - 1) ((M - 1) + 1, (M - 1) + 1) := by unfold NoAtt; simp; omega
                      obtain ⟨hbm2, _, hd2, _⟩ := mk_bmove_delta wk1 (M - 3, M - 1) (M - 1, M - 1) 1 1 hbd1
                        (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) hna2 (Or.inr (Or.inl (by simp; omega)))
                      have hw3_win : Win (2 * (k + 3)) (k + 1) wk1 (M - 3, M - 1) (M, M) := by
                        have heq : ((M - 1) + 1, (M - 1) + 1) = (M, M) := Prod.ext (by omega) (by omega)
                        have h := (hrep2 _ hbm2).2
                        rwa [heq] at h
                      have hbd2 : DistEdge (2 * (k + 3)) (M, M) (k + 1) := by unfold DistEdge; dsimp; omega
                      rcases hw3_win with ⟨wk3, q3, hmv3, _, hrep3⟩
                      rcases hmv3 with ⟨hq3e, _, hkw3, _, _, _⟩ | ⟨hw3e, hoq3, hne_q3w, hne_q3b, _⟩
                      · subst q3
                        have hw3x := hkw3.2.1; have hw3y := hkw3.2.2; rw [abs_le] at hw3x hw3y
                        have hna3 : NoAtt (M - 3, M - 1) (M + 0, M + 1) := by unfold NoAtt; simp; omega
                        obtain ⟨hbm3, hneq3, hd3, hnk3⟩ := mk_bmove_delta wk3 (M - 3, M - 1) (M, M) 0 1 hbd2
                          (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
                          hna3 (Or.inr (Or.inr (Or.inl (by simp; omega))))
                        exact phi_not_win k wk3 (M - 3, M - 1) _ hd3 hnk3 hneq3
                          (Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht => by unfold ThreatYp at ht; dsimp at ht; omega⟩))) (hrep3 _ hbm3).2
                      · subst wk3
                        rcases qmove_from_diag_to_surv hbd2 (by omega) (by simp; omega) (by simp; omega) hoq3 hne_q3w hne_q3b
                          (Or.inr (Or.inl (by simp; omega))) with
                          ⟨b, hbm, hcap⟩ | ⟨b, hbm, _, hde, hsi⟩
                        · exact (hrep3 b hbm).1 hcap
                        · exact surv_not_win k wk1 q3 b hde hsi (hrep3 b hbm).2
    · -- Case 1: Move 1 is q-move (0, 2) → q1, wk1 = (2*M - 1, 0)
      subst wk1
      by_cases hkq1 : KAdj (M - 1, M) q1
      · have hx := hkq1.2.1; have hy := hkq1.2.2; rw [abs_le] at hx hy; simp only at hx hy
        exact (hrep1 q1 ⟨hoq1, hkq1, hne_q1w, (not_kadj_of_gap (a := q1) (b := (2 * M - 1, 0)) (Or.inr (Or.inl (by simp; omega)))).2, Or.inl rfl⟩).1 rfl
      · by_cases hspec : q1 = (0, 0) ∨ q1 = (1, 1) ∨ q1 = (2, 2)
        · -- Subcase 1b: q1 ∈ {(0, 0), (1, 1), (2, 2)}, Black plays b1 = (M, M - 1)
          have hq1b : q1.1 = q1.2 ∧ 0 ≤ q1.1 ∧ q1.1 ≤ 2 := by
            rcases hspec with rfl | rfl | rfl <;> simp
          have hna1 : NoAtt q1 ((M - 1) + 1, M + -1) := by unfold NoAtt; simp; omega
          obtain ⟨hbm1, _, _, _⟩ := mk_bmove_delta (2 * M - 1, 0) q1 (M - 1, M) 1 (-1) hd0
            (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
            hna1 (Or.inr (Or.inl (by simp; omega)))
          have hw2_win : Win (2 * (k + 3)) (k + 2) (2 * M - 1, 0) q1 (M, M - 1) := by
            have heq : ((M - 1) + 1, M + -1) = (M, M - 1) := Prod.ext (by omega) (by omega)
            have h := (hrep1 _ hbm1).2
            rwa [heq] at h
          have hbd1 : DistEdge (2 * (k + 3)) (M, M - 1) (k + 2) := by unfold DistEdge; dsimp; omega
          rcases hw2_win with ⟨wk2, q2, hmv2, _, hrep2⟩
          rcases hmv2 with ⟨hq2e, _, hkw2, _, _, _⟩ | ⟨hw2e, hoq2, hne_q2w, hne_q2b, hrq2⟩
          · subst q2
            have hw2x := hkw2.2.1; have hw2y := hkw2.2.2; rw [abs_le] at hw2x hw2y; dsimp only at hw2x hw2y
            have hna2 : NoAtt q1 (M + -1, (M - 1) + 1) := by unfold NoAtt; simp; omega
            obtain ⟨hbm2, hneq2, hd2, hnk2⟩ := mk_bmove_delta wk2 q1 (M, M - 1) (-1) 1 hbd1
              (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
              hna2 (Or.inr (Or.inl (by simp; omega)))
            have hsi2 : SurvInv (k + 1) wk2 q1 (M + -1, (M - 1) + 1) :=
              ⟨hnk2, hneq2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨by omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩)))))⟩
            exact surv_not_win (k + 1) wk2 q1 _ hd2 hsi2 (hrep2 _ hbm2).2
          · subst wk2
            rcases qmove_from_diag_to_surv hbd1 (by omega) (by simp; omega) (by simp; omega) hoq2 hne_q2w hne_q2b
              (Or.inr (Or.inr ⟨fun h => not_reach_of_noAtt (by unfold NoAtt; simp; omega) (h ▸ hrq2),
                               fun h => not_reach_of_noAtt (by unfold NoAtt; simp; omega) (h ▸ hrq2)⟩)) with
              ⟨b, hbm, hcap⟩ | ⟨b, hbm, _, hde, hsi⟩
            · exact (hrep2 b hbm).1 hcap
            · exact surv_not_win (k + 1) (2 * M - 1, 0) q2 b hde hsi (hrep2 b hbm).2
        · -- Subcase 1c: q1 ∉ {(0,0),(1,1),(2,2)}, apply even_qmove_dichotomy!
          have hnr1 : ¬ NoAtt (0, 2) q1 := fun h => not_reach_of_noAtt h hrq1
          push Not at hspec
          rcases even_qmove_dichotomy (M := M) (by omega) hnr1 hkq1 hne_q1b hspec.1 hspec.2.1 hspec.2.2 with
            ⟨hna1, htA⟩ | ⟨hna1, htB⟩
          · -- Branch A: Black plays b1 = (M - 1, M - 1)
            have hna1' : NoAtt q1 ((M - 1) + 0, M + -1) := by simpa [sub_eq_add_neg] using hna1
            obtain ⟨hbm1, _, _, _⟩ := mk_bmove_delta (2 * M - 1, 0) q1 (M - 1, M) 0 (-1) hd0
              (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
              hna1' (Or.inr (Or.inl (by simp; omega)))
            have hw2_win : Win (2 * (k + 3)) (k + 2) (2 * M - 1, 0) q1 (M - 1, M - 1) := by
              have heq : ((M - 1) + 0, M + -1) = (M - 1, M - 1) := Prod.ext (by omega) (by omega)
              have h := (hrep1 _ hbm1).2
              rwa [heq] at h
            have hbd1 : DistEdge (2 * (k + 3)) (M - 1, M - 1) (k + 2) := by unfold DistEdge; dsimp; omega
            rcases hw2_win with ⟨wk2, q2, hmv2, _, hrep2⟩
            rcases hmv2 with ⟨hq2e, _, hkw2, _, _, _⟩ | ⟨hw2e, hoq2, hne_q2w, hne_q2b, _⟩
            · subst q2
              have hw2x := hkw2.2.1; have hw2y := hkw2.2.2; rw [abs_le] at hw2x hw2y; dsimp only at hw2x hw2y
              have finA : ∀ (dy : ℤ), -1 ≤ dy → dy ≤ 1 →
                  NoAtt q1 ((M - 1) + -1, (M - 1) + dy) → ¬ ThreatXm q1 ((M - 1) + -1, (M - 1) + dy) → False := by
                intro dy hy1' hy2' hna hnt
                obtain ⟨hbm2, hneq2, hd2, hnk2⟩ := mk_bmove_delta wk2 q1 (M - 1, M - 1) (-1) dy hbd1
                  (Or.inl (by omega)) (by omega) (by omega) hy1' hy2' hna (Or.inr (Or.inl (by simp; omega)))
                exact phi_not_win (k + 1) wk2 q1 _ hd2 hnk2 hneq2
                  (Or.inr (Or.inl ⟨by simp; omega, fun ht => False.elim (hnt ht)⟩)) (hrep2 _ hbm2).2
              rcases htA with ⟨ha, hnt⟩ | ⟨ha, hnt⟩ | ⟨ha, hnt⟩
              · exact finA 1 (by omega) (by omega) (by have heq : ((M - 1) + -1, (M - 1) + 1) = (M - 2, M) := Prod.ext (by omega) (by omega); rwa [heq])
                  (by have heq : ((M - 1) + -1, (M - 1) + 1) = (M - 2, M) := Prod.ext (by omega) (by omega); rwa [heq])
              · exact finA 0 (by omega) (by omega) (by have heq : ((M - 1) + -1, (M - 1) + 0) = (M - 2, M - 1) := Prod.ext (by omega) (by omega); rwa [heq])
                  (by have heq : ((M - 1) + -1, (M - 1) + 0) = (M - 2, M - 1) := Prod.ext (by omega) (by omega); rwa [heq])
              · exact finA (-1) (by omega) (by omega) (by have heq : ((M - 1) + -1, (M - 1) + -1) = (M - 2, M - 2) := Prod.ext (by omega) (by omega); rwa [heq])
                  (by have heq : ((M - 1) + -1, (M - 1) + -1) = (M - 2, M - 2) := Prod.ext (by omega) (by omega); rwa [heq])
            · subst wk2
              rcases qmove_from_diag_to_surv hbd1 (by omega) (by simp; omega) (by simp; omega) hoq2 hne_q2w hne_q2b
                (Or.inl (by simp; omega)) with
                ⟨b, hbm, hcap⟩ | ⟨b, hbm, _, hde, hsi⟩
              · exact (hrep2 b hbm).1 hcap
              · exact surv_not_win (k + 1) (2 * M - 1, 0) q2 b hde hsi (hrep2 b hbm).2
          · -- Branch B: Black plays b1 = (M, M)
            have hna1' : NoAtt q1 ((M - 1) + 1, M + 0) := by
              have heq : ((M - 1) + 1, M + 0) = (M, M) := Prod.ext (by omega) (by omega)
              rwa [heq]
            obtain ⟨hbm1, _, _, _⟩ := mk_bmove_delta (2 * M - 1, 0) q1 (M - 1, M) 1 0 hd0
              (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
              hna1' (Or.inr (Or.inl (by simp; omega)))
            have hw2_win : Win (2 * (k + 3)) (k + 2) (2 * M - 1, 0) q1 (M, M) := by
              have heq : ((M - 1) + 1, M + 0) = (M, M) := Prod.ext (by omega) (by omega)
              have h := (hrep1 _ hbm1).2
              rwa [heq] at h
            have hbd1 : DistEdge (2 * (k + 3)) (M, M) (k + 2) := by unfold DistEdge; dsimp; omega
            rcases hw2_win with ⟨wk2, q2, hmv2, _, hrep2⟩
            rcases hmv2 with ⟨hq2e, _, hkw2, _, _, _⟩ | ⟨hw2e, hoq2, hne_q2w, hne_q2b, _⟩
            · subst q2
              have hw2x := hkw2.2.1; have hw2y := hkw2.2.2; rw [abs_le] at hw2x hw2y; dsimp only at hw2x hw2y
              have finB : ∀ (dx : ℤ), -1 ≤ dx → dx ≤ 1 →
                  NoAtt q1 (M + dx, M + 1) → ¬ ThreatYp q1 (M + dx, M + 1) → False := by
                intro dx hx1' hx2' hna hnt
                obtain ⟨hbm2, hneq2, hd2, hnk2⟩ := mk_bmove_delta wk2 q1 (M, M) dx 1 hbd1
                  (Or.inr (by omega)) hx1' hx2' (by omega) (by omega) hna (Or.inr (Or.inr (Or.inl (by simp; omega))))
                exact phi_not_win (k + 1) wk2 q1 _ hd2 hnk2 hneq2
                  (Or.inr (Or.inr (Or.inl ⟨by simp; omega, fun ht => False.elim (hnt ht)⟩))) (hrep2 _ hbm2).2
              rcases htB with ⟨ha, hnt⟩ | ⟨ha, hnt⟩ | ⟨ha, hnt⟩
              · exact finB (-1) (by omega) (by omega) (by simpa [sub_eq_add_neg] using ha) (by simpa [sub_eq_add_neg] using hnt)
              · exact finB 0 (by omega) (by omega) (by simpa using ha) (by simpa using hnt)
              · exact finB 1 (by omega) (by omega) ha hnt
            · subst wk2
              rcases qmove_from_diag_to_surv hbd1 (by omega) (by simp; omega) (by simp; omega) hoq2 hne_q2w hne_q2b
                (Or.inr (Or.inl (by simp; omega))) with
                ⟨b, hbm, hcap⟩ | ⟨b, hbm, _, hde, hsi⟩
              · exact (hrep2 b hbm).1 hcap
              · exact surv_not_win (k + 1) (2 * M - 1, 0) q2 b hde hsi (hrep2 b hbm).2

theorem lower_bound {n : ℕ} (hn : 10 < n) :
    ∃ wk q bk, Start n wk q bk ∧ ¬ Win n (n / 2) wk q bk := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m]
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]
    exact ⟨_, _, _, lower_bound_even (by omega)⟩
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    exact ⟨_, _, _, lower_bound_odd (by omega)⟩

end LowerBound

section UpperBoundGood

lemma win_of_stage_move {n d : ℕ} (hn : 2 ≤ n) {wk q bk q1 : ℤ × ℤ}
    (hm : WMove n wk q bk wk q1)
    (hns : Attacked wk q1 bk ∨ ∃ b, BMove n wk q1 bk b)
    (hrep : ∀ b, BMove n wk q1 bk b → b ≠ q1 ∧ CanForceDir n wk q1 b d) :
    Win n (d + 2) wk q bk := by
  refine ⟨wk, q1, hm, hns, fun b hb => ?_⟩
  obtain ⟨hne, hcf⟩ := hrep b hb
  exact ⟨hne, win_of_can_force hn hb.1 (fun h => hb.2.2.2.1 (kadj_symm h)) hcf⟩

lemma exists_bmove_of_two {n : ℕ} {wk q bk b1 b2 : ℤ × ℤ}
    (ho1 : OnBoard n b1) (hk1 : KAdj bk b1) (hna1 : NoAtt q b1)
    (ho2 : OnBoard n b2) (hk2 : KAdj bk b2) (hna2 : NoAtt q b2)
    (hsep : ¬ ((b1 = wk ∨ KAdj b1 wk) ∧ (b2 = wk ∨ KAdj b2 wk))) :
    ∃ b, BMove n wk q bk b := by
  by_cases h1 : b1 = wk ∨ KAdj b1 wk
  · have h2 : ¬ (b2 = wk ∨ KAdj b2 wk) := fun h => hsep ⟨h1, h⟩
    exact ⟨b2, ho2, hk2, fun he => h2 (Or.inl he), fun ha => h2 (Or.inr ha), Or.inr (not_attacked_of_noAtt hna2)⟩
  · exact ⟨b1, ho1, hk1, fun he => h1 (Or.inl he), fun ha => h1 (Or.inr ha), Or.inr (not_attacked_of_noAtt hna1)⟩

lemma not_both_kadj_of_box {wk bk b1 b2 : ℤ × ℤ}
    (hne : wk ≠ bk) (hnk : ¬ KAdj wk bk)
    (h : ∀ w : ℤ × ℤ, -1 ≤ b1.1 - w.1 → b1.1 - w.1 ≤ 1 → -1 ≤ b1.2 - w.2 → b1.2 - w.2 ≤ 1 →
                      -1 ≤ b2.1 - w.1 → b2.1 - w.1 ≤ 1 → -1 ≤ b2.2 - w.2 → b2.2 - w.2 ≤ 1 →
                      -1 ≤ w.1 - bk.1 ∧ w.1 - bk.1 ≤ 1 ∧ -1 ≤ w.2 - bk.2 ∧ w.2 - bk.2 ≤ 1) :
    ¬ ((b1 = wk ∨ KAdj b1 wk) ∧ (b2 = wk ∨ KAdj b2 wk)) := by
  intro ⟨h1, h2⟩
  have hb1 : -1 ≤ b1.1 - wk.1 ∧ b1.1 - wk.1 ≤ 1 ∧ -1 ≤ b1.2 - wk.2 ∧ b1.2 - wk.2 ≤ 1 := by
    rcases h1 with rfl | hk
    · omega
    · have hx := hk.2.1; have hy := hk.2.2; rw [abs_le] at hx hy; omega
  have hb2 : -1 ≤ b2.1 - wk.1 ∧ b2.1 - wk.1 ≤ 1 ∧ -1 ≤ b2.2 - wk.2 ∧ b2.2 - wk.2 ≤ 1 := by
    rcases h2 with rfl | hk
    · omega
    · have hx := hk.2.1; have hy := hk.2.2; rw [abs_le] at hx hy; omega
  have hw := h wk hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2 hb2.1 hb2.2.1 hb2.2.2.1 hb2.2.2.2
  exact hnk ⟨hne, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

lemma kadj_mk {a b : ℤ × ℤ} (hne : a.1 ≠ b.1 ∨ a.2 ≠ b.2)
    (hx1 : -1 ≤ a.1 - b.1) (hx2 : a.1 - b.1 ≤ 1)
    (hy1 : -1 ≤ a.2 - b.2) (hy2 : a.2 - b.2 ≤ 1) : KAdj a b :=
  ⟨fun h => by rw [h] at hne; omega, abs_le.mpr ⟨hx1, hx2⟩, abs_le.mpr ⟨hy1, hy2⟩⟩

lemma force_down {n dmax : ℕ} {wk q1 b q2 : ℤ × ℤ}
    (ho : OnBoard n q2) (hnw : q2 ≠ wk) (hnb : q2 ≠ b)
    (hr : Reach (fun s => s = wk ∨ s = b) q1 q2)
    (hd : b.2 ≤ (dmax : ℤ)) (hy : q2.2 = b.2 + 2) (hx : -1 ≤ q2.1 - b.1 ∧ q2.1 - b.1 ≤ 1) :
    CanForceDir n wk q1 b dmax :=
  ⟨q2, Or.inr ⟨rfl, ho, hnw, hnb, hr⟩, Or.inl ⟨hd, hy, abs_le.mpr hx⟩⟩

lemma force_up {n dmax : ℕ} {wk q1 b q2 : ℤ × ℤ}
    (ho : OnBoard n q2) (hnw : q2 ≠ wk) (hnb : q2 ≠ b)
    (hr : Reach (fun s => s = wk ∨ s = b) q1 q2)
    (hd : (n : ℤ) - 1 - b.2 ≤ (dmax : ℤ)) (hy : q2.2 = b.2 - 2) (hx : -1 ≤ q2.1 - b.1 ∧ q2.1 - b.1 ≤ 1) :
    CanForceDir n wk q1 b dmax :=
  ⟨q2, Or.inr ⟨rfl, ho, hnw, hnb, hr⟩, Or.inr (Or.inl ⟨hd, hy, abs_le.mpr hx⟩)⟩

lemma force_left {n dmax : ℕ} {wk q1 b q2 : ℤ × ℤ}
    (ho : OnBoard n q2) (hnw : q2 ≠ wk) (hnb : q2 ≠ b)
    (hr : Reach (fun s => s = wk ∨ s = b) q1 q2)
    (hd : b.1 ≤ (dmax : ℤ)) (hx : q2.1 = b.1 + 2) (hy : -1 ≤ q2.2 - b.2 ∧ q2.2 - b.2 ≤ 1) :
    CanForceDir n wk q1 b dmax :=
  ⟨q2, Or.inr ⟨rfl, ho, hnw, hnb, hr⟩, Or.inr (Or.inr (Or.inl ⟨hd, hx, abs_le.mpr hy⟩))⟩

lemma force_right {n dmax : ℕ} {wk q1 b q2 : ℤ × ℤ}
    (ho : OnBoard n q2) (hnw : q2 ≠ wk) (hnb : q2 ≠ b)
    (hr : Reach (fun s => s = wk ∨ s = b) q1 q2)
    (hd : (n : ℤ) - 1 - b.1 ≤ (dmax : ℤ)) (hx : q2.1 = b.1 - 2) (hy : -1 ≤ q2.2 - b.2 ∧ q2.2 - b.2 ≤ 1) :
    CanForceDir n wk q1 b dmax :=
  ⟨q2, Or.inr ⟨rfl, ho, hnw, hnb, hr⟩, Or.inr (Or.inr (Or.inr ⟨hd, hx, abs_le.mpr hy⟩))⟩

lemma bmove_not_on_vert {n : ℕ} {wk q1 bk b : ℤ × ℤ}
    (hb : BMove n wk q1 bk b) (hx : b.1 = q1.1) (hne : b.2 ≠ q1.2)
    (hclr : ∀ y : ℤ, min q1.2 b.2 < y → y < max q1.2 b.2 → (q1.1, y) ≠ wk) : False := by
  rcases hb.2.2.2.2 with hcap | hnatt
  · exact hne (congrArg Prod.snd hcap)
  · exact hnatt (Or.inl (slide_vert hx hne (fun y h1 h2 hw => hclr y h1 h2 hw)))

lemma bmove_not_on_horiz {n : ℕ} {wk q1 bk b : ℤ × ℤ}
    (hb : BMove n wk q1 bk b) (hy : b.2 = q1.2) (hne : b.1 ≠ q1.1)
    (hclr : ∀ x : ℤ, min q1.1 b.1 < x → x < max q1.1 b.1 → (x, q1.2) ≠ wk) : False := by
  rcases hb.2.2.2.2 with hcap | hnatt
  · exact hne (congrArg Prod.fst hcap)
  · exact hnatt (Or.inl (slide_horiz hy hne (fun x h1 h2 hw => hclr x h1 h2 hw)))

lemma bmove_not_on_diag {n : ℕ} {wk q1 bk b : ℤ × ℤ}
    (hb : BMove n wk q1 bk b) (hd : b.1 - b.2 = q1.1 - q1.2) (hne : b.1 ≠ q1.1)
    (hclr : ∀ x : ℤ, min q1.1 b.1 < x → x < max q1.1 b.1 → (x, x - (q1.1 - q1.2)) ≠ wk) : False := by
  rcases hb.2.2.2.2 with hcap | hnatt
  · exact hne (congrArg Prod.fst hcap)
  · exact hnatt (Or.inl (slide_diag hd hne (fun x h1 h2 hw => hclr x h1 h2 hw)))

lemma bmove_not_on_anti {n : ℕ} {wk q1 bk b : ℤ × ℤ}
    (hb : BMove n wk q1 bk b) (hs : b.1 + b.2 = q1.1 + q1.2) (hne : b.1 ≠ q1.1)
    (hclr : ∀ x : ℤ, min q1.1 b.1 < x → x < max q1.1 b.1 → (x, q1.1 + q1.2 - x) ≠ wk) : False := by
  rcases hb.2.2.2.2 with hcap | hnatt
  · exact hne (congrArg Prod.fst hcap)
  · exact hnatt (Or.inl (slide_anti hs hne (fun x h1 h2 hw => hclr x h1 h2 hw)))

lemma bmove_not_jump12 {n : ℕ} {wk q1 bk b : ℤ × ℤ}
    (hb : BMove n wk q1 bk b)
    (hx : b.1 - q1.1 = 1 ∨ b.1 - q1.1 = -1) (hy : b.2 - q1.2 = 2 ∨ b.2 - q1.2 = -2) : False := by
  rcases hb.2.2.2.2 with hcap | hnatt
  · have := congrArg Prod.fst hcap; omega
  · exact hnatt (Or.inr (Or.inl ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega,
                                  by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)]; omega⟩))

lemma bmove_not_jump21 {n : ℕ} {wk q1 bk b : ℤ × ℤ}
    (hb : BMove n wk q1 bk b)
    (hx : b.1 - q1.1 = 2 ∨ b.1 - q1.1 = -2) (hy : b.2 - q1.2 = 1 ∨ b.2 - q1.2 = -1) : False := by
  rcases hb.2.2.2.2 with hcap | hnatt
  · have := congrArg Prod.fst hcap; omega
  · exact hnatt (Or.inr (Or.inr ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)]; omega,
                                  by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega⟩))

lemma bmove_coords {n : ℕ} {wk q1 bk b : ℤ × ℤ} (hb : BMove n wk q1 bk b) :
    -1 ≤ b.1 - bk.1 ∧ b.1 - bk.1 ≤ 1 ∧ -1 ≤ b.2 - bk.2 ∧ b.2 - bk.2 ≤ 1 ∧ b ≠ bk := by
  have hx := hb.2.1.2.1; have hy := hb.2.1.2.2; rw [abs_le] at hx hy
  exact ⟨by omega, by omega, by omega, by omega, hb.2.1.1.symm⟩

-- ===================== REGIME 1 GOODNESS LEMMAS =====================

-- Shape 1A: file x = bk.1, q1.2 >= bk.2 + 4 or q1.2 <= bk.2 - 2
lemma good_1A {n : ℕ} (hn : 10 < n) {wk q bk q1 : ℤ × ℤ}
    (hob : OnBoard n bk) (hby : bk.2 ≤ (n / 2 : ℕ) - 2)
    (hm : WMove n wk q bk wk q1)
    (hqx : q1.1 = bk.1) (hqy : q1.2 ≥ bk.2 + 4 ∨ q1.2 ≤ bk.2 - 2)
    (hclr : ¬ (wk.1 = bk.1 ∧ min q1.2 (bk.2 - 1) ≤ wk.2 ∧ wk.2 ≤ max q1.2 (bk.2 + 3))) :
    Win n (n / 2 + 1) wk q bk := by
  have heq_m : n / 2 + 1 = (n / 2 - 1) + 2 := by omega
  rw [heq_m]
  unfold OnBoard at hob
  refine win_of_stage_move (by omega) hm ?_ ?_
  · left
    exact Or.inl (slide_vert hqx.symm (by omega) (fun y h1 h2 hw => hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩))
  · intro b hb
    obtain ⟨hbx1, hbx2, hby1, hby2, _⟩ := bmove_coords hb
    have hbnx : b.1 ≠ bk.1 := fun h => bmove_not_on_vert hb (by omega) (by omega)
      (fun y h1 h2 hw => hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
    refine ⟨fun hcap => hbnx (by rw [hcap]; exact hqx), ?_⟩
    refine force_down (q2 := (bk.1, b.2 + 2))
      (by unfold OnBoard; dsimp; omega)
      (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
      (fun h => hbnx (congrArg Prod.fst h).symm)
      (Or.inl (slide_vert (by dsimp; omega) (by dsimp; omega) (fun y h1 h2 hblk => by
        rcases hblk with hw | hbb
        · exact hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
        · exact hbnx (by rw [← hbb]; exact hqx))))
      (by omega) rfl ⟨by dsimp; omega, by dsimp; omega⟩

-- Shape 1B: rank y = bk.2, bk.1 <= n/2 - 2 (via isoSwap + good_1A)
lemma good_1B {n : ℕ} (hn : 10 < n) {wk q bk q1 : ℤ × ℤ}
    (hob : OnBoard n bk) (hbx : bk.1 ≤ (n / 2 : ℕ) - 2)
    (hm : WMove n wk q bk wk q1)
    (hqy : q1.2 = bk.2) (hqx : q1.1 ≥ bk.1 + 4 ∨ q1.1 ≤ bk.1 - 2)
    (hclr : ¬ (wk.2 = bk.2 ∧ min q1.1 (bk.1 - 1) ≤ wk.1 ∧ wk.1 ≤ max q1.1 (bk.1 + 3))) :
    Win n (n / 2 + 1) wk q bk := by
  let I := isoSwap n
  have hw := good_1A hn (I.onBoard bk hob) (by simpa [I, isoSwap] using hbx)
    (I.wmove_iff.mpr hm) (by dsimp [I, isoSwap]; exact hqy) (by dsimp [I, isoSwap]; exact hqx)
    (by dsimp [I, isoSwap]; exact hclr)
  simpa [I.invol] using I.win hw

-- Shape 1C: file x = bk.1 + 1, bk.1 <= n/2, bk.2 <= n/2 - 2
lemma good_1C {n : ℕ} (hn : 10 < n) {wk q bk q1 : ℤ × ℤ}
    (how : OnBoard n wk) (hob : OnBoard n bk) (hne_wb : wk ≠ bk) (hnk_wb : ¬ KAdj wk bk)
    (hbx : bk.1 ≤ (n / 2 : ℕ)) (hby : bk.2 ≤ (n / 2 : ℕ) - 2)
    (hm : WMove n wk q bk wk q1)
    (hqx : q1.1 = bk.1 + 1) (hqy : q1.2 ≥ bk.2 + 4 ∨ q1.2 ≤ bk.2 - 2)
    (hclr : ¬ (wk.1 = bk.1 + 1 ∧ min q1.2 (bk.2 - 1) ≤ wk.2 ∧ wk.2 ≤ max q1.2 (bk.2 + 3)))
    (hno_corner : ¬ (bk.1 = 0 ∧ bk.2 = 0 ∧ wk = (0, 2)))
    (hbot : q1.2 ≤ bk.2 - 3 → 1 ≤ bk.1) :
    Win n (n / 2 + 1) wk q bk := by
  have heq_m : n / 2 + 1 = (n / 2 - 1) + 2 := by omega
  rw [heq_m]
  unfold OnBoard at how hob
  refine win_of_stage_move (by omega) hm ?_ ?_
  · by_cases hkn : q1.2 = bk.2 - 2
    · left
      exact Or.inr (Or.inl ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega,
                             by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)]; omega⟩)
    · right
      by_cases hqhi : q1.2 ≥ bk.2 + 4
      · by_cases hby0 : bk.2 = 0
        · by_cases hbx0 : bk.1 = 0
          · have hnk01 : ¬ KAdj (0, 1) wk := by
              intro hk
              have hx := hk.2.1; have hy := hk.2.2; rw [abs_le] at hx hy; dsimp at hx hy
              have hw_not_1 : ¬ (wk.1 = 1 ∧ -1 ≤ wk.2 ∧ wk.2 ≤ q1.2) := fun h => hclr ⟨by omega, by omega, by omega⟩
              by_cases hw02 : wk = (0, 2)
              · exact hno_corner ⟨hbx0, hby0, hw02⟩
              · by_cases hw01 : wk.1 = 0 ∧ wk.2 = 2
                · exact hw02 (Prod.ext hw01.1 hw01.2)
                · exact hnk_wb (kadj_mk (by by_contra hc; exact hne_wb (Prod.ext (by omega) (by omega)))
                    (by omega) (by omega) (by omega) (by omega))
            refine ⟨(0, 1), by unfold OnBoard; dsimp; omega,
              kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
              fun he => hnk_wb (by rw [← he]; exact kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)),
              hnk01, Or.inr (not_attacked_of_noAtt (by unfold NoAtt; dsimp; omega))⟩
          · exact exists_bmove_of_two (b1 := (bk.1 - 1, 0)) (b2 := (bk.1, 1))
              (by unfold OnBoard; dsimp; omega)
              (kadj_mk (Or.inl (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
              (by unfold NoAtt; dsimp; omega)
              (by unfold OnBoard; dsimp; omega)
              (kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
              (by unfold NoAtt; dsimp; omega)
              (not_both_kadj_of_box hne_wb hnk_wb (fun w _ _ _ _ _ _ _ _ => by dsimp at *; omega))
        · exact exists_bmove_of_two (b1 := (bk.1, bk.2 - 1)) (b2 := (bk.1, bk.2 + 1))
            (by unfold OnBoard; dsimp; omega)
            (kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
            (by unfold NoAtt; dsimp; omega)
            (by unfold OnBoard; dsimp; omega)
            (kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
            (by unfold NoAtt; dsimp; omega)
            (not_both_kadj_of_box hne_wb hnk_wb (fun w _ _ _ _ _ _ _ _ => by dsimp at *; omega))
      · have hbx1 : 1 ≤ bk.1 := hbot (by omega)
        exact exists_bmove_of_two (b1 := (bk.1 - 1, bk.2)) (b2 := (bk.1, bk.2 + 1))
          (by unfold OnBoard; dsimp; omega)
          (kadj_mk (Or.inl (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
          (by unfold NoAtt; dsimp; omega)
          (by unfold OnBoard; dsimp; omega)
          (kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
          (by unfold NoAtt; dsimp; omega)
          (not_both_kadj_of_box hne_wb hnk_wb (fun w _ _ _ _ _ _ _ _ => by dsimp at *; omega))
  · intro b hb
    obtain ⟨hbx1, hbx2, hby1, hby2, _⟩ := bmove_coords hb
    have hob_b := hb.1; unfold OnBoard at hob_b
    have hbnx : b.1 ≠ bk.1 + 1 := fun h => bmove_not_on_vert hb (by omega) (by omega)
      (fun y h1 h2 hw => hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
    refine ⟨fun hcap => hbnx (by rw [hcap]; exact hqx), ?_⟩
    by_cases hbx_eq : b.1 = bk.1
    · refine force_down (q2 := (bk.1 + 1, b.2 + 2))
        (by unfold OnBoard; dsimp; omega)
        (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
        (fun h => hbnx (congrArg Prod.fst h).symm)
        (Or.inl (slide_vert (by dsimp; omega) (by dsimp; omega) (fun y h1 h2 hblk => by
          rcases hblk with hw | hbb
          · exact hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
          · exact hbnx (by rw [← hbb]; exact hqx))))
        (by omega) rfl ⟨by dsimp; omega, by dsimp; omega⟩
    · refine force_left (q2 := (bk.1 + 1, b.2))
        (by unfold OnBoard; dsimp; omega)
        (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
        (fun h => hbnx (congrArg Prod.fst h).symm)
        (Or.inl (slide_vert (by dsimp; omega) (by dsimp; omega) (fun y h1 h2 hblk => by
          rcases hblk with hw | hbb
          · exact hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
          · exact hbnx (by rw [← hbb]; exact hqx))))
        (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩

-- Shape 1C': file x = bk.1 - 1, bk.1 >= n - n/2 - 1, bk.1 <= n - 2, bk.2 <= n/2 - 2 (via isoFlipX + good_1C)
lemma good_1C' {n : ℕ} (hn : 10 < n) {wk q bk q1 : ℤ × ℤ}
    (how : OnBoard n wk) (hob : OnBoard n bk) (hne_wb : wk ≠ bk) (hnk_wb : ¬ KAdj wk bk)
    (hbx_lo : (n : ℤ) - (n / 2 : ℕ) - 1 ≤ bk.1) (hbx_hi : bk.1 ≤ (n : ℤ) - 2) (hby : bk.2 ≤ (n / 2 : ℕ) - 2)
    (hm : WMove n wk q bk wk q1)
    (hqx : q1.1 = bk.1 - 1) (hqy : q1.2 ≥ bk.2 + 4 ∨ q1.2 ≤ bk.2 - 2)
    (hclr : ¬ (wk.1 = bk.1 - 1 ∧ min q1.2 (bk.2 - 1) ≤ wk.2 ∧ wk.2 ≤ max q1.2 (bk.2 + 3))) :
    Win n (n / 2 + 1) wk q bk := by
  let I := isoFlipX n
  have hw := good_1C hn (I.onBoard wk how) (I.onBoard bk hob) (I.ne_iff.mpr hne_wb) (mt I.kadj_iff.mp hnk_wb)
    (by dsimp [I, isoFlipX]; omega) (by dsimp [I, isoFlipX]; exact hby)
    (I.wmove_iff.mpr hm) (by dsimp [I, isoFlipX]; omega) (by dsimp [I, isoFlipX]; exact hqy)
    (by dsimp [I, isoFlipX]; intro ⟨h1, h2, h3⟩; exact hclr ⟨by omega, h2, h3⟩)
    (by dsimp [I, isoFlipX]; intro ⟨h1, _, _⟩; omega)
    (by dsimp [I, isoFlipX]; intro _; omega)
  simpa [I.invol] using I.win hw

-- Shape 1D: rank y = bk.2 + 1, bk.1 <= n/2 - 2, bk.2 <= n/2, q1.1 >= bk.1 + 4 (via isoSwap + good_1C)
lemma good_1D {n : ℕ} (hn : 10 < n) {wk q bk q1 : ℤ × ℤ}
    (how : OnBoard n wk) (hob : OnBoard n bk) (hne_wb : wk ≠ bk) (hnk_wb : ¬ KAdj wk bk)
    (hbx : bk.1 ≤ (n / 2 : ℕ) - 2) (hby : bk.2 ≤ (n / 2 : ℕ))
    (hm : WMove n wk q bk wk q1)
    (hqy : q1.2 = bk.2 + 1) (hqx : q1.1 ≥ bk.1 + 4)
    (hclr : ¬ (wk.2 = bk.2 + 1 ∧ bk.1 - 1 ≤ wk.1 ∧ wk.1 ≤ q1.1))
    (hno_corner : ¬ (bk.1 = 0 ∧ bk.2 = 0 ∧ wk = (2, 0))) :
    Win n (n / 2 + 1) wk q bk := by
  let I := isoSwap n
  have hw := good_1C hn (I.onBoard wk how) (I.onBoard bk hob) (I.ne_iff.mpr hne_wb) (mt I.kadj_iff.mp hnk_wb)
    (by dsimp [I, isoSwap]; exact hby) (by dsimp [I, isoSwap]; exact hbx)
    (I.wmove_iff.mpr hm) (by dsimp [I, isoSwap]; exact hqy) (Or.inl (by dsimp [I, isoSwap]; exact hqx))
    (by dsimp [I, isoSwap]; intro ⟨h1, h2, h3⟩; exact hclr ⟨h1, by omega, by omega⟩)
    (by dsimp [I, isoSwap]; intro ⟨h1, h2, h3⟩; exact hno_corner ⟨h2, h1, Prod.ext (by have := congrArg Prod.snd h3; dsimp at this; exact this) (by have := congrArg Prod.fst h3; dsimp at this; exact this)⟩)
    (by dsimp [I, isoSwap]; omega)
  simpa [I.invol] using I.win hw

-- Shape 1E: q1 = (bk.1, bk.2 + 3), bk.2 <= n/2 - 2, wk != (bk.1, bk.2 + 2)
lemma good_1E {n : ℕ} (hn : 10 < n) {wk q bk : ℤ × ℤ}
    (hob : OnBoard n bk) (hne_wb : wk ≠ bk) (hnk_wb : ¬ KAdj wk bk)
    (hby : bk.2 ≤ (n / 2 : ℕ) - 2)
    (hm : WMove n wk q bk wk (bk.1, bk.2 + 3))
    (hw1 : wk ≠ (bk.1, bk.2 + 2)) :
    Win n (n / 2 + 1) wk q bk := by
  have heq_m : n / 2 + 1 = (n / 2 - 1) + 2 := by omega
  rw [heq_m]
  unfold OnBoard at hob
  have hwk_not_1 : wk ≠ (bk.1, bk.2 + 1) := fun h => hnk_wb (by rw [h]; exact kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
  refine win_of_stage_move (by omega) hm ?_ ?_
  · left
    exact Or.inl (slide_vert rfl (by dsimp; omega) (fun y h1 h2 hw => by
      dsimp at h1 h2
      have : y = bk.2 + 1 ∨ y = bk.2 + 2 := by omega
      rcases this with rfl | rfl
      · exact hwk_not_1 hw.symm
      · exact hw1 hw.symm))
  · intro b hb
    obtain ⟨hbx1, hbx2, hby1, hby2, _⟩ := bmove_coords hb
    have hbnx : b.1 ≠ bk.1 := fun h => bmove_not_on_vert hb h (by dsimp; omega) (fun y h1 h2 hw => by
      dsimp at h1 h2
      have : y = bk.2 ∨ y = bk.2 + 1 ∨ y = bk.2 + 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact hne_wb (by rw [← hw])
      · exact hwk_not_1 hw.symm
      · exact hw1 hw.symm)
    have hbn_hi : b.2 ≠ bk.2 + 1 := fun h => bmove_not_jump12 hb (by dsimp; omega) (by dsimp; omega)
    refine ⟨fun hcap => hbnx (by have := congrArg Prod.fst hcap; dsimp at this; exact this), ?_⟩
    by_cases hb0 : b.2 = bk.2
    · refine force_down (q2 := (bk.1, bk.2 + 2))
        (by unfold OnBoard; dsimp; omega) hw1.symm (fun h => hbnx (congrArg Prod.fst h).symm)
        (Or.inl (slide_step1 (by intro h; have := congrArg Prod.snd h; dsimp at this; omega)
          (abs_le.mpr ⟨by dsimp; omega, by dsimp; omega⟩) (abs_le.mpr ⟨by dsimp; omega, by dsimp; omega⟩)))
        (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
    · refine force_down (q2 := (bk.1, bk.2 + 1))
        (by unfold OnBoard; dsimp; omega) hwk_not_1.symm (fun h => hbnx (congrArg Prod.fst h).symm)
        (Or.inl (slide_step2 0 (-1) (by simp [dirs]) (by dsimp; omega) (by dsimp; omega) (by
          rintro (hw | hbb)
          · exact hw1 (Prod.ext (by have := congrArg Prod.fst hw; dsimp at this; omega) (by have := congrArg Prod.snd hw; dsimp at this; omega))
          · exact hbnx (by have := congrArg Prod.fst hbb; dsimp at this; omega))))
        (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩

-- Shape 1E': q1 = (bk.1 + 1, bk.2 + 3), 1 <= bk.1 <= n/2, 1 <= bk.2 <= n/2 - 2
lemma good_1E' {n : ℕ} (hn : 10 < n) {wk q bk : ℤ × ℤ}
    (hob : OnBoard n bk) (hne_wb : wk ≠ bk) (hnk_wb : ¬ KAdj wk bk)
    (hbx1 : 1 ≤ bk.1) (hbx2 : bk.1 ≤ (n / 2 : ℕ)) (hby1 : 1 ≤ bk.2) (hby2 : bk.2 ≤ (n / 2 : ℕ) - 2)
    (hm : WMove n wk q bk wk (bk.1 + 1, bk.2 + 3))
    (hclr : ¬ (wk.1 = bk.1 + 1 ∧ bk.2 - 1 ≤ wk.2 ∧ wk.2 ≤ bk.2 + 2))
    (hwl : wk ≠ (bk.1, bk.2 + 3)) :
    Win n (n / 2 + 1) wk q bk := by
  have heq_m : n / 2 + 1 = (n / 2 - 1) + 2 := by omega
  rw [heq_m]
  unfold OnBoard at hob
  refine win_of_stage_move (by omega) hm ?_ ?_
  · right
    exact exists_bmove_of_two (b1 := (bk.1 - 1, bk.2)) (b2 := (bk.1, bk.2 - 1))
      (by unfold OnBoard; dsimp; omega)
      (kadj_mk (Or.inl (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
      (by unfold NoAtt; dsimp; omega)
      (by unfold OnBoard; dsimp; omega)
      (kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
      (by unfold NoAtt; dsimp; omega)
      (not_both_kadj_of_box hne_wb hnk_wb (fun w _ _ _ _ _ _ _ _ => by dsimp at *; omega))
  · intro b hb
    obtain ⟨hbx_lo, hbx_hi, hby_lo, hby_hi, hne_b⟩ := bmove_coords hb
    have hbnx : b.1 ≠ bk.1 + 1 := fun h => bmove_not_on_vert hb h (by dsimp; omega)
      (fun y h1 h2 hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
    refine ⟨fun hcap => hbnx (congrArg Prod.fst hcap), ?_⟩
    by_cases hb_eq : b.1 = bk.1
    · have hbn_hi : b.2 ≠ bk.2 + 1 := fun h => bmove_not_jump12 hb (by dsimp; omega) (by dsimp; omega)
      have hb_y : b.2 = bk.2 - 1 := by
        by_contra hc
        have : b = bk := Prod.ext hb_eq (by omega)
        exact hne_b this
      refine force_down (q2 := (bk.1 + 1, bk.2 + 1))
        (by unfold OnBoard; dsimp; omega)
        (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
        (fun h => hbnx (congrArg Prod.fst h).symm)
        (Or.inl (slide_vert rfl (by dsimp; omega) (fun y h1 h2 hblk => by
          rcases hblk with hw | hbb
          · exact hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
          · exact hbnx (by rw [← hbb]))))
        (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
    · by_cases hby_hi' : b.2 = bk.2 + 1
      · refine force_down (q2 := (bk.1, bk.2 + 3))
          (by unfold OnBoard; dsimp; omega) hwl.symm (fun h => by have := congrArg Prod.snd h; dsimp at this; omega)
          (Or.inl (slide_step1 (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)
            (abs_le.mpr ⟨by dsimp; omega, by dsimp; omega⟩) (abs_le.mpr ⟨by dsimp; omega, by dsimp; omega⟩)))
          (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
      · refine force_left (q2 := (bk.1 + 1, b.2))
          (by unfold OnBoard; dsimp; omega)
          (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
          (fun h => hbnx (congrArg Prod.fst h).symm)
          (Or.inl (slide_vert rfl (by dsimp; omega) (fun y h1 h2 hblk => by
            rcases hblk with hw | hbb
            · exact hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
            · exact hbnx (by rw [← hbb]))))
          (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩

-- Shape 1E'': q1 = (bk.1 + 2, bk.2 + 2), 1 <= bk.1 <= n/2 - 1, bk.2 <= n/2 - 2, wk = (bk.1 + 1, bk.2 + 2)
lemma good_1E'' {n : ℕ} (hn : 10 < n) {wk q bk : ℤ × ℤ}
    (hob : OnBoard n bk) (hbx1 : 1 ≤ bk.1) (hbx2 : bk.1 ≤ (n / 2 : ℕ) - 1) (hby : bk.2 ≤ (n / 2 : ℕ) - 2)
    (hwk : wk = (bk.1 + 1, bk.2 + 2))
    (hm : WMove n wk q bk wk (bk.1 + 2, bk.2 + 2)) :
    Win n (n / 2 + 1) wk q bk := by
  have heq_m : n / 2 + 1 = (n / 2 - 1) + 2 := by omega
  rw [heq_m]
  unfold OnBoard at hob
  subst hwk
  refine win_of_stage_move (by omega) hm ?_ ?_
  · left
    exact Or.inl (slide_step2 (-1) (-1) (by simp [dirs]) (by dsimp; omega) (by dsimp; omega)
      (fun h => by have := congrArg Prod.snd h; dsimp at this; omega))
  · intro b hb
    obtain ⟨hbx_lo, hbx_hi, hby_lo, hby_hi, hne_b⟩ := bmove_coords hb
    have hnot_w1 : ¬ (b.1 = bk.1 ∧ b.2 = bk.2 + 1) := fun ⟨h1, h2⟩ =>
      hb.2.2.2.1 (kadj_mk (Or.inl (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
    have hnot_w2 : ¬ (b.1 = bk.1 + 1 ∧ b.2 = bk.2 + 1) := fun ⟨h1, h2⟩ =>
      hb.2.2.2.1 (kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
    have hnot_kn : ¬ (b.1 = bk.1 + 1 ∧ b.2 = bk.2) := fun ⟨h1, h2⟩ =>
      bmove_not_jump12 hb (by dsimp; omega) (by dsimp; omega)
    have hnot_dg : ¬ (b.1 = bk.1 - 1 ∧ b.2 = bk.2 - 1) := fun ⟨h1, h2⟩ =>
      bmove_not_on_diag hb (by dsimp; omega) (by dsimp; omega)
        (fun x hx1 hx2 hw => by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega)
    refine ⟨fun hcap => by have := congrArg Prod.fst hcap; dsimp at this; omega, ?_⟩
    by_cases h1 : b.1 = bk.1 + 1 ∧ b.2 = bk.2 - 1
    · refine force_down (q2 := (bk.1 + 2, bk.2 + 1))
        (by unfold OnBoard; dsimp; omega)
        (fun h => by have := congrArg Prod.fst h; dsimp at this; omega)
        (fun h => by have := congrArg Prod.fst h; dsimp at this; omega)
        (Or.inl (slide_step1 (by intro h; have := congrArg Prod.snd h; dsimp at this; omega)
          (abs_le.mpr ⟨by dsimp; omega, by dsimp; omega⟩) (abs_le.mpr ⟨by dsimp; omega, by dsimp; omega⟩)))
        (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
    · by_cases h2 : b.1 = bk.1 ∧ b.2 = bk.2 - 1
      · refine force_down (q2 := (bk.1 + 1, bk.2 + 1))
          (by unfold OnBoard; dsimp; omega)
          (fun h => by have := congrArg Prod.snd h; dsimp at this; omega)
          (fun h => by have := congrArg Prod.fst h; dsimp at this; omega)
          (Or.inl (slide_step1 (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)
            (abs_le.mpr ⟨by dsimp; omega, by dsimp; omega⟩) (abs_le.mpr ⟨by dsimp; omega, by dsimp; omega⟩)))
          (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
      · by_cases h3 : b.1 = bk.1 - 1 ∧ b.2 = bk.2 + 1
        · refine force_down (q2 := (bk.1, bk.2 + 3))
            (by unfold OnBoard; dsimp; omega)
            (fun h => by have := congrArg Prod.fst h; dsimp at this; omega)
            (fun h => by have := congrArg Prod.fst h; dsimp at this; omega)
            (Or.inr (Or.inr ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)]; dsimp; omega,
                             by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; dsimp; omega⟩))
            (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
        · have h4 : b.1 = bk.1 - 1 ∧ b.2 = bk.2 := by
            by_contra hc
            have : b = bk := Prod.ext (by omega) (by omega)
            exact hne_b this
          refine force_left (q2 := (bk.1 + 1, bk.2))
            (by unfold OnBoard; dsimp; omega)
            (fun h => by have := congrArg Prod.snd h; dsimp at this; omega)
            (fun h => by have := congrArg Prod.fst h; dsimp at this; omega)
            (Or.inr (Or.inl ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; dsimp; omega,
                             by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)]; dsimp; omega⟩))
            (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩

-- Shape 1E''': q1 = (bk.1 + 2, bk.2 + 3), bk.1 <= n/2, bk.2 <= n/2 - 2, wk = (bk.1 + 1, bk.2 + 3)
lemma good_1E''' {n : ℕ} (hn : 10 < n) {wk q bk : ℤ × ℤ}
    (hob : OnBoard n bk) (hbx : bk.1 ≤ (n / 2 : ℕ)) (hby : bk.2 ≤ (n / 2 : ℕ) - 2)
    (hwk : wk = (bk.1 + 1, bk.2 + 3))
    (hm : WMove n wk q bk wk (bk.1 + 2, bk.2 + 3)) :
    Win n (n / 2 + 1) wk q bk := by
  have heq_m : n / 2 + 1 = (n / 2 - 1) + 2 := by omega
  rw [heq_m]
  unfold OnBoard at hob
  subst hwk
  refine win_of_stage_move (by omega) hm ?_ ?_
  · right
    refine ⟨(bk.1 + 1, bk.2), by unfold OnBoard; dsimp; omega,
      kadj_mk (Or.inl (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
      by intro h; have := congrArg Prod.snd h; dsimp at this; omega,
      (not_kadj_of_gap (a := (bk.1 + 1, bk.2)) (b := (bk.1 + 1, bk.2 + 3)) (Or.inr (Or.inr (Or.inr (by dsimp; omega))))).2,
      Or.inr (not_attacked_of_noAtt (by unfold NoAtt; dsimp; omega))⟩
  · intro b hb
    obtain ⟨hbx_lo, hbx_hi, hby_lo, hby_hi, hne_b⟩ := bmove_coords hb
    have hnot_kn : ¬ (b.1 = bk.1 + 1 ∧ b.2 = bk.2 + 1) := fun ⟨h1, h2⟩ =>
      bmove_not_jump12 hb (by dsimp; omega) (by dsimp; omega)
    have hnot_d1 : ¬ (b.1 = bk.1 ∧ b.2 = bk.2 + 1) := fun ⟨h1, h2⟩ =>
      bmove_not_on_diag hb (by dsimp; omega) (by dsimp; omega)
        (fun x hx1 hx2 hw => by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega)
    have hnot_d2 : ¬ (b.1 = bk.1 - 1 ∧ b.2 = bk.2) := fun ⟨h1, h2⟩ =>
      bmove_not_on_diag hb (by dsimp; omega) (by dsimp; omega)
        (fun x hx1 hx2 hw => by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega)
    refine ⟨fun hcap => by have := congrArg Prod.snd hcap; dsimp at this; omega, ?_⟩
    by_cases h1 : b.1 = bk.1 + 1 ∧ b.2 = bk.2
    · refine force_down (q2 := (bk.1 + 2, bk.2 + 2))
        (by unfold OnBoard; dsimp; omega)
        (fun h => by have := congrArg Prod.fst h; dsimp at this; omega)
        (fun h => by have := congrArg Prod.fst h; dsimp at this; omega)
        (Or.inl (slide_step1 (by intro h; have := congrArg Prod.snd h; dsimp at this; omega)
          (abs_le.mpr ⟨by dsimp; omega, by dsimp; omega⟩) (abs_le.mpr ⟨by dsimp; omega, by dsimp; omega⟩)))
        (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
    · by_cases h2 : b.1 = bk.1 + 1 ∧ b.2 = bk.2 - 1
      · refine force_down (q2 := (bk.1 + 2, bk.2 + 1))
          (by unfold OnBoard; dsimp; omega)
          (fun h => by have := congrArg Prod.fst h; dsimp at this; omega)
          (fun h => by have := congrArg Prod.fst h; dsimp at this; omega)
          (Or.inl (slide_step2 0 (-1) (by simp [dirs]) (by dsimp; omega) (by dsimp; omega) (by
            rintro (hw | hbb) <;> (have := congrArg Prod.fst (by assumption); dsimp at this; omega))))
          (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
      · by_cases h3 : b.1 = bk.1 ∧ b.2 = bk.2 - 1
        · refine force_down (q2 := (bk.1 + 1, bk.2 + 1))
            (by unfold OnBoard; dsimp; omega)
            (fun h => by have := congrArg Prod.snd h; dsimp at this; omega)
            (fun h => by have := congrArg Prod.fst h; dsimp at this; omega)
            (Or.inr (Or.inl ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; dsimp; omega,
                             by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)]; dsimp; omega⟩))
            (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
        · by_cases h4 : b.1 = bk.1 - 1 ∧ b.2 = bk.2 - 1
          · refine force_down (q2 := (bk.1, bk.2 + 1))
              (by unfold OnBoard; dsimp; omega)
              (fun h => by have := congrArg Prod.fst h; dsimp at this; omega)
              (fun h => by have := congrArg Prod.fst h; dsimp at this; omega)
              (Or.inl (slide_step2 (-1) (-1) (by simp [dirs]) (by dsimp; omega) (by dsimp; omega) (by
                rintro (hw | hbb) <;> (have := congrArg Prod.snd (by assumption); dsimp at this; omega))))
              (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
          · have h5 : b.1 = bk.1 - 1 ∧ b.2 = bk.2 + 1 := by
              by_contra hc; exact hne_b (Prod.ext (by omega) (by omega))
            refine force_left (q2 := (bk.1 + 1, bk.2 + 1))
              (by unfold OnBoard; dsimp; omega)
              (fun h => by have := congrArg Prod.snd h; dsimp at this; omega)
              (fun h => by have := congrArg Prod.fst h; dsimp at this; omega)
              (Or.inr (Or.inl ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; dsimp; omega,
                               by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)]; dsimp; omega⟩))
              (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩

-- Corner (0, 0): file x = 2, q1.2 >= 4
lemma good_1corner_x {n : ℕ} (hn : 10 < n) {wk q q1 : ℤ × ℤ}
    (hne_wb : wk ≠ (0, 0)) (hnk_wb : ¬ KAdj wk (0, 0))
    (hm : WMove n wk q (0, 0) wk q1)
    (hqx : q1.1 = 2) (hqy : q1.2 ≥ 4)
    (hclr : ¬ (wk.1 = 2 ∧ 1 ≤ wk.2 ∧ wk.2 ≤ q1.2)) :
    Win n (n / 2 + 1) wk q (0, 0) := by
  have heq_m : n / 2 + 1 = (n / 2 - 1) + 2 := by omega
  rw [heq_m]
  refine win_of_stage_move (by omega) hm ?_ ?_
  · right
    exact exists_bmove_of_two (b1 := (0, 1)) (b2 := (1, 0))
      (by unfold OnBoard; dsimp; omega)
      (kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
      (by unfold NoAtt; dsimp; omega)
      (by unfold OnBoard; dsimp; omega)
      (kadj_mk (Or.inl (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
      (by unfold NoAtt; dsimp; omega)
      (not_both_kadj_of_box hne_wb hnk_wb (fun w _ _ _ _ _ _ _ _ => by dsimp at *; omega))
  · intro b hb
    obtain ⟨hbx1, hbx2, hby1, hby2, hne_b⟩ := bmove_coords hb
    have hob := hb.1; unfold OnBoard at hob; dsimp at hbx1 hbx2 hby1 hby2
    refine ⟨fun hcap => by have := congrArg Prod.fst hcap; omega, ?_⟩
    by_cases hb0 : b.1 = 0
    · refine force_left (q2 := (2, 1))
        (by unfold OnBoard; dsimp; omega)
        (fun hw => hclr ⟨by rw [← hw], by rw [← hw], by rw [← hw]; dsimp; omega⟩)
        (fun h => by have := congrArg Prod.fst h; dsimp at this; omega)
        (Or.inl (slide_vert (by dsimp; omega) (by dsimp; omega) (fun y h1 h2 hblk => by
          rcases hblk with hw | hbb
          · exact hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
          · have := congrArg Prod.fst hbb; dsimp at this; omega)))
        (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
    · refine force_down (q2 := (2, b.2 + 2))
        (by unfold OnBoard; dsimp; omega)
        (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
        (fun h => by have := congrArg Prod.fst h; dsimp at this; omega)
        (Or.inl (slide_vert (by dsimp; omega) (by dsimp; omega) (fun y h1 h2 hblk => by
          rcases hblk with hw | hbb
          · exact hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
          · have := congrArg Prod.fst hbb; dsimp at this; omega)))
        (by omega) rfl ⟨by dsimp; omega, by dsimp; omega⟩

-- Corner (0, 0): rank y = 2, q1.1 >= 4 (via isoSwap + good_1corner_x)
lemma good_1corner_y {n : ℕ} (hn : 10 < n) {wk q q1 : ℤ × ℤ}
    (hne_wb : wk ≠ (0, 0)) (hnk_wb : ¬ KAdj wk (0, 0))
    (hm : WMove n wk q (0, 0) wk q1)
    (hqy : q1.2 = 2) (hqx : q1.1 ≥ 4)
    (hclr : ¬ (wk.2 = 2 ∧ 1 ≤ wk.1 ∧ wk.1 ≤ q1.1)) :
    Win n (n / 2 + 1) wk q (0, 0) := by
  let I := isoSwap n
  have hfix : I.f (0, 0) = (0, 0) := rfl
  have hw := good_1corner_x hn (by rw [← hfix]; exact I.ne_iff.mpr hne_wb) (by rw [← hfix]; exact mt I.kadj_iff.mp hnk_wb)
    (by rw [← hfix]; exact I.wmove_iff.mpr hm) (by dsimp [I, isoSwap]; exact hqy) (by dsimp [I, isoSwap]; exact hqx)
    (by dsimp [I, isoSwap]; exact hclr)
  have hw' := I.win hw; rw [← hfix] at hw'; simpa [I.invol] using hw'

-- ===================== REGIME 2 GOODNESS LEMMAS (n = 2*m, bk = (m-1, m-1)) =====================

lemma good_2_file_m1 {m : ℕ} (hm6 : 6 ≤ m) {wk q q1 : ℤ × ℤ}
    (hm : WMove (2 * m) wk q ((m : ℤ) - 1, (m : ℤ) - 1) wk q1)
    (hqx : q1.1 = (m : ℤ) - 1) (hqy : q1.2 ≥ (m : ℤ) + 3 ∨ q1.2 ≤ (m : ℤ) - 5)
    (hclr : ¬ (wk.1 = (m : ℤ) - 1 ∧ min q1.2 ((m : ℤ) - 2) ≤ wk.2 ∧ wk.2 ≤ max q1.2 ((m : ℤ) + 1))) :
    Win (2 * m) (m + 1) wk q ((m : ℤ) - 1, (m : ℤ) - 1) := by
  have heq_m : m + 1 = (m - 1) + 2 := by omega
  rw [heq_m]
  refine win_of_stage_move (by omega) hm ?_ ?_
  · left
    exact Or.inl (slide_vert (by dsimp; omega) (by dsimp; omega)
      (fun y h1 h2 hw => hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩))
  · intro b hb
    obtain ⟨hbx1, hbx2, hby1, hby2, _⟩ := bmove_coords hb
    dsimp at hbx1 hbx2 hby1 hby2
    have hbnx : b.1 ≠ (m : ℤ) - 1 := fun h => bmove_not_on_vert hb (by omega) (by omega)
      (fun y h1 h2 hw => hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
    refine ⟨fun hcap => hbnx (by rw [hcap]; exact hqx), ?_⟩
    by_cases hby_top : b.2 = (m : ℤ)
    · refine force_up (q2 := ((m : ℤ) - 1, (m : ℤ) - 2))
        (by unfold OnBoard; dsimp; omega)
        (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
        (fun h => hbnx (congrArg Prod.fst h).symm)
        (Or.inl (slide_vert (by dsimp; omega) (by dsimp; omega) (fun y h1 h2 hblk => by
          rcases hblk with hw | hbb
          · exact hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
          · exact hbnx (by rw [← hbb]; exact hqx))))
        (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
    · refine force_down (q2 := ((m : ℤ) - 1, b.2 + 2))
        (by unfold OnBoard; dsimp; omega)
        (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
        (fun h => hbnx (congrArg Prod.fst h).symm)
        (Or.inl (slide_vert (by dsimp; omega) (by dsimp; omega) (fun y h1 h2 hblk => by
          rcases hblk with hw | hbb
          · exact hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
          · exact hbnx (by rw [← hbb]; exact hqx))))
        (by omega) rfl ⟨by dsimp; omega, by dsimp; omega⟩

lemma good_2_rank_m1 {m : ℕ} (hm6 : 6 ≤ m) {wk q q1 : ℤ × ℤ}
    (hm : WMove (2 * m) wk q ((m : ℤ) - 1, (m : ℤ) - 1) wk q1)
    (hqy : q1.2 = (m : ℤ) - 1) (hqx : q1.1 ≥ (m : ℤ) + 3 ∨ q1.1 ≤ (m : ℤ) - 5)
    (hclr : ¬ (wk.2 = (m : ℤ) - 1 ∧ min q1.1 ((m : ℤ) - 2) ≤ wk.1 ∧ wk.1 ≤ max q1.1 ((m : ℤ) + 1))) :
    Win (2 * m) (m + 1) wk q ((m : ℤ) - 1, (m : ℤ) - 1) := by
  let I := isoSwap (2 * m)
  have hfix : I.f ((m : ℤ) - 1, (m : ℤ) - 1) = ((m : ℤ) - 1, (m : ℤ) - 1) := rfl
  have hw := good_2_file_m1 hm6 (by rw [← hfix]; exact I.wmove_iff.mpr hm) (by dsimp [I, isoSwap]; exact hqy)
    (by dsimp [I, isoSwap]; exact hqx) (by dsimp [I, isoSwap]; exact hclr)
  have hw' := I.win hw; rw [← hfix] at hw'; simpa [I.invol] using hw'

lemma good_2_file_m {m : ℕ} (hm6 : 6 ≤ m) {wk q q1 : ℤ × ℤ}
    (hne_wb : wk ≠ ((m : ℤ) - 1, (m : ℤ) - 1)) (hnk_wb : ¬ KAdj wk ((m : ℤ) - 1, (m : ℤ) - 1))
    (hm : WMove (2 * m) wk q ((m : ℤ) - 1, (m : ℤ) - 1) wk q1)
    (hqx : q1.1 = (m : ℤ)) (hqy : q1.2 ≥ (m : ℤ) + 3 ∨ q1.2 ≤ (m : ℤ) - 5)
    (hclr : ¬ (wk.1 = (m : ℤ) ∧ min q1.2 ((m : ℤ) - 2) ≤ wk.2 ∧ wk.2 ≤ max q1.2 ((m : ℤ) + 1))) :
    Win (2 * m) (m + 1) wk q ((m : ℤ) - 1, (m : ℤ) - 1) := by
  have heq_m : m + 1 = (m - 1) + 2 := by omega
  rw [heq_m]
  refine win_of_stage_move (by omega) hm ?_ ?_
  · right
    exact exists_bmove_of_two (b1 := ((m : ℤ) - 1, (m : ℤ) - 2)) (b2 := ((m : ℤ) - 1, (m : ℤ)))
      (by unfold OnBoard; dsimp; omega)
      (kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
      (by unfold NoAtt; dsimp; omega)
      (by unfold OnBoard; dsimp; omega)
      (kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
      (by unfold NoAtt; dsimp; omega)
      (not_both_kadj_of_box hne_wb hnk_wb (fun w _ _ _ _ _ _ _ _ => by dsimp at *; omega))
  · intro b hb
    obtain ⟨hbx1, hbx2, hby1, hby2, _⟩ := bmove_coords hb
    dsimp at hbx1 hbx2 hby1 hby2
    have hbnx : b.1 ≠ (m : ℤ) := fun h => bmove_not_on_vert hb (by omega) (by omega)
      (fun y h1 h2 hw => hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
    refine ⟨fun hcap => hbnx (by rw [hcap]; exact hqx), ?_⟩
    by_cases hbx_lo : b.1 = (m : ℤ) - 2
    · refine force_left (q2 := ((m : ℤ), b.2))
        (by unfold OnBoard; dsimp; omega)
        (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
        (fun h => hbnx (congrArg Prod.fst h).symm)
        (Or.inl (slide_vert (by dsimp; omega) (by dsimp; omega) (fun y h1 h2 hblk => by
          rcases hblk with hw | hbb
          · exact hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
          · exact hbnx (by rw [← hbb]; exact hqx))))
        (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
    · by_cases hby_top : b.2 = (m : ℤ)
      · refine force_up (q2 := ((m : ℤ), (m : ℤ) - 2))
          (by unfold OnBoard; dsimp; omega)
          (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
          (fun h => hbnx (congrArg Prod.fst h).symm)
          (Or.inl (slide_vert (by dsimp; omega) (by dsimp; omega) (fun y h1 h2 hblk => by
            rcases hblk with hw | hbb
            · exact hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
            · exact hbnx (by rw [← hbb]; exact hqx))))
          (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
      · refine force_down (q2 := ((m : ℤ), b.2 + 2))
          (by unfold OnBoard; dsimp; omega)
          (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
          (fun h => hbnx (congrArg Prod.fst h).symm)
          (Or.inl (slide_vert (by dsimp; omega) (by dsimp; omega) (fun y h1 h2 hblk => by
            rcases hblk with hw | hbb
            · exact hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
            · exact hbnx (by rw [← hbb]; exact hqx))))
          (by omega) rfl ⟨by dsimp; omega, by dsimp; omega⟩

lemma good_2_rank_m {m : ℕ} (hm6 : 6 ≤ m) {wk q q1 : ℤ × ℤ}
    (hne_wb : wk ≠ ((m : ℤ) - 1, (m : ℤ) - 1)) (hnk_wb : ¬ KAdj wk ((m : ℤ) - 1, (m : ℤ) - 1))
    (hm : WMove (2 * m) wk q ((m : ℤ) - 1, (m : ℤ) - 1) wk q1)
    (hqy : q1.2 = (m : ℤ)) (hqx : q1.1 ≥ (m : ℤ) + 3 ∨ q1.1 ≤ (m : ℤ) - 5)
    (hclr : ¬ (wk.2 = (m : ℤ) ∧ min q1.1 ((m : ℤ) - 2) ≤ wk.1 ∧ wk.1 ≤ max q1.1 ((m : ℤ) + 1))) :
    Win (2 * m) (m + 1) wk q ((m : ℤ) - 1, (m : ℤ) - 1) := by
  let I := isoSwap (2 * m)
  have hfix : I.f ((m : ℤ) - 1, (m : ℤ) - 1) = ((m : ℤ) - 1, (m : ℤ) - 1) := rfl
  have hw := good_2_file_m hm6 (by rw [← hfix]; exact I.ne_iff.mpr hne_wb) (by rw [← hfix]; exact mt I.kadj_iff.mp hnk_wb)
    (by rw [← hfix]; exact I.wmove_iff.mpr hm) (by dsimp [I, isoSwap]; exact hqy)
    (by dsimp [I, isoSwap]; exact hqx) (by dsimp [I, isoSwap]; exact hclr)
  have hw' := I.win hw; rw [← hfix] at hw'; simpa [I.invol] using hw'

-- ===================== REGIME 3 GOODNESS LEMMAS (n = 2*m + 1, bk = (m, m)) =====================

lemma good_3_file_p1 {m : ℕ} (hm5 : 5 ≤ m) {wk q q1 : ℤ × ℤ}
    (hne_wb : wk ≠ ((m : ℤ), (m : ℤ))) (hnk_wb : ¬ KAdj wk ((m : ℤ), (m : ℤ)))
    (hm : WMove (2 * m + 1) wk q ((m : ℤ), (m : ℤ)) wk q1)
    (hqx : q1.1 = (m : ℤ) + 1) (hqy : q1.2 ≥ (m : ℤ) + 4 ∨ q1.2 ≤ (m : ℤ) - 4)
    (hclr : ¬ (wk.1 = (m : ℤ) + 1 ∧ min q1.2 ((m : ℤ) - 1) ≤ wk.2 ∧ wk.2 ≤ max q1.2 ((m : ℤ) + 1))) :
    Win (2 * m + 1) (m + 1) wk q ((m : ℤ), (m : ℤ)) := by
  have heq_m : m + 1 = (m - 1) + 2 := by omega
  rw [heq_m]
  refine win_of_stage_move (by omega) hm ?_ ?_
  · right
    exact exists_bmove_of_two (b1 := ((m : ℤ), (m : ℤ) - 1)) (b2 := ((m : ℤ), (m : ℤ) + 1))
      (by unfold OnBoard; dsimp; omega)
      (kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
      (by unfold NoAtt; dsimp; omega)
      (by unfold OnBoard; dsimp; omega)
      (kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
      (by unfold NoAtt; dsimp; omega)
      (not_both_kadj_of_box hne_wb hnk_wb (fun w _ _ _ _ _ _ _ _ => by dsimp at *; omega))
  · intro b hb
    obtain ⟨hbx1, hbx2, hby1, hby2, hne_b⟩ := bmove_coords hb
    dsimp at hbx1 hbx2 hby1 hby2
    have hbnx : b.1 ≠ (m : ℤ) + 1 := fun h => bmove_not_on_vert hb (by omega) (by omega)
      (fun y h1 h2 hw => hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
    refine ⟨fun hcap => hbnx (by rw [hcap]; exact hqx), ?_⟩
    by_cases hbx_lo : b.1 = (m : ℤ) - 1
    · refine force_left (q2 := ((m : ℤ) + 1, b.2))
        (by unfold OnBoard; dsimp; omega)
        (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
        (fun h => hbnx (congrArg Prod.fst h).symm)
        (Or.inl (slide_vert (by dsimp; omega) (by dsimp; omega) (fun y h1 h2 hblk => by
          rcases hblk with hw | hbb
          · exact hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
          · exact hbnx (by rw [← hbb]; exact hqx))))
        (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
    · by_cases hby_lo : b.2 = (m : ℤ) - 1
      · refine force_down (q2 := ((m : ℤ) + 1, (m : ℤ) + 1))
          (by unfold OnBoard; dsimp; omega)
          (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
          (fun h => hbnx (congrArg Prod.fst h).symm)
          (Or.inl (slide_vert (by dsimp; omega) (by dsimp; omega) (fun y h1 h2 hblk => by
            rcases hblk with hw | hbb
            · exact hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
            · exact hbnx (by rw [← hbb]; exact hqx))))
          (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
      · have hby_hi : b.2 = (m : ℤ) + 1 := by
          by_contra hc
          exact hne_b (Prod.ext (by omega) (by omega))
        refine force_up (q2 := ((m : ℤ) + 1, (m : ℤ) - 1))
          (by unfold OnBoard; dsimp; omega)
          (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
          (fun h => hbnx (congrArg Prod.fst h).symm)
          (Or.inl (slide_vert (by dsimp; omega) (by dsimp; omega) (fun y h1 h2 hblk => by
            rcases hblk with hw | hbb
            · exact hclr ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
            · exact hbnx (by rw [← hbb]; exact hqx))))
          (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩

lemma good_3_file_m1 {m : ℕ} (hm5 : 5 ≤ m) {wk q q1 : ℤ × ℤ}
    (hne_wb : wk ≠ ((m : ℤ), (m : ℤ))) (hnk_wb : ¬ KAdj wk ((m : ℤ), (m : ℤ)))
    (hm : WMove (2 * m + 1) wk q ((m : ℤ), (m : ℤ)) wk q1)
    (hqx : q1.1 = (m : ℤ) - 1) (hqy : q1.2 ≥ (m : ℤ) + 4 ∨ q1.2 ≤ (m : ℤ) - 4)
    (hclr : ¬ (wk.1 = (m : ℤ) - 1 ∧ min q1.2 ((m : ℤ) - 1) ≤ wk.2 ∧ wk.2 ≤ max q1.2 ((m : ℤ) + 1))) :
    Win (2 * m + 1) (m + 1) wk q ((m : ℤ), (m : ℤ)) := by
  let I := isoFlipX (2 * m + 1)
  have hfix : I.f ((m : ℤ), (m : ℤ)) = ((m : ℤ), (m : ℤ)) := Prod.ext (by dsimp [I, isoFlipX]; omega) rfl
  have hw := good_3_file_p1 hm5 (by rw [← hfix]; exact I.ne_iff.mpr hne_wb) (by rw [← hfix]; exact mt I.kadj_iff.mp hnk_wb)
    (by rw [← hfix]; exact I.wmove_iff.mpr hm) (by dsimp [I, isoFlipX]; omega) (by dsimp [I, isoFlipX]; exact hqy)
    (by dsimp [I, isoFlipX]; intro ⟨h1, h2, h3⟩; exact hclr ⟨by omega, h2, h3⟩)
  have hw' := I.win hw
  rw [← hfix] at hw'
  simpa [I.invol] using hw'

lemma good_3_rank_p1 {m : ℕ} (hm5 : 5 ≤ m) {wk q q1 : ℤ × ℤ}
    (hne_wb : wk ≠ ((m : ℤ), (m : ℤ))) (hnk_wb : ¬ KAdj wk ((m : ℤ), (m : ℤ)))
    (hm : WMove (2 * m + 1) wk q ((m : ℤ), (m : ℤ)) wk q1)
    (hqy : q1.2 = (m : ℤ) + 1) (hqx : q1.1 ≥ (m : ℤ) + 4 ∨ q1.1 ≤ (m : ℤ) - 4)
    (hclr : ¬ (wk.2 = (m : ℤ) + 1 ∧ min q1.1 ((m : ℤ) - 1) ≤ wk.1 ∧ wk.1 ≤ max q1.1 ((m : ℤ) + 1))) :
    Win (2 * m + 1) (m + 1) wk q ((m : ℤ), (m : ℤ)) := by
  let I := isoSwap (2 * m + 1)
  have hfix : I.f ((m : ℤ), (m : ℤ)) = ((m : ℤ), (m : ℤ)) := rfl
  have hw := good_3_file_p1 hm5 (by rw [← hfix]; exact I.ne_iff.mpr hne_wb) (by rw [← hfix]; exact mt I.kadj_iff.mp hnk_wb)
    (by rw [← hfix]; exact I.wmove_iff.mpr hm) (by dsimp [I, isoSwap]; exact hqy) (by dsimp [I, isoSwap]; exact hqx)
    (by dsimp [I, isoSwap]; exact hclr)
  have hw' := I.win hw; rw [← hfix] at hw'; simpa [I.invol] using hw'

lemma good_3_rank_m1 {m : ℕ} (hm5 : 5 ≤ m) {wk q q1 : ℤ × ℤ}
    (hne_wb : wk ≠ ((m : ℤ), (m : ℤ))) (hnk_wb : ¬ KAdj wk ((m : ℤ), (m : ℤ)))
    (hm : WMove (2 * m + 1) wk q ((m : ℤ), (m : ℤ)) wk q1)
    (hqy : q1.2 = (m : ℤ) - 1) (hqx : q1.1 ≥ (m : ℤ) + 4 ∨ q1.1 ≤ (m : ℤ) - 4)
    (hclr : ¬ (wk.2 = (m : ℤ) - 1 ∧ min q1.1 ((m : ℤ) - 1) ≤ wk.1 ∧ wk.1 ≤ max q1.1 ((m : ℤ) + 1))) :
    Win (2 * m + 1) (m + 1) wk q ((m : ℤ), (m : ℤ)) := by
  let I := isoSwap (2 * m + 1)
  have hfix : I.f ((m : ℤ), (m : ℤ)) = ((m : ℤ), (m : ℤ)) := rfl
  have hw := good_3_file_m1 hm5 (by rw [← hfix]; exact I.ne_iff.mpr hne_wb) (by rw [← hfix]; exact mt I.kadj_iff.mp hnk_wb)
    (by rw [← hfix]; exact I.wmove_iff.mpr hm) (by dsimp [I, isoSwap]; exact hqy) (by dsimp [I, isoSwap]; exact hqx)
    (by dsimp [I, isoSwap]; exact hclr)
  have hw' := I.win hw; rw [← hfix] at hw'; simpa [I.invol] using hw'

-- ===================== REGIME 4 GOODNESS LEMMAS (n = 2*m + 1, bk = (m, m - 1)) =====================

lemma good_4_rank_m {m : ℕ} (hm5 : 5 ≤ m) {wk q q1 : ℤ × ℤ}
    (hne_wb : wk ≠ ((m : ℤ), (m : ℤ) - 1)) (hnk_wb : ¬ KAdj wk ((m : ℤ), (m : ℤ) - 1))
    (hm : WMove (2 * m + 1) wk q ((m : ℤ), (m : ℤ) - 1) wk q1)
    (hqy : q1.2 = (m : ℤ)) (hqx : q1.1 ≥ (m : ℤ) + 2 ∨ q1.1 ≤ (m : ℤ) - 2)
    (hclr : ¬ (wk.2 = (m : ℤ) ∧ min q1.1 ((m : ℤ) - 1) ≤ wk.1 ∧ wk.1 ≤ max q1.1 ((m : ℤ) + 1))) :
    Win (2 * m + 1) (m + 1) wk q ((m : ℤ), (m : ℤ) - 1) := by
  have heq_m : m + 1 = (m - 1) + 2 := by omega
  rw [heq_m]
  refine win_of_stage_move (by omega) hm ?_ ?_
  · by_cases hkn : q1.1 = (m : ℤ) + 2 ∨ q1.1 = (m : ℤ) - 2
    · left
      exact Or.inr (Or.inr ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)]; dsimp; omega,
                             by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; dsimp; omega⟩)
    · right
      by_cases hhi : q1.1 ≥ (m : ℤ) + 3
      · exact exists_bmove_of_two (b1 := ((m : ℤ), (m : ℤ) - 2)) (b2 := ((m : ℤ) - 1, (m : ℤ) - 1))
          (by unfold OnBoard; dsimp; omega)
          (kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
          (by unfold NoAtt; dsimp; omega)
          (by unfold OnBoard; dsimp; omega)
          (kadj_mk (Or.inl (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
          (by unfold NoAtt; dsimp; omega)
          (not_both_kadj_of_box hne_wb hnk_wb (fun w _ _ _ _ _ _ _ _ => by dsimp at *; omega))
      · exact exists_bmove_of_two (b1 := ((m : ℤ), (m : ℤ) - 2)) (b2 := ((m : ℤ) + 1, (m : ℤ) - 1))
          (by unfold OnBoard; dsimp; omega)
          (kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
          (by unfold NoAtt; dsimp; omega)
          (by unfold OnBoard; dsimp; omega)
          (kadj_mk (Or.inl (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
          (by unfold NoAtt; dsimp; omega)
          (not_both_kadj_of_box hne_wb hnk_wb (fun w _ _ _ _ _ _ _ _ => by dsimp at *; omega))
  · intro b hb
    obtain ⟨hbx1, hbx2, hby1, hby2, hne_b⟩ := bmove_coords hb
    dsimp at hbx1 hbx2 hby1 hby2
    have hbny : b.2 ≠ (m : ℤ) := fun h => bmove_not_on_horiz hb (by omega) (by omega)
      (fun x h1 h2 hw => hclr ⟨by rw [← hw]; exact hqy, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
    refine ⟨fun hcap => hbny (by rw [hcap]; exact hqy), ?_⟩
    by_cases hby_lo : b.2 = (m : ℤ) - 2
    · refine force_down (q2 := (b.1, (m : ℤ)))
        (by unfold OnBoard; dsimp; omega)
        (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
        (fun h => hbny (congrArg Prod.snd h).symm)
        (Or.inl (slide_horiz (by dsimp; omega) (by dsimp; omega) (fun x h1 h2 hblk => by
          rcases hblk with hw | hbb
          · exact hclr ⟨by rw [← hw]; exact hqy, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
          · exact hbny (by rw [← hbb]; exact hqy))))
        (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
    · by_cases hbx_lo : b.1 = (m : ℤ) - 1
      · refine force_left (q2 := ((m : ℤ) + 1, (m : ℤ)))
          (by unfold OnBoard; dsimp; omega)
          (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
          (fun h => hbny (congrArg Prod.snd h).symm)
          (Or.inl (slide_horiz (by dsimp; omega) (by dsimp; omega) (fun x h1 h2 hblk => by
            rcases hblk with hw | hbb
            · exact hclr ⟨by rw [← hw]; exact hqy, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
            · exact hbny (by rw [← hbb]; exact hqy))))
          (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
      · have hbx_hi : b.1 = (m : ℤ) + 1 := by
          by_contra hc
          exact hne_b (Prod.ext (by omega) (by omega))
        refine force_right (q2 := ((m : ℤ) - 1, (m : ℤ)))
          (by unfold OnBoard; dsimp; omega)
          (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
          (fun h => hbny (congrArg Prod.snd h).symm)
          (Or.inl (slide_horiz (by dsimp; omega) (by dsimp; omega) (fun x h1 h2 hblk => by
            rcases hblk with hw | hbb
            · exact hclr ⟨by rw [← hw]; exact hqy, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
            · exact hbny (by rw [← hbb]; exact hqy))))
          (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩

lemma good_4_main_diag {m : ℕ} (hm5 : 5 ≤ m) {wk q q1 : ℤ × ℤ}
    (hne_wb : wk ≠ ((m : ℤ), (m : ℤ) - 1)) (hnk_wb : ¬ KAdj wk ((m : ℤ), (m : ℤ) - 1))
    (hm : WMove (2 * m + 1) wk q ((m : ℤ), (m : ℤ) - 1) wk q1)
    (hqd : q1.1 = q1.2) (hqx : q1.1 ≥ (m : ℤ) + 1 ∨ q1.1 ≤ (m : ℤ) - 3)
    (hclr : ¬ (wk.1 = wk.2 ∧ min q1.1 ((m : ℤ) - 1) ≤ wk.1 ∧ wk.1 ≤ max q1.1 ((m : ℤ) + 1))) :
    Win (2 * m + 1) (m + 1) wk q ((m : ℤ), (m : ℤ) - 1) := by
  have heq_m : m + 1 = (m - 1) + 2 := by omega
  rw [heq_m]
  refine win_of_stage_move (by omega) hm ?_ ?_
  · by_cases hkn : q1.1 = (m : ℤ) + 1
    · left
      exact Or.inr (Or.inl ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; dsimp; omega,
                             by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)]; dsimp; omega⟩)
    · right
      exact exists_bmove_of_two (b1 := ((m : ℤ) + 1, (m : ℤ) - 1)) (b2 := ((m : ℤ), (m : ℤ) - 2))
        (by unfold OnBoard; dsimp; omega)
        (kadj_mk (Or.inl (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
        (by unfold NoAtt; dsimp; omega)
        (by unfold OnBoard; dsimp; omega)
        (kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
        (by unfold NoAtt; dsimp; omega)
        (not_both_kadj_of_box hne_wb hnk_wb (fun w _ _ _ _ _ _ _ _ => by dsimp at *; omega))
  · intro b hb
    obtain ⟨hbx1, hbx2, hby1, hby2, hne_b⟩ := bmove_coords hb
    dsimp at hbx1 hbx2 hby1 hby2
    have hbnd : b.1 ≠ b.2 := fun h => bmove_not_on_diag hb (by omega) (by omega)
      (fun x h1 h2 hw => hclr ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
                               by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
    refine ⟨fun hcap => hbnd (by rw [hcap]; exact hqd), ?_⟩
    by_cases hby_lo : b.2 = (m : ℤ) - 2
    · refine force_down (q2 := ((m : ℤ), (m : ℤ)))
        (by unfold OnBoard; dsimp; omega)
        (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
        (fun h => hbnd (by rw [← h]))
        (Or.inl (slide_diag (by dsimp; omega) (by dsimp; omega) (fun x h1 h2 hblk => by
          rcases hblk with hw | hbb
          · exact hclr ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
                        by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
          · exact hbnd (by have := congrArg Prod.fst hbb; have := congrArg Prod.snd hbb; dsimp at *; omega))))
        (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
    · by_cases hbx_hi : b.1 = (m : ℤ) + 1
      · refine force_right (q2 := ((m : ℤ) - 1, (m : ℤ) - 1))
          (by unfold OnBoard; dsimp; omega)
          (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
          (fun h => hbnd (by rw [← h]))
          (Or.inl (slide_diag (by dsimp; omega) (by dsimp; omega) (fun x h1 h2 hblk => by
            rcases hblk with hw | hbb
            · exact hclr ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
                          by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
            · exact hbnd (by have := congrArg Prod.fst hbb; have := congrArg Prod.snd hbb; dsimp at *; omega))))
          (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
      · have hbm : b.1 = (m : ℤ) - 1 ∧ b.2 = (m : ℤ) := by
          by_contra hc
          exact hne_b (Prod.ext (by omega) (by omega))
        have hqne : q1.1 ≠ (m : ℤ) + 1 := fun h => bmove_not_jump21 hb (by omega) (by omega)
        refine force_left (q2 := ((m : ℤ) + 1, (m : ℤ) + 1))
          (by unfold OnBoard; dsimp; omega)
          (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
          (fun h => hbnd (by rw [← h]))
          (Or.inl (slide_diag (by dsimp; omega) (by dsimp; omega) (fun x h1 h2 hblk => by
            rcases hblk with hw | hbb
            · exact hclr ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
                          by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
            · exact hbnd (by have := congrArg Prod.fst hbb; have := congrArg Prod.snd hbb; dsimp at *; omega))))
          (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩

lemma good_4_anti_diag {m : ℕ} (hm5 : 5 ≤ m) {wk q q1 : ℤ × ℤ}
    (hne_wb : wk ≠ ((m : ℤ), (m : ℤ) - 1)) (hnk_wb : ¬ KAdj wk ((m : ℤ), (m : ℤ) - 1))
    (hm : WMove (2 * m + 1) wk q ((m : ℤ), (m : ℤ) - 1) wk q1)
    (hqs : q1.1 + q1.2 = 2 * (m : ℤ)) (hqx : q1.1 ≤ (m : ℤ) - 1 ∨ q1.1 ≥ (m : ℤ) + 3)
    (hclr : ¬ (wk.1 + wk.2 = 2 * (m : ℤ) ∧ min q1.1 ((m : ℤ) - 1) ≤ wk.1 ∧ wk.1 ≤ max q1.1 ((m : ℤ) + 1))) :
    Win (2 * m + 1) (m + 1) wk q ((m : ℤ), (m : ℤ) - 1) := by
  let I := isoFlipX (2 * m + 1)
  have hfix : I.f ((m : ℤ), (m : ℤ) - 1) = ((m : ℤ), (m : ℤ) - 1) :=
    Prod.ext (by dsimp [I, isoFlipX]; omega) rfl
  have hw := good_4_main_diag hm5
    (by rw [← hfix]; exact I.ne_iff.mpr hne_wb) (by rw [← hfix]; exact mt I.kadj_iff.mp hnk_wb)
    (by rw [← hfix]; exact I.wmove_iff.mpr hm)
    (by dsimp [I, isoFlipX]; omega) (by dsimp [I, isoFlipX]; omega)
    (by dsimp [I, isoFlipX]; intro ⟨h1, h2, h3⟩; exact hclr ⟨by omega, by omega, by omega⟩)
  have hw' := I.win hw
  rw [← hfix] at hw'
  simpa [I.invol] using hw'

-- ===================== REGIME 5 GOODNESS LEMMAS (n = 2*m + 1, bk = (m - 1, m - 1)) =====================

lemma good_5A {m : ℕ} (hm5 : 5 ≤ m) {wk q q1 : ℤ × ℤ}
    (hm : WMove (2 * m + 1) wk q ((m : ℤ) - 1, (m : ℤ) - 1) wk q1)
    (hqd : q1.1 = q1.2) (hqx : q1.1 ≤ (m : ℤ) - 3 ∨ q1.1 ≥ (m : ℤ) + 1)
    (hclr : ¬ (wk.1 = wk.2 ∧ min q1.1 ((m : ℤ) - 2) ≤ wk.1 ∧ wk.1 ≤ max q1.1 ((m : ℤ) + 1))) :
    Win (2 * m + 1) (m + 1) wk q ((m : ℤ) - 1, (m : ℤ) - 1) := by
  have heq_m : m + 1 = (m - 1) + 2 := by omega
  rw [heq_m]
  refine win_of_stage_move (by omega) hm ?_ ?_
  · left
    exact Or.inl (slide_diag (by dsimp; omega) (by dsimp; omega)
      (fun x h1 h2 hw => hclr ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
                               by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩))
  · intro b hb
    obtain ⟨hbx1, hbx2, hby1, hby2, _⟩ := bmove_coords hb
    dsimp at hbx1 hbx2 hby1 hby2
    have hbnd : b.1 ≠ b.2 := fun h => bmove_not_on_diag hb (by omega) (by omega)
      (fun x h1 h2 hw => hclr ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
                               by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
    refine ⟨fun hcap => hbnd (by rw [hcap]; exact hqd), ?_⟩
    by_cases hlt : b.1 < b.2
    · by_cases hbx_lo : b.1 = (m : ℤ) - 2
      · refine force_left (q2 := ((m : ℤ), (m : ℤ)))
          (by unfold OnBoard; dsimp; omega)
          (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
          (fun h => hbnd (by rw [← h]))
          (Or.inl (slide_diag (by dsimp; omega) (by dsimp; omega) (fun x h1 h2 hblk => by
            rcases hblk with hw | hbb
            · exact hclr ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
                          by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
            · exact hbnd (by have := congrArg Prod.fst hbb; have := congrArg Prod.snd hbb; dsimp at *; omega))))
          (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
      · have hqne : q1.1 ≠ (m : ℤ) + 1 := fun h => bmove_not_jump21 hb (by omega) (by omega)
        refine force_left (q2 := ((m : ℤ) + 1, (m : ℤ) + 1))
          (by unfold OnBoard; dsimp; omega)
          (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
          (fun h => hbnd (by rw [← h]))
          (Or.inl (slide_diag (by dsimp; omega) (by dsimp; omega) (fun x h1 h2 hblk => by
            rcases hblk with hw | hbb
            · exact hclr ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
                          by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
            · exact hbnd (by have := congrArg Prod.fst hbb; have := congrArg Prod.snd hbb; dsimp at *; omega))))
          (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
    · by_cases hby_lo : b.2 = (m : ℤ) - 2
      · refine force_down (q2 := ((m : ℤ), (m : ℤ)))
          (by unfold OnBoard; dsimp; omega)
          (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
          (fun h => hbnd (by rw [← h]))
          (Or.inl (slide_diag (by dsimp; omega) (by dsimp; omega) (fun x h1 h2 hblk => by
            rcases hblk with hw | hbb
            · exact hclr ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
                          by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
            · exact hbnd (by have := congrArg Prod.fst hbb; have := congrArg Prod.snd hbb; dsimp at *; omega))))
          (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
      · have hqne : q1.1 ≠ (m : ℤ) + 1 := fun h => bmove_not_jump12 hb (by omega) (by omega)
        refine force_down (q2 := ((m : ℤ) + 1, (m : ℤ) + 1))
          (by unfold OnBoard; dsimp; omega)
          (fun hw => hclr ⟨by rw [← hw], by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
          (fun h => hbnd (by rw [← h]))
          (Or.inl (slide_diag (by dsimp; omega) (by dsimp; omega) (fun x h1 h2 hblk => by
            rcases hblk with hw | hbb
            · exact hclr ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
                          by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
            · exact hbnd (by have := congrArg Prod.fst hbb; have := congrArg Prod.snd hbb; dsimp at *; omega))))
          (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩

lemma good_5B {m : ℕ} (hm5 : 5 ≤ m) {wk q q1 : ℤ × ℤ}
    (hne_wb : wk ≠ ((m : ℤ) - 1, (m : ℤ) - 1)) (hnk_wb : ¬ KAdj wk ((m : ℤ) - 1, (m : ℤ) - 1))
    (hm : WMove (2 * m + 1) wk q ((m : ℤ) - 1, (m : ℤ) - 1) wk q1)
    (hqs : q1.1 + q1.2 = 2 * (m : ℤ)) (hqx : q1.1 ≤ (m : ℤ) - 2 ∨ q1.1 ≥ (m : ℤ) + 2)
    (hclr : ¬ (wk.1 + wk.2 = 2 * (m : ℤ) ∧ min q1.1 ((m : ℤ) - 1) ≤ wk.1 ∧ wk.1 ≤ max q1.1 ((m : ℤ) + 1))) :
    Win (2 * m + 1) (m + 1) wk q ((m : ℤ) - 1, (m : ℤ) - 1) := by
  refine ⟨wk, q1, hm, ?_, ?_⟩
  · right
    rcases hqx with hlo | hhi
    · exact exists_bmove_of_two (b1 := ((m : ℤ) - 1, (m : ℤ) - 2)) (b2 := ((m : ℤ), (m : ℤ) - 1))
        (by unfold OnBoard; dsimp; omega)
        (kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
        (by unfold NoAtt; dsimp; omega)
        (by unfold OnBoard; dsimp; omega)
        (kadj_mk (Or.inl (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
        (by unfold NoAtt; dsimp; omega)
        (not_both_kadj_of_box hne_wb hnk_wb (fun w _ _ _ _ _ _ _ _ => by dsimp at *; omega))
    · exact exists_bmove_of_two (b1 := ((m : ℤ) - 2, (m : ℤ) - 1)) (b2 := ((m : ℤ) - 1, (m : ℤ)))
        (by unfold OnBoard; dsimp; omega)
        (kadj_mk (Or.inl (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
        (by unfold NoAtt; dsimp; omega)
        (by unfold OnBoard; dsimp; omega)
        (kadj_mk (Or.inr (by dsimp; omega)) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
        (by unfold NoAtt; dsimp; omega)
        (not_both_kadj_of_box hne_wb hnk_wb (fun w _ _ _ _ _ _ _ _ => by dsimp at *; omega))
  · intro b hb
    obtain ⟨hbx1, hbx2, hby1, hby2, hne_b⟩ := bmove_coords hb
    dsimp at hbx1 hbx2 hby1 hby2
    have hbns : b.1 + b.2 ≠ 2 * (m : ℤ) := fun h => bmove_not_on_anti hb (by omega) (by omega)
      (fun x h1 h2 hw => hclr ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
                               by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
    refine ⟨fun hcap => hbns (by rw [hcap]; exact hqs), ?_⟩
    by_cases hcor : b = ((m : ℤ) - 2, (m : ℤ) - 2)
    · -- 2-step miracle: slide q1 -> (m, m) along x + y = 2*m, then q3 = (m - 1, m - 1)!
      subst hcor
      have hm2 : WMove (2 * m + 1) wk q1 ((m : ℤ) - 2, (m : ℤ) - 2) wk ((m : ℤ), (m : ℤ)) :=
        Or.inr ⟨rfl, by unfold OnBoard; dsimp; omega,
          fun hw => hclr ⟨by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩,
          fun h => by have := congrArg Prod.fst h; dsimp at this; omega,
          Or.inl (slide_anti (by dsimp; omega) (by dsimp; omega) (fun x h1 h2 hblk => by
            rcases hblk with hw | hbb
            · exact hclr ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
                          by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
            · have := congrArg Prod.fst hbb; have := congrArg Prod.snd hbb; dsimp at *; omega))⟩
      refine win_mono (k1 := (m - 2) + 2) (by omega) (win_of_stage_move (by omega) hm2 ?_ ?_)
      · left
        exact Or.inl (slide_step2 (-1) (-1) (by simp [dirs]) (by dsimp; omega) (by dsimp; omega)
          (fun hw => hne_wb (by have h1 := congrArg Prod.fst hw; have h2 := congrArg Prod.snd hw; dsimp at h1 h2; exact Prod.ext (by omega) (by omega))))
      · intro b2 hb2
        obtain ⟨h2x1, h2x2, h2y1, h2y2, hne_b2⟩ := bmove_coords hb2
        dsimp at h2x1 h2x2 h2y1 h2y2
        have h2nd : b2.1 ≠ b2.2 := fun h => bmove_not_on_diag hb2 (by dsimp; omega) (by dsimp; omega)
          (fun x hx1 hx2 hw => by
            have h1 := congrArg Prod.fst hw; have h2 := congrArg Prod.snd hw; dsimp at h1 h2 hx1 hx2
            have : x = (m : ℤ) - 1 ∨ x = (m : ℤ) - 2 := by omega
            rcases this with rfl | rfl
            · exact hne_wb (Prod.ext (by omega) (by omega))
            · exact hb.2.2.1 (Prod.ext (by omega) (by omega)))
        have h2k1 : ¬ (b2.1 = (m : ℤ) - 2 ∧ b2.2 = (m : ℤ) - 1) := fun ⟨h1, h2⟩ =>
          bmove_not_jump21 hb2 (by dsimp; omega) (by dsimp; omega)
        have h2k2 : ¬ (b2.1 = (m : ℤ) - 1 ∧ b2.2 = (m : ℤ) - 2) := fun ⟨h1, h2⟩ =>
          bmove_not_jump12 hb2 (by dsimp; omega) (by dsimp; omega)
        refine ⟨fun hcap => h2nd (by rw [hcap]), ?_⟩
        have hq3_reach : Reach (fun s => s = wk ∨ s = b2) ((m : ℤ), (m : ℤ)) ((m : ℤ) - 1, (m : ℤ) - 1) :=
          Or.inl (slide_step1 (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)
            (abs_le.mpr ⟨by dsimp; omega, by dsimp; omega⟩) (abs_le.mpr ⟨by dsimp; omega, by dsimp; omega⟩))
        by_cases h2lt : b2.1 = (m : ℤ) - 3
        · exact force_left (q2 := ((m : ℤ) - 1, (m : ℤ) - 1))
            (by unfold OnBoard; dsimp; omega) hne_wb.symm (fun h => h2nd (by rw [← h]))
            hq3_reach (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
        · exact force_down (q2 := ((m : ℤ) - 1, (m : ℤ) - 1))
            (by unfold OnBoard; dsimp; omega) hne_wb.symm (fun h => h2nd (by rw [← h]))
            hq3_reach (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
    · -- All other 6 neighbors of (m - 1, m - 1) forced directly along x + y = 2*m!
      refine win_mono (k1 := (m - 1) + 1) (by omega) (win_of_can_force (by omega) hb.1 (fun h => hb.2.2.2.1 (kadj_symm h)) ?_)
      have hb_not_cor : b.1 ≠ (m : ℤ) - 2 ∨ b.2 ≠ (m : ℤ) - 2 := by
        by_contra hc; exact hcor (Prod.ext (by omega) (by omega))
      by_cases hlt : b.1 < b.2
      · by_cases hbx_lo : b.1 = (m : ℤ) - 2
        · refine force_left (q2 := ((m : ℤ), (m : ℤ)))
            (by unfold OnBoard; dsimp; omega)
            (fun hw => hclr ⟨by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
            (fun h => hbns (by rw [← h]; dsimp; omega))
            (Or.inl (slide_anti (by dsimp; omega) (by dsimp; omega) (fun x h1 h2 hblk => by
              rcases hblk with hw | hbb
              · exact hclr ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
                            by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
              · exact hbns (by have := congrArg Prod.fst hbb; have := congrArg Prod.snd hbb; dsimp at *; omega))))
            (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
        · refine force_left (q2 := ((m : ℤ) + 1, (m : ℤ) - 1))
            (by unfold OnBoard; dsimp; omega)
            (fun hw => hclr ⟨by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
            (fun h => hbns (by rw [← h]; dsimp; omega))
            (Or.inl (slide_anti (by dsimp; omega) (by dsimp; omega) (fun x h1 h2 hblk => by
              rcases hblk with hw | hbb
              · exact hclr ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
                            by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
              · exact hbns (by have := congrArg Prod.fst hbb; have := congrArg Prod.snd hbb; dsimp at *; omega))))
            (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
      · by_cases hby_lo : b.2 = (m : ℤ) - 2
        · refine force_down (q2 := ((m : ℤ), (m : ℤ)))
            (by unfold OnBoard; dsimp; omega)
            (fun hw => hclr ⟨by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
            (fun h => hbns (by rw [← h]; dsimp; omega))
            (Or.inl (slide_anti (by dsimp; omega) (by dsimp; omega) (fun x h1 h2 hblk => by
              rcases hblk with hw | hbb
              · exact hclr ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
                            by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
              · exact hbns (by have := congrArg Prod.fst hbb; have := congrArg Prod.snd hbb; dsimp at *; omega))))
            (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
        · refine force_down (q2 := ((m : ℤ) - 1, (m : ℤ) + 1))
            (by unfold OnBoard; dsimp; omega)
            (fun hw => hclr ⟨by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩)
            (fun h => hbns (by rw [← h]; dsimp; omega))
            (Or.inl (slide_anti (by dsimp; omega) (by dsimp; omega) (fun x h1 h2 hblk => by
              rcases hblk with hw | hbb
              · exact hclr ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
                            by rw [← hw]; dsimp; omega, by rw [← hw]; dsimp; omega⟩
              · exact hbns (by have := congrArg Prod.fst hbb; have := congrArg Prod.snd hbb; dsimp at *; omega))))
            (by omega) (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩

end UpperBoundGood

section UpperBoundR2345

def Betw (a b x : ℤ) : Prop := (a ≤ x ∨ b ≤ x) ∧ (x ≤ a ∨ x ≤ b)

def InRng (a b c d x : ℤ) : Prop := (a ≤ x ∨ b ≤ x) ∧ (x ≤ c ∨ x ≤ d)

lemma inRng_of_minmax {a b c d x : ℤ} (h : min a b ≤ x ∧ x ≤ max c d) : InRng a b c d x := by
  unfold InRng
  refine ⟨?_, ?_⟩
  · rcases le_total a b with hab | hba
    · rw [min_eq_left hab] at h; left; omega
    · rw [min_eq_right hba] at h; right; omega
  · rcases le_total c d with hcd | hdc
    · rw [max_eq_right hcd] at h; right; omega
    · rw [max_eq_left hdc] at h; left; omega

def ClearVert (wk bk q q1 : ℤ × ℤ) : Prop :=
  q1.1 = q.1 ∧ q1.2 ≠ q.2 ∧
  ¬ (wk.1 = q.1 ∧ Betw q.2 q1.2 wk.2) ∧
  ¬ (bk.1 = q.1 ∧ Betw q.2 q1.2 bk.2)

def ClearHoriz (wk bk q q1 : ℤ × ℤ) : Prop :=
  q1.2 = q.2 ∧ q1.1 ≠ q.1 ∧
  ¬ (wk.2 = q.2 ∧ Betw q.1 q1.1 wk.1) ∧
  ¬ (bk.2 = q.2 ∧ Betw q.1 q1.1 bk.1)

def ClearDiag (wk bk q q1 : ℤ × ℤ) : Prop :=
  q1.1 - q1.2 = q.1 - q.2 ∧ q1.1 ≠ q.1 ∧
  ¬ (wk.1 - wk.2 = q.1 - q.2 ∧ Betw q.1 q1.1 wk.1) ∧
  ¬ (bk.1 - bk.2 = q.1 - q.2 ∧ Betw q.1 q1.1 bk.1)

def ClearAnti (wk bk q q1 : ℤ × ℤ) : Prop :=
  q1.1 + q1.2 = q.1 + q.2 ∧ q1.1 ≠ q.1 ∧
  ¬ (wk.1 + wk.2 = q.1 + q.2 ∧ Betw q.1 q1.1 wk.1) ∧
  ¬ (bk.1 + bk.2 = q.1 + q.2 ∧ Betw q.1 q1.1 bk.1)

lemma wmove_vert {n : ℕ} {wk bk q q1 : ℤ × ℤ} (ho : OnBoard n q1) (hc : ClearVert wk bk q q1) :
    WMove n wk q bk wk q1 := by
  rcases hc with ⟨hx, hne, hw, hb⟩
  refine Or.inr ⟨rfl, ho, fun h => hw ⟨by rw [← h]; exact hx, by rw [← h]; unfold Betw; omega⟩,
    fun h => hb ⟨by rw [← h]; exact hx, by rw [← h]; unfold Betw; omega⟩,
    Or.inl (slide_vert hx hne (fun y h1 h2 hblk => ?_))⟩
  rcases hblk with h1' | h2'
  · exact hw ⟨by rw [← h1'], by rw [← h1']; unfold Betw; dsimp; omega⟩
  · exact hb ⟨by rw [← h2'], by rw [← h2']; unfold Betw; dsimp; omega⟩

lemma wmove_horiz {n : ℕ} {wk bk q q1 : ℤ × ℤ} (ho : OnBoard n q1) (hc : ClearHoriz wk bk q q1) :
    WMove n wk q bk wk q1 := by
  rcases hc with ⟨hy, hne, hw, hb⟩
  refine Or.inr ⟨rfl, ho, fun h => hw ⟨by rw [← h]; exact hy, by rw [← h]; unfold Betw; omega⟩,
    fun h => hb ⟨by rw [← h]; exact hy, by rw [← h]; unfold Betw; omega⟩,
    Or.inl (slide_horiz hy hne (fun x h1 h2 hblk => ?_))⟩
  rcases hblk with h1' | h2'
  · exact hw ⟨by rw [← h1'], by rw [← h1']; unfold Betw; dsimp; omega⟩
  · exact hb ⟨by rw [← h2'], by rw [← h2']; unfold Betw; dsimp; omega⟩

lemma wmove_diag {n : ℕ} {wk bk q q1 : ℤ × ℤ} (ho : OnBoard n q1) (hc : ClearDiag wk bk q q1) :
    WMove n wk q bk wk q1 := by
  rcases hc with ⟨hd, hne, hw, hb⟩
  refine Or.inr ⟨rfl, ho, fun h => hw ⟨by rw [← h]; exact hd, by rw [← h]; unfold Betw; omega⟩,
    fun h => hb ⟨by rw [← h]; exact hd, by rw [← h]; unfold Betw; omega⟩,
    Or.inl (slide_diag hd hne (fun x h1 h2 hblk => ?_))⟩
  rcases hblk with h1' | h2'
  · exact hw ⟨by have := congrArg Prod.fst h1'; have := congrArg Prod.snd h1'; dsimp at *; omega,
              by rw [← h1']; unfold Betw; dsimp; omega⟩
  · exact hb ⟨by have := congrArg Prod.fst h2'; have := congrArg Prod.snd h2'; dsimp at *; omega,
              by rw [← h2']; unfold Betw; dsimp; omega⟩

lemma wmove_anti {n : ℕ} {wk bk q q1 : ℤ × ℤ} (ho : OnBoard n q1) (hc : ClearAnti wk bk q q1) :
    WMove n wk q bk wk q1 := by
  rcases hc with ⟨hs, hne, hw, hb⟩
  refine Or.inr ⟨rfl, ho, fun h => hw ⟨by rw [← h]; exact hs, by rw [← h]; unfold Betw; omega⟩,
    fun h => hb ⟨by rw [← h]; exact hs, by rw [← h]; unfold Betw; omega⟩,
    Or.inl (slide_anti hs hne (fun x h1 h2 hblk => ?_))⟩
  rcases hblk with h1' | h2'
  · exact hw ⟨by have := congrArg Prod.fst h1'; have := congrArg Prod.snd h1'; dsimp at *; omega,
              by rw [← h1']; unfold Betw; dsimp; omega⟩
  · exact hb ⟨by have := congrArg Prod.fst h2'; have := congrArg Prod.snd h2'; dsimp at *; omega,
              by rw [← h2']; unfold Betw; dsimp; omega⟩

lemma wmove_jump {n : ℕ} {wk bk q q1 : ℤ × ℤ} (ho : OnBoard n q1) (hnw : q1 ≠ wk) (hnb : q1 ≠ bk)
    (hj : ((q1.1 - q.1 = 1 ∨ q1.1 - q.1 = -1) ∧ (q1.2 - q.2 = 2 ∨ q1.2 - q.2 = -2)) ∨
          ((q1.1 - q.1 = 2 ∨ q1.1 - q.1 = -2) ∧ (q1.2 - q.2 = 1 ∨ q1.2 - q.2 = -1))) :
    WMove n wk q bk wk q1 := by
  refine Or.inr ⟨rfl, ho, hnw, hnb, Or.inr ?_⟩
  rcases hj with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega,
                  by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)]; omega⟩
  · exact Or.inr ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)]; omega,
                  by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega⟩

lemma start_facts {n : ℕ} {wk q bk : ℤ × ℤ} (hs : Start n wk q bk) :
    (0 ≤ wk.1 ∧ wk.1 < n ∧ 0 ≤ wk.2 ∧ wk.2 < n) ∧
    (0 ≤ q.1 ∧ q.1 < n ∧ 0 ≤ q.2 ∧ q.2 < n) ∧
    (0 ≤ bk.1 ∧ bk.1 < n ∧ 0 ≤ bk.2 ∧ bk.2 < n) ∧
    (wk.1 ≠ q.1 ∨ wk.2 ≠ q.2) ∧
    (wk.1 ≠ bk.1 ∨ wk.2 ≠ bk.2) ∧
    (q.1 ≠ bk.1 ∨ q.2 ≠ bk.2) ∧
    (wk.1 - bk.1 ≥ 2 ∨ bk.1 - wk.1 ≥ 2 ∨ wk.2 - bk.2 ≥ 2 ∨ bk.2 - wk.2 ≥ 2) ∧
    ¬ ((bk.1 - q.1 = 1 ∨ bk.1 - q.1 = -1) ∧ (bk.2 - q.2 = 2 ∨ bk.2 - q.2 = -2)) ∧
    ¬ ((bk.1 - q.1 = 2 ∨ bk.1 - q.1 = -2) ∧ (bk.2 - q.2 = 1 ∨ bk.2 - q.2 = -1)) ∧
    (q.1 = bk.1 → wk.1 = bk.1 ∧ ((q.2 < wk.2 ∧ wk.2 < bk.2) ∨ (bk.2 < wk.2 ∧ wk.2 < q.2))) ∧
    (q.2 = bk.2 → wk.2 = bk.2 ∧ ((q.1 < wk.1 ∧ wk.1 < bk.1) ∨ (bk.1 < wk.1 ∧ wk.1 < q.1))) ∧
    (q.1 - q.2 = bk.1 - bk.2 → wk.1 - wk.2 = bk.1 - bk.2 ∧ ((q.1 < wk.1 ∧ wk.1 < bk.1) ∨ (bk.1 < wk.1 ∧ wk.1 < q.1))) ∧
    (q.1 + q.2 = bk.1 + bk.2 → wk.1 + wk.2 = bk.1 + bk.2 ∧ ((q.1 < wk.1 ∧ wk.1 < bk.1) ∨ (bk.1 < wk.1 ∧ wk.1 < q.1))) := by
  rcases hs with ⟨how, hoq, hob, hne_wq, hne_qb, hne_wb, hnk, hna⟩
  have h1 : wk.1 ≠ q.1 ∨ wk.2 ≠ q.2 := by by_contra hc; exact hne_wq (Prod.ext (by omega) (by omega))
  have h2 : wk.1 ≠ bk.1 ∨ wk.2 ≠ bk.2 := by by_contra hc; exact hne_wb (Prod.ext (by omega) (by omega))
  have h3 : q.1 ≠ bk.1 ∨ q.2 ≠ bk.2 := by by_contra hc; exact hne_qb (Prod.ext (by omega) (by omega))
  have hgap := not_kadj_coords hnk hne_wb
  refine ⟨how, hoq, hob, h1, h2, h3, hgap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨hx, hy⟩
    exact hna (Or.inr (Or.inl ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega,
                               by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)]; omega⟩))
  · intro ⟨hx, hy⟩
    exact hna (Or.inr (Or.inr ⟨by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)]; omega,
                               by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega⟩))
  · intro hqx
    by_contra hc
    exact hna (Or.inl (slide_vert hqx.symm (by omega) (fun y hy1 hy2 hw =>
      hc ⟨by rw [← hw]; exact hqx, by rw [← hw]; dsimp; omega⟩)))
  · intro hqy
    by_contra hc
    exact hna (Or.inl (slide_horiz hqy.symm (by omega) (fun x hx1 hx2 hw =>
      hc ⟨by rw [← hw]; exact hqy, by rw [← hw]; dsimp; omega⟩)))
  · intro hqd
    by_contra hc
    exact hna (Or.inl (slide_diag hqd.symm (by omega) (fun x hx1 hx2 hw =>
      hc ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
          by rw [← hw]; dsimp; omega⟩)))
  · intro hqs
    by_contra hc
    exact hna (Or.inl (slide_anti hqs.symm (by omega) (fun x hx1 hx2 hw =>
      hc ⟨by have := congrArg Prod.fst hw; have := congrArg Prod.snd hw; dsimp at *; omega,
          by rw [← hw]; dsimp; omega⟩)))

-- ===================== REGIME 5: odd n = 2*m + 1, bk = (m - 1, m - 1) =====================

set_option maxHeartbeats 800000 in
lemma r5_case53_arith {m wx wy qx qy : ℤ} (hm : 5 ≤ m)
    (hw1 : 0 ≤ wx ∧ wx < 2 * m + 1 ∧ 0 ≤ wy ∧ wy < 2 * m + 1)
    (hq1 : 0 ≤ qx ∧ qx < 2 * m + 1 ∧ 0 ≤ qy ∧ qy < 2 * m + 1)
    (hqle : qy < qx) (hqa : qx + qy ≠ 2 * m)
    (hwq : wx ≠ qx ∨ wy ≠ qy)
    (hgap : wx - (m - 1) ≥ 2 ∨ (m - 1) - wx ≥ 2 ∨ wy - (m - 1) ≥ 2 ∨ (m - 1) - wy ≥ 2)
    (hj1 : ¬ ((m - 1 - qx = 1 ∨ m - 1 - qx = -1) ∧ (m - 1 - qy = 2 ∨ m - 1 - qy = -2)))
    (hj2 : ¬ ((m - 1 - qx = 2 ∨ m - 1 - qx = -2) ∧ (m - 1 - qy = 1 ∨ m - 1 - qy = -1)))
    (hbv : qx = m - 1 → wx = m - 1 ∧ ((qy < wy ∧ wy < m - 1) ∨ (m - 1 < wy ∧ wy < qy)))
    (hbh : qy = m - 1 → wy = m - 1 ∧ ((qx < wx ∧ wx < m - 1) ∨ (m - 1 < wx ∧ wx < qx)))
    (hba : qx + qy = 2 * m - 2 → wx + wy = 2 * m - 2 ∧ ((qx < wx ∧ wx < m - 1) ∨ (m - 1 < wx ∧ wx < qx))) :
    ((qy ≤ m - 3 ∨ qy ≥ m + 1) ∧ ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (qy, qy) ∧
      ¬ (wx = wy ∧ InRng qy (m - 2) qy (m + 1) wx)) ∨
    ((qx ≤ m - 3 ∨ qx ≥ m + 1) ∧ ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (qx, qx) ∧
      ¬ (wx = wy ∧ InRng qx (m - 2) qx (m + 1) wx)) ∨
    ((2 * m - qy ≤ m - 2 ∨ 2 * m - qy ≥ m + 2) ∧ ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (2 * m - qy, qy) ∧
      ¬ (wx + wy = 2 * m ∧ InRng (2 * m - qy) (m - 1) (2 * m - qy) (m + 1) wx)) ∨
    ((qx ≤ m - 2 ∨ qx ≥ m + 2) ∧ ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (qx, 2 * m - qx) ∧
      ¬ (wx + wy = 2 * m ∧ InRng qx (m - 1) qx (m + 1) wx)) ∨
    ((qx + qy) % 2 = 0 ∧ (((qx + qy) / 2 ≤ m - 3 ∨ (qx + qy) / 2 ≥ m + 1) ∧
      ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) ((qx + qy) / 2, (qx + qy) / 2) ∧
      ¬ (wx = wy ∧ InRng ((qx + qy) / 2) (m - 2) ((qx + qy) / 2) (m + 1) wx))) ∨
    ((qx + qy) % 2 = 0 ∧ ((m + (qx - qy) / 2 ≤ m - 2 ∨ m + (qx - qy) / 2 ≥ m + 2) ∧
      ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m + (qx - qy) / 2, m - (qx - qy) / 2) ∧
      ¬ (wx + wy = 2 * m ∧ InRng (m + (qx - qy) / 2) (m - 1) (m + (qx - qy) / 2) (m + 1) wx))) := by
  unfold ClearHoriz ClearVert ClearDiag ClearAnti Betw InRng at *
  by_cases hwd : wx = wy
  · grind (splits := 25)
  · by_cases hwa : wx + wy = 2 * m
    · grind (splits := 25)
    · by_cases hwx : wx = qx
      · grind (splits := 25)
      · by_cases hwy : wy = qy
        · grind (splits := 25)
        · grind (splits := 25)

set_option maxHeartbeats 800000 in
lemma upper_regime5_half {m : ℕ} (hm : 5 ≤ m) {wk q : ℤ × ℤ}
    (hs : Start (2 * m + 1) wk q ((m : ℤ) - 1, (m : ℤ) - 1)) (hqle : q.2 ≤ q.1) :
    Win (2 * m + 1) (m + 1) wk q ((m : ℤ) - 1, (m : ℤ) - 1) := by
  obtain ⟨hw, hq, _, hwq, hwb, hqb, hgap, hj1, hj2, hbv, hbh, hbd, hba⟩ := start_facts hs
  dsimp at hwb hqb hgap hj1 hj2 hbv hbh hbd hba
  have hne_wb : wk ≠ ((m : ℤ) - 1, (m : ℤ) - 1) := hs.2.2.2.2.2.1
  have hnk_wb : ¬ KAdj wk ((m : ℤ) - 1, (m : ℤ) - 1) := hs.2.2.2.2.2.2.1
  let bk : ℤ × ℤ := ((m : ℤ) - 1, (m : ℤ) - 1)
  have try5A : ∀ q1 : ℤ × ℤ, OnBoard (2 * m + 1) q1 →
      (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1) →
      q1.1 = q1.2 → (q1.1 ≤ (m : ℤ) - 3 ∨ q1.1 ≥ (m : ℤ) + 1) →
      ¬ (wk.1 = wk.2 ∧ InRng q1.1 ((m : ℤ) - 2) q1.1 ((m : ℤ) + 1) wk.1) →
      Win (2 * m + 1) (m + 1) wk q bk := by
    intro q1 ho hcl hqd hqx hclr
    have hmv : WMove (2 * m + 1) wk q bk wk q1 := by
      rcases hcl with c | c | c | c <;> [exact wmove_vert ho c; exact wmove_horiz ho c; exact wmove_diag ho c; exact wmove_anti ho c]
    exact good_5A hm hmv hqd hqx (fun ⟨a, b, c⟩ => hclr ⟨a, inRng_of_minmax ⟨b, c⟩⟩)
  have try5B : ∀ q1 : ℤ × ℤ, OnBoard (2 * m + 1) q1 →
      (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1) →
      q1.1 + q1.2 = 2 * (m : ℤ) → (q1.1 ≤ (m : ℤ) - 2 ∨ q1.1 ≥ (m : ℤ) + 2) →
      ¬ (wk.1 + wk.2 = 2 * (m : ℤ) ∧ InRng q1.1 ((m : ℤ) - 1) q1.1 ((m : ℤ) + 1) wk.1) →
      Win (2 * m + 1) (m + 1) wk q bk := by
    intro q1 ho hcl hqs hqx hclr
    have hmv : WMove (2 * m + 1) wk q bk wk q1 := by
      rcases hcl with c | c | c | c <;> [exact wmove_vert ho c; exact wmove_horiz ho c; exact wmove_diag ho c; exact wmove_anti ho c]
    exact good_5B hm hne_wb hnk_wb hmv hqs hqx (fun ⟨a, b, c⟩ => hclr ⟨a, inRng_of_minmax ⟨b, c⟩⟩)
  by_cases hq_d : q.1 = q.2
  · have hwd := hbd (by omega)
    exact try5B (2 * (m : ℤ) - q.2, q.2) (by unfold OnBoard; dsimp; omega)
      (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by unfold Betw; dsimp; omega, by unfold Betw; dsimp [bk]; omega⟩))
      (by dsimp; omega) (by dsimp; omega) (by unfold InRng; dsimp; omega)
  · by_cases hq_a : q.1 + q.2 = 2 * (m : ℤ)
    · by_cases h1 : ClearAnti wk bk q (2 * (m : ℤ), 0) ∧ ¬ (wk.1 + wk.2 = 2 * (m : ℤ) ∧ (m : ℤ) - 1 ≤ wk.1 ∧ wk.1 ≤ 2 * (m : ℤ))
      · exact try5B (2 * (m : ℤ), 0) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr h1.1)))
          (by dsimp; omega) (by dsimp; omega) (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h1.2 ⟨a, by omega, by omega⟩)
      · by_cases h2 : ClearAnti wk bk q (0, 2 * (m : ℤ)) ∧ ¬ (wk.1 + wk.2 = 2 * (m : ℤ) ∧ 0 ≤ wk.1 ∧ wk.1 ≤ (m : ℤ) + 1)
        · exact try5B (0, 2 * (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr h2.1)))
            (by dsimp; omega) (by dsimp; omega) (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h2.2 ⟨a, by omega, by omega⟩)
        · exact try5A (q.1, q.1) (by unfold OnBoard; dsimp; omega)
            (Or.inl ⟨rfl, by dsimp; omega,
              by simp only [ClearAnti, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega,
              by simp only [ClearAnti, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega⟩)
            rfl (by dsimp; simp only [ClearAnti, Betw] at h1 h2; dsimp [bk] at h1 h2; omega)
            (by unfold InRng; dsimp; simp only [ClearAnti, Betw] at h1 h2; dsimp [bk] at h1 h2; omega)
    · rcases r5_case53_arith (m := (m : ℤ)) (by omega)
        (by omega) (by omega) (by omega) hq_a hwq hgap hj1 hj2 hbv hbh (by intro h; have := hba (by omega); exact ⟨by omega, this.2⟩) with
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨hp, h1, h2, h3⟩ | ⟨hp, h1, h2, h3⟩
      · exact try5A (q.2, q.2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h2)) rfl h1 h3
      · exact try5A (q.1, q.1) (by unfold OnBoard; dsimp; omega) (Or.inl h2) rfl h1 h3
      · exact try5B (2 * (m : ℤ) - q.2, q.2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h2)) (by dsimp; omega) h1 h3
      · exact try5B (q.1, 2 * (m : ℤ) - q.1) (by unfold OnBoard; dsimp; omega) (Or.inl h2) (by dsimp; omega) h1 h3
      · exact try5A ((q.1 + q.2) / 2, (q.1 + q.2) / 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr h2))) rfl h1 h3
      · exact try5B ((m : ℤ) + (q.1 - q.2) / 2, (m : ℤ) - (q.1 - q.2) / 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h2))) (by dsimp; omega) h1 h3

lemma upper_regime5 {m : ℕ} (hm : 5 ≤ m) {wk q : ℤ × ℤ}
    (hs : Start (2 * m + 1) wk q ((m : ℤ) - 1, (m : ℤ) - 1)) :
    Win (2 * m + 1) (m + 1) wk q ((m : ℤ) - 1, (m : ℤ) - 1) := by
  by_cases hle : q.2 ≤ q.1
  · exact upper_regime5_half hm hs hle
  · let I := isoSwap (2 * m + 1)
    have hfix : I.f ((m : ℤ) - 1, (m : ℤ) - 1) = ((m : ℤ) - 1, (m : ℤ) - 1) := rfl
    have hw := upper_regime5_half hm (by rw [← hfix]; exact I.start hs) (by dsimp [I, isoSwap]; omega)
    have hw' := I.win hw; rw [← hfix] at hw'; simpa [I.invol] using hw'

-- ===================== REGIME 4: odd n = 2*m + 1, bk = (m, m - 1) =====================

set_option maxHeartbeats 1600000 in
lemma r4_case44_arith {m wx wy qx qy : ℤ} (hm : 5 ≤ m)
    (hw1 : 0 ≤ wx ∧ wx < 2 * m + 1 ∧ 0 ≤ wy ∧ wy < 2 * m + 1)
    (hq1 : 0 ≤ qx ∧ qx < 2 * m + 1 ∧ 0 ≤ qy ∧ qy < 2 * m + 1)
    (hqx : qx ≤ m) (hqr : qy ≠ m) (hqd : qx ≠ qy) (hqa : qx + qy ≠ 2 * m)
    (hwq : wx ≠ qx ∨ wy ≠ qy)
    (hgap : wx - m ≥ 2 ∨ m - wx ≥ 2 ∨ wy - (m - 1) ≥ 2 ∨ (m - 1) - wy ≥ 2)
    (hj1 : ¬ ((m - qx = 1 ∨ m - qx = -1) ∧ (m - 1 - qy = 2 ∨ m - 1 - qy = -2)))
    (hj2 : ¬ ((m - qx = 2 ∨ m - qx = -2) ∧ (m - 1 - qy = 1 ∨ m - 1 - qy = -1)))
    (hbv : qx = m → wx = m ∧ ((qy < wy ∧ wy < m - 1) ∨ (m - 1 < wy ∧ wy < qy)))
    (hbh : qy = m - 1 → wy = m - 1 ∧ ((qx < wx ∧ wx < m) ∨ (m < wx ∧ wx < qx)))
    (hbd : qx - qy = 1 → wx - wy = 1 ∧ ((qx < wx ∧ wx < m) ∨ (m < wx ∧ wx < qx)))
    (hba : qx + qy = 2 * m - 1 → wx + wy = 2 * m - 1 ∧ ((qx < wx ∧ wx < m) ∨ (m < wx ∧ wx < qx))) :
    (qx ≤ m - 2 ∧ ClearVert (wx, wy) (m, m - 1) (qx, qy) (qx, m) ∧
      ¬ (wy = m ∧ InRng qx (m - 1) qx (m + 1) wx)) ∨
    (0 ≤ qx + (m - qy) ∧ qx + (m - qy) < 2 * m + 1 ∧ (qx + (m - qy) ≥ m + 2 ∨ qx + (m - qy) ≤ m - 2) ∧
      ClearDiag (wx, wy) (m, m - 1) (qx, qy) (qx + (m - qy), m) ∧
      ¬ (wy = m ∧ InRng (qx + (m - qy)) (m - 1) (qx + (m - qy)) (m + 1) wx)) ∨
    (0 ≤ qx - (m - qy) ∧ qx - (m - qy) < 2 * m + 1 ∧ (qx - (m - qy) ≥ m + 2 ∨ qx - (m - qy) ≤ m - 2) ∧
      ClearAnti (wx, wy) (m, m - 1) (qx, qy) (qx - (m - qy), m) ∧
      ¬ (wy = m ∧ InRng (qx - (m - qy)) (m - 1) (qx - (m - qy)) (m + 1) wx)) ∨
    ((qy ≥ m + 1 ∨ qy ≤ m - 3) ∧ ClearHoriz (wx, wy) (m, m - 1) (qx, qy) (qy, qy) ∧
      ¬ (wx = wy ∧ InRng qy (m - 1) qy (m + 1) wx)) ∨
    (qx ≤ m - 3 ∧ ClearVert (wx, wy) (m, m - 1) (qx, qy) (qx, qx) ∧
      ¬ (wx = wy ∧ InRng qx (m - 1) qx (m + 1) wx)) ∨
    ((2 * m - qy ≤ m - 1 ∨ 2 * m - qy ≥ m + 3) ∧ ClearHoriz (wx, wy) (m, m - 1) (qx, qy) (2 * m - qy, qy) ∧
      ¬ (wx + wy = 2 * m ∧ InRng (2 * m - qy) (m - 1) (2 * m - qy) (m + 1) wx)) ∨
    (qx ≤ m - 1 ∧ ClearVert (wx, wy) (m, m - 1) (qx, qy) (qx, 2 * m - qx) ∧
      ¬ (wx + wy = 2 * m ∧ InRng qx (m - 1) qx (m + 1) wx)) ∨
    ((qx + qy) % 2 = 0 ∧ (((qx + qy) / 2 ≥ m + 1 ∨ (qx + qy) / 2 ≤ m - 3) ∧
      ClearAnti (wx, wy) (m, m - 1) (qx, qy) ((qx + qy) / 2, (qx + qy) / 2) ∧
      ¬ (wx = wy ∧ InRng ((qx + qy) / 2) (m - 1) ((qx + qy) / 2) (m + 1) wx))) ∨
    ((qx + qy) % 2 = 0 ∧ ((m + (qx - qy) / 2 ≤ m - 1 ∨ m + (qx - qy) / 2 ≥ m + 3) ∧
      ClearDiag (wx, wy) (m, m - 1) (qx, qy) (m + (qx - qy) / 2, m - (qx - qy) / 2) ∧
      ¬ (wx + wy = 2 * m ∧ InRng (m + (qx - qy) / 2) (m - 1) (m + (qx - qy) / 2) (m + 1) wx))) := by
  unfold ClearHoriz ClearVert ClearDiag ClearAnti Betw InRng at *
  by_cases hwr : wy = m
  · by_cases hwx : wx = qx <;> grind (splits := 25)
  · by_cases hwd : wx = wy
    · by_cases hwx : wx = qx <;> grind (splits := 25)
    · by_cases hwa : wx + wy = 2 * m
      · by_cases hwx : wx = qx <;> grind (splits := 25)
      · by_cases hwx : wx = qx
        · grind (splits := 25)
        · by_cases hwy : wy = qy
          · grind (splits := 25)
          · grind (splits := 25)

set_option maxHeartbeats 800000 in
lemma upper_regime4_half {m : ℕ} (hm : 5 ≤ m) {wk q : ℤ × ℤ}
    (hs : Start (2 * m + 1) wk q ((m : ℤ), (m : ℤ) - 1)) (hqx : q.1 ≤ (m : ℤ)) :
    Win (2 * m + 1) (m + 1) wk q ((m : ℤ), (m : ℤ) - 1) := by
  obtain ⟨hw, hq, _, hwq, hwb, hqb, hgap, hj1, hj2, hbv, hbh, hbd, hba⟩ := start_facts hs
  dsimp at hwb hqb hgap hj1 hj2 hbv hbh hbd hba
  have hne_wb : wk ≠ ((m : ℤ), (m : ℤ) - 1) := hs.2.2.2.2.2.1
  have hnk_wb : ¬ KAdj wk ((m : ℤ), (m : ℤ) - 1) := hs.2.2.2.2.2.2.1
  let bk : ℤ × ℤ := ((m : ℤ), (m : ℤ) - 1)
  have tryR : ∀ q1 : ℤ × ℤ, OnBoard (2 * m + 1) q1 →
      (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1) →
      q1.2 = (m : ℤ) → (q1.1 ≥ (m : ℤ) + 2 ∨ q1.1 ≤ (m : ℤ) - 2) →
      ¬ (wk.2 = (m : ℤ) ∧ InRng q1.1 ((m : ℤ) - 1) q1.1 ((m : ℤ) + 1) wk.1) →
      Win (2 * m + 1) (m + 1) wk q bk := by
    intro q1 ho hcl hy hx hclr
    have hmv : WMove (2 * m + 1) wk q bk wk q1 := by
      rcases hcl with c | c | c | c <;> [exact wmove_vert ho c; exact wmove_horiz ho c; exact wmove_diag ho c; exact wmove_anti ho c]
    exact good_4_rank_m hm hne_wb hnk_wb hmv hy hx (fun ⟨a, b, c⟩ => hclr ⟨a, inRng_of_minmax ⟨b, c⟩⟩)
  have tryD : ∀ q1 : ℤ × ℤ, OnBoard (2 * m + 1) q1 →
      (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1) →
      q1.1 = q1.2 → (q1.1 ≥ (m : ℤ) + 1 ∨ q1.1 ≤ (m : ℤ) - 3) →
      ¬ (wk.1 = wk.2 ∧ InRng q1.1 ((m : ℤ) - 1) q1.1 ((m : ℤ) + 1) wk.1) →
      Win (2 * m + 1) (m + 1) wk q bk := by
    intro q1 ho hcl hd hx hclr
    have hmv : WMove (2 * m + 1) wk q bk wk q1 := by
      rcases hcl with c | c | c | c <;> [exact wmove_vert ho c; exact wmove_horiz ho c; exact wmove_diag ho c; exact wmove_anti ho c]
    exact good_4_main_diag hm hne_wb hnk_wb hmv hd hx (fun ⟨a, b, c⟩ => hclr ⟨a, inRng_of_minmax ⟨b, c⟩⟩)
  have tryA : ∀ q1 : ℤ × ℤ, OnBoard (2 * m + 1) q1 →
      (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1) →
      q1.1 + q1.2 = 2 * (m : ℤ) → (q1.1 ≤ (m : ℤ) - 1 ∨ q1.1 ≥ (m : ℤ) + 3) →
      ¬ (wk.1 + wk.2 = 2 * (m : ℤ) ∧ InRng q1.1 ((m : ℤ) - 1) q1.1 ((m : ℤ) + 1) wk.1) →
      Win (2 * m + 1) (m + 1) wk q bk := by
    intro q1 ho hcl hs' hx hclr
    have hmv : WMove (2 * m + 1) wk q bk wk q1 := by
      rcases hcl with c | c | c | c <;> [exact wmove_vert ho c; exact wmove_horiz ho c; exact wmove_diag ho c; exact wmove_anti ho c]
    exact good_4_anti_diag hm hne_wb hnk_wb hmv hs' hx (fun ⟨a, b, c⟩ => hclr ⟨a, inRng_of_minmax ⟨b, c⟩⟩)
  by_cases hq_r : q.2 = (m : ℤ)
  · by_cases h1 : ClearHoriz wk bk q (0, (m : ℤ)) ∧ ¬ (wk.2 = (m : ℤ) ∧ 0 ≤ wk.1 ∧ wk.1 ≤ (m : ℤ) + 1)
    · exact tryR (0, (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h1.1)) rfl (Or.inr (by dsimp; omega))
        (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h1.2 ⟨a, by omega, by omega⟩)
    · by_cases h2 : ClearHoriz wk bk q (2 * (m : ℤ), (m : ℤ)) ∧ ¬ (wk.2 = (m : ℤ) ∧ (m : ℤ) - 1 ≤ wk.1 ∧ wk.1 ≤ 2 * (m : ℤ))
      · exact tryR (2 * (m : ℤ), (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h2.1)) rfl (Or.inl (by dsimp; omega))
          (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h2.2 ⟨a, by omega, by omega⟩)
      · by_cases h3 : q.1 ≤ (m : ℤ) - 3
        · exact tryD (q.1, q.1) (by unfold OnBoard; dsimp; omega)
            (Or.inl ⟨rfl, by dsimp; omega,
              by simp only [ClearHoriz, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega,
              by simp only [ClearHoriz, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega⟩)
            rfl (Or.inr (by dsimp; omega)) (by unfold InRng; dsimp; simp only [ClearHoriz, Betw] at h1 h2; dsimp [bk] at h1 h2; omega)
        · exact tryA (q.1, 2 * (m : ℤ) - q.1) (by unfold OnBoard; dsimp; omega)
            (Or.inl ⟨rfl, by dsimp; omega,
              by simp only [ClearHoriz, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega,
              by simp only [ClearHoriz, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega⟩)
            (by dsimp; omega) (by dsimp; simp only [ClearHoriz, Betw] at h1 h2; dsimp [bk] at h1 h2; omega)
            (by unfold InRng; dsimp; simp only [ClearHoriz, Betw] at h1 h2; dsimp [bk] at h1 h2; omega)
  · by_cases hq_d : q.1 = q.2
    · by_cases h1 : ClearDiag wk bk q (0, 0) ∧ ¬ (wk.1 = wk.2 ∧ 0 ≤ wk.1 ∧ wk.1 ≤ (m : ℤ) + 1)
      · exact tryD (0, 0) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1.1))) rfl (Or.inr (by dsimp; omega))
          (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h1.2 ⟨a, by omega, by omega⟩)
      · by_cases h2 : ClearDiag wk bk q (2 * (m : ℤ), 2 * (m : ℤ)) ∧ ¬ (wk.1 = wk.2 ∧ (m : ℤ) - 1 ≤ wk.1 ∧ wk.1 ≤ 2 * (m : ℤ))
        · exact tryD (2 * (m : ℤ), 2 * (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h2.1))) rfl (Or.inl (by dsimp; omega))
            (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h2.2 ⟨a, by omega, by omega⟩)
        · by_cases h3 : q.1 ≤ (m : ℤ) - 2
          · exact tryR (q.1, (m : ℤ)) (by unfold OnBoard; dsimp; omega)
              (Or.inl ⟨rfl, by dsimp; omega,
                by simp only [ClearDiag, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega,
                by simp only [ClearDiag, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega⟩)
              rfl (Or.inr (by dsimp; omega)) (by unfold InRng; dsimp; simp only [ClearDiag, Betw] at h1 h2; dsimp [bk] at h1 h2; omega)
          · exact tryA (q.1, 2 * (m : ℤ) - q.1) (by unfold OnBoard; dsimp; omega)
              (Or.inl ⟨rfl, by dsimp; omega,
                by simp only [ClearDiag, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega,
                by simp only [ClearDiag, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega⟩)
              (by dsimp; omega) (by dsimp; simp only [ClearDiag, Betw] at h1 h2; dsimp [bk] at h1 h2; omega)
              (by unfold InRng; dsimp; simp only [ClearDiag, Betw] at h1 h2; dsimp [bk] at h1 h2; omega)
    · by_cases hq_a : q.1 + q.2 = 2 * (m : ℤ)
      · by_cases h1 : ClearAnti wk bk q (0, 2 * (m : ℤ)) ∧ ¬ (wk.1 + wk.2 = 2 * (m : ℤ) ∧ 0 ≤ wk.1 ∧ wk.1 ≤ (m : ℤ) + 1)
        · exact tryA (0, 2 * (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr h1.1))) (by dsimp; omega) (Or.inl (by dsimp; omega))
            (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h1.2 ⟨a, by omega, by omega⟩)
        · by_cases h2 : ClearAnti wk bk q (2 * (m : ℤ), 0) ∧ ¬ (wk.1 + wk.2 = 2 * (m : ℤ) ∧ (m : ℤ) - 1 ≤ wk.1 ∧ wk.1 ≤ 2 * (m : ℤ))
          · exact tryA (2 * (m : ℤ), 0) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr h2.1))) (by dsimp; omega) (Or.inr (by dsimp; omega))
              (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h2.2 ⟨a, by omega, by omega⟩)
          · by_cases h3 : q.1 ≤ (m : ℤ) - 2
            · exact tryR (q.1, (m : ℤ)) (by unfold OnBoard; dsimp; omega)
                (Or.inl ⟨rfl, by dsimp; omega,
                  by simp only [ClearAnti, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega,
                  by simp only [ClearAnti, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega⟩)
                rfl (Or.inr (by dsimp; omega)) (by unfold InRng; dsimp; simp only [ClearAnti, Betw] at h1 h2; dsimp [bk] at h1 h2; omega)
            · exact tryD (q.2, q.2) (by unfold OnBoard; dsimp; omega)
                (Or.inr (Or.inl ⟨rfl, by dsimp; omega,
                  by simp only [ClearAnti, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega,
                  by simp only [ClearAnti, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega⟩))
                rfl (by dsimp; simp only [ClearAnti, Betw] at h1 h2; dsimp [bk] at h1 h2; omega)
                (by unfold InRng; dsimp; simp only [ClearAnti, Betw] at h1 h2; dsimp [bk] at h1 h2; omega)
      · rcases r4_case44_arith (m := (m : ℤ)) (by omega)
          (by omega) (by omega) hqx hq_r hq_d hq_a hwq hgap hj1 hj2 hbv hbh
          (by intro h; have := hbd (by omega); exact ⟨by omega, this.2⟩) (by intro h; have := hba (by omega); exact ⟨by omega, this.2⟩) with
          ⟨h1, h2, h3⟩ | ⟨ho1, ho2, h1, h2, h3⟩ | ⟨ho1, ho2, h1, h2, h3⟩ |
          ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
          ⟨hp, h1, h2, h3⟩ | ⟨hp, h1, h2, h3⟩
        · exact tryR (q.1, (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inl h2) rfl (Or.inr h1) h3
        · exact tryR (q.1 + ((m : ℤ) - q.2), (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h2))) rfl h1 h3
        · exact tryR (q.1 - ((m : ℤ) - q.2), (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr h2))) rfl h1 h3
        · exact tryD (q.2, q.2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h2)) rfl h1 h3
        · exact tryD (q.1, q.1) (by unfold OnBoard; dsimp; omega) (Or.inl h2) rfl (Or.inr h1) h3
        · exact tryA (2 * (m : ℤ) - q.2, q.2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h2)) (by dsimp; omega) h1 h3
        · exact tryA (q.1, 2 * (m : ℤ) - q.1) (by unfold OnBoard; dsimp; omega) (Or.inl h2) (by dsimp; omega) (Or.inl h1) h3
        · exact tryD ((q.1 + q.2) / 2, (q.1 + q.2) / 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr h2))) rfl h1 h3
        · exact tryA ((m : ℤ) + (q.1 - q.2) / 2, (m : ℤ) - (q.1 - q.2) / 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h2))) (by dsimp; omega) h1 h3

lemma upper_regime4 {m : ℕ} (hm : 5 ≤ m) {wk q : ℤ × ℤ}
    (hs : Start (2 * m + 1) wk q ((m : ℤ), (m : ℤ) - 1)) :
    Win (2 * m + 1) (m + 1) wk q ((m : ℤ), (m : ℤ) - 1) := by
  by_cases hle : q.1 ≤ (m : ℤ)
  · exact upper_regime4_half hm hs hle
  · let I := isoFlipX (2 * m + 1)
    have hfix : I.f ((m : ℤ), (m : ℤ) - 1) = ((m : ℤ), (m : ℤ) - 1) :=
      Prod.ext (by dsimp [I, isoFlipX]; omega) rfl
    have hw := upper_regime4_half hm (by rw [← hfix]; exact I.start hs) (by dsimp [I, isoFlipX]; omega)
    have hw' := I.win hw; rw [← hfix] at hw'; simpa [I.invol] using hw'

-- ===================== REGIME 3: odd n = 2*m + 1, bk = (m, m) =====================

set_option maxHeartbeats 800000 in
lemma r3_lo_arith {m wx wy qx qy : ℤ} (hm : 5 ≤ m)
    (hw1 : 0 ≤ wx ∧ wx < 2 * m + 1 ∧ 0 ≤ wy ∧ wy < 2 * m + 1)
    (hq1 : 0 ≤ qx ∧ qx ≤ m - 2 ∧ 0 ≤ qy ∧ qy ≤ m - 4 ∧ qy ≤ qx)
    (hwq : wx ≠ qx ∨ wy ≠ qy)
    (hgap : wx - m ≥ 2 ∨ m - wx ≥ 2 ∨ wy - m ≥ 2 ∨ m - wy ≥ 2)
    (hbd : qx = qy → wx = wy ∧ ((qx < wx ∧ wx < m) ∨ (m < wx ∧ wx < qx))) :
    (ClearHoriz (wx, wy) (m, m) (qx, qy) (m - 1, qy) ∧ ¬ (wx = m - 1 ∧ InRng qy (m - 1) qy (m + 1) wy)) ∨
    (ClearHoriz (wx, wy) (m, m) (qx, qy) (m + 1, qy) ∧ ¬ (wx = m + 1 ∧ InRng qy (m - 1) qy (m + 1) wy)) ∨
    (qx ≤ m - 4 ∧ ClearVert (wx, wy) (m, m) (qx, qy) (qx, m - 1) ∧ ¬ (wy = m - 1 ∧ InRng qx (m - 1) qx (m + 1) wx)) ∨
    (qx ≤ m - 4 ∧ ClearVert (wx, wy) (m, m) (qx, qy) (qx, m + 1) ∧ ¬ (wy = m + 1 ∧ InRng qx (m - 1) qx (m + 1) wx)) ∨
    ClearDiag (wx, wy) (m, m) (qx, qy) (m - 2, m) ∨
    ClearDiag (wx, wy) (m, m) (qx, qy) (m - 2, m - 1) ∨
    ClearDiag (wx, wy) (m, m) (qx, qy) (m - 1, m - 2) ∨
    ClearDiag (wx, wy) (m, m) (qx, qy) (m, m - 2) ∨
    ClearDiag (wx, wy) (m, m) (qx, qy) (m + 1, m - 2) ∨
    ClearVert (wx, wy) (m, m) (qx, qy) (m - 2, m - 1) ∨
    (0 ≤ qx + (m - 1 - qy) ∧ qx + (m - 1 - qy) < 2 * m + 1 ∧ (qx + (m - 1 - qy) ≥ m + 4 ∨ qx + (m - 1 - qy) ≤ m - 4) ∧
      ClearDiag (wx, wy) (m, m) (qx, qy) (qx + (m - 1 - qy), m - 1) ∧
      ¬ (wy = m - 1 ∧ InRng (qx + (m - 1 - qy)) (m - 1) (qx + (m - 1 - qy)) (m + 1) wx)) ∨
    (0 ≤ qx - (m - 1 - qy) ∧ qx - (m - 1 - qy) < 2 * m + 1 ∧ (qx - (m - 1 - qy) ≥ m + 4 ∨ qx - (m - 1 - qy) ≤ m - 4) ∧
      ClearAnti (wx, wy) (m, m) (qx, qy) (qx - (m - 1 - qy), m - 1) ∧
      ¬ (wy = m - 1 ∧ InRng (qx - (m - 1 - qy)) (m - 1) (qx - (m - 1 - qy)) (m + 1) wx)) ∨
    (0 ≤ qy + (m - 1 - qx) ∧ qy + (m - 1 - qx) < 2 * m + 1 ∧ (qy + (m - 1 - qx) ≥ m + 4 ∨ qy + (m - 1 - qx) ≤ m - 4) ∧
      ClearDiag (wx, wy) (m, m) (qx, qy) (m - 1, qy + (m - 1 - qx)) ∧
      ¬ (wx = m - 1 ∧ InRng (qy + (m - 1 - qx)) (m - 1) (qy + (m - 1 - qx)) (m + 1) wy)) := by
  unfold ClearHoriz ClearVert ClearDiag ClearAnti Betw InRng at *
  by_cases hwy : wy = qy
  · by_cases hwx : wx = m - 1 <;> grind (splits := 25)
  · by_cases hwx1 : wx = m - 1
    · grind (splits := 25)
    · by_cases hwx2 : wx = m + 1
      · grind (splits := 25)
      · grind (splits := 25)

set_option maxHeartbeats 800000 in
lemma r3_hi_arith {m wx wy qx qy : ℤ} (hm : 5 ≤ m)
    (hw1 : 0 ≤ wx ∧ wx < 2 * m + 1 ∧ 0 ≤ wy ∧ wy < 2 * m + 1)
    (hq1 : m - 3 ≤ qy ∧ qy ≤ qx ∧ qx ≤ m)
    (hwq : wx ≠ qx ∨ wy ≠ qy) (hqb : qx ≠ m ∨ qy ≠ m)
    (hgap : wx - m ≥ 2 ∨ m - wx ≥ 2 ∨ wy - m ≥ 2 ∨ m - wy ≥ 2)
    (hj1 : ¬ ((m - qx = 1 ∨ m - qx = -1) ∧ (m - qy = 2 ∨ m - qy = -2)))
    (hj2 : ¬ ((m - qx = 2 ∨ m - qx = -2) ∧ (m - qy = 1 ∨ m - qy = -1)))
    (hbv : qx = m → wx = m ∧ ((qy < wy ∧ wy < m) ∨ (m < wy ∧ wy < qy)))
    (hbh : qy = m → wy = m ∧ ((qx < wx ∧ wx < m) ∨ (m < wx ∧ wx < qx)))
    (hbd : qx = qy → wx = wy ∧ ((qx < wx ∧ wx < m) ∨ (m < wx ∧ wx < qx))) :
    ClearHoriz (wx, wy) (m, m) (qx, qy) (m - 2, m - 1) ∨
    ClearVert (wx, wy) (m, m) (qx, qy) (m - 2, m - 1) ∨
    ClearDiag (wx, wy) (m, m) (qx, qy) (m - 2, m - 1) ∨
    ClearHoriz (wx, wy) (m, m) (qx, qy) (m - 1, m - 2) ∨
    ClearVert (wx, wy) (m, m) (qx, qy) (m - 1, m - 2) ∨
    ClearDiag (wx, wy) (m, m) (qx, qy) (m - 1, m - 2) ∨
    ClearAnti (wx, wy) (m, m) (qx, qy) (m - 1, m - 2) ∨
    ClearVert (wx, wy) (m, m) (qx, qy) (m, m - 2) ∨
    ClearDiag (wx, wy) (m, m) (qx, qy) (m, m - 2) ∨
    ClearDiag (wx, wy) (m, m) (qx, qy) (m + 1, m - 2) ∨
    ((m - 2 ≠ wx ∨ m - 1 ≠ wy) ∧ qx = m - 3 ∧ qy = m - 3) ∨
    (ClearVert (wx, wy) (m, m) (qx, qy) (m - 1, 0) ∧ ¬ (wx = m - 1 ∧ 0 ≤ wy ∧ wy ≤ m + 1)) := by
  unfold ClearHoriz ClearVert ClearDiag ClearAnti Betw at *
  have hqx_c : qx = m - 3 ∨ qx = m - 2 ∨ qx = m - 1 ∨ qx = m := by omega
  have hqy_c : qy = m - 3 ∨ qy = m - 2 ∨ qy = m - 1 ∨ qy = m := by omega
  rcases hqx_c with rfl | rfl | rfl | rfl <;> rcases hqy_c with rfl | rfl | rfl | rfl <;> grind (splits := 20)

lemma upper_regime3_oct {m : ℕ} (hm : 5 ≤ m) {wk q : ℤ × ℤ}
    (hs : Start (2 * m + 1) wk q ((m : ℤ), (m : ℤ))) (hqle : q.2 ≤ q.1) (hqm : q.1 ≤ (m : ℤ)) :
    Win (2 * m + 1) (m + 1) wk q ((m : ℤ), (m : ℤ)) := by
  obtain ⟨hw, hq, _, hwq, hwb, hqb, hgap, hj1, hj2, hbv, hbh, hbd, hba⟩ := start_facts hs
  dsimp at hwb hqb hgap hj1 hj2 hbv hbh hbd hba
  have hne_wb : wk ≠ ((m : ℤ), (m : ℤ)) := hs.2.2.2.2.2.1
  have hnk_wb : ¬ KAdj wk ((m : ℤ), (m : ℤ)) := hs.2.2.2.2.2.2.1
  let bk : ℤ × ℤ := ((m : ℤ), (m : ℤ))
  have tryF : ∀ q1 : ℤ × ℤ, OnBoard (2 * m + 1) q1 →
      (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1 ∨
        (q1 ≠ wk ∧ q1 ≠ bk ∧
          (((q1.1 - q.1 = 1 ∨ q1.1 - q.1 = -1) ∧ (q1.2 - q.2 = 2 ∨ q1.2 - q.2 = -2)) ∨
           ((q1.1 - q.1 = 2 ∨ q1.1 - q.1 = -2) ∧ (q1.2 - q.2 = 1 ∨ q1.2 - q.2 = -1))))) →
      ((q1.1 = (m : ℤ) - 2 ∧ (m : ℤ) - 1 ≤ q1.2 ∧ q1.2 ≤ (m : ℤ) + 1) ∨
       (q1.2 = (m : ℤ) - 2 ∧ (m : ℤ) - 1 ≤ q1.1 ∧ q1.1 ≤ (m : ℤ) + 1)) →
      Win (2 * m + 1) (m + 1) wk q bk := by
    intro q1 ho hcl hf
    have hmv : WMove (2 * m + 1) wk q bk wk q1 := by
      rcases hcl with c | c | c | c | ⟨hnw, hnb, hj⟩
      · exact wmove_vert ho c
      · exact wmove_horiz ho c
      · exact wmove_diag ho c
      · exact wmove_anti ho c
      · exact wmove_jump ho hnw hnb hj
    refine win_of_can_force (by omega) hs.2.2.1 hnk_wb ⟨q1, hmv, ?_⟩
    rcases hf with ⟨hx, hy1, hy2⟩ | ⟨hy, hx1, hx2⟩
    · exact Or.inr (Or.inr (Or.inr ⟨by dsimp [bk]; omega, by dsimp [bk]; omega, abs_le.mpr ⟨by dsimp [bk]; omega, by dsimp [bk]; omega⟩⟩))
    · exact Or.inr (Or.inl ⟨by dsimp [bk]; omega, by dsimp [bk]; omega, abs_le.mpr ⟨by dsimp [bk]; omega, by dsimp [bk]; omega⟩⟩)
  have tryFm1 : ∀ q1 : ℤ × ℤ, OnBoard (2 * m + 1) q1 →
      (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1) →
      q1.1 = (m : ℤ) - 1 → (q1.2 ≥ (m : ℤ) + 4 ∨ q1.2 ≤ (m : ℤ) - 4) →
      ¬ (wk.1 = (m : ℤ) - 1 ∧ InRng q1.2 ((m : ℤ) - 1) q1.2 ((m : ℤ) + 1) wk.2) →
      Win (2 * m + 1) (m + 1) wk q bk := by
    intro q1 ho hcl hx hy hclr
    have hmv : WMove (2 * m + 1) wk q bk wk q1 := by
      rcases hcl with c | c | c | c <;> [exact wmove_vert ho c; exact wmove_horiz ho c; exact wmove_diag ho c; exact wmove_anti ho c]
    exact good_3_file_m1 hm hne_wb hnk_wb hmv hx hy (fun ⟨a, b, c⟩ => hclr ⟨a, inRng_of_minmax ⟨b, c⟩⟩)
  have tryFp1 : ∀ q1 : ℤ × ℤ, OnBoard (2 * m + 1) q1 →
      (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1) →
      q1.1 = (m : ℤ) + 1 → (q1.2 ≥ (m : ℤ) + 4 ∨ q1.2 ≤ (m : ℤ) - 4) →
      ¬ (wk.1 = (m : ℤ) + 1 ∧ InRng q1.2 ((m : ℤ) - 1) q1.2 ((m : ℤ) + 1) wk.2) →
      Win (2 * m + 1) (m + 1) wk q bk := by
    intro q1 ho hcl hx hy hclr
    have hmv : WMove (2 * m + 1) wk q bk wk q1 := by
      rcases hcl with c | c | c | c <;> [exact wmove_vert ho c; exact wmove_horiz ho c; exact wmove_diag ho c; exact wmove_anti ho c]
    exact good_3_file_p1 hm hne_wb hnk_wb hmv hx hy (fun ⟨a, b, c⟩ => hclr ⟨a, inRng_of_minmax ⟨b, c⟩⟩)
  have tryRm1 : ∀ q1 : ℤ × ℤ, OnBoard (2 * m + 1) q1 →
      (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1) →
      q1.2 = (m : ℤ) - 1 → (q1.1 ≥ (m : ℤ) + 4 ∨ q1.1 ≤ (m : ℤ) - 4) →
      ¬ (wk.2 = (m : ℤ) - 1 ∧ InRng q1.1 ((m : ℤ) - 1) q1.1 ((m : ℤ) + 1) wk.1) →
      Win (2 * m + 1) (m + 1) wk q bk := by
    intro q1 ho hcl hy hx hclr
    have hmv : WMove (2 * m + 1) wk q bk wk q1 := by
      rcases hcl with c | c | c | c <;> [exact wmove_vert ho c; exact wmove_horiz ho c; exact wmove_diag ho c; exact wmove_anti ho c]
    exact good_3_rank_m1 hm hne_wb hnk_wb hmv hy hx (fun ⟨a, b, c⟩ => hclr ⟨a, inRng_of_minmax ⟨b, c⟩⟩)
  have tryRp1 : ∀ q1 : ℤ × ℤ, OnBoard (2 * m + 1) q1 →
      (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1) →
      q1.2 = (m : ℤ) + 1 → (q1.1 ≥ (m : ℤ) + 4 ∨ q1.1 ≤ (m : ℤ) - 4) →
      ¬ (wk.2 = (m : ℤ) + 1 ∧ InRng q1.1 ((m : ℤ) - 1) q1.1 ((m : ℤ) + 1) wk.1) →
      Win (2 * m + 1) (m + 1) wk q bk := by
    intro q1 ho hcl hy hx hclr
    have hmv : WMove (2 * m + 1) wk q bk wk q1 := by
      rcases hcl with c | c | c | c <;> [exact wmove_vert ho c; exact wmove_horiz ho c; exact wmove_diag ho c; exact wmove_anti ho c]
    exact good_3_rank_p1 hm hne_wb hnk_wb hmv hy hx (fun ⟨a, b, c⟩ => hclr ⟨a, inRng_of_minmax ⟨b, c⟩⟩)
  by_cases hylo : q.2 ≤ (m : ℤ) - 4
  · by_cases hxm : q.1 = (m : ℤ)
    · have hwv := hbv hxm
      exact tryFm1 ((m : ℤ) - 1, q.2) (by unfold OnBoard; dsimp; omega)
        (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by unfold Betw; dsimp; omega, by unfold Betw; dsimp [bk]; omega⟩))
        rfl (Or.inr hylo) (by unfold InRng; dsimp; omega)
    · by_cases hxm1 : q.1 = (m : ℤ) - 1
      · by_cases h1 : ClearVert wk bk q ((m : ℤ) - 1, 0) ∧ ¬ (wk.1 = (m : ℤ) - 1 ∧ 0 ≤ wk.2 ∧ wk.2 ≤ (m : ℤ) + 1)
        · exact tryFm1 ((m : ℤ) - 1, 0) (by unfold OnBoard; dsimp; omega) (Or.inl h1.1) rfl (Or.inr (by dsimp; omega))
            (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h1.2 ⟨a, by omega, by omega⟩)
        · by_cases h2 : ClearVert wk bk q ((m : ℤ) - 1, 2 * (m : ℤ)) ∧ ¬ (wk.1 = (m : ℤ) - 1 ∧ (m : ℤ) - 1 ≤ wk.2 ∧ wk.2 ≤ 2 * (m : ℤ))
          · exact tryFm1 ((m : ℤ) - 1, 2 * (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inl h2.1) rfl (Or.inl (by dsimp; omega))
              (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h2.2 ⟨a, by omega, by omega⟩)
          · exact tryFp1 ((m : ℤ) + 1, q.2) (by unfold OnBoard; dsimp; omega)
              (Or.inr (Or.inl ⟨rfl, by dsimp; omega,
                by simp only [ClearVert, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega,
                by simp only [ClearVert, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega⟩))
              rfl (Or.inr hylo) (by unfold InRng; dsimp; simp only [ClearVert, Betw] at h1 h2; dsimp [bk] at h1 h2; omega)
      · rcases r3_lo_arith (m := (m : ℤ)) (by omega) (by omega) (by omega) hwq hgap
          (by intro h; have := hbd (by omega); exact ⟨by omega, this.2⟩) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
          h1 | h1 | h1 | h1 | h1 | h1 |
          ⟨ho1, ho2, h1, h2, h3⟩ | ⟨ho1, ho2, h1, h2, h3⟩ | ⟨ho1, ho2, h1, h2, h3⟩
        · exact tryFm1 ((m : ℤ) - 1, q.2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h1)) rfl (Or.inr hylo) h2
        · exact tryFp1 ((m : ℤ) + 1, q.2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h1)) rfl (Or.inr hylo) h2
        · exact tryRm1 (q.1, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inl h2) rfl (Or.inr h1) h3
        · exact tryRp1 (q.1, (m : ℤ) + 1) (by unfold OnBoard; dsimp; omega) (Or.inl h2) rfl (Or.inr h1) h3
        · exact tryF ((m : ℤ) - 2, (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1))) (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
        · exact tryF ((m : ℤ) - 2, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1))) (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
        · exact tryF ((m : ℤ) - 1, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1))) (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
        · exact tryF ((m : ℤ), (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1))) (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
        · exact tryF ((m : ℤ) + 1, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1))) (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
        · exact tryF ((m : ℤ) - 2, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inl h1) (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
        · exact tryRm1 (q.1 + ((m : ℤ) - 1 - q.2), (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h2))) rfl h1 h3
        · exact tryRm1 (q.1 - ((m : ℤ) - 1 - q.2), (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr h2))) rfl h1 h3
        · exact tryFm1 ((m : ℤ) - 1, q.2 + ((m : ℤ) - 1 - q.1)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h2))) rfl h1 h3
  · rcases r3_hi_arith (m := (m : ℤ)) (by omega) (by omega) (by omega) hwq hqb hgap hj1 hj2 hbv hbh
      (by intro h; have := hbd (by omega); exact ⟨by omega, this.2⟩) with
      h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | ⟨hnw, hqx3, hqy3⟩ | ⟨h1, h2⟩
    · exact tryF ((m : ℤ) - 2, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h1)) (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
    · exact tryF ((m : ℤ) - 2, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inl h1) (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
    · exact tryF ((m : ℤ) - 2, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1))) (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
    · exact tryF ((m : ℤ) - 1, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h1)) (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
    · exact tryF ((m : ℤ) - 1, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inl h1) (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
    · exact tryF ((m : ℤ) - 1, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1))) (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
    · exact tryF ((m : ℤ) - 1, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr (Or.inl h1)))) (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
    · exact tryF ((m : ℤ), (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inl h1) (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
    · exact tryF ((m : ℤ), (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1))) (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
    · exact tryF ((m : ℤ) + 1, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1))) (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
    · exact tryF ((m : ℤ) - 2, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨by intro h; have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp at *; omega,
          by intro h; have := congrArg Prod.fst h; dsimp [bk] at *; omega, Or.inl ⟨Or.inl (by dsimp; omega), Or.inl (by dsimp; omega)⟩⟩))))
        (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
    · exact tryFm1 ((m : ℤ) - 1, 0) (by unfold OnBoard; dsimp; omega) (Or.inl h1) rfl (Or.inr (by dsimp; omega))
        (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h2 ⟨a, by omega, by omega⟩)

lemma upper_regime3 {m : ℕ} (hm : 5 ≤ m) {wk q : ℤ × ℤ}
    (hs : Start (2 * m + 1) wk q ((m : ℤ), (m : ℤ))) :
    Win (2 * m + 1) (m + 1) wk q ((m : ℤ), (m : ℤ)) := by
  have Hquad : ∀ wk q, Start (2 * m + 1) wk q ((m : ℤ), (m : ℤ)) → q.1 ≤ (m : ℤ) → q.2 ≤ (m : ℤ) →
      Win (2 * m + 1) (m + 1) wk q ((m : ℤ), (m : ℤ)) := by
    intro wk q hs h1 h2
    by_cases hle : q.2 ≤ q.1
    · exact upper_regime3_oct hm hs hle h1
    · let I := isoSwap (2 * m + 1)
      have hfix : I.f ((m : ℤ), (m : ℤ)) = ((m : ℤ), (m : ℤ)) := rfl
      have hw := upper_regime3_oct hm (by rw [← hfix]; exact I.start hs) (by dsimp [I, isoSwap]; omega) (by dsimp [I, isoSwap]; omega)
      have hw' := I.win hw; rw [← hfix] at hw'; simpa [I.invol] using hw'
  have Hleft : ∀ wk q, Start (2 * m + 1) wk q ((m : ℤ), (m : ℤ)) → q.1 ≤ (m : ℤ) →
      Win (2 * m + 1) (m + 1) wk q ((m : ℤ), (m : ℤ)) := by
    intro wk q hs h1
    by_cases h2 : q.2 ≤ (m : ℤ)
    · exact Hquad wk q hs h1 h2
    · let I := isoFlipY (2 * m + 1)
      have hfix : I.f ((m : ℤ), (m : ℤ)) = ((m : ℤ), (m : ℤ)) := Prod.ext rfl (by dsimp [I, isoFlipY]; omega)
      have hw := Hquad (I.f wk) (I.f q) (by rw [← hfix]; exact I.start hs) (by dsimp [I, isoFlipY]; omega) (by dsimp [I, isoFlipY]; omega)
      have hw' := I.win hw; rw [← hfix] at hw'; simpa [I.invol] using hw'
  by_cases h1 : q.1 ≤ (m : ℤ)
  · exact Hleft wk q hs h1
  · let I := isoFlipX (2 * m + 1)
    have hfix : I.f ((m : ℤ), (m : ℤ)) = ((m : ℤ), (m : ℤ)) := Prod.ext (by dsimp [I, isoFlipX]; omega) rfl
    have hw := Hleft (I.f wk) (I.f q) (by rw [← hfix]; exact I.start hs) (by dsimp [I, isoFlipX]; omega)
    have hw' := I.win hw; rw [← hfix] at hw'; simpa [I.invol] using hw'

-- ===================== REGIME 2: even n = 2*m, bk = (m - 1, m - 1) =====================

lemma r2_hi_arith {m wx wy qx qy : ℤ} (hm : 6 ≤ m)
    (hw1 : 0 ≤ wx ∧ wx < 2 * m ∧ 0 ≤ wy ∧ wy < 2 * m)
    (hq1 : m + 3 ≤ qy ∧ qy ≤ qx ∧ qx < 2 * m)
    (hwq : wx ≠ qx ∨ wy ≠ qy) :
    (ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (m - 1, qy) ∧ ¬ (wx = m - 1 ∧ InRng qy (m - 2) qy (m + 1) wy)) ∨
    (ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (m, qy) ∧ ¬ (wx = m ∧ InRng qy (m - 2) qy (m + 1) wy)) ∨
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (qx, m - 1) ∧ ¬ (wy = m - 1 ∧ InRng qx (m - 2) qx (m + 1) wx)) ∨
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (qx, m) ∧ ¬ (wy = m ∧ InRng qx (m - 2) qx (m + 1) wx)) := by
  unfold ClearHoriz ClearVert Betw InRng at *
  grind (splits := 20)

set_option maxHeartbeats 1600000 in
lemma r2_lo_arith {m wx wy qx qy : ℤ} (hm : 6 ≤ m)
    (hw1 : 0 ≤ wx ∧ wx < 2 * m ∧ 0 ≤ wy ∧ wy < 2 * m)
    (hq1 : 0 ≤ qy ∧ qy ≤ m - 5 ∧ qy ≤ qx ∧ qx < 2 * m ∧ qx ≠ m - 1 ∧ qx ≠ m)
    (hwq : wx ≠ qx ∨ wy ≠ qy)
    (hgap : wx - (m - 1) ≥ 2 ∨ (m - 1) - wx ≥ 2 ∨ wy - (m - 1) ≥ 2 ∨ (m - 1) - wy ≥ 2)
    (hbd : qx = qy → wx = wy ∧ ((qx < wx ∧ wx < m - 1) ∨ (m - 1 < wx ∧ wx < qx)))
    (hba : qx + qy = 2 * m - 2 → wx + wy = 2 * m - 2 ∧ ((qx < wx ∧ wx < m - 1) ∨ (m - 1 < wx ∧ wx < qx))) :
    (ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (m - 1, qy) ∧ ¬ (wx = m - 1 ∧ InRng qy (m - 2) qy (m + 1) wy)) ∨
    (ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (m, qy) ∧ ¬ (wx = m ∧ InRng qy (m - 2) qy (m + 1) wy)) ∨
    ((qx ≤ m - 5 ∨ qx ≥ m + 3) ∧ ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (qx, m - 1) ∧ ¬ (wy = m - 1 ∧ InRng qx (m - 2) qx (m + 1) wx)) ∨
    ((qx ≤ m - 5 ∨ qx ≥ m + 3) ∧ ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (qx, m) ∧ ¬ (wy = m ∧ InRng qx (m - 2) qx (m + 1) wx)) ∨
    ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m - 3, m - 1) ∨
    ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m - 3, m - 1) ∨
    ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m - 3, m - 2) ∨
    ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m - 3, m - 2) ∨
    ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m - 2, m - 3) ∨
    ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m - 2, m - 3) ∨
    ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m - 2, m - 3) ∨
    ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m - 1, m - 3) ∨
    ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m, m - 3) ∨
    ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 1) ∨
    ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 1) ∨
    ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 1) ∨
    ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 2) ∨
    ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 2) ∨
    (0 ≤ qx + (m - 1 - qy) ∧ qx + (m - 1 - qy) < 2 * m ∧ (qx + (m - 1 - qy) ≥ m + 3 ∨ qx + (m - 1 - qy) ≤ m - 5) ∧
      ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (qx + (m - 1 - qy), m - 1) ∧
      ¬ (wy = m - 1 ∧ InRng (qx + (m - 1 - qy)) (m - 2) (qx + (m - 1 - qy)) (m + 1) wx)) ∨
    (0 ≤ qx - (m - 1 - qy) ∧ qx - (m - 1 - qy) < 2 * m ∧ (qx - (m - 1 - qy) ≥ m + 3 ∨ qx - (m - 1 - qy) ≤ m - 5) ∧
      ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (qx - (m - 1 - qy), m - 1) ∧
      ¬ (wy = m - 1 ∧ InRng (qx - (m - 1 - qy)) (m - 2) (qx - (m - 1 - qy)) (m + 1) wx)) ∨
    (0 ≤ qx + (m - qy) ∧ qx + (m - qy) < 2 * m ∧ (qx + (m - qy) ≥ m + 3 ∨ qx + (m - qy) ≤ m - 5) ∧
      ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (qx + (m - qy), m) ∧
      ¬ (wy = m ∧ InRng (qx + (m - qy)) (m - 2) (qx + (m - qy)) (m + 1) wx)) ∨
    (0 ≤ qx - (m - qy) ∧ qx - (m - qy) < 2 * m ∧ (qx - (m - qy) ≥ m + 3 ∨ qx - (m - qy) ≤ m - 5) ∧
      ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (qx - (m - qy), m) ∧
      ¬ (wy = m ∧ InRng (qx - (m - qy)) (m - 2) (qx - (m - qy)) (m + 1) wx)) := by
  unfold ClearHoriz ClearVert ClearDiag ClearAnti Betw InRng at *
  by_cases hwy : wy = qy
  · by_cases hwx : wx = m - 1 <;> by_cases hwx2 : wx = m <;> grind (splits := 25)
  · by_cases hwx1 : wx = m - 1
    · grind (splits := 25)
    · by_cases hwx2 : wx = m
      · grind (splits := 25)
      · grind (splits := 25)

set_option maxHeartbeats 1600000 in
lemma r2_right_arith {m wx wy qx qy : ℤ} (hm : 6 ≤ m)
    (hw1 : 0 ≤ wx ∧ wx < 2 * m ∧ 0 ≤ wy ∧ wy < 2 * m)
    (hq1 : m - 4 ≤ qy ∧ qy ≤ m + 2 ∧ m + 3 ≤ qx ∧ qx < 2 * m ∧ qy ≠ m - 1 ∧ qy ≠ m)
    (hwq : wx ≠ qx ∨ wy ≠ qy)
    (hgap : wx - (m - 1) ≥ 2 ∨ (m - 1) - wx ≥ 2 ∨ wy - (m - 1) ≥ 2 ∨ (m - 1) - wy ≥ 2) :
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (qx, m - 1) ∧ ¬ (wy = m - 1 ∧ InRng qx (m - 2) qx (m + 1) wx)) ∨
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (qx, m) ∧ ¬ (wy = m ∧ InRng qx (m - 2) qx (m + 1) wx)) ∨
    ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 2) ∨
    ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 2) ∨
    ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 2) ∨
    ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 1) ∨
    ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 1) ∨
    ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m) ∨
    ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m) ∨
    ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (m, m + 1) ∨
    ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m, m + 1) ∨
    (0 ≤ qy + (m - 1 - qx) ∧ qy + (m - 1 - qx) < 2 * m ∧ (qy + (m - 1 - qx) ≥ m + 3 ∨ qy + (m - 1 - qx) ≤ m - 5) ∧
      ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m - 1, qy + (m - 1 - qx)) ∧
      ¬ (wx = m - 1 ∧ InRng (qy + (m - 1 - qx)) (m - 2) (qy + (m - 1 - qx)) (m + 1) wy)) ∨
    (0 ≤ qy - (m - 1 - qx) ∧ qy - (m - 1 - qx) < 2 * m ∧ (qy - (m - 1 - qx) ≥ m + 3 ∨ qy - (m - 1 - qx) ≤ m - 5) ∧
      ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m - 1, qy - (m - 1 - qx)) ∧
      ¬ (wx = m - 1 ∧ InRng (qy - (m - 1 - qx)) (m - 2) (qy - (m - 1 - qx)) (m + 1) wy)) ∨
    (0 ≤ qy + (m - qx) ∧ qy + (m - qx) < 2 * m ∧ (qy + (m - qx) ≥ m + 3 ∨ qy + (m - qx) ≤ m - 5) ∧
      ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m, qy + (m - qx)) ∧
      ¬ (wx = m ∧ InRng (qy + (m - qx)) (m - 2) (qy + (m - qx)) (m + 1) wy)) ∨
    (0 ≤ qy - (m - qx) ∧ qy - (m - qx) < 2 * m ∧ (qy - (m - qx) ≥ m + 3 ∨ qy - (m - qx) ≤ m - 5) ∧
      ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m, qy - (m - qx)) ∧
      ¬ (wx = m ∧ InRng (qy - (m - qx)) (m - 2) (qy - (m - qx)) (m + 1) wy)) := by
  unfold ClearHoriz ClearVert ClearDiag ClearAnti Betw InRng at *
  by_cases hwx : wx = qx
  · by_cases hwy : wy = m - 1 <;> by_cases hwy2 : wy = m <;> grind (splits := 25)
  · by_cases hwy1 : wy = m - 1
    · grind (splits := 25)
    · by_cases hwy2 : wy = m
      · grind (splits := 25)
      · grind (splits := 25)

set_option maxHeartbeats 1600000 in
lemma r2_box_arith {m wx wy qx qy : ℤ} (hm : 6 ≤ m)
    (hw1 : 0 ≤ wx ∧ wx < 2 * m ∧ 0 ≤ wy ∧ wy < 2 * m)
    (hq1 : m - 4 ≤ qy ∧ qy ≤ qx ∧ qx ≤ m + 2)
    (hwq : wx ≠ qx ∨ wy ≠ qy) (hqb : qx ≠ m - 1 ∨ qy ≠ m - 1)
    (hgap : wx - (m - 1) ≥ 2 ∨ (m - 1) - wx ≥ 2 ∨ wy - (m - 1) ≥ 2 ∨ (m - 1) - wy ≥ 2)
    (hj1 : ¬ ((m - 1 - qx = 1 ∨ m - 1 - qx = -1) ∧ (m - 1 - qy = 2 ∨ m - 1 - qy = -2)))
    (hj2 : ¬ ((m - 1 - qx = 2 ∨ m - 1 - qx = -2) ∧ (m - 1 - qy = 1 ∨ m - 1 - qy = -1)))
    (hbv : qx = m - 1 → wx = m - 1 ∧ ((qy < wy ∧ wy < m - 1) ∨ (m - 1 < wy ∧ wy < qy)))
    (hbh : qy = m - 1 → wy = m - 1 ∧ ((qx < wx ∧ wx < m - 1) ∨ (m - 1 < wx ∧ wx < qx)))
    (hbd : qx = qy → wx = wy ∧ ((qx < wx ∧ wx < m - 1) ∨ (m - 1 < wx ∧ wx < qx)))
    (hba : qx + qy = 2 * m - 2 → wx + wy = 2 * m - 2 ∧ ((qx < wx ∧ wx < m - 1) ∨ (m - 1 < wx ∧ wx < qx))) :
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m - 1, 0) ∧ ¬ (wx = m - 1 ∧ 0 ≤ wy ∧ wy ≤ m + 1)) ∨
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m - 1, 2 * m - 1) ∧ ¬ (wx = m - 1 ∧ m - 2 ≤ wy ∧ wy ≤ 2 * m - 1)) ∨
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m, 0) ∧ ¬ (wx = m ∧ 0 ≤ wy ∧ wy ≤ m + 1)) ∨
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m, 2 * m - 1) ∧ ¬ (wx = m ∧ m - 2 ≤ wy ∧ wy ≤ 2 * m - 1)) ∨
    (ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (0, m - 1) ∧ ¬ (wy = m - 1 ∧ 0 ≤ wx ∧ wx ≤ m + 1)) ∨
    (ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (2 * m - 1, m - 1) ∧ ¬ (wy = m - 1 ∧ m - 2 ≤ wx ∧ wx ≤ 2 * m - 1)) ∨
    (ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (0, m) ∧ ¬ (wy = m ∧ 0 ≤ wx ∧ wx ≤ m + 1)) ∨
    (ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (2 * m - 1, m) ∧ ¬ (wy = m ∧ m - 2 ≤ wx ∧ wx ≤ 2 * m - 1)) ∨
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m - 3, m - 2) ∨ ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (m - 3, m - 2) ∨ ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m - 3, m - 2) ∨ ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m - 3, m - 2)) ∨
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m - 3, m - 1) ∨ ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (m - 3, m - 1) ∨ ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m - 3, m - 1) ∨ ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m - 3, m - 1)) ∨
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m - 2, m - 3) ∨ ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (m - 2, m - 3) ∨ ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m - 2, m - 3) ∨ ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m - 2, m - 3)) ∨
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m - 1, m - 3) ∨ ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (m - 1, m - 3) ∨ ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m - 1, m - 3) ∨ ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m - 1, m - 3)) ∨
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m, m - 3) ∨ ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (m, m - 3) ∨ ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m, m - 3) ∨ ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m, m - 3)) ∨
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 2) ∨ ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 2) ∨ ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 2) ∨ ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 2)) ∨
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 1) ∨ ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 1) ∨ ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 1) ∨ ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m - 1)) ∨
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m) ∨ ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m) ∨ ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m) ∨ ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m + 1, m)) ∨
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m, m + 1) ∨ ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (m, m + 1) ∨ ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m, m + 1) ∨ ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m, m + 1)) ∨
    (ClearVert (wx, wy) (m - 1, m - 1) (qx, qy) (m - 1, m + 1) ∨ ClearHoriz (wx, wy) (m - 1, m - 1) (qx, qy) (m - 1, m + 1) ∨ ClearDiag (wx, wy) (m - 1, m - 1) (qx, qy) (m - 1, m + 1) ∨ ClearAnti (wx, wy) (m - 1, m - 1) (qx, qy) (m - 1, m + 1)) ∨
    ((m + 1 ≠ wx ∨ m - 2 ≠ wy) ∧ ((((m + 1 - qx = 1 ∨ m + 1 - qx = -1) ∧ (m - 2 - qy = 2 ∨ m - 2 - qy = -2)) ∨ ((m + 1 - qx = 2 ∨ m + 1 - qx = -2) ∧ (m - 2 - qy = 1 ∨ m - 2 - qy = -1))))) ∨
    ((m - 2 ≠ wx ∨ m - 3 ≠ wy) ∧ ((((m - 2 - qx = 1 ∨ m - 2 - qx = -1) ∧ (m - 3 - qy = 2 ∨ m - 3 - qy = -2)) ∨ ((m - 2 - qx = 2 ∨ m - 2 - qx = -2) ∧ (m - 3 - qy = 1 ∨ m - 3 - qy = -1))))) ∨
    ((m + 1 ≠ wx ∨ m ≠ wy) ∧ qx = m + 2 ∧ qy = m + 2) := by
  unfold ClearHoriz ClearVert ClearDiag ClearAnti Betw at *
  have hqx_c : qx = m - 4 ∨ qx = m - 3 ∨ qx = m - 2 ∨ qx = m - 1 ∨ qx = m ∨ qx = m + 1 ∨ qx = m + 2 := by omega
  have hqy_c : qy = m - 4 ∨ qy = m - 3 ∨ qy = m - 2 ∨ qy = m - 1 ∨ qy = m ∨ qy = m + 1 ∨ qy = m + 2 := by omega
  rcases hqx_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hqy_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  grind (splits := 20)

set_option maxHeartbeats 1600000 in
lemma upper_regime2_half {m : ℕ} (hm : 6 ≤ m) {wk q : ℤ × ℤ}
    (hs : Start (2 * m) wk q ((m : ℤ) - 1, (m : ℤ) - 1)) (hqle : q.2 ≤ q.1) :
    Win (2 * m) (m + 1) wk q ((m : ℤ) - 1, (m : ℤ) - 1) := by
  obtain ⟨hw, hq, _, hwq, hwb, hqb, hgap, hj1, hj2, hbv, hbh, hbd, hba⟩ := start_facts hs
  dsimp at hwb hqb hgap hj1 hj2 hbv hbh hbd hba
  have hne_wb : wk ≠ ((m : ℤ) - 1, (m : ℤ) - 1) := hs.2.2.2.2.2.1
  have hnk_wb : ¬ KAdj wk ((m : ℤ) - 1, (m : ℤ) - 1) := hs.2.2.2.2.2.2.1
  let bk : ℤ × ℤ := ((m : ℤ) - 1, (m : ℤ) - 1)
  have tryF : ∀ q1 : ℤ × ℤ, OnBoard (2 * m) q1 →
      (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1 ∨
        (q1 ≠ wk ∧ q1 ≠ bk ∧
          (((q1.1 - q.1 = 1 ∨ q1.1 - q.1 = -1) ∧ (q1.2 - q.2 = 2 ∨ q1.2 - q.2 = -2)) ∨
           ((q1.1 - q.1 = 2 ∨ q1.1 - q.1 = -2) ∧ (q1.2 - q.2 = 1 ∨ q1.2 - q.2 = -1))))) →
      ((q1.1 = (m : ℤ) - 3 ∧ (m : ℤ) - 2 ≤ q1.2 ∧ q1.2 ≤ (m : ℤ)) ∨
       (q1.1 = (m : ℤ) + 1 ∧ (m : ℤ) - 2 ≤ q1.2 ∧ q1.2 ≤ (m : ℤ)) ∨
       (q1.2 = (m : ℤ) - 3 ∧ (m : ℤ) - 2 ≤ q1.1 ∧ q1.1 ≤ (m : ℤ)) ∨
       (q1.2 = (m : ℤ) + 1 ∧ (m : ℤ) - 2 ≤ q1.1 ∧ q1.1 ≤ (m : ℤ))) →
      Win (2 * m) (m + 1) wk q bk := by
    intro q1 ho hcl hf
    have hmv : WMove (2 * m) wk q bk wk q1 := by
      rcases hcl with c | c | c | c | ⟨hnw, hnb, hj⟩
      · exact wmove_vert ho c
      · exact wmove_horiz ho c
      · exact wmove_diag ho c
      · exact wmove_anti ho c
      · exact wmove_jump ho hnw hnb hj
    refine win_of_can_force (by omega) hs.2.2.1 hnk_wb ⟨q1, hmv, ?_⟩
    rcases hf with ⟨hx, hy1, hy2⟩ | ⟨hx, hy1, hy2⟩ | ⟨hy, hx1, hx2⟩ | ⟨hy, hx1, hx2⟩
    · exact Or.inr (Or.inr (Or.inr ⟨by dsimp [bk]; omega, by dsimp [bk]; omega, abs_le.mpr ⟨by dsimp [bk]; omega, by dsimp [bk]; omega⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by dsimp [bk]; omega, by dsimp [bk]; omega, abs_le.mpr ⟨by dsimp [bk]; omega, by dsimp [bk]; omega⟩⟩))
    · exact Or.inr (Or.inl ⟨by dsimp [bk]; omega, by dsimp [bk]; omega, abs_le.mpr ⟨by dsimp [bk]; omega, by dsimp [bk]; omega⟩⟩)
    · exact Or.inl ⟨by dsimp [bk]; omega, by dsimp [bk]; omega, abs_le.mpr ⟨by dsimp [bk]; omega, by dsimp [bk]; omega⟩⟩
  have tryFm1 : ∀ q1 : ℤ × ℤ, OnBoard (2 * m) q1 →
      (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1) →
      q1.1 = (m : ℤ) - 1 → (q1.2 ≥ (m : ℤ) + 3 ∨ q1.2 ≤ (m : ℤ) - 5) →
      ¬ (wk.1 = (m : ℤ) - 1 ∧ InRng q1.2 ((m : ℤ) - 2) q1.2 ((m : ℤ) + 1) wk.2) →
      Win (2 * m) (m + 1) wk q bk := by
    intro q1 ho hcl hx hy hclr
    have hmv : WMove (2 * m) wk q bk wk q1 := by
      rcases hcl with c | c | c | c <;> [exact wmove_vert ho c; exact wmove_horiz ho c; exact wmove_diag ho c; exact wmove_anti ho c]
    exact good_2_file_m1 hm hmv hx hy (fun ⟨a, b, c⟩ => hclr ⟨a, inRng_of_minmax ⟨b, c⟩⟩)
  have tryFm : ∀ q1 : ℤ × ℤ, OnBoard (2 * m) q1 →
      (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1) →
      q1.1 = (m : ℤ) → (q1.2 ≥ (m : ℤ) + 3 ∨ q1.2 ≤ (m : ℤ) - 5) →
      ¬ (wk.1 = (m : ℤ) ∧ InRng q1.2 ((m : ℤ) - 2) q1.2 ((m : ℤ) + 1) wk.2) →
      Win (2 * m) (m + 1) wk q bk := by
    intro q1 ho hcl hx hy hclr
    have hmv : WMove (2 * m) wk q bk wk q1 := by
      rcases hcl with c | c | c | c <;> [exact wmove_vert ho c; exact wmove_horiz ho c; exact wmove_diag ho c; exact wmove_anti ho c]
    exact good_2_file_m hm hne_wb hnk_wb hmv hx hy (fun ⟨a, b, c⟩ => hclr ⟨a, inRng_of_minmax ⟨b, c⟩⟩)
  have tryRm1 : ∀ q1 : ℤ × ℤ, OnBoard (2 * m) q1 →
      (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1) →
      q1.2 = (m : ℤ) - 1 → (q1.1 ≥ (m : ℤ) + 3 ∨ q1.1 ≤ (m : ℤ) - 5) →
      ¬ (wk.2 = (m : ℤ) - 1 ∧ InRng q1.1 ((m : ℤ) - 2) q1.1 ((m : ℤ) + 1) wk.1) →
      Win (2 * m) (m + 1) wk q bk := by
    intro q1 ho hcl hy hx hclr
    have hmv : WMove (2 * m) wk q bk wk q1 := by
      rcases hcl with c | c | c | c <;> [exact wmove_vert ho c; exact wmove_horiz ho c; exact wmove_diag ho c; exact wmove_anti ho c]
    exact good_2_rank_m1 hm hmv hy hx (fun ⟨a, b, c⟩ => hclr ⟨a, inRng_of_minmax ⟨b, c⟩⟩)
  have tryRm : ∀ q1 : ℤ × ℤ, OnBoard (2 * m) q1 →
      (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1) →
      q1.2 = (m : ℤ) → (q1.1 ≥ (m : ℤ) + 3 ∨ q1.1 ≤ (m : ℤ) - 5) →
      ¬ (wk.2 = (m : ℤ) ∧ InRng q1.1 ((m : ℤ) - 2) q1.1 ((m : ℤ) + 1) wk.1) →
      Win (2 * m) (m + 1) wk q bk := by
    intro q1 ho hcl hy hx hclr
    have hmv : WMove (2 * m) wk q bk wk q1 := by
      rcases hcl with c | c | c | c <;> [exact wmove_vert ho c; exact wmove_horiz ho c; exact wmove_diag ho c; exact wmove_anti ho c]
    exact good_2_rank_m hm hne_wb hnk_wb hmv hy hx (fun ⟨a, b, c⟩ => hclr ⟨a, inRng_of_minmax ⟨b, c⟩⟩)
  by_cases hyhi : q.2 ≥ (m : ℤ) + 3
  · rcases r2_hi_arith (m := (m : ℤ)) (by omega) (by omega) (by omega) hwq with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact tryFm1 ((m : ℤ) - 1, q.2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h1)) rfl (Or.inl hyhi) h2
    · exact tryFm ((m : ℤ), q.2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h1)) rfl (Or.inl hyhi) h2
    · exact tryRm1 (q.1, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inl h1) rfl (Or.inl (by omega)) h2
    · exact tryRm (q.1, (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inl h1) rfl (Or.inl (by omega)) h2
  · by_cases hylo : q.2 ≤ (m : ℤ) - 5
    · by_cases hxm1 : q.1 = (m : ℤ) - 1
      · have hwv := hbv hxm1
        exact tryFm ((m : ℤ), q.2) (by unfold OnBoard; dsimp; omega)
          (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by unfold Betw; dsimp; omega, by unfold Betw; dsimp [bk]; omega⟩))
          rfl (Or.inr hylo) (by unfold InRng; dsimp; omega)
      · by_cases hxm : q.1 = (m : ℤ)
        · by_cases h1 : ClearVert wk bk q ((m : ℤ), 0) ∧ ¬ (wk.1 = (m : ℤ) ∧ 0 ≤ wk.2 ∧ wk.2 ≤ (m : ℤ) + 1)
          · exact tryFm ((m : ℤ), 0) (by unfold OnBoard; dsimp; omega) (Or.inl h1.1) rfl (Or.inr (by dsimp; omega))
              (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h1.2 ⟨a, by omega, by omega⟩)
          · by_cases h2 : ClearVert wk bk q ((m : ℤ), 2 * (m : ℤ) - 1) ∧ ¬ (wk.1 = (m : ℤ) ∧ (m : ℤ) - 2 ≤ wk.2 ∧ wk.2 ≤ 2 * (m : ℤ) - 1)
            · exact tryFm ((m : ℤ), 2 * (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inl h2.1) rfl (Or.inl (by dsimp; omega))
                (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h2.2 ⟨a, by omega, by omega⟩)
            · exact tryFm1 ((m : ℤ) - 1, q.2) (by unfold OnBoard; dsimp; omega)
                (Or.inr (Or.inl ⟨rfl, by dsimp; omega,
                  by simp only [ClearVert, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega,
                  by simp only [ClearVert, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega⟩))
                rfl (Or.inr hylo) (by unfold InRng; dsimp; simp only [ClearVert, Betw] at h1 h2; dsimp [bk] at h1 h2; omega)
        · rcases r2_lo_arith (m := (m : ℤ)) (by omega) (by omega) (by omega) hwq hgap
            (by intro h; have := hbd (by omega); exact ⟨by omega, this.2⟩) (by intro h; have := hba (by omega); exact ⟨by omega, this.2⟩) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
            h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
            ⟨ho1, ho2, h1, h2, h3⟩ | ⟨ho1, ho2, h1, h2, h3⟩ | ⟨ho1, ho2, h1, h2, h3⟩ | ⟨ho1, ho2, h1, h2, h3⟩
          · exact tryFm1 ((m : ℤ) - 1, q.2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h1)) rfl (Or.inr hylo) h2
          · exact tryFm ((m : ℤ), q.2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h1)) rfl (Or.inr hylo) h2
          · exact tryRm1 (q.1, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inl h2) rfl h1.symm h3
          · exact tryRm (q.1, (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inl h2) rfl h1.symm h3
          · exact tryF ((m : ℤ) - 3, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1))) (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
          · exact tryF ((m : ℤ) - 3, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inl h1) (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
          · exact tryF ((m : ℤ) - 3, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1))) (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
          · exact tryF ((m : ℤ) - 3, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inl h1) (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
          · exact tryF ((m : ℤ) - 2, (m : ℤ) - 3) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1))) (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)))
          · exact tryF ((m : ℤ) - 2, (m : ℤ) - 3) (by unfold OnBoard; dsimp; omega) (Or.inl h1) (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)))
          · exact tryF ((m : ℤ) - 2, (m : ℤ) - 3) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr (Or.inl h1)))) (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)))
          · exact tryF ((m : ℤ) - 1, (m : ℤ) - 3) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr (Or.inl h1)))) (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)))
          · exact tryF ((m : ℤ), (m : ℤ) - 3) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr (Or.inl h1)))) (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)))
          · exact tryF ((m : ℤ) + 1, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr (Or.inl h1)))) (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
          · exact tryF ((m : ℤ) + 1, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inl h1) (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
          · exact tryF ((m : ℤ) + 1, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1))) (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
          · exact tryF ((m : ℤ) + 1, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr (Or.inl h1)))) (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
          · exact tryF ((m : ℤ) + 1, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inl h1) (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
          · exact tryRm1 (q.1 + ((m : ℤ) - 1 - q.2), (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h2))) rfl h1 h3
          · exact tryRm1 (q.1 - ((m : ℤ) - 1 - q.2), (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr h2))) rfl h1 h3
          · exact tryRm (q.1 + ((m : ℤ) - q.2), (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h2))) rfl h1 h3
          · exact tryRm (q.1 - ((m : ℤ) - q.2), (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr h2))) rfl h1 h3
    · by_cases hxhi : q.1 ≥ (m : ℤ) + 3
      · by_cases hym1 : q.2 = (m : ℤ) - 1
        · have hwh := hbh hym1
          exact tryRm (q.1, (m : ℤ)) (by unfold OnBoard; dsimp; omega)
            (Or.inl ⟨rfl, by dsimp; omega, by unfold Betw; dsimp; omega, by unfold Betw; dsimp [bk]; omega⟩)
            rfl (Or.inl hxhi) (by unfold InRng; dsimp; omega)
        · by_cases hym : q.2 = (m : ℤ)
          · by_cases h1 : ClearHoriz wk bk q (2 * (m : ℤ) - 1, (m : ℤ)) ∧ ¬ (wk.2 = (m : ℤ) ∧ (m : ℤ) - 2 ≤ wk.1 ∧ wk.1 ≤ 2 * (m : ℤ) - 1)
            · exact tryRm (2 * (m : ℤ) - 1, (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h1.1)) rfl (Or.inl (by dsimp; omega))
                (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h1.2 ⟨a, by omega, by omega⟩)
            · by_cases h2 : ClearHoriz wk bk q (0, (m : ℤ)) ∧ ¬ (wk.2 = (m : ℤ) ∧ 0 ≤ wk.1 ∧ wk.1 ≤ (m : ℤ) + 1)
              · exact tryRm (0, (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h2.1)) rfl (Or.inr (by dsimp; omega))
                  (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h2.2 ⟨a, by omega, by omega⟩)
              · exact tryRm1 (q.1, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega)
                  (Or.inl ⟨rfl, by dsimp; omega,
                    by simp only [ClearHoriz, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega,
                    by simp only [ClearHoriz, Betw] at h1 h2 ⊢; dsimp [bk] at h1 h2 ⊢; omega⟩)
                  rfl (Or.inl hxhi) (by unfold InRng; dsimp; simp only [ClearHoriz, Betw] at h1 h2; dsimp [bk] at h1 h2; omega)
          · rcases r2_right_arith (m := (m : ℤ)) (by omega) (by omega) (by omega) hwq hgap with
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
              ⟨ho1, ho2, h1, h2, h3⟩ | ⟨ho1, ho2, h1, h2, h3⟩ | ⟨ho1, ho2, h1, h2, h3⟩ | ⟨ho1, ho2, h1, h2, h3⟩
            · exact tryRm1 (q.1, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inl h1) rfl (Or.inl hxhi) h2
            · exact tryRm (q.1, (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inl h1) rfl (Or.inl hxhi) h2
            · exact tryF ((m : ℤ) + 1, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h1)) (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
            · exact tryF ((m : ℤ) + 1, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1))) (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
            · exact tryF ((m : ℤ) + 1, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr (Or.inl h1)))) (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
            · exact tryF ((m : ℤ) + 1, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1))) (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
            · exact tryF ((m : ℤ) + 1, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr (Or.inl h1)))) (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
            · exact tryF ((m : ℤ) + 1, (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h1))) (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
            · exact tryF ((m : ℤ) + 1, (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr (Or.inl h1)))) (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
            · exact tryF ((m : ℤ), (m : ℤ) + 1) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h1)) (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)))
            · exact tryF ((m : ℤ), (m : ℤ) + 1) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr (Or.inl h1)))) (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)))
            · exact tryFm1 ((m : ℤ) - 1, q.2 + ((m : ℤ) - 1 - q.1)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h2))) rfl h1 h3
            · exact tryFm1 ((m : ℤ) - 1, q.2 - ((m : ℤ) - 1 - q.1)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr h2))) rfl h1 h3
            · exact tryFm ((m : ℤ), q.2 + ((m : ℤ) - q.1)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inl h2))) rfl h1 h3
            · exact tryFm ((m : ℤ), q.2 - ((m : ℤ) - q.1)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr h2))) rfl h1 h3
      · have lift4 : ∀ {q1 : ℤ × ℤ},
            (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1) →
            (ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1 ∨
              (q1 ≠ wk ∧ q1 ≠ bk ∧
                (((q1.1 - q.1 = 1 ∨ q1.1 - q.1 = -1) ∧ (q1.2 - q.2 = 2 ∨ q1.2 - q.2 = -2)) ∨
                 ((q1.1 - q.1 = 2 ∨ q1.1 - q.1 = -2) ∧ (q1.2 - q.2 = 1 ∨ q1.2 - q.2 = -1))))) := by
          intro q1 h
          rcases h with c | c | c | c
          · exact Or.inl c
          · exact Or.inr (Or.inl c)
          · exact Or.inr (Or.inr (Or.inl c))
          · exact Or.inr (Or.inr (Or.inr (Or.inl c)))
        rcases r2_box_arith (m := (m : ℤ)) (by omega) (by omega) (by omega) hwq hqb hgap hj1 hj2 hbv hbh
          (by intro h; have := hbd (by omega); exact ⟨by omega, this.2⟩) (by intro h; have := hba (by omega); exact ⟨by omega, this.2⟩) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | ⟨hnw, hj⟩ | ⟨hnw, hj⟩ | ⟨hnw, hqx2, hqy2⟩
        · exact tryFm1 ((m : ℤ) - 1, 0) (by unfold OnBoard; dsimp; omega) (Or.inl h1) rfl (Or.inr (by dsimp; omega)) (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h2 ⟨a, by omega, by omega⟩)
        · exact tryFm1 ((m : ℤ) - 1, 2 * (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inl h1) rfl (Or.inl (by dsimp; omega)) (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h2 ⟨a, by omega, by omega⟩)
        · exact tryFm ((m : ℤ), 0) (by unfold OnBoard; dsimp; omega) (Or.inl h1) rfl (Or.inr (by dsimp; omega)) (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h2 ⟨a, by omega, by omega⟩)
        · exact tryFm ((m : ℤ), 2 * (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inl h1) rfl (Or.inl (by dsimp; omega)) (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h2 ⟨a, by omega, by omega⟩)
        · exact tryRm1 (0, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h1)) rfl (Or.inr (by dsimp; omega)) (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h2 ⟨a, by omega, by omega⟩)
        · exact tryRm1 (2 * (m : ℤ) - 1, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h1)) rfl (Or.inl (by dsimp; omega)) (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h2 ⟨a, by omega, by omega⟩)
        · exact tryRm (0, (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h1)) rfl (Or.inr (by dsimp; omega)) (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h2 ⟨a, by omega, by omega⟩)
        · exact tryRm (2 * (m : ℤ) - 1, (m : ℤ)) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inl h1)) rfl (Or.inl (by dsimp; omega)) (by unfold InRng; dsimp; intro ⟨a, b, c⟩; exact h2 ⟨a, by omega, by omega⟩)
        · exact tryF ((m : ℤ) - 3, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (lift4 h1) (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
        · exact tryF ((m : ℤ) - 3, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (lift4 h1) (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
        · exact tryF ((m : ℤ) - 2, (m : ℤ) - 3) (by unfold OnBoard; dsimp; omega) (lift4 h1) (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)))
        · exact tryF ((m : ℤ) - 1, (m : ℤ) - 3) (by unfold OnBoard; dsimp; omega) (lift4 h1) (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)))
        · exact tryF ((m : ℤ), (m : ℤ) - 3) (by unfold OnBoard; dsimp; omega) (lift4 h1) (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)))
        · exact tryF ((m : ℤ) + 1, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (lift4 h1) (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
        · exact tryF ((m : ℤ) + 1, (m : ℤ) - 1) (by unfold OnBoard; dsimp; omega) (lift4 h1) (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
        · exact tryF ((m : ℤ) + 1, (m : ℤ)) (by unfold OnBoard; dsimp; omega) (lift4 h1) (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
        · exact tryF ((m : ℤ), (m : ℤ) + 1) (by unfold OnBoard; dsimp; omega) (lift4 h1) (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)))
        · exact tryF ((m : ℤ) - 1, (m : ℤ) + 1) (by unfold OnBoard; dsimp; omega) (lift4 h1) (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)))
        · exact tryF ((m : ℤ) + 1, (m : ℤ) - 2) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr (Or.inr ⟨by intro h; have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp at *; omega, by intro h; have := congrArg Prod.fst h; dsimp [bk] at *; omega, hj⟩)))) (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
        · exact tryF ((m : ℤ) - 2, (m : ℤ) - 3) (by unfold OnBoard; dsimp; omega) (Or.inr (Or.inr (Or.inr (Or.inr ⟨by intro h; have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp at *; omega, by intro h; have := congrArg Prod.fst h; dsimp [bk] at *; omega, hj⟩)))) (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)))
        · exact tryF ((m : ℤ) + 1, (m : ℤ)) (by unfold OnBoard; dsimp; omega)
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨by intro h; have := congrArg Prod.fst h; have := congrArg Prod.snd h; dsimp at *; omega,
              by intro h; have := congrArg Prod.fst h; dsimp [bk] at *; omega, Or.inl ⟨Or.inr (by dsimp; omega), Or.inr (by dsimp; omega)⟩⟩))))
            (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))

lemma upper_regime2 {m : ℕ} (hm : 6 ≤ m) {wk q : ℤ × ℤ}
    (hs : Start (2 * m) wk q ((m : ℤ) - 1, (m : ℤ) - 1)) :
    Win (2 * m) (m + 1) wk q ((m : ℤ) - 1, (m : ℤ) - 1) := by
  by_cases hle : q.2 ≤ q.1
  · exact upper_regime2_half hm hs hle
  · let I := isoSwap (2 * m)
    have hfix : I.f ((m : ℤ) - 1, (m : ℤ) - 1) = ((m : ℤ) - 1, (m : ℤ) - 1) := rfl
    have hw := upper_regime2_half hm (by rw [← hfix]; exact I.start hs) (by dsimp [I, isoSwap]; omega)
    have hw' := I.win hw; rw [← hfix] at hw'; simpa [I.invol] using hw'

end UpperBoundR2345

section UpperBoundR1

def ClearSlide (wk bk q q1 : ℤ × ℤ) : Prop :=
  ClearVert wk bk q q1 ∨ ClearHoriz wk bk q q1 ∨ ClearDiag wk bk q q1 ∨ ClearAnti wk bk q q1

lemma wmove_clearSlide {n : ℕ} {wk bk q q1 : ℤ × ℤ} (ho : OnBoard n q1) (hc : ClearSlide wk bk q q1) :
    WMove n wk q bk wk q1 := by
  rcases hc with c | c | c | c
  · exact wmove_vert ho c
  · exact wmove_horiz ho c
  · exact wmove_diag ho c
  · exact wmove_anti ho c

def OnB (n x y : ℤ) : Prop := 0 ≤ x ∧ x < n ∧ 0 ≤ y ∧ y < n

def G1A (n wx wy bx by_ q1y : ℤ) : Prop :=
  0 ≤ q1y ∧ q1y < n ∧ (q1y ≥ by_ + 4 ∨ q1y ≤ by_ - 2) ∧ ¬ (wx = bx ∧ InRng q1y (by_ - 1) q1y (by_ + 3) wy)

def G1B (n m wx wy bx by_ q1x : ℤ) : Prop :=
  0 ≤ q1x ∧ q1x < n ∧ bx ≤ m - 2 ∧ (q1x ≥ bx + 4 ∨ q1x ≤ bx - 2) ∧ ¬ (wy = by_ ∧ InRng q1x (bx - 1) q1x (bx + 3) wx)

def G1C (n wx wy bx by_ q1y : ℤ) : Prop :=
  0 ≤ q1y ∧ q1y < n ∧ 0 ≤ bx + 1 ∧ bx + 1 < n ∧ (q1y ≥ by_ + 4 ∨ q1y ≤ by_ - 2) ∧
  ¬ (wx = bx + 1 ∧ InRng q1y (by_ - 1) q1y (by_ + 3) wy) ∧ ¬ (bx = 0 ∧ by_ = 0 ∧ wx = 0 ∧ wy = 2)

def G1C' (n m wx wy bx by_ q1y : ℤ) : Prop :=
  0 ≤ q1y ∧ q1y < n ∧ 0 ≤ bx - 1 ∧ bx - 1 < n ∧ n - m - 1 ≤ bx ∧ (q1y ≥ by_ + 4 ∨ q1y ≤ by_ - 2) ∧
  ¬ (wx = bx - 1 ∧ InRng q1y (by_ - 1) q1y (by_ + 3) wy)

def G1D (n m wx wy bx by_ q1x : ℤ) : Prop :=
  0 ≤ q1x ∧ q1x < n ∧ 0 ≤ by_ + 1 ∧ by_ + 1 < n ∧ bx ≤ m - 2 ∧ q1x ≥ bx + 4 ∧
  ¬ (wy = by_ + 1 ∧ bx - 1 ≤ wx ∧ wx ≤ q1x) ∧ ¬ (bx = 0 ∧ by_ = 0 ∧ wx = 2 ∧ wy = 0)

def G1E (n wx wy bx by_ : ℤ) : Prop :=
  0 ≤ by_ + 3 ∧ by_ + 3 < n ∧ (wx ≠ bx ∨ wy ≠ by_ + 2)

def G1E' (n wx wy bx by_ : ℤ) : Prop :=
  1 ≤ bx ∧ 1 ≤ by_ ∧ bx + 1 < n ∧ by_ + 3 < n ∧
  ¬ (wx = bx + 1 ∧ by_ - 1 ≤ wy ∧ wy ≤ by_ + 2) ∧ (wx ≠ bx ∨ wy ≠ by_ + 3)

def G1E'' (n m wx wy bx by_ : ℤ) : Prop :=
  1 ≤ bx ∧ bx ≤ m - 1 ∧ bx + 2 < n ∧ by_ + 2 < n ∧ wx = bx + 1 ∧ wy = by_ + 2

def G1E''' (n wx wy bx by_ : ℤ) : Prop :=
  bx + 2 < n ∧ by_ + 3 < n ∧ wx = bx + 1 ∧ wy = by_ + 3

def G1cx (n wx wy bx by_ q1y : ℤ) : Prop :=
  bx = 0 ∧ by_ = 0 ∧ 4 ≤ q1y ∧ q1y < n ∧ ¬ (wx = 2 ∧ 1 ≤ wy ∧ wy ≤ q1y)

def G1cy (n wx wy bx by_ q1x : ℤ) : Prop :=
  bx = 0 ∧ by_ = 0 ∧ 4 ≤ q1x ∧ q1x < n ∧ ¬ (wy = 2 ∧ 1 ≤ wx ∧ wx ≤ q1x)

-- Branch A: qy >= by_ + 4 or qy <= by_ - 2
set_option maxHeartbeats 3200000 in
lemma r1_branchA_arith {n m wx wy bx by_ qx qy : ℤ}
    (hn : 10 < n) (hm : 2 * m ≤ n ∧ n ≤ 2 * m + 1)
    (hw1 : 0 ≤ wx ∧ wx < n ∧ 0 ≤ wy ∧ wy < n)
    (hq1 : 0 ≤ qx ∧ qx < n ∧ 0 ≤ qy ∧ qy < n)
    (hbo : 0 ≤ by_ ∧ by_ ≤ bx ∧ 2 * bx ≤ n - 1 ∧ by_ ≤ m - 2)
    (hband : qy ≥ by_ + 4 ∨ qy ≤ by_ - 2)
    (hwq : wx ≠ qx ∨ wy ≠ qy)
    (hgap : wx - bx ≥ 2 ∨ bx - wx ≥ 2 ∨ wy - by_ ≥ 2 ∨ by_ - wy ≥ 2)
    (hbv : qx = bx → wx = bx ∧ ((qy < wy ∧ wy < by_) ∨ (by_ < wy ∧ wy < qy)))
    (hbd : qx - qy = bx - by_ → wx - wy = bx - by_ ∧ ((qx < wx ∧ wx < bx) ∨ (bx < wx ∧ wx < qx)))
    (hba : qx + qy = bx + by_ → wx + wy = bx + by_ ∧ ((qx < wx ∧ wx < bx) ∨ (bx < wx ∧ wx < qx))) :
    (ClearHoriz (wx, wy) (bx, by_) (qx, qy) (bx, qy) ∧ G1A n wx wy bx by_ qy) ∨
    (ClearHoriz (wx, wy) (bx, by_) (qx, qy) (bx + 1, qy) ∧ G1C n wx wy bx by_ qy) ∨
    (ClearHoriz (wx, wy) (bx, by_) (qx, qy) (bx - 1, qy) ∧ G1C' n m wx wy bx by_ qy) ∨
    (ClearHoriz (wx, wy) (bx, by_) (qx, qy) (2, qy) ∧ G1cx n wx wy bx by_ qy) ∨
    (ClearVert (wx, wy) (bx, by_) (qx, qy) (bx + 1, n - 1) ∧ G1C n wx wy bx by_ (n - 1)) ∨
    (ClearVert (wx, wy) (bx, by_) (qx, qy) (bx + 1, 0) ∧ G1C n wx wy bx by_ 0) ∨
    (ClearVert (wx, wy) (bx, by_) (qx, qy) (bx, n - 1) ∧ G1A n wx wy bx by_ (n - 1)) ∨
    (ClearVert (wx, wy) (bx, by_) (qx, qy) (bx, 0) ∧ G1A n wx wy bx by_ 0) ∨
    (ClearDiag (wx, wy) (bx, by_) (qx, qy) (bx, qy + (bx - qx)) ∧ G1A n wx wy bx by_ (qy + (bx - qx))) ∨
    (ClearAnti (wx, wy) (bx, by_) (qx, qy) (bx, qy - (bx - qx)) ∧ G1A n wx wy bx by_ (qy - (bx - qx))) ∨
    (ClearDiag (wx, wy) (bx, by_) (qx, qy) (bx + 1, qy + (bx + 1 - qx)) ∧ G1C n wx wy bx by_ (qy + (bx + 1 - qx))) ∨
    (ClearAnti (wx, wy) (bx, by_) (qx, qy) (bx + 1, qy - (bx + 1 - qx)) ∧ G1C n wx wy bx by_ (qy - (bx + 1 - qx))) ∨
    (ClearVert (wx, wy) (bx, by_) (qx, qy) (qx, by_) ∧ G1B n m wx wy bx by_ qx) ∨
    (ClearVert (wx, wy) (bx, by_) (qx, qy) (qx, by_ + 1) ∧ G1D n m wx wy bx by_ qx) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx - 1, by_ + 2) ∧ OnB n (bx - 1) (by_ + 2)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx, by_ + 2) ∧ OnB n bx (by_ + 2)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 1, by_ + 2) ∧ OnB n (bx + 1) (by_ + 2)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 2, by_ - 1) ∧ OnB n (bx + 2) (by_ - 1)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 2, by_) ∧ OnB n (bx + 2) by_) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 2, by_ + 1) ∧ OnB n (bx + 2) (by_ + 1)) := by
  unfold ClearSlide ClearVert ClearHoriz ClearDiag ClearAnti Betw OnB G1A G1B G1C G1C' G1D G1cx InRng at *
  by_cases hwy : wy = qy
  · by_cases hqx_c : qx = bx
    · grind (splits := 25)
    · by_cases hqx_c1 : qx = bx + 1
      · grind (splits := 25)
      · by_cases hwx0 : wx = bx
        · grind (splits := 30)
        · by_cases hwx1 : wx = bx + 1 <;> grind (splits := 30)
  · by_cases hwx0 : wx = bx
    · grind (splits := 25)
    · by_cases hwx1 : wx = bx + 1
      · grind (splits := 25)
      · grind (splits := 25)

-- Branch B: by_ - 1 <= qy <= by_ + 3 and qx >= bx + 4
set_option maxHeartbeats 1600000 in
lemma r1_branchB_arith {n m wx wy bx by_ qx qy : ℤ}
    (hn : 10 < n) (hm : 2 * m ≤ n ∧ n ≤ 2 * m + 1)
    (hw1 : 0 ≤ wx ∧ wx < n ∧ 0 ≤ wy ∧ wy < n)
    (hq1 : 0 ≤ qx ∧ qx < n ∧ 0 ≤ qy ∧ qy < n)
    (hbo : 0 ≤ by_ ∧ by_ ≤ bx ∧ 2 * bx ≤ n - 1 ∧ by_ ≤ m - 2)
    (hstrip : by_ - 1 ≤ qy ∧ qy ≤ by_ + 3 ∧ qx ≥ bx + 4)
    (hwq : wx ≠ qx ∨ wy ≠ qy)
    (hgap : wx - bx ≥ 2 ∨ bx - wx ≥ 2 ∨ wy - by_ ≥ 2 ∨ by_ - wy ≥ 2)
    (hbh : qy = by_ → wy = by_ ∧ ((qx < wx ∧ wx < bx) ∨ (bx < wx ∧ wx < qx)))
    (hbd : qx - qy = bx - by_ → wx - wy = bx - by_ ∧ ((qx < wx ∧ wx < bx) ∨ (bx < wx ∧ wx < qx)))
    (hba : qx + qy = bx + by_ → wx + wy = bx + by_ ∧ ((qx < wx ∧ wx < bx) ∨ (bx < wx ∧ wx < qx))) :
    (ClearVert (wx, wy) (bx, by_) (qx, qy) (qx, by_) ∧ G1B n m wx wy bx by_ qx) ∨
    (ClearVert (wx, wy) (bx, by_) (qx, qy) (qx, by_ + 1) ∧ G1D n m wx wy bx by_ qx) ∨
    (ClearVert (wx, wy) (bx, by_) (qx, qy) (qx, 2) ∧ G1cy n wx wy bx by_ qx) ∨
    (ClearDiag (wx, wy) (bx, by_) (qx, qy) (qx - (qy - by_), by_) ∧ G1B n m wx wy bx by_ (qx - (qy - by_))) ∨
    (ClearAnti (wx, wy) (bx, by_) (qx, qy) (qx + (qy - by_), by_) ∧ G1B n m wx wy bx by_ (qx + (qy - by_))) ∨
    (ClearDiag (wx, wy) (bx, by_) (qx, qy) (qx - (qy - by_ - 1), by_ + 1) ∧ G1D n m wx wy bx by_ (qx - (qy - by_ - 1))) ∨
    (ClearAnti (wx, wy) (bx, by_) (qx, qy) (qx + (qy - by_ - 1), by_ + 1) ∧ G1D n m wx wy bx by_ (qx + (qy - by_ - 1))) ∨
    (ClearDiag (wx, wy) (bx, by_) (qx, qy) (qx - (qy - 2), 2) ∧ G1cy n wx wy bx by_ (qx - (qy - 2))) ∨
    (ClearAnti (wx, wy) (bx, by_) (qx, qy) (qx + (qy - 2), 2) ∧ G1cy n wx wy bx by_ (qx + (qy - 2))) ∨
    (ClearHoriz (wx, wy) (bx, by_) (qx, qy) (n - 1, by_) ∧ G1B n m wx wy bx by_ (n - 1)) ∨
    (ClearHoriz (wx, wy) (bx, by_) (qx, qy) (n - 1, by_ + 1) ∧ G1D n m wx wy bx by_ (n - 1)) ∨
    (ClearAnti (wx, wy) (bx, by_) (qx, qy) (bx, qy + (qx - bx)) ∧ G1A n wx wy bx by_ (qy + (qx - bx))) ∨
    (ClearAnti (wx, wy) (bx, by_) (qx, qy) (bx + 1, qy + (qx - bx - 1)) ∧ G1C n wx wy bx by_ (qy + (qx - bx - 1))) ∨
    (ClearAnti (wx, wy) (bx, by_) (qx, qy) (bx - 1, qy + (qx - bx + 1)) ∧ G1C' n m wx wy bx by_ (qy + (qx - bx + 1))) ∨
    (ClearDiag (wx, wy) (bx, by_) (qx, qy) (bx, qy - (qx - bx)) ∧ G1A n wx wy bx by_ (qy - (qx - bx))) ∨
    (ClearDiag (wx, wy) (bx, by_) (qx, qy) (bx + 1, qy - (qx - bx - 1)) ∧ G1C n wx wy bx by_ (qy - (qx - bx - 1))) ∨
    (ClearDiag (wx, wy) (bx, by_) (qx, qy) (bx - 1, qy - (qx - bx + 1)) ∧ G1C' n m wx wy bx by_ (qy - (qx - bx + 1))) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx, by_ + 2) ∧ OnB n bx (by_ + 2)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 1, by_ + 2) ∧ OnB n (bx + 1) (by_ + 2)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx - 1, by_ + 2) ∧ OnB n (bx - 1) (by_ + 2)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx, by_ + 3) ∧ G1E n wx wy bx by_) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 1, by_ + 3) ∧ G1E' n wx wy bx by_) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 2, by_ + 3) ∧ G1E''' n wx wy bx by_) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 2, by_ - 1) ∧ OnB n (bx + 2) (by_ - 1)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 2, by_) ∧ OnB n (bx + 2) by_) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 2, by_ + 1) ∧ OnB n (bx + 2) (by_ + 1)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 2, by_ + 2) ∧ G1E'' n m wx wy bx by_) := by
  unfold ClearSlide ClearVert ClearHoriz ClearDiag ClearAnti Betw OnB G1A G1B G1C G1C' G1D G1E G1E' G1E'' G1E''' G1cy InRng at *
  have hqy_c : qy = by_ - 1 ∨ qy = by_ ∨ qy = by_ + 1 ∨ qy = by_ + 2 ∨ qy = by_ + 3 := by omega
  rcases hqy_c with rfl | rfl | rfl | rfl | rfl
  · by_cases hbx_lo : bx ≤ m - 2 <;> by_cases hwx : wx = qx <;> grind (splits := 25)
  · by_cases hbx_lo : bx ≤ m - 2 <;> grind (splits := 25)
  · by_cases hbx_lo : bx ≤ m - 2 <;> by_cases hwx : wx = qx <;> grind (splits := 25)
  · by_cases hbx_lo : bx ≤ m - 2 <;> by_cases hwx : wx = qx <;> grind (splits := 25)
  · by_cases hbx_lo : bx ≤ m - 2 <;> by_cases hwx : wx = qx <;> grind (splits := 25)

-- Branch C: by_ - 1 <= qy <= by_ + 3 and qx <= bx - 2
set_option maxHeartbeats 1600000 in
lemma r1_branchC_arith {n m wx wy bx by_ qx qy : ℤ}
    (hn : 10 < n) (hm : 2 * m ≤ n ∧ n ≤ 2 * m + 1)
    (hw1 : 0 ≤ wx ∧ wx < n ∧ 0 ≤ wy ∧ wy < n)
    (hq1 : 0 ≤ qx ∧ qx < n ∧ 0 ≤ qy ∧ qy < n)
    (hbo : 0 ≤ by_ ∧ by_ ≤ bx ∧ 2 * bx ≤ n - 1 ∧ by_ ≤ m - 2)
    (hstrip : by_ - 1 ≤ qy ∧ qy ≤ by_ + 3 ∧ qx ≤ bx - 2)
    (hwq : wx ≠ qx ∨ wy ≠ qy)
    (hgap : wx - bx ≥ 2 ∨ bx - wx ≥ 2 ∨ wy - by_ ≥ 2 ∨ by_ - wy ≥ 2)
    (hj1 : ¬ ((bx - qx = 1 ∨ bx - qx = -1) ∧ (by_ - qy = 2 ∨ by_ - qy = -2)))
    (hj2 : ¬ ((bx - qx = 2 ∨ bx - qx = -2) ∧ (by_ - qy = 1 ∨ by_ - qy = -1)))
    (hbh : qy = by_ → wy = by_ ∧ ((qx < wx ∧ wx < bx) ∨ (bx < wx ∧ wx < qx)))
    (hbd : qx - qy = bx - by_ → wx - wy = bx - by_ ∧ ((qx < wx ∧ wx < bx) ∨ (bx < wx ∧ wx < qx)))
    (hba : qx + qy = bx + by_ → wx + wy = bx + by_ ∧ ((qx < wx ∧ wx < bx) ∨ (bx < wx ∧ wx < qx))) :
    (ClearVert (wx, wy) (bx, by_) (qx, qy) (qx, by_) ∧ G1B n m wx wy bx by_ qx) ∨
    (ClearHoriz (wx, wy) (bx, by_) (qx, qy) (0, by_) ∧ G1B n m wx wy bx by_ 0) ∨
    (ClearAnti (wx, wy) (bx, by_) (qx, qy) (qx + (by_ - qy), by_) ∧ G1B n m wx wy bx by_ (qx + (by_ - qy))) ∨
    (ClearDiag (wx, wy) (bx, by_) (qx, qy) (qx - (by_ - qy), by_) ∧ G1B n m wx wy bx by_ (qx - (by_ - qy))) ∨
    (ClearAnti (wx, wy) (bx, by_) (qx, qy) (qx + (by_ + 1 - qy), by_ + 1) ∧ G1D n m wx wy bx by_ (qx + (by_ + 1 - qy))) ∨
    (ClearDiag (wx, wy) (bx, by_) (qx, qy) (qx - (by_ + 1 - qy), by_ + 1) ∧ G1D n m wx wy bx by_ (qx - (by_ + 1 - qy))) ∨
    (ClearDiag (wx, wy) (bx, by_) (qx, qy) (bx, qy + (bx - qx)) ∧ G1A n wx wy bx by_ (qy + (bx - qx))) ∨
    (ClearDiag (wx, wy) (bx, by_) (qx, qy) (bx + 1, qy + (bx + 1 - qx)) ∧ G1C n wx wy bx by_ (qy + (bx + 1 - qx))) ∨
    (ClearDiag (wx, wy) (bx, by_) (qx, qy) (bx - 1, qy + (bx - 1 - qx)) ∧ G1C' n m wx wy bx by_ (qy + (bx - 1 - qx))) ∨
    (ClearAnti (wx, wy) (bx, by_) (qx, qy) (bx, qy - (bx - qx)) ∧ G1A n wx wy bx by_ (qy - (bx - qx))) ∨
    (ClearAnti (wx, wy) (bx, by_) (qx, qy) (bx + 1, qy - (bx + 1 - qx)) ∧ G1C n wx wy bx by_ (qy - (bx + 1 - qx))) ∨
    (ClearAnti (wx, wy) (bx, by_) (qx, qy) (bx - 1, qy - (bx - 1 - qx)) ∧ G1C' n m wx wy bx by_ (qy - (bx - 1 - qx))) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx - 1, by_ + 2) ∧ OnB n (bx - 1) (by_ + 2)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx, by_ + 2) ∧ OnB n bx (by_ + 2)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 1, by_ + 2) ∧ OnB n (bx + 1) (by_ + 2)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 2, by_ - 1) ∧ OnB n (bx + 2) (by_ - 1)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 2, by_) ∧ OnB n (bx + 2) by_) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 2, by_ + 1) ∧ OnB n (bx + 2) (by_ + 1)) ∨
    (n - 1 - bx ≤ m ∧ ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx - 2, by_ - 1) ∧ OnB n (bx - 2) (by_ - 1)) ∨
    (n - 1 - bx ≤ m ∧ ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx - 2, by_) ∧ OnB n (bx - 2) by_) ∨
    (n - 1 - bx ≤ m ∧ ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx - 2, by_ + 1) ∧ OnB n (bx - 2) (by_ + 1)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx, by_ + 3) ∧ G1E n wx wy bx by_) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 1, by_ + 3) ∧ G1E' n wx wy bx by_) := by
  unfold ClearSlide ClearVert ClearHoriz ClearDiag ClearAnti Betw OnB G1A G1B G1C G1C' G1D G1E G1E' InRng at *
  have hqy_c : qy = by_ - 1 ∨ qy = by_ ∨ qy = by_ + 1 ∨ qy = by_ + 2 ∨ qy = by_ + 3 := by omega
  rcases hqy_c with rfl | rfl | rfl | rfl | rfl
  · by_cases hbx_lo : bx ≤ m - 2 <;> by_cases hwx : wx = qx <;> grind (splits := 25)
  · by_cases hbx_lo : bx ≤ m - 2 <;> grind (splits := 25)
  · by_cases hbx_lo : bx ≤ m - 2 <;> by_cases hwx : wx = qx <;> grind (splits := 25)
  · by_cases hbx_lo : bx ≤ m - 2 <;> by_cases hwx : wx = qx <;> grind (splits := 25)
  · by_cases hbx_lo : bx ≤ m - 2 <;> by_cases hwx : wx = qx <;> by_cases hwy : wy = by_ + 3 <;> grind (splits := 40)

-- Branch D: 5x5 box (bx - 1 <= qx <= bx + 3 and by_ - 1 <= qy <= by_ + 3)
set_option maxHeartbeats 1600000 in
lemma r1_branchD_arith {n m wx wy bx by_ qx qy : ℤ}
    (hn : 10 < n) (hm : 2 * m ≤ n ∧ n ≤ 2 * m + 1)
    (hw1 : 0 ≤ wx ∧ wx < n ∧ 0 ≤ wy ∧ wy < n)
    (hq1 : 0 ≤ qx ∧ qx < n ∧ 0 ≤ qy ∧ qy < n)
    (hbo : 0 ≤ by_ ∧ by_ ≤ bx ∧ 2 * bx ≤ n - 1 ∧ by_ ≤ m - 2)
    (hbox : bx - 1 ≤ qx ∧ qx ≤ bx + 3 ∧ by_ - 1 ≤ qy ∧ qy ≤ by_ + 3)
    (hwq : wx ≠ qx ∨ wy ≠ qy) (hqb : qx ≠ bx ∨ qy ≠ by_)
    (hgap : wx - bx ≥ 2 ∨ bx - wx ≥ 2 ∨ wy - by_ ≥ 2 ∨ by_ - wy ≥ 2)
    (hj1 : ¬ ((bx - qx = 1 ∨ bx - qx = -1) ∧ (by_ - qy = 2 ∨ by_ - qy = -2)))
    (hj2 : ¬ ((bx - qx = 2 ∨ bx - qx = -2) ∧ (by_ - qy = 1 ∨ by_ - qy = -1)))
    (hbv : qx = bx → wx = bx ∧ ((qy < wy ∧ wy < by_) ∨ (by_ < wy ∧ wy < qy)))
    (hbh : qy = by_ → wy = by_ ∧ ((qx < wx ∧ wx < bx) ∨ (bx < wx ∧ wx < qx)))
    (hbd : qx - qy = bx - by_ → wx - wy = bx - by_ ∧ ((qx < wx ∧ wx < bx) ∨ (bx < wx ∧ wx < qx)))
    (hba : qx + qy = bx + by_ → wx + wy = bx + by_ ∧ ((qx < wx ∧ wx < bx) ∨ (bx < wx ∧ wx < qx))) :
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx - 1, by_ + 2) ∧ OnB n (bx - 1) (by_ + 2)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx, by_ + 2) ∧ OnB n bx (by_ + 2)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 1, by_ + 2) ∧ OnB n (bx + 1) (by_ + 2)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 2, by_ - 1) ∧ OnB n (bx + 2) (by_ - 1)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 2, by_) ∧ OnB n (bx + 2) by_) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 2, by_ + 1) ∧ OnB n (bx + 2) (by_ + 1)) ∨
    (n - 1 - bx ≤ m ∧ ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx - 2, by_ - 1) ∧ OnB n (bx - 2) (by_ - 1)) ∨
    (n - 1 - bx ≤ m ∧ ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx - 2, by_) ∧ OnB n (bx - 2) by_) ∨
    (n - 1 - bx ≤ m ∧ ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx - 2, by_ + 1) ∧ OnB n (bx - 2) (by_ + 1)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx, by_ + 3) ∧ G1E n wx wy bx by_) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 1, by_ + 3) ∧ G1E' n wx wy bx by_) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 2, by_ + 2) ∧ G1E'' n m wx wy bx by_) ∨
    (ClearVert (wx, wy) (bx, by_) (qx, qy) (bx, n - 1) ∧ G1A n wx wy bx by_ (n - 1)) ∨
    (ClearVert (wx, wy) (bx, by_) (qx, qy) (bx + 1, n - 1) ∧ G1C n wx wy bx by_ (n - 1)) ∨
    (ClearVert (wx, wy) (bx, by_) (qx, qy) (bx - 1, n - 1) ∧ G1C' n m wx wy bx by_ (n - 1)) ∨
    (ClearHoriz (wx, wy) (bx, by_) (qx, qy) (n - 1, by_) ∧ G1B n m wx wy bx by_ (n - 1)) ∨
    (ClearHoriz (wx, wy) (bx, by_) (qx, qy) (n - 1, by_ + 1) ∧ G1D n m wx wy bx by_ (n - 1)) ∨
    (ClearVert (wx, wy) (bx, by_) (qx, qy) (2, n - 1) ∧ G1cx n wx wy bx by_ (n - 1)) ∨
    (ClearHoriz (wx, wy) (bx, by_) (qx, qy) (n - 1, 2) ∧ G1cy n wx wy bx by_ (n - 1)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx, by_ + 4) ∧ G1A n wx wy bx by_ (by_ + 4)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 1, by_ + 4) ∧ G1C n wx wy bx by_ (by_ + 4)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx, by_ + 5) ∧ G1A n wx wy bx by_ (by_ + 5)) ∨
    (ClearSlide (wx, wy) (bx, by_) (qx, qy) (bx + 1, by_ + 5) ∧ G1C n wx wy bx by_ (by_ + 5)) := by
  unfold ClearSlide ClearVert ClearHoriz ClearDiag ClearAnti Betw OnB G1A G1B G1C G1C' G1D G1E G1E' G1E'' G1cx G1cy InRng at *
  have hqx_c : qx = bx - 1 ∨ qx = bx ∨ qx = bx + 1 ∨ qx = bx + 2 ∨ qx = bx + 3 := by omega
  have hqy_c : qy = by_ - 1 ∨ qy = by_ ∨ qy = by_ + 1 ∨ qy = by_ + 2 ∨ qy = by_ + 3 := by omega
  rcases hqx_c with rfl | rfl | rfl | rfl | rfl <;>
  rcases hqy_c with rfl | rfl | rfl | rfl | rfl <;>
  grind (splits := 20)

lemma upper_regime1 {n : ℕ} (hn : 10 < n) {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk) (hby0 : 0 ≤ bk.2) (hxy : bk.2 ≤ bk.1)
    (hbx : 2 * bk.1 ≤ (n : ℤ) - 1) (hby : bk.2 ≤ (n / 2 : ℕ) - 2) :
    Win n (n / 2 + 1) wk q bk := by
  obtain ⟨hw, hq, _, hwq, hwb, hqb, hgap, hj1, hj2, hbv, hbh, hbd, hba⟩ := start_facts hs
  have hne_wb : wk ≠ bk := hs.2.2.2.2.2.1
  have hnk_wb : ¬ KAdj wk bk := hs.2.2.2.2.2.2.1
  have how : OnBoard n wk := hs.1
  have hob : OnBoard n bk := hs.2.2.1
  have hm : 2 * ((n / 2 : ℕ) : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ 2 * ((n / 2 : ℕ) : ℤ) + 1 := by omega
  have hbo : 0 ≤ bk.2 ∧ bk.2 ≤ bk.1 ∧ 2 * bk.1 ≤ (n : ℤ) - 1 ∧ bk.2 ≤ ((n / 2 : ℕ) : ℤ) - 2 := ⟨hby0, hxy, hbx, hby⟩
  have tryFy : ∀ (q1x q1y : ℤ), ClearSlide wk bk q (q1x, q1y) → OnB (n : ℤ) q1x q1y →
      q1y = bk.2 + 2 → bk.1 - 1 ≤ q1x → q1x ≤ bk.1 + 1 → Win n (n / 2 + 1) wk q bk := fun q1x q1y hcl ho hy hx1 hx2 =>
    win_of_can_force (by omega) hob hnk_wb ⟨(q1x, q1y), wmove_clearSlide ho hcl, Or.inl ⟨by omega, hy, abs_le.mpr ⟨by omega, by omega⟩⟩⟩
  have tryFxR : ∀ (q1x q1y : ℤ), ClearSlide wk bk q (q1x, q1y) → OnB (n : ℤ) q1x q1y →
      q1x = bk.1 + 2 → bk.2 - 1 ≤ q1y → q1y ≤ bk.2 + 1 → Win n (n / 2 + 1) wk q bk := fun q1x q1y hcl ho hx hy1 hy2 =>
    win_of_can_force (by omega) hob hnk_wb ⟨(q1x, q1y), wmove_clearSlide ho hcl, Or.inr (Or.inr (Or.inl ⟨by omega, hx, abs_le.mpr ⟨by omega, by omega⟩⟩))⟩
  have tryFxL : ∀ (q1x q1y : ℤ), (n : ℤ) - 1 - bk.1 ≤ ((n / 2 : ℕ) : ℤ) → ClearSlide wk bk q (q1x, q1y) → OnB (n : ℤ) q1x q1y →
      q1x = bk.1 - 2 → bk.2 - 1 ≤ q1y → q1y ≤ bk.2 + 1 → Win n (n / 2 + 1) wk q bk := fun q1x q1y hbr hcl ho hx hy1 hy2 =>
    win_of_can_force (by omega) hob hnk_wb ⟨(q1x, q1y), wmove_clearSlide ho hcl, Or.inr (Or.inr (Or.inr ⟨hbr, hx, abs_le.mpr ⟨by omega, by omega⟩⟩))⟩
  have try1A : ∀ (q1y : ℤ), ClearSlide wk bk q (bk.1, q1y) → G1A (n : ℤ) wk.1 wk.2 bk.1 bk.2 q1y → Win n (n / 2 + 1) wk q bk := by
    intro q1y hcl ⟨h1, h2, h3, h4⟩
    exact good_1A (q1 := (bk.1, q1y)) hn hob hby (wmove_clearSlide ⟨hob.1, hob.2.1, h1, h2⟩ hcl) rfl h3 (fun ⟨a, b, c⟩ => h4 ⟨a, inRng_of_minmax ⟨b, c⟩⟩)
  have try1B : ∀ (q1x : ℤ), ClearSlide wk bk q (q1x, bk.2) → G1B (n : ℤ) ((n / 2 : ℕ) : ℤ) wk.1 wk.2 bk.1 bk.2 q1x → Win n (n / 2 + 1) wk q bk := by
    intro q1x hcl ⟨h1, h2, h3, h4, h5⟩
    exact good_1B (q1 := (q1x, bk.2)) hn hob h3 (wmove_clearSlide ⟨h1, h2, hob.2.2.1, hob.2.2.2⟩ hcl) rfl h4 (fun ⟨a, b, c⟩ => h5 ⟨a, inRng_of_minmax ⟨b, c⟩⟩)
  have try1C : ∀ (q1y : ℤ), ClearSlide wk bk q (bk.1 + 1, q1y) → G1C (n : ℤ) wk.1 wk.2 bk.1 bk.2 q1y → Win n (n / 2 + 1) wk q bk := by
    intro q1y hcl ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact good_1C hn how hob hne_wb hnk_wb (by omega) hby (wmove_clearSlide ⟨h3, h4, h1, h2⟩ hcl) rfl h5
      (fun ⟨a, b, c⟩ => h6 ⟨a, inRng_of_minmax ⟨b, c⟩⟩) (fun ⟨a, b, c⟩ => h7 ⟨a, b, by rw [c], by rw [c]⟩) (fun h => by omega)
  have try1C' : ∀ (q1y : ℤ), ClearSlide wk bk q (bk.1 - 1, q1y) → G1C' (n : ℤ) ((n / 2 : ℕ) : ℤ) wk.1 wk.2 bk.1 bk.2 q1y → Win n (n / 2 + 1) wk q bk := by
    intro q1y hcl ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact good_1C' hn how hob hne_wb hnk_wb h5 (by omega) hby (wmove_clearSlide ⟨h3, h4, h1, h2⟩ hcl) rfl h6
      (fun ⟨a, b, c⟩ => h7 ⟨a, inRng_of_minmax ⟨b, c⟩⟩)
  have try1D : ∀ (q1x : ℤ), ClearSlide wk bk q (q1x, bk.2 + 1) → G1D (n : ℤ) ((n / 2 : ℕ) : ℤ) wk.1 wk.2 bk.1 bk.2 q1x → Win n (n / 2 + 1) wk q bk := by
    intro q1x hcl ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact good_1D hn how hob hne_wb hnk_wb h5 (by omega) (wmove_clearSlide ⟨h1, h2, h3, h4⟩ hcl) rfl h6 h7
      (fun ⟨a, b, c⟩ => h8 ⟨a, b, by rw [c], by rw [c]⟩)
  have try1E : ClearSlide wk bk q (bk.1, bk.2 + 3) → G1E (n : ℤ) wk.1 wk.2 bk.1 bk.2 → Win n (n / 2 + 1) wk q bk := by
    intro hcl ⟨h1, h2, h3⟩
    exact good_1E hn hob hne_wb hnk_wb hby (wmove_clearSlide ⟨hob.1, hob.2.1, h1, h2⟩ hcl) (fun h => by rw [h] at h3; dsimp at h3; omega)
  have try1E' : ClearSlide wk bk q (bk.1 + 1, bk.2 + 3) → G1E' (n : ℤ) wk.1 wk.2 bk.1 bk.2 → Win n (n / 2 + 1) wk q bk := by
    intro hcl ⟨h1, h2, h3, h4, h5, h6⟩
    exact good_1E' hn hob hne_wb hnk_wb h1 (by omega) h2 hby (wmove_clearSlide ⟨by omega, h3, by omega, h4⟩ hcl) h5 (fun h => by rw [h] at h6; dsimp at h6; omega)
  have try1E'' : ClearSlide wk bk q (bk.1 + 2, bk.2 + 2) → G1E'' (n : ℤ) ((n / 2 : ℕ) : ℤ) wk.1 wk.2 bk.1 bk.2 → Win n (n / 2 + 1) wk q bk := by
    intro hcl ⟨h1, h2, h3, h4, h5, h6⟩
    exact good_1E'' hn hob h1 h2 hby (Prod.ext h5 h6) (wmove_clearSlide ⟨by omega, h3, by omega, h4⟩ hcl)
  have try1E''' : ClearSlide wk bk q (bk.1 + 2, bk.2 + 3) → G1E''' (n : ℤ) wk.1 wk.2 bk.1 bk.2 → Win n (n / 2 + 1) wk q bk := by
    intro hcl ⟨h1, h2, h3, h4⟩
    exact good_1E''' hn hob (by omega) hby (Prod.ext h3 h4) (wmove_clearSlide ⟨by omega, h1, by omega, h2⟩ hcl)
  have try1cx : ∀ (q1y : ℤ), ClearSlide wk bk q (2, q1y) → G1cx (n : ℤ) wk.1 wk.2 bk.1 bk.2 q1y → Win n (n / 2 + 1) wk q bk := by
    intro q1y hcl ⟨h1, h2, h3, h4, h5⟩
    have hmv := wmove_clearSlide ⟨by omega, by omega, by omega, h4⟩ hcl
    have hbk0 : bk = (0, 0) := Prod.ext h1 h2
    rw [hbk0] at hne_wb hnk_wb hmv ⊢
    exact good_1corner_x hn hne_wb hnk_wb hmv rfl h3 h5
  have try1cy : ∀ (q1x : ℤ), ClearSlide wk bk q (q1x, 2) → G1cy (n : ℤ) wk.1 wk.2 bk.1 bk.2 q1x → Win n (n / 2 + 1) wk q bk := by
    intro q1x hcl ⟨h1, h2, h3, h4, h5⟩
    have hmv := wmove_clearSlide ⟨by omega, h4, by omega, by omega⟩ hcl
    have hbk0 : bk = (0, 0) := Prod.ext h1 h2
    rw [hbk0] at hne_wb hnk_wb hmv ⊢
    exact good_1corner_y hn hne_wb hnk_wb hmv rfl h3 h5
  by_cases hband : q.2 ≥ bk.2 + 4 ∨ q.2 ≤ bk.2 - 2
  · rcases r1_branchA_arith (by omega) hm hw hq hbo hband hwq hgap hbv hbd hba with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact try1A q.2 (Or.inr (Or.inl h1)) h2
    · exact try1C q.2 (Or.inr (Or.inl h1)) h2
    · exact try1C' q.2 (Or.inr (Or.inl h1)) h2
    · exact try1cx q.2 (Or.inr (Or.inl h1)) h2
    · exact try1C ((n : ℤ) - 1) (Or.inl h1) h2
    · exact try1C 0 (Or.inl h1) h2
    · exact try1A ((n : ℤ) - 1) (Or.inl h1) h2
    · exact try1A 0 (Or.inl h1) h2
    · exact try1A (q.2 + (bk.1 - q.1)) (Or.inr (Or.inr (Or.inl h1))) h2
    · exact try1A (q.2 - (bk.1 - q.1)) (Or.inr (Or.inr (Or.inr h1))) h2
    · exact try1C (q.2 + (bk.1 + 1 - q.1)) (Or.inr (Or.inr (Or.inl h1))) h2
    · exact try1C (q.2 - (bk.1 + 1 - q.1)) (Or.inr (Or.inr (Or.inr h1))) h2
    · exact try1B q.1 (Or.inl h1) h2
    · exact try1D q.1 (Or.inl h1) h2
    · exact tryFy (bk.1 - 1) (bk.2 + 2) h1 h2 rfl (by omega) (by omega)
    · exact tryFy bk.1 (bk.2 + 2) h1 h2 rfl (by omega) (by omega)
    · exact tryFy (bk.1 + 1) (bk.2 + 2) h1 h2 rfl (by omega) (by omega)
    · exact tryFxR (bk.1 + 2) (bk.2 - 1) h1 h2 rfl (by omega) (by omega)
    · exact tryFxR (bk.1 + 2) bk.2 h1 h2 rfl (by omega) (by omega)
    · exact tryFxR (bk.1 + 2) (bk.2 + 1) h1 h2 rfl (by omega) (by omega)
  · by_cases hright : q.1 ≥ bk.1 + 4
    · rcases r1_branchB_arith (by omega) hm hw hq hbo ⟨by omega, by omega, hright⟩ hwq hgap hbh hbd hba with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact try1B q.1 (Or.inl h1) h2
      · exact try1D q.1 (Or.inl h1) h2
      · exact try1cy q.1 (Or.inl h1) h2
      · exact try1B (q.1 - (q.2 - bk.2)) (Or.inr (Or.inr (Or.inl h1))) h2
      · exact try1B (q.1 + (q.2 - bk.2)) (Or.inr (Or.inr (Or.inr h1))) h2
      · exact try1D (q.1 - (q.2 - bk.2 - 1)) (Or.inr (Or.inr (Or.inl h1))) h2
      · exact try1D (q.1 + (q.2 - bk.2 - 1)) (Or.inr (Or.inr (Or.inr h1))) h2
      · exact try1cy (q.1 - (q.2 - 2)) (Or.inr (Or.inr (Or.inl h1))) h2
      · exact try1cy (q.1 + (q.2 - 2)) (Or.inr (Or.inr (Or.inr h1))) h2
      · exact try1B ((n : ℤ) - 1) (Or.inr (Or.inl h1)) h2
      · exact try1D ((n : ℤ) - 1) (Or.inr (Or.inl h1)) h2
      · exact try1A (q.2 + (q.1 - bk.1)) (Or.inr (Or.inr (Or.inr h1))) h2
      · exact try1C (q.2 + (q.1 - bk.1 - 1)) (Or.inr (Or.inr (Or.inr h1))) h2
      · exact try1C' (q.2 + (q.1 - bk.1 + 1)) (Or.inr (Or.inr (Or.inr h1))) h2
      · exact try1A (q.2 - (q.1 - bk.1)) (Or.inr (Or.inr (Or.inl h1))) h2
      · exact try1C (q.2 - (q.1 - bk.1 - 1)) (Or.inr (Or.inr (Or.inl h1))) h2
      · exact try1C' (q.2 - (q.1 - bk.1 + 1)) (Or.inr (Or.inr (Or.inl h1))) h2
      · exact tryFy bk.1 (bk.2 + 2) h1 h2 rfl (by omega) (by omega)
      · exact tryFy (bk.1 + 1) (bk.2 + 2) h1 h2 rfl (by omega) (by omega)
      · exact tryFy (bk.1 - 1) (bk.2 + 2) h1 h2 rfl (by omega) (by omega)
      · exact try1E h1 h2
      · exact try1E' h1 h2
      · exact try1E''' h1 h2
      · exact tryFxR (bk.1 + 2) (bk.2 - 1) h1 h2 rfl (by omega) (by omega)
      · exact tryFxR (bk.1 + 2) bk.2 h1 h2 rfl (by omega) (by omega)
      · exact tryFxR (bk.1 + 2) (bk.2 + 1) h1 h2 rfl (by omega) (by omega)
      · exact try1E'' h1 h2
    · by_cases hleft : q.1 ≤ bk.1 - 2
      · rcases r1_branchC_arith (by omega) hm hw hq hbo ⟨by omega, by omega, hleft⟩ hwq hgap hj1 hj2 hbh hbd hba with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact try1B q.1 (Or.inl h1) h2
        · exact try1B 0 (Or.inr (Or.inl h1)) h2
        · exact try1B (q.1 + (bk.2 - q.2)) (Or.inr (Or.inr (Or.inr h1))) h2
        · exact try1B (q.1 - (bk.2 - q.2)) (Or.inr (Or.inr (Or.inl h1))) h2
        · exact try1D (q.1 + (bk.2 + 1 - q.2)) (Or.inr (Or.inr (Or.inr h1))) h2
        · exact try1D (q.1 - (bk.2 + 1 - q.2)) (Or.inr (Or.inr (Or.inl h1))) h2
        · exact try1A (q.2 + (bk.1 - q.1)) (Or.inr (Or.inr (Or.inl h1))) h2
        · exact try1C (q.2 + (bk.1 + 1 - q.1)) (Or.inr (Or.inr (Or.inl h1))) h2
        · exact try1C' (q.2 + (bk.1 - 1 - q.1)) (Or.inr (Or.inr (Or.inl h1))) h2
        · exact try1A (q.2 - (bk.1 - q.1)) (Or.inr (Or.inr (Or.inr h1))) h2
        · exact try1C (q.2 - (bk.1 + 1 - q.1)) (Or.inr (Or.inr (Or.inr h1))) h2
        · exact try1C' (q.2 - (bk.1 - 1 - q.1)) (Or.inr (Or.inr (Or.inr h1))) h2
        · exact tryFy (bk.1 - 1) (bk.2 + 2) h1 h2 rfl (by omega) (by omega)
        · exact tryFy bk.1 (bk.2 + 2) h1 h2 rfl (by omega) (by omega)
        · exact tryFy (bk.1 + 1) (bk.2 + 2) h1 h2 rfl (by omega) (by omega)
        · exact tryFxR (bk.1 + 2) (bk.2 - 1) h1 h2 rfl (by omega) (by omega)
        · exact tryFxR (bk.1 + 2) bk.2 h1 h2 rfl (by omega) (by omega)
        · exact tryFxR (bk.1 + 2) (bk.2 + 1) h1 h2 rfl (by omega) (by omega)
        · exact tryFxL (bk.1 - 2) (bk.2 - 1) h0 h1 h2 rfl (by omega) (by omega)
        · exact tryFxL (bk.1 - 2) bk.2 h0 h1 h2 rfl (by omega) (by omega)
        · exact tryFxL (bk.1 - 2) (bk.2 + 1) h0 h1 h2 rfl (by omega) (by omega)
        · exact try1E h1 h2
        · exact try1E' h1 h2
      · rcases r1_branchD_arith (by omega) hm hw hq hbo ⟨by omega, by omega, by omega, by omega⟩ hwq hqb hgap hj1 hj2 hbv hbh hbd hba with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact tryFy (bk.1 - 1) (bk.2 + 2) h1 h2 rfl (by omega) (by omega)
        · exact tryFy bk.1 (bk.2 + 2) h1 h2 rfl (by omega) (by omega)
        · exact tryFy (bk.1 + 1) (bk.2 + 2) h1 h2 rfl (by omega) (by omega)
        · exact tryFxR (bk.1 + 2) (bk.2 - 1) h1 h2 rfl (by omega) (by omega)
        · exact tryFxR (bk.1 + 2) bk.2 h1 h2 rfl (by omega) (by omega)
        · exact tryFxR (bk.1 + 2) (bk.2 + 1) h1 h2 rfl (by omega) (by omega)
        · exact tryFxL (bk.1 - 2) (bk.2 - 1) h0 h1 h2 rfl (by omega) (by omega)
        · exact tryFxL (bk.1 - 2) bk.2 h0 h1 h2 rfl (by omega) (by omega)
        · exact tryFxL (bk.1 - 2) (bk.2 + 1) h0 h1 h2 rfl (by omega) (by omega)
        · exact try1E h1 h2
        · exact try1E' h1 h2
        · exact try1E'' h1 h2
        · exact try1A ((n : ℤ) - 1) (Or.inl h1) h2
        · exact try1C ((n : ℤ) - 1) (Or.inl h1) h2
        · exact try1C' ((n : ℤ) - 1) (Or.inl h1) h2
        · exact try1B ((n : ℤ) - 1) (Or.inr (Or.inl h1)) h2
        · exact try1D ((n : ℤ) - 1) (Or.inr (Or.inl h1)) h2
        · exact try1cx ((n : ℤ) - 1) (Or.inl h1) h2
        · exact try1cy ((n : ℤ) - 1) (Or.inr (Or.inl h1)) h2
        · exact try1A (bk.2 + 4) h1 h2
        · exact try1C (bk.2 + 4) h1 h2
        · exact try1A (bk.2 + 5) h1 h2
        · exact try1C (bk.2 + 5) h1 h2

end UpperBoundR1

section MainAssembly

theorem upper_bound_octant {n : ℕ} (hn : 10 < n) {wk q bk : ℤ × ℤ}
    (hs : Start n wk q bk) (hby : 0 ≤ bk.2) (hxy : bk.2 ≤ bk.1) (hbx : 2 * bk.1 ≤ (n : ℤ) - 1) :
    Win n (n / 2 + 1) wk q bk := by
  by_cases hr1 : bk.2 ≤ (n / 2 : ℕ) - 2
  · exact upper_regime1 hn hs hby hxy hbx hr1
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : m + m = 2 * m := by omega
      rw [h2m] at hs hbx hr1 ⊢
      have hdiv : (2 * m) / 2 = m := by omega
      rw [hdiv] at hr1 ⊢
      have hbk : bk = ((m : ℤ) - 1, (m : ℤ) - 1) := Prod.ext (by omega) (by omega)
      rw [hbk] at hs ⊢
      exact upper_regime2 (by omega) hs
    · have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv] at hr1 ⊢
      by_cases h1 : bk = ((m : ℤ), (m : ℤ))
      · rw [h1] at hs ⊢
        exact upper_regime3 (by omega) hs
      · by_cases h2 : bk = ((m : ℤ), (m : ℤ) - 1)
        · rw [h2] at hs ⊢
          exact upper_regime4 (by omega) hs
        · have h3 : bk = ((m : ℤ) - 1, (m : ℤ) - 1) := by
            by_contra hc
            have hx_c : bk.1 = (m : ℤ) ∨ bk.1 = (m : ℤ) - 1 := by omega
            have hy_c : bk.2 = (m : ℤ) ∨ bk.2 = (m : ℤ) - 1 := by omega
            rcases hx_c with hx | hx <;> rcases hy_c with hy | hy
            · exact h1 (Prod.ext hx hy)
            · exact h2 (Prod.ext hx hy)
            · omega
            · exact hc (Prod.ext hx hy)
          rw [h3] at hs ⊢
          exact upper_regime5 (by omega) hs

theorem upper_bound {n : ℕ} (hn : 10 < n) :
    ∀ wk q bk, Start n wk q bk → Win n (n / 2 + 1) wk q bk :=
  wlog_octant (fun _ _ _ hs h1 h2 h3 => upper_bound_octant hn hs h1 h2 h3)

theorem main_proved : ∀ n : ℕ, 10 < n → a n = (n + 2) / 2 := by
  intro n hn
  have htarget : (n + 2) / 2 = n / 2 + 1 := by omega
  rw [htarget]
  unfold a
  obtain ⟨wk0, q0, bk0, hs0, hnw0⟩ := lower_bound hn
  have hmem : n / 2 + 1 ∈ {k | ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} k} := by
    refine ⟨wk0, q0, bk0, hs0, upper_bound hn wk0 q0 bk0 hs0, ?_⟩
    intro j hj
    by_contra hlt
    exact hnw0 (win_mono (by omega : j ≤ n / 2) hj)
  have hbdd : ∀ k ∈ {k | ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} k}, k ≤ n / 2 + 1 := by
    rintro k ⟨wk, q, bk, hs, _, hmin⟩
    exact hmin (upper_bound hn wk q bk hs)
  exact le_antisymm (csSup_le ⟨n / 2 + 1, hmem⟩ hbdd) (le_csSup ⟨n / 2 + 1, hbdd⟩ hmem)

end MainAssembly

end OMA.S_oeis_a225553

theorem OMA.solution : type_of% @OMA.S_oeis_a225553.main := OMA.S_oeis_a225553.main_proved
