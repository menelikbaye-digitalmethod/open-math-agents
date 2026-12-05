import OMAStatements.S_mo_499752

-- Credit: @devallibus

namespace Mo499752Part1


def Step8 (p q : ℕ × ℤ) : Prop :=
  ((p.1 : ℤ) - (q.1 : ℤ)).natAbs ≤ 1 ∧ (p.2 - q.2).natAbs ≤ 1

lemma step8_refl (p : ℕ × ℤ) : Step8 p p := by
  simp [Step8]

lemma step8_symm {p q : ℕ × ℤ} (h : Step8 p q) : Step8 q p := by
  unfold Step8 at *; omega

inductive Reaches (K : Finset (ℕ × ℤ)) (P : ℕ × ℤ → Prop) : ℕ × ℤ → Prop
  | base {q} : q ∈ K → P q → Reaches K P q
  | step {q q'} : q ∈ K → Step8 q q' → Reaches K P q' → Reaches K P q

lemma reaches_mem {K : Finset (ℕ × ℤ)} {P : ℕ × ℤ → Prop} {q : ℕ × ℤ}
    (h : Reaches K P q) : q ∈ K := by
  cases h with
  | base hq _ => exact hq
  | step hq _ _ => exact hq

lemma reaches_mono {K K' : Finset (ℕ × ℤ)} {P P' : ℕ × ℤ → Prop}
    (hK : K ⊆ K') (hP : ∀ x ∈ K, P x → P' x) {q : ℕ × ℤ}
    (h : Reaches K P q) : Reaches K' P' q := by
  induction h with
  | base hq hp => exact Reaches.base (hK hq) (hP _ hq hp)
  | step hq hs _ ih => exact Reaches.step (hK hq) hs ih

lemma reaches_image [DecidableEq (ℕ × ℤ)] {K : Finset (ℕ × ℤ)} {P P' : ℕ × ℤ → Prop}
    (f : ℕ × ℤ → ℕ × ℤ)
    (hf : ∀ x y, x ∈ K → y ∈ K → Step8 x y → Step8 (f x) (f y))
    (hP : ∀ x ∈ K, P x → P' (f x)) {q : ℕ × ℤ}
    (h : Reaches K P q) : Reaches (K.image f) P' (f q) := by
  induction h with
  | base hq hp =>
    exact Reaches.base (Finset.mem_image_of_mem f hq) (hP _ hq hp)
  | step hq hs hr ih =>
    exact Reaches.step (Finset.mem_image_of_mem f hq) (hf _ _ hq (reaches_mem hr) hs) ih

lemma reaches_exists_target {K : Finset (ℕ × ℤ)} {P : ℕ × ℤ → Prop} {q : ℕ × ℤ}
    (h : Reaches K P q) : ∃ x ∈ K, P x := by
  induction h with
  | base hq hp => exact ⟨_, hq, hp⟩
  | step _ _ _ ih => exact ih

lemma reaches_row_ivt_up {K : Finset (ℕ × ℤ)} {target : ℕ} {q : ℕ × ℤ}
    (h : Reaches K (fun x => x.1 = target) q) :
    ∀ r : ℕ, q.1 ≤ r → r ≤ target → ∃ x ∈ K, x.1 = r := by
  induction h with
  | @base x hq hp =>
    intro r h1 h2
    exact ⟨x, hq, by omega⟩
  | @step x y hq hs _ ih =>
    intro r h1 h2
    by_cases hr : r = x.1
    · exact ⟨x, hq, hr.symm⟩
    · apply ih r _ h2
      unfold Step8 at hs; omega

lemma reaches_row_ivt_down {K : Finset (ℕ × ℤ)} {target : ℕ} {q : ℕ × ℤ}
    (h : Reaches K (fun x => x.1 = target) q) :
    ∀ r : ℕ, target ≤ r → r ≤ q.1 → ∃ x ∈ K, x.1 = r := by
  induction h with
  | @base x hq hp =>
    intro r h1 h2
    exact ⟨x, hq, by omega⟩
  | @step x y hq hs _ ih =>
    intro r h1 h2
    by_cases hr : r = x.1
    · exact ⟨x, hq, hr.symm⟩
    · apply ih r h1
      unfold Step8 at hs; omega

lemma reaches_col_ivt_down {K : Finset (ℕ × ℤ)} {target : ℤ} {q : ℕ × ℤ}
    (h : Reaches K (fun x => x.2 = target) q) :
    ∀ c : ℤ, target ≤ c → c ≤ q.2 → ∃ x ∈ K, x.2 = c := by
  induction h with
  | @base x hq hp =>
    intro c h1 h2
    exact ⟨x, hq, by omega⟩
  | @step x y hq hs _ ih =>
    intro c h1 h2
    by_cases hc : c = x.2
    · exact ⟨x, hq, hc.symm⟩
    · apply ih c h1
      unfold Step8 at hs; omega

lemma reaches_col_ivt_up {K : Finset (ℕ × ℤ)} {target : ℤ} {q : ℕ × ℤ}
    (h : Reaches K (fun x => x.2 = target) q) :
    ∀ c : ℤ, q.2 ≤ c → c ≤ target → ∃ x ∈ K, x.2 = c := by
  induction h with
  | @base x hq hp =>
    intro c h1 h2
    exact ⟨x, hq, by omega⟩
  | @step x y hq hs _ ih =>
    intro c h1 h2
    by_cases hc : c = x.2
    · exact ⟨x, hq, hc.symm⟩
    · apply ih c _ h2
      unfold Step8 at hs; omega

lemma reaches_stop_before_top {K : Finset (ℕ × ℤ)} {B : ℕ} {q : ℕ × ℤ}
    (h : Reaches K (fun x => x.1 = B) q) (hq : q.1 < B) :
    Reaches (K.filter (fun x => x.1 < B)) (fun x => x.1 + 1 = B) q := by
  induction h with
  | base _ hp => omega
  | @step x y hx hs _ ih =>
    have hxf : x ∈ K.filter (fun z => z.1 < B) := Finset.mem_filter.mpr ⟨hx, hq⟩
    by_cases hy : y.1 < B
    · exact Reaches.step hxf hs (ih hy)
    · exact Reaches.base hxf (by unfold Step8 at hs; omega)

lemma reaches_stop_before_zero {K : Finset (ℕ × ℤ)} {q : ℕ × ℤ}
    (h : Reaches K (fun x => x.1 = 0) q) (hq : 1 ≤ q.1) :
    Reaches (K.filter (fun x => 1 ≤ x.1)) (fun x => x.1 = 1) q := by
  induction h with
  | base _ hp => omega
  | @step x y hx hs _ ih =>
    have hxf : x ∈ K.filter (fun z => 1 ≤ z.1) := Finset.mem_filter.mpr ⟨hx, hq⟩
    by_cases hy : 1 ≤ y.1
    · exact Reaches.step hxf hs (ih hy)
    · exact Reaches.base hxf (by unfold Step8 at hs; omega)

lemma reaches_first_hit_row {K : Finset (ℕ × ℤ)} {B : ℕ} {q : ℕ × ℤ}
    (h : Reaches K (fun x => x.1 = B) q) (hq : q.1 < B) :
    ∃ a b, a ∈ K ∧ b ∈ K ∧ Step8 a b ∧ a.1 + 1 = B ∧ b.1 = B := by
  induction h with
  | base _ hp => omega
  | @step x y hx hs hr ih =>
    by_cases hy : y.1 < B
    · exact ih hy
    · exact ⟨x, y, hx, reaches_mem hr, hs, by unfold Step8 at hs; omega, by unfold Step8 at hs; omega⟩

lemma reaches_first_hit_zero {K : Finset (ℕ × ℤ)} {q : ℕ × ℤ}
    (h : Reaches K (fun x => x.1 = 0) q) (hq : 1 ≤ q.1) :
    ∃ a b, a ∈ K ∧ b ∈ K ∧ Step8 a b ∧ a.1 = 1 ∧ b.1 = 0 := by
  induction h with
  | base _ hp => omega
  | @step x y hx hs hr ih =>
    by_cases hy : 1 ≤ y.1
    · exact ih hy
    · exact ⟨x, y, hx, reaches_mem hr, hs, by unfold Step8 at hs; omega, by omega⟩

lemma reaches_stay_lt {K : Finset (ℕ × ℤ)} {P : ℕ × ℤ → Prop} {c : ℤ}
    (hne : ∀ x ∈ K, x.2 ≠ c) {q : ℕ × ℤ}
    (h : Reaches K P q) (hq : q.2 < c) :
    Reaches (K.filter (fun x => x.2 < c)) P q := by
  induction h with
  | @base x hx hp =>
    exact Reaches.base (Finset.mem_filter.mpr ⟨hx, hq⟩) hp
  | @step x y hx hs hr ih =>
    have hyc : y.2 ≠ c := hne y (reaches_mem hr)
    have hylt : y.2 < c := by unfold Step8 at hs; omega
    exact Reaches.step (Finset.mem_filter.mpr ⟨hx, hq⟩) hs (ih hylt)

lemma reaches_stay_gt {K : Finset (ℕ × ℤ)} {P : ℕ × ℤ → Prop} {c : ℤ}
    (hne : ∀ x ∈ K, x.2 ≠ c) {q : ℕ × ℤ}
    (h : Reaches K P q) (hq : c < q.2) :
    Reaches (K.filter (fun x => c < x.2)) P q := by
  induction h with
  | @base x hx hp =>
    exact Reaches.base (Finset.mem_filter.mpr ⟨hx, hq⟩) hp
  | @step x y hx hs hr ih =>
    have hyc : y.2 ≠ c := hne y (reaches_mem hr)
    have hygt : c < y.2 := by unfold Step8 at hs; omega
    exact Reaches.step (Finset.mem_filter.mpr ⟨hx, hq⟩) hs (ih hygt)

lemma card_ge_of_row_range {K : Finset (ℕ × ℤ)} {a b : ℕ} (_hab : a ≤ b)
    (h : ∀ r : ℕ, a ≤ r → r ≤ b → ∃ x ∈ K, x.1 = r) :
    b + 1 - a ≤ K.card := by
  have hsub : Finset.Icc a b ⊆ K.image Prod.fst := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    obtain ⟨x, hx, rfl⟩ := h r hr.1 hr.2
    exact Finset.mem_image_of_mem Prod.fst hx
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h1
  exact le_trans h1 Finset.card_image_le

lemma card_ge_of_col_range {K : Finset (ℕ × ℤ)} {a b : ℤ} (_hab : a ≤ b)
    (h : ∀ c : ℤ, a ≤ c → c ≤ b → ∃ x ∈ K, x.2 = c) :
    (b + 1 - a).toNat ≤ K.card := by
  have hsub : Finset.Icc a b ⊆ K.image Prod.snd := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    obtain ⟨x, hx, rfl⟩ := h c hc.1 hc.2
    exact Finset.mem_image_of_mem Prod.snd hx
  have h1 := Finset.card_le_card hsub
  rw [Int.card_Icc] at h1
  exact le_trans h1 Finset.card_image_le

def inSq (v q : ℕ × ℤ) : Prop :=
  (v.1 = q.1 ∨ v.1 = q.1 + 1) ∧ (v.2 = q.2 ∨ v.2 = q.2 + 1)

def covBy (v : ℕ × ℤ) (K : Finset (ℕ × ℤ)) : Prop :=
  ∃ q ∈ K, inSq v q

def StripInst (R M : ℕ) (Ktop Kbot : Finset (ℕ × ℤ)) : Prop :=
  (∀ q ∈ Ktop, q.1 + 2 ≤ R) ∧
  (∀ q ∈ Kbot, 1 ≤ q.1 ∧ q.1 + 1 ≤ R) ∧
  (∀ q ∈ Ktop, Reaches Ktop (fun x => x.1 = 0) q) ∧
  (∀ q ∈ Kbot, Reaches Kbot (fun x => x.1 + 1 = R) q) ∧
  (∀ c : ℤ, 1 ≤ c → c ≤ M →
    ∃ r : ℕ, r + 1 ≤ R ∧ (r = 0 ∨ covBy (r, c) Ktop) ∧ (r + 1 = R ∨ covBy (r + 1, c) Kbot))

def psi (R M : ℕ) : ℕ :=
  if M ≤ 2 then R - 1 else if M = 3 then R else R + M - 4

lemma strip_r4_ge3 {M : ℕ} {Ktop Kbot : Finset (ℕ × ℤ)}
    (hM : 1 ≤ M) (hS : StripInst 4 M Ktop Kbot) :
    3 ≤ Ktop.card + Kbot.card := by
  obtain ⟨hKt_bd, hKb_bd, hKt_r, hKb_r, hcuts⟩ := hS
  obtain ⟨r, hrR, hU, hL⟩ := hcuts 1 (by omega) (by omega)
  have hbot_ge : ∀ q ∈ Kbot, 4 - q.1 ≤ Kbot.card := by
    intro q hq
    have hqbd := hKb_bd q hq
    have hr3 : Reaches Kbot (fun x => x.1 = 3) q :=
      reaches_mono (fun _ hx => hx) (fun _ _ hx => by omega) (hKb_r q hq)
    have := card_ge_of_row_range (by omega : q.1 ≤ 3) (reaches_row_ivt_up hr3)
    omega
  have htop_ge : ∀ q ∈ Ktop, q.1 + 1 ≤ Ktop.card := by
    intro q hq
    have := card_ge_of_row_range (by omega : 0 ≤ q.1) (reaches_row_ivt_down (hKt_r q hq))
    omega
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · rcases hL with h1 | ⟨q, hq, hsq⟩
    · omega
    · have hqbd := hKb_bd q hq
      have hq1 : q.1 = 1 := by unfold inSq at hsq; omega
      have := hbot_ge q hq; omega
  · rcases hU with h1 | ⟨qt, hqt, hsqt⟩
    · omega
    · rcases hL with h2 | ⟨qb, hqb, hsqb⟩
      · omega
      · have hqb_bd := hKb_bd qb hqb
        have hqb_le : qb.1 ≤ 2 := by unfold inSq at hsqb; omega
        have := htop_ge qt hqt
        have := hbot_ge qb hqb
        omega
  · rcases hU with h1 | ⟨qt, hqt, hsqt⟩
    · omega
    · rcases hL with h2 | ⟨qb, hqb, hsqb⟩
      · omega
      · have hqb_bd := hKb_bd qb hqb
        have hqt_ge : 1 ≤ qt.1 := by unfold inSq at hsqt; omega
        have := htop_ge qt hqt
        have := hbot_ge qb hqb
        omega
  · rcases hU with h1 | ⟨qt, hqt, hsqt⟩
    · omega
    · have hqt_bd := hKt_bd qt hqt
      have hqt2 : qt.1 = 2 := by unfold inSq at hsqt; omega
      have := htop_ge qt hqt; omega

lemma strip_r4_m3 {Ktop Kbot : Finset (ℕ × ℤ)}
    (hS : StripInst 4 3 Ktop Kbot) :
    4 ≤ Ktop.card + Kbot.card := by
  obtain ⟨hKt_bd, hKb_bd, hKt_r, hKb_r, hcuts⟩ := hS
  obtain ⟨r1, hr1_bd, hU1, hL1⟩ := hcuts 1 (by omega) (by omega)
  obtain ⟨r2, hr2_bd, hU2, hL2⟩ := hcuts 2 (by omega) (by omega)
  obtain ⟨r3, hr3_bd, hU3, hL3⟩ := hcuts 3 (by omega) (by omega)
  have hbot_ge : ∀ r : ℕ, r + 1 ≤ 4 → (r + 1 = 4 ∨ ∃ c, covBy (r + 1, c) Kbot) →
      3 - r ≤ Kbot.card := by
    intro r hr h
    by_cases hr3 : r = 3
    · omega
    · rcases h with hbad | ⟨c, qb, hqb, hsqb⟩
      · omega
      · have hqb_bd := hKb_bd qb hqb
        have hqb_le : qb.1 ≤ r + 1 := by unfold inSq at hsqb; omega
        have hr_reach : Reaches Kbot (fun x => x.1 = 3) qb :=
          reaches_mono (fun _ hx => hx) (fun _ _ hx => by omega) (hKb_r qb hqb)
        have := card_ge_of_row_range (by omega : qb.1 ≤ 3) (reaches_row_ivt_up hr_reach)
        omega
  have htop_ge : ∀ r : ℕ, r + 1 ≤ 4 → (r = 0 ∨ ∃ c, covBy (r, c) Ktop) →
      r ≤ Ktop.card := by
    intro r hr h
    by_cases hr0 : r = 0
    · omega
    · rcases h with hbad | ⟨c, qt, hqt, hsqt⟩
      · omega
      · have hqt_ge : r - 1 ≤ qt.1 := by unfold inSq at hsqt; omega
        have := card_ge_of_row_range (by omega : 0 ≤ qt.1) (reaches_row_ivt_down (hKt_r qt hqt))
        omega
  let a := min (min r1 r2) r3
  let b := max (max r1 r2) r3
  by_cases hab : a < b
  · have hb_ge : b ≤ Ktop.card := by
      have : b = r1 ∨ b = r2 ∨ b = r3 := by dsimp [b]; omega
      rcases this with h | h | h
      · rw [h]; exact htop_ge r1 hr1_bd (hU1.imp id (fun hc => ⟨1, hc⟩))
      · rw [h]; exact htop_ge r2 hr2_bd (hU2.imp id (fun hc => ⟨2, hc⟩))
      · rw [h]; exact htop_ge r3 hr3_bd (hU3.imp id (fun hc => ⟨3, hc⟩))
    have ha_ge : 3 - a ≤ Kbot.card := by
      have : a = r1 ∨ a = r2 ∨ a = r3 := by dsimp [a]; omega
      rcases this with h | h | h
      · rw [h]; exact hbot_ge r1 hr1_bd (hL1.imp id (fun hc => ⟨1, hc⟩))
      · rw [h]; exact hbot_ge r2 hr2_bd (hL2.imp id (fun hc => ⟨2, hc⟩))
      · rw [h]; exact hbot_ge r3 hr3_bd (hL3.imp id (fun hc => ⟨3, hc⟩))
    omega
  · -- r1 = r2 = r3 = r1
    have hr12 : r2 = r1 := by dsimp [a, b] at hab; omega
    have hr13 : r3 = r1 := by dsimp [a, b] at hab; omega
    subst r2; subst r3
    by_cases hr1_lt3 : r1 ≤ 2
    · have htop_r1 : r1 ≤ Ktop.card := htop_ge r1 hr1_bd (hU1.imp id (fun hc => ⟨1, hc⟩))
      rcases hL1 with hbad | ⟨qA, hqA, hsqA⟩
      · omega
      · rcases hL3 with hbad | ⟨qB, hqB, hsqB⟩
        · omega
        · by_cases hex_low : ∃ q ∈ Kbot, q.1 ≤ r1
          · obtain ⟨ql, hql, hql_le⟩ := hex_low
            have hql_bd := hKb_bd ql hql
            have hr_reach : Reaches Kbot (fun x => x.1 = 3) ql :=
              reaches_mono (fun _ hx => hx) (fun _ _ hx => by omega) (hKb_r ql hql)
            have := card_ge_of_row_range (by omega : ql.1 ≤ 3) (reaches_row_ivt_up hr_reach)
            omega
          · have hqA_r : qA.1 = r1 + 1 := by
              have : ¬ qA.1 ≤ r1 := fun h => hex_low ⟨qA, hqA, h⟩
              unfold inSq at hsqA; omega
            have hqB_r : qB.1 = r1 + 1 := by
              have : ¬ qB.1 ≤ r1 := fun h => hex_low ⟨qB, hqB, h⟩
              unfold inSq at hsqB; omega
            have hAB_ne : qA ≠ qB := by
              intro heq; rw [heq] at hsqA
              unfold inSq at hsqA hsqB; omega
            have hcard_row : 2 ≤ (Kbot.filter (fun q => q.1 = r1 + 1)).card := by
              have hsub : ({qA, qB} : Finset (ℕ × ℤ)) ⊆ Kbot.filter (fun q => q.1 = r1 + 1) := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rw [Finset.mem_filter]
                rcases hz with rfl | rfl
                · exact ⟨hqA, hqA_r⟩
                · exact ⟨hqB, hqB_r⟩
              have := Finset.card_le_card hsub
              rwa [Finset.card_pair hAB_ne] at this
            have hcard_gt : 3 - (r1 + 1) ≤ (Kbot.filter (fun q => r1 + 2 ≤ q.1)).card := by
              by_cases hr1_2 : r1 = 2
              · omega
              · have hr_reach : Reaches Kbot (fun x => x.1 = 3) qA :=
                  reaches_mono (fun _ hx => hx) (fun _ _ hx => by omega) (hKb_r qA hqA)
                have hivt := reaches_row_ivt_up hr_reach
                have hcg := card_ge_of_row_range (by omega : r1 + 2 ≤ 3)
                  (K := Kbot.filter (fun q => r1 + 2 ≤ q.1))
                  (fun r hr_lo hr_hi => by
                    obtain ⟨x, hx, hxr⟩ := hivt r (by omega) hr_hi
                    exact ⟨x, Finset.mem_filter.mpr ⟨hx, by omega⟩, hxr⟩)
                omega
            have hdisj : Disjoint (Kbot.filter (fun q => q.1 = r1 + 1))
                (Kbot.filter (fun q => r1 + 2 ≤ q.1)) := by
              rw [Finset.disjoint_left]
              intro z h1 h2; rw [Finset.mem_filter] at h1 h2; omega
            have hle_tot : (Kbot.filter (fun q => q.1 = r1 + 1)).card +
                (Kbot.filter (fun q => r1 + 2 ≤ q.1)).card ≤ Kbot.card := by
              rw [← Finset.card_union_of_disjoint hdisj]
              exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            omega
    · have hr1_eq3 : r1 = 3 := by omega
      subst hr1_eq3
      rcases hU1 with hbad | ⟨qA, hqA, hsqA⟩
      · omega
      · rcases hU3 with hbad | ⟨qB, hqB, hsqB⟩
        · omega
        · have hqA_bd := hKt_bd qA hqA
          have hqB_bd := hKt_bd qB hqB
          have hqA_r : qA.1 = 2 := by unfold inSq at hsqA; omega
          have hqB_r : qB.1 = 2 := by unfold inSq at hsqB; omega
          have hAB_ne : qA ≠ qB := by
            intro heq; rw [heq] at hsqA; unfold inSq at hsqA hsqB; omega
          have hcard_row2 : 2 ≤ (Ktop.filter (fun q => q.1 = 2)).card := by
            have hsub : ({qA, qB} : Finset (ℕ × ℤ)) ⊆ Ktop.filter (fun q => q.1 = 2) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [Finset.mem_filter]
              rcases hz with rfl | rfl
              · exact ⟨hqA, hqA_r⟩
              · exact ⟨hqB, hqB_r⟩
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair hAB_ne] at this
          have hivt := reaches_row_ivt_down (hKt_r qA hqA)
          have hcard_lt2 : 2 ≤ (Ktop.filter (fun q => q.1 ≤ 1)).card := by
            have := card_ge_of_row_range (by omega : 0 ≤ 1) (K := Ktop.filter (fun q => q.1 ≤ 1))
              (fun r hr0 hr1 => by
                obtain ⟨x, hx, hxr⟩ := hivt r hr0 (by omega)
                exact ⟨x, Finset.mem_filter.mpr ⟨hx, by omega⟩, hxr⟩)
            omega
          have hdisj : Disjoint (Ktop.filter (fun q => q.1 = 2)) (Ktop.filter (fun q => q.1 ≤ 1)) := by
            rw [Finset.disjoint_left]
            intro z h1 h2; rw [Finset.mem_filter] at h1 h2; omega
          have hle_tot : (Ktop.filter (fun q => q.1 = 2)).card +
              (Ktop.filter (fun q => q.1 ≤ 1)).card ≤ Ktop.card := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          omega

lemma sum_filter_col (K : Finset (ℕ × ℤ)) (S : Finset ℤ) :
    ∑ c ∈ S, (K.filter (fun q => q.2 = c)).card = (K.filter (fun q => q.2 ∈ S)).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨c, hc, hq, rfl⟩; exact ⟨hq, hc⟩
    · rintro ⟨hq, hc⟩; exact ⟨q.2, hc, hq, rfl⟩
  · intro c1 _ c2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro q h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

lemma eq_one_of_sum_le_card {α : Type*} [DecidableEq α] {s : Finset α} {g : α → ℕ}
    (h1 : ∀ x ∈ s, 1 ≤ g x) (hsum : ∑ x ∈ s, g x ≤ s.card) :
    ∀ x ∈ s, g x = 1 := by
  intro x hx
  by_contra hne
  have hx2 : 2 ≤ g x := by specialize h1 x hx; omega
  have hlt : s.card < ∑ y ∈ s, g y := by
    calc s.card = ∑ y ∈ s, 1 := by simp
      _ = 1 + ∑ y ∈ s.erase x, 1 := by
          rw [← Finset.add_sum_erase s (fun _ => 1) hx]
      _ < g x + ∑ y ∈ s.erase x, g y := by
          have hle : ∑ y ∈ s.erase x, 1 ≤ ∑ y ∈ s.erase x, g y :=
            Finset.sum_le_sum (fun y hy => h1 y (Finset.mem_of_mem_erase hy))
          omega
      _ = ∑ y ∈ s, g y := Finset.add_sum_erase s g hx
  omega

lemma strip_r4_ge_M : ∀ M : ℕ, 1 ≤ M → ∀ Ktop Kbot : Finset (ℕ × ℤ),
    StripInst 4 M Ktop Kbot → M ≤ Ktop.card + Kbot.card := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM Ktop Kbot hS
    by_cases hM2 : M ≤ 2
    · have := strip_r4_ge3 hM hS; omega
    · have hM3 : 3 ≤ M := by omega
      let Smid : Finset ℤ := Finset.Icc 1 ((M : ℤ) - 1)
      by_cases hemp : ∃ c ∈ Smid,
          (Ktop.filter (fun q => q.2 = c)).card + (Kbot.filter (fun q => q.2 = c)).card = 0
      · obtain ⟨c, hcS, hc0⟩ := hemp
        rw [Finset.mem_Icc] at hcS
        have hKt_no : ∀ q ∈ Ktop, q.2 ≠ c := by
          intro q hq hqc
          have : q ∈ Ktop.filter (fun x => x.2 = c) := Finset.mem_filter.mpr ⟨hq, hqc⟩
          have := Finset.card_pos.mpr ⟨q, this⟩; omega
        have hKb_no : ∀ q ∈ Kbot, q.2 ≠ c := by
          intro q hq hqc
          have : q ∈ Kbot.filter (fun x => x.2 = c) := Finset.mem_filter.mpr ⟨hq, hqc⟩
          have := Finset.card_pos.mpr ⟨q, this⟩; omega
        let sh : ℕ × ℤ → ℕ × ℤ := fun x => (x.1, x.2 - c)
        have hsh_inj : Function.Injective sh := by
          intro a b hab; simp [sh] at hab; ext <;> omega
        let KtL := Ktop.filter (fun q => q.2 < c)
        let KtR := (Ktop.filter (fun q => c < q.2)).image sh
        let KbL := Kbot.filter (fun q => q.2 < c)
        let KbR := (Kbot.filter (fun q => c < q.2)).image sh
        obtain ⟨hKt_bd, hKb_bd, hKt_r, hKb_r, hcuts⟩ := hS
        have hL_inst : StripInst 4 c.toNat KtL KbL := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro q hq; exact hKt_bd q (Finset.mem_filter.mp hq).1
          · intro q hq; exact hKb_bd q (Finset.mem_filter.mp hq).1
          · intro q hq
            exact reaches_stay_lt hKt_no (hKt_r q (Finset.mem_filter.mp hq).1) (Finset.mem_filter.mp hq).2
          · intro q hq
            exact reaches_stay_lt hKb_no (hKb_r q (Finset.mem_filter.mp hq).1) (Finset.mem_filter.mp hq).2
          · intro j hj1 hj2
            have hjM : j ≤ M := by omega
            obtain ⟨r, hr4, hU, hL⟩ := hcuts j hj1 hjM
            refine ⟨r, hr4, ?_, ?_⟩
            · rcases hU with rfl | ⟨q, hq, hsq⟩
              · left; rfl
              · right
                have hqc : q.2 ≠ c := hKt_no q hq
                have hqlt : q.2 < c := by unfold inSq at hsq; omega
                exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqlt⟩, hsq⟩
            · rcases hL with hr3 | ⟨q, hq, hsq⟩
              · left; exact hr3
              · right
                have hqc : q.2 ≠ c := hKb_no q hq
                have hqlt : q.2 < c := by unfold inSq at hsq; omega
                exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqlt⟩, hsq⟩
        have hR_inst : StripInst 4 (M - c.toNat) KtR KbR := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro q hq
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
            exact hKt_bd x (Finset.mem_filter.mp hx).1
          · intro q hq
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
            exact hKb_bd x (Finset.mem_filter.mp hx).1
          · intro q hq
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
            have hr0 := reaches_stay_gt hKt_no (hKt_r x (Finset.mem_filter.mp hx).1) (Finset.mem_filter.mp hx).2
            exact reaches_image sh (fun u v _ _ hs => by unfold Step8 sh at *; omega) (fun u _ hu => hu) hr0
          · intro q hq
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
            have hr0 := reaches_stay_gt hKb_no (hKb_r x (Finset.mem_filter.mp hx).1) (Finset.mem_filter.mp hx).2
            exact reaches_image sh (fun u v _ _ hs => by unfold Step8 sh at *; omega) (fun u _ hu => hu) hr0
          · intro j hj1 hj2
            obtain ⟨r, hr4, hU, hL⟩ := hcuts (c + j) (by omega) (by omega)
            refine ⟨r, hr4, ?_, ?_⟩
            · rcases hU with rfl | ⟨q, hq, hsq⟩
              · left; rfl
              · right
                have hqc : q.2 ≠ c := hKt_no q hq
                have hqgt : c < q.2 := by unfold inSq at hsq; omega
                refine ⟨sh q, Finset.mem_image_of_mem sh (Finset.mem_filter.mpr ⟨hq, hqgt⟩), ?_⟩
                unfold inSq sh at *; omega
            · rcases hL with hr3 | ⟨q, hq, hsq⟩
              · left; exact hr3
              · right
                have hqc : q.2 ≠ c := hKb_no q hq
                have hqgt : c < q.2 := by unfold inSq at hsq; omega
                refine ⟨sh q, Finset.mem_image_of_mem sh (Finset.mem_filter.mpr ⟨hq, hqgt⟩), ?_⟩
                unfold inSq sh at *; omega
        have ihL := ih c.toNat (by omega) (by omega) KtL KbL hL_inst
        have ihR := ih (M - c.toNat) (by omega) (by omega) KtR KbR hR_inst
        have hKt_split : KtL.card + KtR.card ≤ Ktop.card := by
          rw [Finset.card_image_of_injective _ hsh_inj]
          have hd : Disjoint (Ktop.filter (fun q => q.2 < c)) (Ktop.filter (fun q => c < q.2)) := by
            rw [Finset.disjoint_left]
            intro q h1 h2; rw [Finset.mem_filter] at h1 h2; omega
          rw [← Finset.card_union_of_disjoint hd]
          exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hKb_split : KbL.card + KbR.card ≤ Kbot.card := by
          rw [Finset.card_image_of_injective _ hsh_inj]
          have hd : Disjoint (Kbot.filter (fun q => q.2 < c)) (Kbot.filter (fun q => c < q.2)) := by
            rw [Finset.disjoint_left]
            intro q h1 h2; rw [Finset.mem_filter] at h1 h2; omega
          rw [← Finset.card_union_of_disjoint hd]
          exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        omega
      · have hemp' : ∀ c ∈ Smid,
            1 ≤ (Ktop.filter (fun q => q.2 = c)).card + (Kbot.filter (fun q => q.2 = c)).card := by
          intro c hc
          by_contra h0
          exact hemp ⟨c, hc, by omega⟩
        by_contra hltM
        have hcardS : Smid.card = M - 1 := by
          simp [Smid, Int.card_Icc]
        let g : ℤ → ℕ := fun c =>
          (Ktop.filter (fun q => q.2 = c)).card + (Kbot.filter (fun q => q.2 = c)).card
        have hg1 : ∀ c ∈ Smid, 1 ≤ g c := hemp'
        have hsum_mid : ∑ c ∈ Smid, g c =
            (Ktop.filter (fun q => q.2 ∈ Smid)).card + (Kbot.filter (fun q => q.2 ∈ Smid)).card := by
          dsimp [g]
          rw [Finset.sum_add_distrib, sum_filter_col, sum_filter_col]
        have hKt_sub : (Ktop.filter (fun q => q.2 ∈ Smid)).card ≤ Ktop.card :=
          Finset.card_filter_le _ _
        have hKb_sub : (Kbot.filter (fun q => q.2 ∈ Smid)).card ≤ Kbot.card :=
          Finset.card_filter_le _ _
        have hsum_le : ∑ c ∈ Smid, g c ≤ Smid.card := by omega
        have hg_eq1 : ∀ c ∈ Smid, g c = 1 := eq_one_of_sum_le_card hg1 hsum_le
        have hsum_eq : ∑ c ∈ Smid, g c = Smid.card := by
          calc ∑ c ∈ Smid, g c = ∑ c ∈ Smid, 1 := Finset.sum_congr rfl hg_eq1
            _ = Smid.card := by simp
        have hKt_all : ∀ q ∈ Ktop, q.2 ∈ Smid := by
          have heq : (Ktop.filter (fun q => q.2 ∈ Smid)).card = Ktop.card := by omega
          have hset := Finset.eq_of_subset_of_card_le
            (Finset.filter_subset (fun q => q.2 ∈ Smid) Ktop) (by omega)
          intro q hq; rw [← hset] at hq; exact (Finset.mem_filter.mp hq).2
        have hKb_all : ∀ q ∈ Kbot, q.2 ∈ Smid := by
          have heq : (Kbot.filter (fun q => q.2 ∈ Smid)).card = Kbot.card := by omega
          have hset := Finset.eq_of_subset_of_card_le
            (Finset.filter_subset (fun q => q.2 ∈ Smid) Kbot) (by omega)
          intro q hq; rw [← hset] at hq; exact (Finset.mem_filter.mp hq).2
        obtain ⟨hKt_bd, hKb_bd, hKt_r, hKb_r, hcuts⟩ := hS
        obtain ⟨r1, hr1_bd, hU1, hL1⟩ := hcuts 1 (by omega) (by omega)
        have h1_in : (1 : ℤ) ∈ Smid := by simp [Smid]; omega
        have hcov1_Kt : ∀ r, covBy (r, 1) Ktop → ∃ q ∈ Ktop, q.2 = 1 ∧ (r = q.1 ∨ r = q.1 + 1) := by
          intro r ⟨q, hq, hsq⟩
          have hqS := Finset.mem_Icc.mp (hKt_all q hq)
          exact ⟨q, hq, by unfold inSq at hsq; omega, hsq.1⟩
        have hcov1_Kb : ∀ r, covBy (r, 1) Kbot → ∃ q ∈ Kbot, q.2 = 1 ∧ (r = q.1 ∨ r = q.1 + 1) := by
          intro r ⟨q, hq, hsq⟩
          have hqS := Finset.mem_Icc.mp (hKb_all q hq)
          exact ⟨q, hq, by unfold inSq at hsq; omega, hsq.1⟩
        have hKb_uniq : ∀ q1 ∈ Kbot, ∀ q2 ∈ Kbot, q1.2 = q2.2 → q1 = q2 := by
          intro q1 h1 q2 h2 heq
          by_contra hne
          have hcS : q1.2 ∈ Smid := hKb_all q1 h1
          have hsub : ({q1, q2} : Finset (ℕ × ℤ)) ⊆ Kbot.filter (fun q => q.2 = q1.2) := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [Finset.mem_filter]
            rcases hz with rfl | rfl
            · exact ⟨h1, rfl⟩
            · exact ⟨h2, heq.symm⟩
          have h2le : 2 ≤ (Kbot.filter (fun q => q.2 = q1.2)).card := by
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair hne] at this
          have := hg_eq1 q1.2 hcS; dsimp [g] at this; omega
        have hKt_uniq : ∀ q1 ∈ Ktop, ∀ q2 ∈ Ktop, q1.2 = q2.2 → q1 = q2 := by
          intro q1 h1 q2 h2 heq
          by_contra hne
          have hcS : q1.2 ∈ Smid := hKt_all q1 h1
          have hsub : ({q1, q2} : Finset (ℕ × ℤ)) ⊆ Ktop.filter (fun q => q.2 = q1.2) := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [Finset.mem_filter]
            rcases hz with rfl | rfl
            · exact ⟨h1, rfl⟩
            · exact ⟨h2, heq.symm⟩
          have h2le : 2 ≤ (Ktop.filter (fun q => q.2 = q1.2)).card := by
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair hne] at this
          have := hg_eq1 q1.2 hcS; dsimp [g] at this; omega
        have hdisj_col : ∀ qt ∈ Ktop, ∀ qb ∈ Kbot, qt.2 ≠ qb.2 := by
          intro qt hqt qb hqb heq
          have hcS : qt.2 ∈ Smid := hKt_all qt hqt
          have h1 : 1 ≤ (Ktop.filter (fun q => q.2 = qt.2)).card :=
            Finset.card_pos.mpr ⟨qt, Finset.mem_filter.mpr ⟨hqt, rfl⟩⟩
          have h2 : 1 ≤ (Kbot.filter (fun q => q.2 = qt.2)).card :=
            Finset.card_pos.mpr ⟨qb, Finset.mem_filter.mpr ⟨hqb, heq.symm⟩⟩
          have := hg_eq1 qt.2 hcS; dsimp [g] at this; omega
        rcases (by omega : r1 = 0 ∨ (1 ≤ r1 ∧ r1 ≤ 2) ∨ r1 = 3) with rfl | ⟨hr1a, hr1b⟩ | rfl
        · rcases hL1 with hbad | hcov
          · omega
          · obtain ⟨q0, hq0, hq0_c, hq0_r⟩ := hcov1_Kb 1 hcov
            have hq0_bd := hKb_bd q0 hq0
            have hq0_1 : q0.1 = 1 := by omega
            have hr3 : Reaches Kbot (fun x => x.1 = 3) q0 :=
              reaches_mono (fun _ hx => hx) (fun _ _ hx => by omega) (hKb_r q0 hq0)
            obtain ⟨a, b, ha, hb, hsab, ha1, hb1⟩ := reaches_first_hit_row hr3 (by omega)
            have hab_c : a.2 ≠ b.2 := fun heq => by
              have := hKb_uniq a ha b hb heq
              rw [this] at ha1; omega
            have haS := Finset.mem_Icc.mp (hKb_all a ha)
            have hbS := Finset.mem_Icc.mp (hKb_all b hb)
            let c0 : ℤ := max a.2 b.2
            have hc0_pair : (a.2 = c0 - 1 ∧ b.2 = c0) ∨ (b.2 = c0 - 1 ∧ a.2 = c0) := by
              unfold Step8 at hsab; dsimp [c0]; omega
            have hc0_bounds : 2 ≤ c0 ∧ c0 ≤ (M : ℤ) - 1 := by dsimp [c0]; omega
            obtain ⟨rc, hrc_bd, hUc, hLc⟩ := hcuts c0 (by omega) (by omega)
            have hrc0 : rc = 0 := by
              rcases hUc with hr0 | ⟨qt, hqt, hsqt⟩
              · exact hr0
              · exfalso
                have hqtc : qt.2 = c0 - 1 ∨ qt.2 = c0 := by unfold inSq at hsqt; omega
                rcases hc0_pair with ⟨hac, hbc⟩ | ⟨hbc, hac⟩
                · rcases hqtc with h1 | h2
                  · exact hdisj_col qt hqt a ha (h1.trans hac.symm)
                  · exact hdisj_col qt hqt b hb (h2.trans hbc.symm)
                · rcases hqtc with h1 | h2
                  · exact hdisj_col qt hqt b hb (h1.trans hbc.symm)
                  · exact hdisj_col qt hqt a ha (h2.trans hac.symm)
            rw [hrc0] at hLc
            rcases hLc with hbad | ⟨qb, hqb, hsqb⟩
            · omega
            · have hqbc : qb.2 = c0 - 1 ∨ qb.2 = c0 := by unfold inSq at hsqb; omega
              have hqbr : qb.1 ≤ 1 := by unfold inSq at hsqb; omega
              rcases hc0_pair with ⟨hac, hbc⟩ | ⟨hbc, hac⟩
              · rcases hqbc with h1 | h2
                · have := hKb_uniq qb hqb a ha (h1.trans hac.symm); rw [this] at hqbr; omega
                · have := hKb_uniq qb hqb b hb (h2.trans hbc.symm); rw [this] at hqbr; omega
              · rcases hqbc with h1 | h2
                · have := hKb_uniq qb hqb b hb (h1.trans hbc.symm); rw [this] at hqbr; omega
                · have := hKb_uniq qb hqb a ha (h2.trans hac.symm); rw [this] at hqbr; omega
        · rcases hU1 with hbad | hcovU
          · omega
          · rcases hL1 with hbad | hcovL
            · omega
            · obtain ⟨qt, hqt, hqtc, _⟩ := hcov1_Kt r1 hcovU
              obtain ⟨qb, hqb, hqbc, _⟩ := hcov1_Kb (r1 + 1) hcovL
              exact hdisj_col qt hqt qb hqb (hqtc.trans hqbc.symm)
        · rcases hU1 with hbad | ⟨qt0, hqt0⟩
          · omega
          · obtain ⟨q0, hq0, hq0_c, hq0_r⟩ := hcov1_Kt 3 ⟨qt0, hqt0⟩
            have hq0_bd := hKt_bd q0 hq0
            have hq0_2 : q0.1 = 2 := by omega
            obtain ⟨a, b, ha, hb, hsab, ha1, hb1⟩ := reaches_first_hit_zero (hKt_r q0 hq0) (by omega)
            have hab_c : a.2 ≠ b.2 := fun heq => by
              have := hKt_uniq a ha b hb heq
              rw [this] at ha1; omega
            have haS := Finset.mem_Icc.mp (hKt_all a ha)
            have hbS := Finset.mem_Icc.mp (hKt_all b hb)
            let c0 : ℤ := max a.2 b.2
            have hc0_pair : (a.2 = c0 - 1 ∧ b.2 = c0) ∨ (b.2 = c0 - 1 ∧ a.2 = c0) := by
              unfold Step8 at hsab; dsimp [c0]; omega
            have hc0_bounds : 2 ≤ c0 ∧ c0 ≤ (M : ℤ) - 1 := by dsimp [c0]; omega
            obtain ⟨rc, hrc_bd, hUc, hLc⟩ := hcuts c0 (by omega) (by omega)
            have hrc3 : rc = 3 := by
              rcases hLc with hr3 | ⟨qb, hqb, hsqb⟩
              · omega
              · exfalso
                have hqbc : qb.2 = c0 - 1 ∨ qb.2 = c0 := by unfold inSq at hsqb; omega
                rcases hc0_pair with ⟨hac, hbc⟩ | ⟨hbc, hac⟩
                · rcases hqbc with h1 | h2
                  · exact hdisj_col a ha qb hqb (hac.trans h1.symm)
                  · exact hdisj_col b hb qb hqb (hbc.trans h2.symm)
                · rcases hqbc with h1 | h2
                  · exact hdisj_col b hb qb hqb (hbc.trans h1.symm)
                  · exact hdisj_col a ha qb hqb (hac.trans h2.symm)
            rw [hrc3] at hUc
            rcases hUc with hbad | ⟨qt, hqt, hsqt⟩
            · omega
            · have hqtc : qt.2 = c0 - 1 ∨ qt.2 = c0 := by unfold inSq at hsqt; omega
              have hqtr : 2 ≤ qt.1 := by unfold inSq at hsqt; omega
              rcases hc0_pair with ⟨hac, hbc⟩ | ⟨hbc, hac⟩
              · rcases hqtc with h1 | h2
                · have := hKt_uniq qt hqt a ha (h1.trans hac.symm); rw [this] at hqtr; omega
                · have := hKt_uniq qt hqt b hb (h2.trans hbc.symm); rw [this] at hqtr; omega
              · rcases hqtc with h1 | h2
                · have := hKt_uniq qt hqt b hb (h1.trans hbc.symm); rw [this] at hqtr; omega
                · have := hKt_uniq qt hqt a ha (h2.trans hac.symm); rw [this] at hqtr; omega

lemma strip_r4 {M : ℕ} {Ktop Kbot : Finset (ℕ × ℤ)}
    (hM : 1 ≤ M) (hS : StripInst 4 M Ktop Kbot) :
    psi 4 M ≤ Ktop.card + Kbot.card := by
  unfold psi
  split_ifs with h1 h2
  · exact strip_r4_ge3 hM hS
  · subst h2; exact strip_r4_m3 hS
  · have := strip_r4_ge_M M hM Ktop Kbot hS; omega

lemma strip_step {R M : ℕ} {Ktop Kbot : Finset (ℕ × ℤ)}
    (hR : 5 ≤ R) (hM : 1 ≤ M)
    (ih : ∀ Kt Kb : Finset (ℕ × ℤ), StripInst (R - 1) M Kt Kb → psi (R - 1) M ≤ Kt.card + Kb.card)
    (hS : StripInst R M Ktop Kbot) :
    psi R M ≤ Ktop.card + Kbot.card := by
  have hpsi : psi R M = psi (R - 1) M + 1 := by unfold psi; split_ifs <;> omega
  obtain ⟨hKt_bd, hKb_bd, hKt_r, hKb_r, hcuts⟩ := hS
  by_cases hKb_ne : Kbot.Nonempty
  · obtain ⟨q0, hq0⟩ := hKb_ne
    obtain ⟨q1, hq1, hq1_row⟩ := reaches_exists_target (hKb_r q0 hq0)
    let Kbot' := Kbot.filter (fun q => q.1 < R - 1)
    let cl : ℕ × ℤ → ℕ × ℤ := fun q => (min q.1 (R - 3), q.2)
    let Ktop' := Ktop.image cl
    have hKb_lt : Kbot'.card < Kbot.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have : q1 ∈ Kbot' := by rw [heq]; exact hq1
      rw [Finset.mem_filter] at this; omega
    have hKt_le : Ktop'.card ≤ Ktop.card := Finset.card_image_le
    have hinst' : StripInst (R - 1) M Ktop' Kbot' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        dsimp [cl]; omega
      · intro q hq
        obtain ⟨hqK, hqlt⟩ := Finset.mem_filter.mp hq
        have := hKb_bd q hqK; omega
      · intro q hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        exact reaches_image cl (fun u v _ _ hs => by unfold Step8 cl at *; omega)
          (fun u _ hu => by dsimp [cl]; omega) (hKt_r x hx)
      · intro q hq
        obtain ⟨hqK, hqlt⟩ := Finset.mem_filter.mp hq
        have hrB : Reaches Kbot (fun x => x.1 = R - 1) q :=
          reaches_mono (fun _ hx => hx) (fun _ _ hx => by omega) (hKb_r q hqK)
        exact reaches_mono (fun _ hx => hx) (fun _ _ hx => by omega)
          (reaches_stop_before_top hrB hqlt)
      · intro c hc1 hcM
        obtain ⟨r, hrR, hU, hL⟩ := hcuts c hc1 hcM
        refine ⟨min r (R - 2), by omega, ?_, ?_⟩
        · rcases hU with rfl | ⟨qt, hqt, hsqt⟩
          · left; simp
          · right
            have hqt_bd := hKt_bd qt hqt
            refine ⟨cl qt, Finset.mem_image_of_mem cl hqt, ?_⟩
            unfold inSq cl at *; omega
        · by_cases hr2 : r < R - 2
          · right
            rcases hL with hbad | ⟨qb, hqb, hsqb⟩
            · omega
            · have hqb_lt : qb.1 < R - 1 := by unfold inSq at hsqb; omega
              refine ⟨qb, Finset.mem_filter.mpr ⟨hqb, hqb_lt⟩, ?_⟩
              unfold inSq at *; omega
          · left; omega
    have hih := ih Ktop' Kbot' hinst'
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hKb_ne
    subst hKb_ne
    obtain ⟨r1, hr1R, hU1, hL1⟩ := hcuts 1 (by omega) (by omega)
    have hr1_eq : r1 + 1 = R := by
      rcases hL1 with h | ⟨q, hq, _⟩
      · exact h
      · simp at hq
    obtain ⟨qt0, hqt0, _⟩ : covBy (r1, 1) Ktop := by
      rcases hU1 with h0 | hc
      · omega
      · exact hc
    obtain ⟨q1, hq1, hq1_row⟩ := reaches_exists_target (hKt_r qt0 hqt0)
    let Kt_pos := Ktop.filter (fun q => 1 ≤ q.1)
    let shU : ℕ × ℤ → ℕ × ℤ := fun q => (q.1 - 1, q.2)
    let Ktop' := Kt_pos.image shU
    have hKt_lt : Ktop'.card < Ktop.card := by
      calc Ktop'.card ≤ Kt_pos.card := Finset.card_image_le
        _ < Ktop.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          have : q1 ∈ Kt_pos := by rw [heq]; exact hq1
          rw [Finset.mem_filter] at this; omega
    have hinst' : StripInst (R - 1) M Ktop' ∅ := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        have := hKt_bd x (Finset.mem_filter.mp hx).1
        dsimp [shU]; omega
      · intro q hq; simp at hq
      · intro q hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hxK, hx1⟩ := Finset.mem_filter.mp hx
        have hr1 := reaches_stop_before_zero (hKt_r x hxK) hx1
        exact reaches_image shU
          (fun u v hu hv hs => by
            have := (Finset.mem_filter.mp hu).2
            have := (Finset.mem_filter.mp hv).2
            unfold Step8 shU at *; omega)
          (fun u _ hu => by dsimp [shU]; omega) hr1
      · intro q hq; simp at hq
      · intro c hc1 hcM
        obtain ⟨r, hrR, hU, hL⟩ := hcuts c hc1 hcM
        have hr_eq : r + 1 = R := by
          rcases hL with h | ⟨q, hq, _⟩
          · exact h
          · simp at hq
        rcases hU with h0 | ⟨qt, hqt, hsqt⟩
        · omega
        · have hqt_bd := hKt_bd qt hqt
          have hqt_ge1 : 1 ≤ qt.1 := by unfold inSq at hsqt; omega
          refine ⟨R - 2, by omega, Or.inr ⟨shU qt,
            Finset.mem_image_of_mem shU (Finset.mem_filter.mpr ⟨hqt, hqt_ge1⟩), ?_⟩, Or.inl (by omega)⟩
          unfold inSq shU at *; omega
    have hih := ih Ktop' ∅ hinst'
    simp at hih; omega

theorem strip_lemma : ∀ R : ℕ, 4 ≤ R → ∀ M : ℕ, 1 ≤ M → ∀ Ktop Kbot : Finset (ℕ × ℤ),
    StripInst R M Ktop Kbot → psi R M ≤ Ktop.card + Kbot.card := by
  intro R hR
  induction R, hR using Nat.le_induction with
  | base =>
    intro M hM Ktop Kbot hS
    exact strip_r4 hM hS
  | succ k hk ih =>
    intro M hM Ktop Kbot hS
    exact strip_step (by omega) hM (fun Kt Kb h => ih M hM Kt Kb h) hS

lemma reaches_self_filter {K : Finset (ℕ × ℤ)} {P : ℕ × ℤ → Prop}
    [DecidablePred (fun x => Reaches K P x)] {q : ℕ × ℤ}
    (h : Reaches K P q) :
    Reaches (K.filter (fun x => Reaches K P x)) P q := by
  induction h with
  | @base x hx hp =>
    exact Reaches.base (Finset.mem_filter.mpr ⟨hx, Reaches.base hx hp⟩) hp
  | @step x y hx hs hr ih =>
    exact Reaches.step (Finset.mem_filter.mpr ⟨hx, Reaches.step hx hs hr⟩) hs ih

lemma reaches_other_filter {K : Finset (ℕ × ℤ)} {P Q : ℕ × ℤ → Prop}
    [DecidablePred (fun x => Reaches K P x)] {q : ℕ × ℤ}
    (h : Reaches K (fun x => P x ∨ Q x) q) (hn : ¬ Reaches K P q) :
    Reaches (K.filter (fun x => ¬ Reaches K P x)) Q q := by
  induction h with
  | @base x hx hpq =>
    rcases hpq with hp | hq_ok
    · exact False.elim (hn (Reaches.base hx hp))
    · exact Reaches.base (Finset.mem_filter.mpr ⟨hx, hn⟩) hq_ok
  | @step x y hx hs hr ih =>
    have hny : ¬ Reaches K P y := fun hry => hn (Reaches.step hx hs hry)
    exact Reaches.step (Finset.mem_filter.mpr ⟨hx, hn⟩) hs (ih hny)

def CutOnlyInst (n : ℕ) (KU KL : Finset (ℕ × ℤ)) : Prop :=
  (∀ q ∈ KU, q.1 + 2 ≤ n ∧ 1 ≤ q.2 ∧ q.2 ≤ (n : ℤ) - 1) ∧
  (∀ q ∈ KL, 1 ≤ q.1 ∧ q.1 + 1 ≤ n ∧ 0 ≤ q.2 ∧ q.2 ≤ (n : ℤ) - 2) ∧
  (∀ q ∈ KU, Reaches KU (fun x => x.1 = 0 ∨ x.2 = (n : ℤ) - 1) q) ∧
  (∀ q ∈ KL, Reaches KL (fun x => x.2 = 0 ∨ x.1 + 1 = n) q) ∧
  (∀ c : ℤ, 1 ≤ c → c ≤ (n : ℤ) - 1 →
    ∃ r : ℕ, r + 1 ≤ n ∧ (r = 0 ∨ covBy (r, c) KU) ∧ (r + 1 = n ∨ covBy (r + 1, c) KL)) ∧
  (∀ r : ℕ, 1 ≤ r → r + 1 ≤ n →
    ∃ c : ℤ, 0 ≤ c ∧ c + 1 ≤ (n : ℤ) ∧
      (c + 1 = (n : ℤ) ∨ covBy (r, c + 1) KU) ∧ (c = 0 ∨ covBy (r, c) KL))

theorem cut_only_theorem {n : ℕ} (hn : 4 ≤ n) {KU KL : Finset (ℕ × ℤ)}
    (hC : CutOnlyInst n KU KL) :
    (if n = 4 then 4 else 2 * n - 5) ≤ KU.card + KL.card := by
  classical
  obtain ⟨hKU_bd, hKL_bd, hKU_r, hKL_r, hcol_cuts, hrow_cuts⟩ := hC
  let Ktop := KU.filter (fun q => Reaches KU (fun x => x.1 = 0) q)
  let Kright := KU.filter (fun q => ¬ Reaches KU (fun x => x.1 = 0) q)
  let Kbot := KL.filter (fun q => Reaches KL (fun x => x.1 + 1 = n) q)
  let Kleft := KL.filter (fun q => ¬ Reaches KL (fun x => x.1 + 1 = n) q)
  have hKU_card : Ktop.card + Kright.card = KU.card :=
    Finset.card_filter_add_card_filter_not _
  have hKL_card : Kbot.card + Kleft.card = KL.card :=
    Finset.card_filter_add_card_filter_not _
  have hKt_reach : ∀ q ∈ Ktop, Reaches Ktop (fun x => x.1 = 0) q := by
    intro q hq; exact reaches_self_filter (Finset.mem_filter.mp hq).2
  have hKr_reach : ∀ q ∈ Kright, Reaches Kright (fun x => x.2 = (n : ℤ) - 1) q := by
    intro q hq
    obtain ⟨hqU, hnq⟩ := Finset.mem_filter.mp hq
    exact reaches_other_filter (hKU_r q hqU) hnq
  have hKb_reach : ∀ q ∈ Kbot, Reaches Kbot (fun x => x.1 + 1 = n) q := by
    intro q hq; exact reaches_self_filter (Finset.mem_filter.mp hq).2
  have hKl_reach : ∀ q ∈ Kleft, Reaches Kleft (fun x => x.2 = 0) q := by
    intro q hq
    obtain ⟨hqL, hnq⟩ := Finset.mem_filter.mp hq
    have hswap : Reaches KL (fun x => (x.1 + 1 = n) ∨ x.2 = 0) q :=
      reaches_mono (fun _ hx => hx) (fun _ _ h => h.symm) (hKL_r q hqL)
    exact reaches_other_filter hswap hnq
  -- Reach parameters a, b, t, d
  have hex_a : ∃ a : ℕ, a ≤ Kleft.card ∧ (∀ v, covBy v Kleft → v.2 ≤ (a : ℤ)) := by
    by_cases hne : Kleft.Nonempty
    · let m := (Kleft.image Prod.snd).max' (hne.image _)
      obtain ⟨qm, hqm, hqm_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (Kleft.image Prod.snd) (hne.image _))
      change qm.2 = m at hqm_eq
      have hqm_bd := hKL_bd qm (Finset.mem_filter.mp hqm).1
      refine ⟨(m + 1).toNat, ?_, ?_⟩
      · have hivt := reaches_col_ivt_down (hKl_reach qm hqm)
        have hc := card_ge_of_col_range (by omega : (0 : ℤ) ≤ qm.2) hivt
        omega
      · intro v ⟨q, hq, hsq⟩
        have hle : q.2 ≤ m := Finset.le_max' (Kleft.image Prod.snd) q.2 (Finset.mem_image_of_mem Prod.snd hq)
        have hm0 : 0 ≤ m := by omega
        unfold inSq at hsq; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, by simp [hne], fun v ⟨q, hq, _⟩ => by simp [hne] at hq⟩
  have hex_b : ∃ b : ℕ, b ≤ Kright.card ∧ (∀ v, covBy v Kright → (n : ℤ) - b ≤ v.2) := by
    by_cases hne : Kright.Nonempty
    · let m := (Kright.image Prod.snd).min' (hne.image _)
      obtain ⟨qm, hqm, hqm_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (Kright.image Prod.snd) (hne.image _))
      change qm.2 = m at hqm_eq
      have hqm_bd := hKU_bd qm (Finset.mem_filter.mp hqm).1
      refine ⟨((n : ℤ) - m).toNat, ?_, ?_⟩
      · have hivt := reaches_col_ivt_up (hKr_reach qm hqm)
        have hc := card_ge_of_col_range (by omega : qm.2 ≤ (n : ℤ) - 1) hivt
        omega
      · intro v ⟨q, hq, hsq⟩
        have hge : m ≤ q.2 := Finset.min'_le (Kright.image Prod.snd) q.2 (Finset.mem_image_of_mem Prod.snd hq)
        have hmn : m ≤ (n : ℤ) := by omega
        unfold inSq at hsq; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, by simp [hne], fun v ⟨q, hq, _⟩ => by simp [hne] at hq⟩
  have hex_t : ∃ t : ℕ, t ≤ Ktop.card ∧ (∀ v, covBy v Ktop → v.1 ≤ t) := by
    by_cases hne : Ktop.Nonempty
    · let m := (Ktop.image Prod.fst).max' (hne.image _)
      obtain ⟨qm, hqm, hqm_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (Ktop.image Prod.fst) (hne.image _))
      change qm.1 = m at hqm_eq
      refine ⟨m + 1, ?_, ?_⟩
      · have hivt := reaches_row_ivt_down (hKt_reach qm hqm)
        have hc := card_ge_of_row_range (by omega : 0 ≤ qm.1) hivt
        omega
      · intro v ⟨q, hq, hsq⟩
        have hle : q.1 ≤ m := Finset.le_max' (Ktop.image Prod.fst) q.1 (Finset.mem_image_of_mem Prod.fst hq)
        unfold inSq at hsq; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, by simp [hne], fun v ⟨q, hq, _⟩ => by simp [hne] at hq⟩
  have hex_d : ∃ d : ℕ, d ≤ Kbot.card ∧ (∀ v, covBy v Kbot → n - d ≤ v.1) := by
    by_cases hne : Kbot.Nonempty
    · let m := (Kbot.image Prod.fst).min' (hne.image _)
      obtain ⟨qm, hqm, hqm_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (Kbot.image Prod.fst) (hne.image _))
      change qm.1 = m at hqm_eq
      have hqm_bd := hKL_bd qm (Finset.mem_filter.mp hqm).1
      refine ⟨n - m, ?_, ?_⟩
      · have hr_eq : Reaches Kbot (fun x => x.1 = n - 1) qm :=
          reaches_mono (fun _ hx => hx) (fun _ _ h => by omega) (hKb_reach qm hqm)
        have hivt := reaches_row_ivt_up hr_eq
        have hc := card_ge_of_row_range (by omega : qm.1 ≤ n - 1) hivt
        omega
      · intro v ⟨q, hq, hsq⟩
        have hge : m ≤ q.1 := Finset.min'_le (Kbot.image Prod.fst) q.1 (Finset.mem_image_of_mem Prod.fst hq)
        unfold inSq at hsq; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, by simp [hne], fun v ⟨q, hq, _⟩ => by simp [hne] at hq⟩
  obtain ⟨a, ha_card, ha_cov⟩ := hex_a
  obtain ⟨b, hb_card, hb_cov⟩ := hex_b
  obtain ⟨t, ht_card, ht_cov⟩ := hex_t
  obtain ⟨d, hd_card, hd_cov⟩ := hex_d
  by_cases hab : a + b ≤ n - 2
  · -- Apply Strip Lemma vertically on M = n - 1 - (a + b)
    let M := n - 1 - (a + b)
    let sh : ℕ × ℤ → ℕ × ℤ := fun q => (q.1, q.2 - (a : ℤ))
    have hsh_inj : Function.Injective sh := by
      intro x y hxy; simp [sh] at hxy; ext <;> omega
    let Kt' := Ktop.image sh
    let Kb' := Kbot.image sh
    have hinst : StripInst n M Kt' Kb' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        exact (hKU_bd x (Finset.mem_filter.mp hx).1).1
      · intro q hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        have := hKL_bd x (Finset.mem_filter.mp hx).1
        exact ⟨this.1, this.2.1⟩
      · intro q hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        exact reaches_image sh (fun u v _ _ hs => by unfold Step8 sh at *; omega)
          (fun _ _ h => h) (hKt_reach x hx)
      · intro q hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        exact reaches_image sh (fun u v _ _ hs => by unfold Step8 sh at *; omega)
          (fun _ _ h => h) (hKb_reach x hx)
      · intro j hj1 hjM
        obtain ⟨r, hrn, hU, hL⟩ := hcol_cuts ((a : ℤ) + j) (by omega) (by omega)
        refine ⟨r, hrn, ?_, ?_⟩
        · rcases hU with rfl | ⟨q, hq, hsq⟩
          · left; rfl
          · right
            by_cases hqT : Reaches KU (fun x => x.1 = 0) q
            · refine ⟨sh q, Finset.mem_image_of_mem sh (Finset.mem_filter.mpr ⟨hq, hqT⟩), ?_⟩
              unfold inSq sh at *; omega
            · exfalso
              have := hb_cov (r, (a : ℤ) + j) ⟨q, Finset.mem_filter.mpr ⟨hq, hqT⟩, hsq⟩
              omega
        · rcases hL with hr_end | ⟨q, hq, hsq⟩
          · left; exact hr_end
          · right
            by_cases hqB : Reaches KL (fun x => x.1 + 1 = n) q
            · refine ⟨sh q, Finset.mem_image_of_mem sh (Finset.mem_filter.mpr ⟨hq, hqB⟩), ?_⟩
              unfold inSq sh at *; omega
            · exfalso
              have := ha_cov (r + 1, (a : ℤ) + j) ⟨q, Finset.mem_filter.mpr ⟨hq, hqB⟩, hsq⟩
              omega
    have hst := strip_lemma n hn M (by omega) Kt' Kb' hinst
    rw [Finset.card_image_of_injective _ hsh_inj, Finset.card_image_of_injective _ hsh_inj] at hst
    unfold psi at hst
    split_ifs at hst ⊢ <;> omega
  · by_cases htd : t + d ≤ n - 2
    · -- Apply Strip Lemma horizontally via coordinate swap sw (r, c) = (c.toNat, r - t)
      let M := n - 1 - (t + d)
      let sw : ℕ × ℤ → ℕ × ℤ := fun q => (q.2.toNat, (q.1 : ℤ) - (t : ℤ))
      have hsw_inj_L : Set.InjOn sw Kleft := by
        intro x hx y hy hxy
        have hx0 := (hKL_bd x (Finset.mem_filter.mp hx).1).2.2.1
        have hy0 := (hKL_bd y (Finset.mem_filter.mp hy).1).2.2.1
        simp [sw] at hxy; ext <;> omega
      have hsw_inj_R : Set.InjOn sw Kright := by
        intro x hx y hy hxy
        have hx0 := (hKU_bd x (Finset.mem_filter.mp hx).1).2.1
        have hy0 := (hKU_bd y (Finset.mem_filter.mp hy).1).2.1
        simp [sw] at hxy; ext <;> omega
      let Kt' := Kleft.image sw
      let Kb' := Kright.image sw
      have hinst : StripInst n M Kt' Kb' := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro q hq
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
          have := hKL_bd x (Finset.mem_filter.mp hx).1
          dsimp [sw]; omega
        · intro q hq
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
          have := hKU_bd x (Finset.mem_filter.mp hx).1
          dsimp [sw]; omega
        · intro q hq
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
          refine reaches_image sw (fun u v hu hv hs => ?_) (fun u hu h => ?_) (hKl_reach x hx)
          · have := (hKL_bd u (Finset.mem_filter.mp hu).1).2.2.1
            have := (hKL_bd v (Finset.mem_filter.mp hv).1).2.2.1
            unfold Step8 sw at *; omega
          · have := (hKL_bd u (Finset.mem_filter.mp hu).1).2.2.1
            dsimp [sw]; omega
        · intro q hq
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
          refine reaches_image sw (fun u v hu hv hs => ?_) (fun u hu h => ?_) (hKr_reach x hx)
          · have := (hKU_bd u (Finset.mem_filter.mp hu).1).2.1
            have := (hKU_bd v (Finset.mem_filter.mp hv).1).2.1
            unfold Step8 sw at *; omega
          · have := (hKU_bd u (Finset.mem_filter.mp hu).1).2.1
            dsimp [sw]; omega
        · intro j hj1 hjM
          let r0 : ℕ := t + j.toNat
          obtain ⟨c, hc0, hcn, hU, hL⟩ := hrow_cuts r0 (by omega) (by omega)
          refine ⟨c.toNat, by omega, ?_, ?_⟩
          · rcases hL with hc_zero | ⟨q, hq, hsq⟩
            · left; omega
            · right
              by_cases hqB : Reaches KL (fun x => x.1 + 1 = n) q
              · exfalso
                have := hd_cov (r0, c) ⟨q, Finset.mem_filter.mpr ⟨hq, hqB⟩, hsq⟩
                omega
              · have hqbd := hKL_bd q hq
                refine ⟨sw q, Finset.mem_image_of_mem sw (Finset.mem_filter.mpr ⟨hq, hqB⟩), ?_⟩
                unfold inSq sw at *; omega
          · rcases hU with hc_end | ⟨q, hq, hsq⟩
            · left; omega
            · right
              by_cases hqT : Reaches KU (fun x => x.1 = 0) q
              · exfalso
                have := ht_cov (r0, c + 1) ⟨q, Finset.mem_filter.mpr ⟨hq, hqT⟩, hsq⟩
                omega
              · have hqbd := hKU_bd q hq
                refine ⟨sw q, Finset.mem_image_of_mem sw (Finset.mem_filter.mpr ⟨hq, hqT⟩), ?_⟩
                unfold inSq sw at *; omega
      have hst := strip_lemma n hn M (by omega) Kt' Kb' hinst
      rw [Finset.card_image_of_injOn hsw_inj_L, Finset.card_image_of_injOn hsw_inj_R] at hst
      unfold psi at hst
      split_ifs at hst ⊢ <;> omega
    · split_ifs <;> omega


end Mo499752Part1

namespace Mo499752Part2

open OMA.S_mo_499752 Mo499752Part1

lemma grid_adj {n : ℕ} {x y : Fin n × Fin n} :
    (grid n).Adj x y ↔
      ((x.1.1 + 1 = y.1.1 ∨ y.1.1 + 1 = x.1.1) ∧ x.2 = y.2) ∨
      ((x.2.1 + 1 = y.2.1 ∨ y.2.1 + 1 = x.2.1) ∧ x.1 = y.1) := by
  simp only [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]

def liftWalk {n : ℕ} {R : (Fin n × Fin n) → (Fin n × Fin n) → Prop}
    (hR : ∀ u v, R u v → (grid n).Adj u v) :
    {u v : Fin n × Fin n} → (SimpleGraph.fromRel R).Walk u v → (grid n).Walk u v
  | _, _, .nil => .nil
  | a, _, .cons h rest =>
    have hadj : (grid n).Adj a _ := by
      rcases h with ⟨_, h1 | h2⟩
      · exact hR _ _ h1
      · exact (hR _ _ h2).symm
    .cons hadj (liftWalk hR rest)

lemma liftWalk_support {n : ℕ} {R : (Fin n × Fin n) → (Fin n × Fin n) → Prop}
    (hR : ∀ u v, R u v → (grid n).Adj u v)
    {u v : Fin n × Fin n} (w : (SimpleGraph.fromRel R).Walk u v) :
    (liftWalk hR w).support = w.support := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [liftWalk, ih]

lemma liftWalk_edges {n : ℕ} {R : (Fin n × Fin n) → (Fin n × Fin n) → Prop}
    (hR : ∀ u v, R u v → (grid n).Adj u v)
    {u v : Fin n × Fin n} (w : (SimpleGraph.fromRel R).Walk u v) :
    (liftWalk hR w).edges = w.edges := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [liftWalk, ih]

abbrev subGraphAvoid (n : ℕ) (S : Finset (Fin n × Fin n)) (e0 : Sym2 (Fin n × Fin n)) :
    SimpleGraph (Fin n × Fin n) :=
  SimpleGraph.fromRel (fun x y => (grid n).Adj x y ∧ x ∉ S ∧ y ∉ S ∧ s(x, y) ≠ e0)

lemma subGraphAvoid_adj {n : ℕ} {S : Finset (Fin n × Fin n)} {e0 : Sym2 (Fin n × Fin n)}
    {x y : Fin n × Fin n} :
    (subGraphAvoid n S e0).Adj x y ↔
      (grid n).Adj x y ∧ x ∉ S ∧ y ∉ S ∧ s(x, y) ≠ e0 := by
  simp only [subGraphAvoid, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨h1, h2, h3, h4⟩
    · exact ⟨h1.symm, h3, h2, by rw [Sym2.eq_swap]; exact h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1.ne, Or.inl ⟨h1, h2, h3, h4⟩⟩

lemma reachable_not_mem_S {n : ℕ} {S : Finset (Fin n × Fin n)} {e0 : Sym2 (Fin n × Fin n)}
    {s z : Fin n × Fin n} (hs : s ∉ S)
    (hr : (subGraphAvoid n S e0).Reachable s z) : z ∉ S := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact hs
  | cons h _ ih => exact ih (subGraphAvoid_adj.mp h).2.2.1

lemma edge_is_bridge {n : ℕ} {S : Finset (Fin n × Fin n)} {s t : Fin n × Fin n}
    (hs : s ∉ S) {p : (grid n).Walk s t}
    (hp_uniq : ∀ q : (grid n).Walk s t, q.IsPath ∧ (∀ v ∈ q.support, v ∉ S) → q = p)
    {e0 : Sym2 (Fin n × Fin n)} (he0 : e0 ∈ p.edges) :
    ¬ (subGraphAvoid n S e0).Reachable s t := by
  rintro ⟨w⟩
  let wp := w.toPath
  have hR : ∀ u v, ((grid n).Adj u v ∧ u ∉ S ∧ v ∉ S ∧ s(u, v) ≠ e0) → (grid n).Adj u v :=
    fun _ _ h => h.1
  let q := liftWalk hR wp.1
  have hq_path : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    dsimp [q]; rw [liftWalk_support]
    exact wp.2.support_nodup
  have hq_disj : ∀ v ∈ q.support, v ∉ S := by
    dsimp [q]; rw [liftWalk_support]
    have haux : ∀ {a b : Fin n × Fin n} (w0 : (subGraphAvoid n S e0).Walk a b),
        a ∉ S → ∀ v ∈ w0.support, v ∉ S := by
      intro a b w0 ha
      induction w0 with
      | nil => simp [ha]
      | cons h rest ih =>
        have hadj := subGraphAvoid_adj.mp h
        intro v hv
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact ha
        · exact ih hadj.2.2.1 v hv'
    exact haux wp.1 hs
  have hqp : q = p := hp_uniq q ⟨hq_path, hq_disj⟩
  have he0_not : e0 ∉ wp.1.edges := by
    have haux : ∀ {a b : Fin n × Fin n} (w0 : (subGraphAvoid n S e0).Walk a b),
        e0 ∉ w0.edges := by
      intro a b w0
      induction w0 with
      | nil => simp
      | cons h rest ih =>
        have hadj := subGraphAvoid_adj.mp h
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
        exact ⟨hadj.2.2.2.symm, ih⟩
    exact haux wp.1
  rw [← hqp] at he0
  dsimp [q] at he0
  rw [liftWalk_edges] at he0
  exact he0_not he0

lemma walk_split_at_edge {n : ℕ} {S : Finset (Fin n × Fin n)} {x y : Fin n × Fin n}
    {a b : Fin n × Fin n} (w : (grid n).Walk a b)
    (hnd : w.edges.Nodup) (hdisj : ∀ v ∈ w.support, v ∉ S) (hmem : s(x, y) ∈ w.edges) :
    ((subGraphAvoid n S s(x, y)).Reachable a x ∧ (subGraphAvoid n S s(x, y)).Reachable y b) ∨
    ((subGraphAvoid n S s(x, y)).Reachable a y ∧ (subGraphAvoid n S s(x, y)).Reachable x b) := by
  have h_no_e0 : ∀ {u v : Fin n × Fin n} (w0 : (grid n).Walk u v),
      (∀ z ∈ w0.support, z ∉ S) → s(x, y) ∉ w0.edges →
      (subGraphAvoid n S s(x, y)).Reachable u v := by
    intro u v w0 hz hn
    induction w0 with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u1 u2 _ hadj rest ih0 =>
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hn
      have hu1 : u1 ∉ S := hz u1 (by simp)
      have hu2 : u2 ∉ S := hz u2 (by simp)
      have hstep : (subGraphAvoid n S s(x, y)).Adj u1 u2 :=
        subGraphAvoid_adj.mpr ⟨hadj, hu1, hu2, Ne.symm hn.1⟩
      exact (SimpleGraph.Adj.reachable hstep).trans
        (ih0 (fun z hzm => hz z (SimpleGraph.Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hzm)) hn.2)
  induction w with
  | nil => simp at hmem
  | @cons u1 u2 u3 hadj rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd hmem
    have hdisj_rest : ∀ v ∈ rest.support, v ∉ S :=
      fun z hz => hdisj z (SimpleGraph.Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hz)
    rcases hmem with heq | hmem_rest
    · have hrt : (subGraphAvoid n S s(x, y)).Reachable u2 u3 :=
        h_no_e0 rest hdisj_rest (heq.symm ▸ hnd.1)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hrt⟩
      · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hrt⟩
    · have hne_step : s(u1, u2) ≠ s(x, y) := fun h => by
        rw [h] at hnd; exact hnd.1 hmem_rest
      have hu1 : u1 ∉ S := hdisj u1 (by simp)
      have hu2 : u2 ∉ S := hdisj u2 (by simp)
      have hstep : (subGraphAvoid n S s(x, y)).Reachable u1 u2 :=
        SimpleGraph.Adj.reachable (subGraphAvoid_adj.mpr ⟨hadj, hu1, hu2, hne_step⟩)
      rcases ih hnd.2 hdisj_rest hmem_rest with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hstep.trans h1, h2⟩
      · exact Or.inr ⟨hstep.trans h1, h2⟩

lemma bridge_endpoints_split {n : ℕ} {S : Finset (Fin n × Fin n)} {s t : Fin n × Fin n}
    (hs : s ∉ S) {p : (grid n).Walk s t}
    (hp_path : p.IsPath) (hp_disj : ∀ v ∈ p.support, v ∉ S)
    (hp_uniq : ∀ q : (grid n).Walk s t, q.IsPath ∧ (∀ v ∈ q.support, v ∉ S) → q = p)
    {x y : Fin n × Fin n} (he0 : s(x, y) ∈ p.edges) :
    ((subGraphAvoid n S s(x, y)).Reachable s x ∧ ¬ (subGraphAvoid n S s(x, y)).Reachable s y) ∨
    ((subGraphAvoid n S s(x, y)).Reachable s y ∧ ¬ (subGraphAvoid n S s(x, y)).Reachable s x) := by
  have hbr := edge_is_bridge hs hp_uniq he0
  rcases walk_split_at_edge p hp_path.edges_nodup hp_disj he0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, fun hy => hbr (hy.trans h2)⟩
  · exact Or.inr ⟨h1, fun hx => hbr (hx.trans h2)⟩

-- Winding parity function chi
def stepCross {n : ℕ} (u v : Fin n × Fin n) (r c : ℕ) : Bool :=
  decide (u.1.1 < r ∧ u.1 = v.1 ∧ ((u.2.1 + 1 = c ∧ v.2.1 = c) ∨ (v.2.1 + 1 = c ∧ u.2.1 = c)))

def walkCross {n : ℕ} : {a b : Fin n × Fin n} → (grid n).Walk a b → ℕ → ℕ → Bool
  | _, _, .nil, _, _ => false
  | u, _, @SimpleGraph.Walk.cons _ _ _ v _ _ rest, r, c =>
    bne (stepCross u v r c) (walkCross rest r c)

def stepHoriz {n : ℕ} (u v : Fin n × Fin n) (r c : ℕ) : Bool :=
  decide (u.1.1 = r ∧ v.1.1 = r ∧ ((u.2.1 + 1 = c ∧ v.2.1 = c) ∨ (v.2.1 + 1 = c ∧ u.2.1 = c)))

def walkHoriz {n : ℕ} : {a b : Fin n × Fin n} → (grid n).Walk a b → ℕ → ℕ → Bool
  | _, _, .nil, _, _ => false
  | u, _, @SimpleGraph.Walk.cons _ _ _ v _ _ rest, r, c =>
    bne (stepHoriz u v r c) (walkHoriz rest r c)

def stepVert {n : ℕ} (u v : Fin n × Fin n) (r c : ℕ) : Bool :=
  decide (u.2.1 = c ∧ v.2.1 = c ∧ ((u.1.1 + 1 = r ∧ v.1.1 = r) ∨ (v.1.1 + 1 = r ∧ u.1.1 = r)))

def walkVert {n : ℕ} : {a b : Fin n × Fin n} → (grid n).Walk a b → ℕ → ℕ → Bool
  | _, _, .nil, _, _ => false
  | u, _, @SimpleGraph.Walk.cons _ _ _ v _ _ rest, r, c =>
    bne (stepVert u v r c) (walkVert rest r c)

lemma walkCross_zero_row {n : ℕ} {a b : Fin n × Fin n} (w : (grid n).Walk a b) (c : ℕ) :
    walkCross w 0 c = false := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [walkCross, stepCross, ih]

lemma walkCross_zero_col {n : ℕ} {a b : Fin n × Fin n} (w : (grid n).Walk a b) (r : ℕ) :
    walkCross w r 0 = false := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [walkCross, stepCross, ih]

lemma walkCross_n_col {n : ℕ} {a b : Fin n × Fin n} (w : (grid n).Walk a b) (r : ℕ) :
    walkCross w r n = false := by
  induction w with
  | nil => rfl
  | @cons u v _ _ _ ih =>
    have hv : v.2.1 < n := v.2.2
    have hu : u.2.1 < n := u.2.2
    have hsc : stepCross u v r n = false := by
      unfold stepCross; rw [decide_eq_false_iff_not]; omega
    simp [walkCross, hsc, ih]

lemma stepCross_n_row {n : ℕ} {u v : Fin n × Fin n} (hadj : (grid n).Adj u v) (c : ℕ) :
    stepCross u v n c = bne (decide (c ≤ u.2.1)) (decide (c ≤ v.2.1)) := by
  have hu1 : u.1.1 < n := u.1.2
  have padj := grid_adj.mp hadj
  unfold stepCross
  rcases padj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hne : u.1 ≠ v.1 := fun h => by have := congr_arg Fin.val h; omega
    simp [hne, h2]
  · rw [h2]
    by_cases hcu : c ≤ u.2.1 <;> by_cases hcv : c ≤ v.2.1 <;> simp [hcu, hcv] <;> omega

lemma walkCross_n_row {n : ℕ} {a b : Fin n × Fin n} (w : (grid n).Walk a b) (c : ℕ) :
    walkCross w n c = bne (decide (c ≤ a.2.1)) (decide (c ≤ b.2.1)) := by
  induction w with
  | nil => simp [walkCross]
  | @cons u v u3 hadj rest ih =>
    simp only [walkCross, stepCross_n_row hadj c, ih]
    generalize decide (c ≤ u.2.1) = b1
    generalize decide (c ≤ v.2.1) = b2
    generalize decide (c ≤ u3.2.1) = b3
    cases b1 <;> cases b2 <;> cases b3 <;> rfl

lemma stepCross_diff_row {n : ℕ} (u v : Fin n × Fin n) (r c : ℕ) :
    bne (stepCross u v r c) (stepCross u v (r + 1) c) = stepHoriz u v r c := by
  unfold stepCross stepHoriz
  by_cases h1 : u.1 = v.1
  · rw [h1]
    by_cases hc : (u.2.1 + 1 = c ∧ v.2.1 = c) ∨ (v.2.1 + 1 = c ∧ u.2.1 = c)
    · simp only [hc, and_true]
      by_cases hr1 : v.1.1 < r <;> by_cases hr2 : v.1.1 = r <;>
        by_cases hr3 : v.1.1 < r + 1 <;> simp [hr1, hr2, hr3] <;> omega
    · simp [hc]
  · have h1' : u.1.1 ≠ v.1.1 := fun h => h1 (Fin.ext h)
    have f1 : decide (u.1.1 < r ∧ u.1 = v.1 ∧ ((u.2.1 + 1 = c ∧ v.2.1 = c) ∨ (v.2.1 + 1 = c ∧ u.2.1 = c))) = false := by
      simp [h1]
    have f2 : decide (u.1.1 < r + 1 ∧ u.1 = v.1 ∧ ((u.2.1 + 1 = c ∧ v.2.1 = c) ∨ (v.2.1 + 1 = c ∧ u.2.1 = c))) = false := by
      simp [h1]
    have f3 : decide (u.1.1 = r ∧ v.1.1 = r ∧ ((u.2.1 + 1 = c ∧ v.2.1 = c) ∨ (v.2.1 + 1 = c ∧ u.2.1 = c))) = false := by
      rw [decide_eq_false_iff_not]; omega
    rw [f1, f2, f3]; rfl

lemma walkCross_diff_row {n : ℕ} {a b : Fin n × Fin n} (w : (grid n).Walk a b) (r c : ℕ) :
    bne (walkCross w r c) (walkCross w (r + 1) c) = walkHoriz w r c := by
  induction w with
  | nil => rfl
  | @cons u v _ _ rest ih =>
    simp only [walkCross, walkHoriz, ← ih, ← stepCross_diff_row]
    cases stepCross u v r c <;> cases stepCross u v (r + 1) c <;>
      cases walkCross rest r c <;> cases walkCross rest (r + 1) c <;> rfl

lemma step_box_parity {n : ℕ} {u v : Fin n × Fin n} (hadj : (grid n).Adj u v) (r c : ℕ) :
    bne (bne (stepCross u v r c) (stepCross u v r (c + 1))) (stepVert u v r c) =
      bne (decide (u.1.1 < r ∧ u.2.1 = c)) (decide (v.1.1 < r ∧ v.2.1 = c)) := by
  have padj := grid_adj.mp hadj
  unfold stepCross stepVert
  rcases padj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hne1 : u.1 ≠ v.1 := fun heq => by have := congr_arg Fin.val heq; omega
    have h2v : u.2.1 = v.2.1 := congr_arg Fin.val h2
    simp only [hne1, false_and, and_false, decide_false, Bool.bne_false, h2v]
    by_cases hvc : v.2.1 = c
    · simp only [hvc, and_true, true_and]
      by_cases hur : u.1.1 < r <;> by_cases hvr : v.1.1 < r <;>
        by_cases he : (u.1.1 + 1 = r ∧ v.1.1 = r) ∨ (v.1.1 + 1 = r ∧ u.1.1 = r) <;>
        simp [hur, hvr, he] <;> omega
    · simp [hvc]
  · have hne2 : u.2.1 ≠ v.2.1 := by omega
    have hsv : decide (u.2.1 = c ∧ v.2.1 = c ∧
        ((u.1.1 + 1 = r ∧ v.1.1 = r) ∨ (v.1.1 + 1 = r ∧ u.1.1 = r))) = false := by
      rw [decide_eq_false_iff_not]; omega
    rw [hsv, Bool.bne_false, h2]
    by_cases hvr : v.1.1 < r
    · simp only [hvr, true_and]
      rcases h1 with huv | hvu
      · have hd1 : decide ((u.2.1 + 1 = c ∧ v.2.1 = c) ∨ (v.2.1 + 1 = c ∧ u.2.1 = c)) = decide (v.2.1 = c) := by
          rw [decide_eq_decide]; omega
        have hd2 : decide ((u.2.1 + 1 = c + 1 ∧ v.2.1 = c + 1) ∨ (v.2.1 + 1 = c + 1 ∧ u.2.1 = c + 1)) = decide (u.2.1 = c) := by
          rw [decide_eq_decide]; omega
        rw [hd1, hd2]
        generalize decide (u.2.1 = c) = b1
        generalize decide (v.2.1 = c) = b2
        cases b1 <;> cases b2 <;> rfl
      · have hd1 : decide ((u.2.1 + 1 = c ∧ v.2.1 = c) ∨ (v.2.1 + 1 = c ∧ u.2.1 = c)) = decide (u.2.1 = c) := by
          rw [decide_eq_decide]; omega
        have hd2 : decide ((u.2.1 + 1 = c + 1 ∧ v.2.1 = c + 1) ∨ (v.2.1 + 1 = c + 1 ∧ u.2.1 = c + 1)) = decide (v.2.1 = c) := by
          rw [decide_eq_decide]; omega
        rw [hd1, hd2]
    · simp [hvr]

lemma walk_box_parity {n : ℕ} {a b : Fin n × Fin n} (w : (grid n).Walk a b) (r c : ℕ) :
    bne (bne (walkCross w r c) (walkCross w r (c + 1))) (walkVert w r c) =
      bne (decide (a.1.1 < r ∧ a.2.1 = c)) (decide (b.1.1 < r ∧ b.2.1 = c)) := by
  induction w with
  | nil => simp [walkCross, walkVert]
  | @cons u v u3 hadj rest ih =>
    simp only [walkCross, walkVert]
    have hst := step_box_parity hadj r c
    have h_alg : ∀ s1 w1 s2 w2 sv wv : Bool,
        bne (bne (bne s1 w1) (bne s2 w2)) (bne sv wv) =
          bne (bne (bne s1 s2) sv) (bne (bne w1 w2) wv) := by
      intro s1 w1 s2 w2 sv wv
      cases s1 <;> cases w1 <;> cases s2 <;> cases w2 <;> cases sv <;> cases wv <;> rfl
    rw [h_alg, hst, ih]
    generalize decide (u.1.1 < r ∧ u.2.1 = c) = b1
    generalize decide (v.1.1 < r ∧ v.2.1 = c) = b2
    generalize decide (u3.1.1 < r ∧ u3.2.1 = c) = b3
    cases b1 <;> cases b2 <;> cases b3 <;> rfl

lemma walkHoriz_eq_mem_edges {n : ℕ} {a b : Fin n × Fin n} (w : (grid n).Walk a b)
    (hnd : w.edges.Nodup) (r c : ℕ) (hr : r < n) (hc1 : 1 ≤ c) (hc2 : c < n) :
    walkHoriz w r c =
      decide (s((⟨r, hr⟩, ⟨c - 1, by omega⟩), (⟨r, hr⟩, ⟨c, hc2⟩)) ∈ w.edges) := by
  have hstep : ∀ u v : Fin n × Fin n,
      stepHoriz u v r c = decide (s(u, v) = s((⟨r, hr⟩, ⟨c - 1, by omega⟩), (⟨r, hr⟩, ⟨c, hc2⟩))) := by
    intro u v
    unfold stepHoriz
    rw [decide_eq_decide]
    simp only [Sym2.eq_iff, Prod.ext_iff, Fin.ext_iff]
    omega
  induction w with
  | nil => simp [walkHoriz]
  | @cons u z _ _ rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    rw [SimpleGraph.Walk.edges_cons, walkHoriz, hstep u z, ih hnd.2]
    let e0 : Sym2 (Fin n × Fin n) := s((⟨r, hr⟩, ⟨c - 1, by omega⟩), (⟨r, hr⟩, ⟨c, hc2⟩))
    change bne (decide (s(u, z) = e0)) (decide (e0 ∈ rest.edges)) = decide (e0 ∈ s(u, z) :: rest.edges)
    by_cases heq : s(u, z) = e0
    · have hn : e0 ∉ rest.edges := heq ▸ hnd.1; simp [heq, hn]
    · have hne : e0 ≠ s(u, z) := Ne.symm heq; simp [heq, hne]

lemma walkVert_eq_mem_edges {n : ℕ} {a b : Fin n × Fin n} (w : (grid n).Walk a b)
    (hnd : w.edges.Nodup) (r c : ℕ) (hr1 : 1 ≤ r) (hr2 : r < n) (hc : c < n) :
    walkVert w r c =
      decide (s((⟨r - 1, by omega⟩, ⟨c, hc⟩), (⟨r, hr2⟩, ⟨c, hc⟩)) ∈ w.edges) := by
  have hstep : ∀ u v : Fin n × Fin n,
      stepVert u v r c = decide (s(u, v) = s((⟨r - 1, by omega⟩, ⟨c, hc⟩), (⟨r, hr2⟩, ⟨c, hc⟩))) := by
    intro u v
    unfold stepVert
    rw [decide_eq_decide]
    simp only [Sym2.eq_iff, Prod.ext_iff, Fin.ext_iff]
    omega
  induction w with
  | nil => simp [walkVert]
  | @cons u z _ _ rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    rw [SimpleGraph.Walk.edges_cons, walkVert, hstep u z, ih hnd.2]
    let e0 : Sym2 (Fin n × Fin n) := s((⟨r - 1, by omega⟩, ⟨c, hc⟩), (⟨r, hr2⟩, ⟨c, hc⟩))
    change bne (decide (s(u, z) = e0)) (decide (e0 ∈ rest.edges)) = decide (e0 ∈ s(u, z) :: rest.edges)
    by_cases heq : s(u, z) = e0
    · have hn : e0 ∉ rest.edges := heq ▸ hnd.1; simp [heq, hn]
    · have hne : e0 ≠ s(u, z) := Ne.symm heq; simp [heq, hne]

abbrev Corner (n : ℕ) := Fin (n + 1) × Fin (n + 1)

def chi {n : ℕ} {s t : Fin n × Fin n} (p : (grid n).Walk s t) (w : Corner n) : Bool :=
  bne (decide (w.2.1 = 0 ∧ 0 < w.1.1)) (walkCross p w.1.1 w.2.1)

lemma chi_top {n : ℕ} {s t : Fin n × Fin n} (p : (grid n).Walk s t) (c : Fin (n + 1)) :
    chi p (⟨0, Nat.succ_pos n⟩, c) = false := by
  simp [chi, walkCross_zero_row]

lemma chi_right {n : ℕ} {s t : Fin n × Fin n} (p : (grid n).Walk s t)
    (r : Fin (n + 1)) (_hr : r.1 < n) :
    chi p (r, ⟨n, Nat.lt_succ_self n⟩) = false := by
  have hn0 : n ≠ 0 := by omega
  simp [chi, hn0, walkCross_n_col]

lemma chi_left {n : ℕ} {s t : Fin n × Fin n} (p : (grid n).Walk s t)
    (r : Fin (n + 1)) (hr : 1 ≤ r.1) :
    chi p (r, ⟨0, Nat.succ_pos n⟩) = true := by
  have hr0 : 0 < r.1 := by omega
  simp [chi, hr0, walkCross_zero_col]

lemma chi_bot {n : ℕ} (hn : 2 ≤ n) (p : (grid n).Walk (⟨0, by omega⟩, ⟨0, by omega⟩)
    (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)) (c : Fin (n + 1)) (hc : c.1 < n) :
    chi p (⟨n, Nat.lt_succ_self n⟩, c) = true := by
  by_cases hc0 : c.1 = 0
  · have hc_eq : c = ⟨0, Nat.succ_pos n⟩ := Fin.ext hc0
    rw [hc_eq]
    exact chi_left p ⟨n, Nat.lt_succ_self n⟩ (by dsimp; omega)
  · unfold chi
    have h1 : decide (c.1 = 0 ∧ 0 < n) = false := by simp [hc0]
    rw [h1, Bool.false_bne, walkCross_n_row]
    have h2 : ¬ (c.1 ≤ 0) := by omega
    have h3 : c.1 ≤ n - 1 := by omega
    simp [h2, h3]

lemma chi_vert_step {n : ℕ} (_hn : 2 ≤ n)
    (p : (grid n).Walk (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩))
    (hp : p.IsPath) (r c : ℕ) (hr : r < n) (hc1 : 1 ≤ c) (hc2 : c < n) :
    bne (chi p (⟨r, by omega⟩, ⟨c, by omega⟩)) (chi p (⟨r + 1, by omega⟩, ⟨c, by omega⟩)) =
      decide (s((⟨r, hr⟩, ⟨c - 1, by omega⟩), (⟨r, hr⟩, ⟨c, hc2⟩)) ∈ p.edges) := by
  unfold chi
  have hc0 : c ≠ 0 := by omega
  simp only [hc0, false_and, decide_false, Bool.false_bne]
  rw [walkCross_diff_row, walkHoriz_eq_mem_edges p hp.edges_nodup r c hr hc1 hc2]

lemma chi_horiz_step {n : ℕ} (_hn : 2 ≤ n)
    (p : (grid n).Walk (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩))
    (hp : p.IsPath) (r c : ℕ) (hr1 : 1 ≤ r) (hr2 : r < n) (hc : c < n) :
    bne (chi p (⟨r, by omega⟩, ⟨c, by omega⟩)) (chi p (⟨r, by omega⟩, ⟨c + 1, by omega⟩)) =
      decide (s((⟨r - 1, by omega⟩, ⟨c, hc⟩), (⟨r, hr2⟩, ⟨c, hc⟩)) ∈ p.edges) := by
  unfold chi
  have hbox := walk_box_parity p r c
  rw [walkVert_eq_mem_edges p hp.edges_nodup r c hr1 hr2 hc] at hbox
  have hr0 : 0 < r := by omega
  have hnr : ¬ (n - 1 < r) := by omega
  simp only [hr0, true_and, hnr, false_and, decide_false, Bool.bne_false] at hbox
  have hc1 : c + 1 ≠ 0 := by omega
  simp only [hc1, decide_false, Bool.false_bne, hr0, and_true]
  generalize walkCross p r c = wc1 at hbox ⊢
  generalize walkCross p r (c + 1) = wc2 at hbox ⊢
  generalize decide (s((⟨r - 1, _⟩, ⟨c, hc⟩), (⟨r, hr2⟩, ⟨c, hc⟩)) ∈ p.edges) = ed at hbox ⊢
  have heq_c : decide (c = 0) = decide (0 = c) := by
    rw [decide_eq_decide]; omega
  rw [heq_c]
  generalize decide (0 = c) = c0 at hbox ⊢
  cases wc1 <;> cases wc2 <;> cases ed <;> cases c0 <;> simp at hbox ⊢

lemma edges_mem_support {n : ℕ} {a b x y : Fin n × Fin n}
    (w : (grid n).Walk a b) (h : s(x, y) ∈ w.edges) :
    x ∈ w.support ∧ y ∈ w.support := by
  induction w with
  | nil => simp at h
  | @cons u v _ _ rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, SimpleGraph.Walk.support_cons] at h ⊢
    rcases h with heq | hrest
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl rfl, Or.inr rest.start_mem_support⟩
      · exact ⟨Or.inr rest.start_mem_support, Or.inl rfl⟩
    · obtain ⟨hx, hy⟩ := ih hrest
      exact ⟨Or.inr hx, Or.inr hy⟩

lemma chi_cell_const {n : ℕ} (hn : 2 ≤ n)
    (p : (grid n).Walk (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩))
    (hp : p.IsPath) (q : Fin n × Fin n) (hq : q ∉ p.support) :
    let c00 : Corner n := (⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩)
    let c01 : Corner n := (⟨q.1.1, by omega⟩, ⟨q.2.1 + 1, by omega⟩)
    let c10 : Corner n := (⟨q.1.1 + 1, by omega⟩, ⟨q.2.1, by omega⟩)
    let c11 : Corner n := (⟨q.1.1 + 1, by omega⟩, ⟨q.2.1 + 1, by omega⟩)
    chi p c01 = chi p c00 ∧ chi p c10 = chi p c00 ∧ chi p c11 = chi p c00 := by
  have hqs : q ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := fun heq => by
    rw [heq] at hq; exact hq p.start_mem_support
  have hqt : q ≠ (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) := fun heq => by
    rw [heq] at hq; exact hq p.end_mem_support
  have h01 : chi p (⟨q.1.1, by omega⟩, ⟨q.2.1 + 1, by omega⟩) =
      chi p (⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩) := by
    by_cases hr0 : q.1.1 = 0
    · have e1 : (⟨q.1.1, by omega⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ := Fin.ext hr0
      rw [e1, chi_top, chi_top]
    · have hstep := chi_horiz_step hn p hp q.1.1 q.2.1 (by omega) q.1.2 q.2.2
      have hnot : s((⟨q.1.1 - 1, by omega⟩, ⟨q.2.1, q.2.2⟩), (⟨q.1.1, q.1.2⟩, ⟨q.2.1, q.2.2⟩)) ∉ p.edges := by
        intro hm
        have := (edges_mem_support p hm).2
        have heq : (⟨q.1.1, q.1.2⟩, ⟨q.2.1, q.2.2⟩) = q := by ext <;> rfl
        rw [heq] at this; exact hq this
      simp only [hnot, decide_false, bne_eq_false_iff_eq] at hstep
      exact hstep.symm
  have h10 : chi p (⟨q.1.1 + 1, by omega⟩, ⟨q.2.1, by omega⟩) =
      chi p (⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩) := by
    by_cases hc0 : q.2.1 = 0
    · have hr1 : 1 ≤ q.1.1 := by
        by_contra h0
        apply hqs; ext <;> simp <;> omega
      have e2 : (⟨q.2.1, by omega⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ := Fin.ext hc0
      rw [e2, chi_left p _ (by dsimp; omega), chi_left p _ hr1]
    · have hstep := chi_vert_step hn p hp q.1.1 q.2.1 q.1.2 (by omega) q.2.2
      have hnot : s((⟨q.1.1, q.1.2⟩, ⟨q.2.1 - 1, by omega⟩), (⟨q.1.1, q.1.2⟩, ⟨q.2.1, q.2.2⟩)) ∉ p.edges := by
        intro hm
        have := (edges_mem_support p hm).2
        have heq : (⟨q.1.1, q.1.2⟩, ⟨q.2.1, q.2.2⟩) = q := by ext <;> rfl
        rw [heq] at this; exact hq this
      simp only [hnot, decide_false, bne_eq_false_iff_eq] at hstep
      exact hstep.symm
  have h11 : chi p (⟨q.1.1 + 1, by omega⟩, ⟨q.2.1 + 1, by omega⟩) =
      chi p (⟨q.1.1 + 1, by omega⟩, ⟨q.2.1, by omega⟩) := by
    by_cases hrn : q.1.1 + 1 = n
    · have hcn : q.2.1 + 1 < n := by
        by_contra h0
        apply hqt; ext <;> simp <;> omega
      have e1 : (⟨q.1.1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hrn
      rw [e1, chi_bot hn p _ hcn, chi_bot hn p _ q.2.2]
    · have hstep := chi_horiz_step hn p hp (q.1.1 + 1) q.2.1 (by omega) (by omega) q.2.2
      have hnot : s((⟨q.1.1 + 1 - 1, by omega⟩, ⟨q.2.1, q.2.2⟩), (⟨q.1.1 + 1, by omega⟩, ⟨q.2.1, q.2.2⟩)) ∉ p.edges := by
        intro hm
        have := (edges_mem_support p hm).1
        have heq : (⟨q.1.1 + 1 - 1, by omega⟩, ⟨q.2.1, q.2.2⟩) = q := by ext <;> simp
        rw [heq] at this; exact hq this
      simp only [hnot, decide_false, bne_eq_false_iff_eq] at hstep
      exact hstep.symm
  exact ⟨h01, h10, h11.trans h10⟩

-- Finite Handshaking Lemma
inductive ReachesV {V : Type*} (adj : V → V → Bool) : V → V → Prop
  | refl (u : V) : ReachesV adj u u
  | step {u v w : V} : adj u v = true → ReachesV adj v w → ReachesV adj u w

lemma reachesV_trans {V : Type*} {adj : V → V → Bool} {a b c : V}
    (h1 : ReachesV adj a b) (h2 : ReachesV adj b c) : ReachesV adj a c := by
  induction h1 with
  | refl => exact h2
  | step hab _ ih => exact ReachesV.step hab (ih h2)

lemma reachesV_symm {V : Type*} {adj : V → V → Bool}
    (hsym : ∀ u v, adj u v = adj v u) {a b : V}
    (h : ReachesV adj a b) : ReachesV adj b a := by
  induction h with
  | refl => exact ReachesV.refl _
  | @step u v _ huv _ ih =>
    exact reachesV_trans ih (ReachesV.step (by rw [hsym]; exact huv) (ReachesV.refl _))

lemma even_graph_two_odd_reaches {V : Type*} [Fintype V] [DecidableEq V]
    (idx : V → ℕ) (hidx : Function.Injective idx)
    (adj : V → V → Bool) (hirr : ∀ u, adj u u = false) (hsym : ∀ u v, adj u v = adj v u)
    (a b : V)
    (ha_odd : (Finset.univ.filter (fun w => adj a w = true)).card % 2 = 1)
    (h_even : ∀ v : V, v ≠ a → v ≠ b → (Finset.univ.filter (fun w => adj v w = true)).card % 2 = 0) :
    ReachesV adj a b := by
  classical
  by_contra hnot
  let C : Finset V := Finset.univ.filter (fun v => ReachesV adj a v)
  have haC : a ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ReachesV.refl a⟩
  have hbC : b ∉ C := fun hb => hnot (Finset.mem_filter.mp hb).2
  have hclosed : ∀ u ∈ C, Finset.univ.filter (fun w => adj u w = true) =
      C.filter (fun w => adj u w = true) := by
    intro u hu
    have hreach_u := (Finset.mem_filter.mp hu).2
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, C]
    constructor
    · intro hadj
      exact ⟨reachesV_trans hreach_u (ReachesV.step hadj (ReachesV.refl w)), hadj⟩
    · intro h; exact h.2
  have hsum_odd : (∑ u ∈ C, (C.filter (fun w => adj u w = true)).card) % 2 = 1 := by
    rw [← Finset.add_sum_erase C _ haC, ← hclosed a haC]
    have hrest_even : (∑ u ∈ C.erase a, (C.filter (fun w => adj u w = true)).card) % 2 = 0 := by
      apply Nat.dvd_iff_mod_eq_zero.mp
      apply Finset.dvd_sum
      intro u hu
      obtain ⟨hua, huC⟩ := Finset.mem_erase.mp hu
      have hub : u ≠ b := fun h => hbC (h ▸ huC)
      rw [← hclosed u huC]
      exact Nat.dvd_iff_mod_eq_zero.mpr (h_even u hua hub)
    omega
  let P : Finset (V × V) := (C ×ˢ C).filter (fun p => adj p.1 p.2 = true)
  have hP_sum : P.card = ∑ u ∈ C, (C.filter (fun w => adj u w = true)).card := by
    simp only [P, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  let Plt := P.filter (fun p => idx p.1 < idx p.2)
  let Pgt := P.filter (fun p => idx p.2 < idx p.1)
  have hP_union : P = Plt ∪ Pgt := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, Finset.mem_filter, Plt, Pgt]
    constructor
    · intro hp
      have huv : u ≠ v := fun heq => by subst heq; simp [P, hirr] at hp
      have hidx_ne : idx u ≠ idx v := fun h => huv (hidx h)
      rcases Nat.lt_or_gt_of_ne hidx_ne with h1 | h2
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, h2⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hP_disj : Disjoint Plt Pgt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.mem_filter] at h1 h2; omega
  have hPgt_eq : Pgt = Plt.image Prod.swap := by
    ext ⟨u, v⟩
    simp only [Pgt, Plt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨⟨⟨hu, hv⟩, hadj⟩, hlt⟩
      exact ⟨v, u, ⟨⟨⟨hv, hu⟩, by rw [hsym]; exact hadj⟩, hlt⟩, rfl⟩
    · rintro ⟨x, y, ⟨⟨⟨hx, hy⟩, hadj⟩, hlt⟩, heq⟩
      cases heq
      exact ⟨⟨⟨hy, hx⟩, by rw [hsym]; exact hadj⟩, hlt⟩
  have hswap_inj : Function.Injective (@Prod.swap V V) := Prod.swap_injective
  have hP_even : P.card % 2 = 0 := by
    rw [hP_union, Finset.card_union_of_disjoint hP_disj, hPgt_eq, Finset.card_image_of_injective _ hswap_inj]
    omega
  omega

-- Boundary dual graph bdryAdj using Nat coordinates!
def inCellSet {n : ℕ} (A : Finset (Fin n × Fin n)) (r c : ℤ) : Bool :=
  if h : 0 ≤ r ∧ r < n ∧ 0 ≤ c ∧ c < n then
    decide ((⟨r.toNat, by omega⟩, ⟨c.toNat, by omega⟩) ∈ A)
  else false

def bdryAdj {n : ℕ} (A : Finset (Fin n × Fin n)) (w1 w2 : Corner n) : Bool :=
  if w1.1.1 = w2.1.1 ∧ w1.2.1 + 1 = w2.2.1 then
    bne (inCellSet A ((w1.1.1 : ℤ) - 1) w1.2.1) (inCellSet A w1.1.1 w1.2.1)
  else if w1.1.1 = w2.1.1 ∧ w2.2.1 + 1 = w1.2.1 then
    bne (inCellSet A ((w2.1.1 : ℤ) - 1) w2.2.1) (inCellSet A w2.1.1 w2.2.1)
  else if w1.2.1 = w2.2.1 ∧ w1.1.1 + 1 = w2.1.1 then
    bne (inCellSet A w1.1.1 ((w1.2.1 : ℤ) - 1)) (inCellSet A w1.1.1 w1.2.1)
  else if w1.2.1 = w2.2.1 ∧ w2.1.1 + 1 = w1.1.1 then
    bne (inCellSet A w2.1.1 ((w2.2.1 : ℤ) - 1)) (inCellSet A w2.1.1 w2.2.1)
  else false

lemma bdryAdj_irrefl {n : ℕ} (A : Finset (Fin n × Fin n)) (w : Corner n) :
    bdryAdj A w w = false := by
  unfold bdryAdj; split_ifs <;> first | rfl | omega

lemma bdryAdj_symm {n : ℕ} (A : Finset (Fin n × Fin n)) (w1 w2 : Corner n) :
    bdryAdj A w1 w2 = bdryAdj A w2 w1 := by
  unfold bdryAdj; split_ifs <;> first | rfl | omega

lemma bdryAdj_horiz' {n : ℕ} (A : Finset (Fin n × Fin n)) (w1 w2 : Corner n)
    (hr : w1.1.1 = w2.1.1) (hc : w1.2.1 + 1 = w2.2.1) :
    bdryAdj A w1 w2 = bne (inCellSet A ((w1.1.1 : ℤ) - 1) w1.2.1) (inCellSet A w1.1.1 w1.2.1) := by
  unfold bdryAdj; split_ifs <;> first | rfl | omega

lemma bdryAdj_vert' {n : ℕ} (A : Finset (Fin n × Fin n)) (w1 w2 : Corner n)
    (hc : w1.2.1 = w2.2.1) (hr : w1.1.1 + 1 = w2.1.1) :
    bdryAdj A w1 w2 = bne (inCellSet A w1.1.1 ((w1.2.1 : ℤ) - 1)) (inCellSet A w1.1.1 w1.2.1) := by
  unfold bdryAdj; split_ifs <;> first | rfl | omega

lemma bdryAdj_horiz {n : ℕ} (A : Finset (Fin n × Fin n)) (r c : ℕ) (hr : r ≤ n) (hc : c < n) :
    bdryAdj A (⟨r, by omega⟩, ⟨c, by omega⟩) (⟨r, by omega⟩, ⟨c + 1, by omega⟩) =
      bne (inCellSet A ((r : ℤ) - 1) c) (inCellSet A r c) :=
  bdryAdj_horiz' A _ _ rfl rfl

lemma bdryAdj_vert {n : ℕ} (A : Finset (Fin n × Fin n)) (r c : ℕ) (hr : r < n) (hc : c ≤ n) :
    bdryAdj A (⟨r, by omega⟩, ⟨c, by omega⟩) (⟨r + 1, by omega⟩, ⟨c, by omega⟩) =
      bne (inCellSet A r ((c : ℤ) - 1)) (inCellSet A r c) :=
  bdryAdj_vert' A _ _ rfl rfl

lemma bdryAdj_deg_even {n : ℕ} (A : Finset (Fin n × Fin n)) (w : Corner n) :
    (Finset.univ.filter (fun z => bdryAdj A w z = true)).card % 2 = 0 := by
  let r := w.1.1
  let c := w.2.1
  let sN : Finset (Corner n) := if hr : 0 < r then {(⟨r - 1, by omega⟩, w.2)} else ∅
  let sS : Finset (Corner n) := if hr : r < n then {(⟨r + 1, by omega⟩, w.2)} else ∅
  let sW : Finset (Corner n) := if hc : 0 < c then {(w.1, ⟨c - 1, by omega⟩)} else ∅
  let sE : Finset (Corner n) := if hc : c < n then {(w.1, ⟨c + 1, by omega⟩)} else ∅
  have hsub : Finset.univ.filter (fun z => bdryAdj A w z = true) =
      ((sN ∪ sS) ∪ (sW ∪ sE)).filter (fun z => bdryAdj A w z = true) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hb
      refine ⟨?_, hb⟩
      unfold bdryAdj at hb
      split_ifs at hb with h1 h2 h3 h4
      · right; right
        have hc_lt : c < n := by have := z.2.2; dsimp [c]; omega
        simp only [sE, hc_lt, ↓reduceDIte, Finset.mem_singleton]
        ext; exact h1.1.symm; dsimp [c]; omega
      · right; left
        have hc_gt : 0 < c := by dsimp [c]; omega
        simp only [sW, hc_gt, ↓reduceDIte, Finset.mem_singleton]
        ext; exact h2.1.symm; dsimp [c]; omega
      · left; right
        have hr_lt : r < n := by have := z.1.2; dsimp [r]; omega
        simp only [sS, hr_lt, ↓reduceDIte, Finset.mem_singleton]
        ext; dsimp [r]; omega; exact h3.1.symm
      · left; left
        have hr_gt : 0 < r := by dsimp [r]; omega
        simp only [sN, hr_gt, ↓reduceDIte, Finset.mem_singleton]
        ext; dsimp [r]; omega; exact h4.1.symm
    · intro h; exact h.2
  rw [hsub, Finset.filter_union, Finset.filter_union, Finset.filter_union]
  have hd_NS : Disjoint (sN.filter (fun z => bdryAdj A w z = true))
      (sS.filter (fun z => bdryAdj A w z = true)) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    replace h1 := (Finset.mem_filter.mp h1).1
    replace h2 := (Finset.mem_filter.mp h2).1
    dsimp [sN, sS] at h1 h2
    split_ifs at h1 h2 <;> simp at h1 h2
    rw [h1] at h2; have := congr_arg (fun p : Corner n => p.1.1) h2; dsimp at this; omega
  have hd_WE : Disjoint (sW.filter (fun z => bdryAdj A w z = true))
      (sE.filter (fun z => bdryAdj A w z = true)) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    replace h1 := (Finset.mem_filter.mp h1).1
    replace h2 := (Finset.mem_filter.mp h2).1
    dsimp [sW, sE] at h1 h2
    split_ifs at h1 h2 <;> simp at h1 h2
    rw [h1] at h2; have := congr_arg (fun p : Corner n => p.2.1) h2; dsimp at this; omega
  have hd_all : Disjoint (sN.filter (fun z => bdryAdj A w z = true) ∪
      sS.filter (fun z => bdryAdj A w z = true))
      (sW.filter (fun z => bdryAdj A w z = true) ∪
      sE.filter (fun z => bdryAdj A w z = true)) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    have hz1 : z.1.1 ≠ r := by
      rcases Finset.mem_union.mp h1 with ha | hb
      · have := (Finset.mem_filter.mp ha).1; dsimp [sN] at this
        split_ifs at this <;> simp at this; subst this; dsimp; omega
      · have := (Finset.mem_filter.mp hb).1; dsimp [sS] at this
        split_ifs at this <;> simp at this; subst this; dsimp; omega
    have hz2 : z.1.1 = r := by
      rcases Finset.mem_union.mp h2 with ha | hb
      · have := (Finset.mem_filter.mp ha).1; dsimp [sW] at this
        split_ifs at this <;> simp at this; subst this; rfl
      · have := (Finset.mem_filter.mp hb).1; dsimp [sE] at this
        split_ifs at this <;> simp at this; subst this; rfl
    exact hz1 hz2
  rw [Finset.card_union_of_disjoint hd_all,
      Finset.card_union_of_disjoint hd_NS,
      Finset.card_union_of_disjoint hd_WE]
  let bNW := inCellSet A ((r : ℤ) - 1) ((c : ℤ) - 1)
  let bNE := inCellSet A ((r : ℤ) - 1) (c : ℤ)
  let bSE := inCellSet A (r : ℤ) (c : ℤ)
  let bSW := inCellSet A (r : ℤ) ((c : ℤ) - 1)
  have cN : (sN.filter (fun z => bdryAdj A w z = true)).card = if bne bNW bNE then 1 else 0 := by
    dsimp [sN]
    by_cases hr : 0 < r
    · simp only [hr, ↓reduceDIte, Finset.filter_singleton]
      have hbd : bdryAdj A w (⟨r - 1, by omega⟩, w.2) = bne bNW bNE := by
        rw [bdryAdj_symm, bdryAdj_vert' A (⟨r - 1, by omega⟩, w.2) w rfl (by dsimp [r]; omega)]
        have heq_r : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
        dsimp [bNW, bNE, c]; rw [heq_r]
      simp only [hbd]; cases bne bNW bNE <;> simp
    · simp only [hr, ↓reduceDIte, Finset.filter_empty, Finset.card_empty]
      have hr0 : r = 0 := by omega
      have hNW : bNW = false := by dsimp [bNW]; rw [hr0]; simp [inCellSet]
      have hNE : bNE = false := by dsimp [bNE]; rw [hr0]; simp [inCellSet]
      rw [hNW, hNE]; rfl
  have cS : (sS.filter (fun z => bdryAdj A w z = true)).card = if bne bSW bSE then 1 else 0 := by
    dsimp [sS]
    by_cases hr : r < n
    · simp only [hr, ↓reduceDIte, Finset.filter_singleton]
      have hbd : bdryAdj A w (⟨r + 1, by omega⟩, w.2) = bne bSW bSE :=
        bdryAdj_vert' A w _ rfl rfl
      simp only [hbd]; cases bne bSW bSE <;> simp
    · simp only [hr, ↓reduceDIte, Finset.filter_empty, Finset.card_empty]
      have hrn : r = n := by have := w.1.2; dsimp [r] at *; omega
      have hSW : bSW = false := by dsimp [bSW]; rw [hrn]; simp [inCellSet]
      have hSE : bSE = false := by dsimp [bSE]; rw [hrn]; simp [inCellSet]
      rw [hSW, hSE]; rfl
  have cW : (sW.filter (fun z => bdryAdj A w z = true)).card = if bne bNW bSW then 1 else 0 := by
    dsimp [sW]
    by_cases hc : 0 < c
    · simp only [hc, ↓reduceDIte, Finset.filter_singleton]
      have hbd : bdryAdj A w (w.1, ⟨c - 1, by omega⟩) = bne bNW bSW := by
        rw [bdryAdj_symm, bdryAdj_horiz' A (w.1, ⟨c - 1, by omega⟩) w rfl (by dsimp [c]; omega)]
        have heq_c : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by omega
        dsimp [bNW, bSW, r]; rw [heq_c]
      simp only [hbd]; cases bne bNW bSW <;> simp
    · simp only [hc, ↓reduceDIte, Finset.filter_empty, Finset.card_empty]
      have hc0 : c = 0 := by omega
      have hNW : bNW = false := by dsimp [bNW]; rw [hc0]; simp [inCellSet]
      have hSW : bSW = false := by dsimp [bSW]; rw [hc0]; simp [inCellSet]
      rw [hNW, hSW]; rfl
  have cE : (sE.filter (fun z => bdryAdj A w z = true)).card = if bne bNE bSE then 1 else 0 := by
    dsimp [sE]
    by_cases hc : c < n
    · simp only [hc, ↓reduceDIte, Finset.filter_singleton]
      have hbd : bdryAdj A w (w.1, ⟨c + 1, by omega⟩) = bne bNE bSE :=
        bdryAdj_horiz' A w _ rfl rfl
      simp only [hbd]; cases bne bNE bSE <;> simp
    · simp only [hc, ↓reduceDIte, Finset.filter_empty, Finset.card_empty]
      have hcn : c = n := by have := w.2.2; dsimp [c] at *; omega
      have hNE : bNE = false := by dsimp [bNE]; rw [hcn]; simp [inCellSet]
      have hSE : bSE = false := by dsimp [bSE]; rw [hcn]; simp [inCellSet]
      rw [hNE, hSE]; rfl
  rw [cN, cS, cW, cE]
  cases bNW <;> cases bNE <;> cases bSE <;> cases bSW <;> rfl

-- Connecting bdryAdj + Handshaking to CutOnlyInst
def tlCorner {n : ℕ} (q : Fin n × Fin n) : Corner n :=
  (⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩)

def toNZ {n : ℕ} (q : Fin n × Fin n) : ℕ × ℤ :=
  (q.1.1, (q.2.1 : ℤ))

lemma toNZ_inj {n : ℕ} : Function.Injective (@toNZ n) := by
  intro a b hab
  unfold toNZ at hab
  simp only [Prod.mk.injEq, Nat.cast_inj] at hab
  ext; exact hab.1; exact hab.2

def cornerToNZ {n : ℕ} (w : Corner n) : ℕ × ℤ :=
  (w.1.1, (w.2.1 : ℤ))

lemma inCellSet_valid {n : ℕ} (A : Finset (Fin n × Fin n)) (r c : ℕ) (hr : r < n) (hc : c < n) :
    inCellSet A r c = decide ((⟨r, hr⟩, ⟨c, hc⟩) ∈ A) := by
  unfold inCellSet
  have h : 0 ≤ (r : ℤ) ∧ (r : ℤ) < n ∧ 0 ≤ (c : ℤ) ∧ (c : ℤ) < n := by omega
  simp [h]

lemma interior_sameChi_step {n : ℕ} (hn : 2 ≤ n)
    {S : Finset (Fin n × Fin n)}
    (hs : (⟨0, by omega⟩, ⟨0, by omega⟩) ∉ S)
    {p : (grid n).Walk (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)}
    (hp : p.IsPath) (hp_disj : ∀ v ∈ p.support, v ∉ S)
    {e0 : Sym2 (Fin n × Fin n)} (he0 : e0 ∈ p.edges)
    {A : Finset (Fin n × Fin n)}
    (hA_def : ∀ z, z ∈ A ↔ (subGraphAvoid n S e0).Reachable (⟨0, by omega⟩, ⟨0, by omega⟩) z)
    {w1 w2 : Corner n}
    (hw1_int : 1 ≤ w1.1.1 ∧ w1.1.1 < n ∧ 1 ≤ w1.2.1 ∧ w1.2.1 < n)
    (hbd : bdryAdj A w1 w2 = true)
    (hsame : chi p w1 = chi p w2) :
    ∃ y ∈ S, chi p (tlCorner y) = chi p w1 ∧
      inSq (cornerToNZ w1) (toNZ y) ∧ inSq (cornerToNZ w2) (toNZ y) := by
  have sep_cell : ∀ u v : Fin n × Fin n, (grid n).Adj u v → s(u, v) ∉ p.edges →
      bne (decide (u ∈ A)) (decide (v ∈ A)) = true →
      u ∈ S ∨ v ∈ S := by
    intro u v hadj hnot_p hdiff
    have hne_e0 : s(u, v) ≠ e0 := fun h => hnot_p (h ▸ he0)
    by_cases huA : u ∈ A
    · have hvA : v ∉ A := by simp [huA] at hdiff; exact hdiff
      have huS : u ∉ S := reachable_not_mem_S hs ((hA_def u).mp huA)
      right; by_contra hnvS
      have hadj' : (subGraphAvoid n S e0).Adj u v := subGraphAvoid_adj.mpr ⟨hadj, huS, hnvS, hne_e0⟩
      exact hvA ((hA_def v).mpr (((hA_def u).mp huA).trans (SimpleGraph.Adj.reachable hadj')))
    · have hvA : v ∈ A := by simp [huA] at hdiff; exact hdiff
      have hvS : v ∉ S := reachable_not_mem_S hs ((hA_def v).mp hvA)
      left; by_contra hnuS
      have hadj' : (subGraphAvoid n S e0).Adj v u :=
        subGraphAvoid_adj.mpr ⟨hadj.symm, hvS, hnuS, by rw [Sym2.eq_swap]; exact hne_e0⟩
      exact huA ((hA_def u).mpr (((hA_def v).mp hvA).trans (SimpleGraph.Adj.reachable hadj')))
  have hS_not_p : ∀ y ∈ S, y ∉ p.support := fun y hy hyp => hp_disj y hyp hy
  unfold bdryAdj at hbd
  split_ifs at hbd with h1 h2 h3 h4
  · -- Horizontal right: w1 = (r, c), w2 = (r, c+1)
    let r := w1.1.1; let c := w1.2.1
    have hc_lt : c < n := hw1_int.2.2.2
    have hr_lt : r < n := hw1_int.2.1
    have hr_ge : 1 ≤ r := hw1_int.1
    let u : Fin n × Fin n := (⟨r - 1, by omega⟩, ⟨c, hc_lt⟩)
    let v : Fin n × Fin n := (⟨r, hr_lt⟩, ⟨c, hc_lt⟩)
    have hadj : (grid n).Adj u v := grid_adj.mpr (Or.inl ⟨Or.inl (by dsimp [u, v]; omega), rfl⟩)
    have hw1_eq : w1 = (⟨r, by omega⟩, ⟨c, by omega⟩) := by ext <;> rfl
    have hw2_eq : w2 = (⟨r, by omega⟩, ⟨c + 1, by omega⟩) := by ext; exact h1.1.symm; exact h1.2.symm
    have hnot_p : s(u, v) ∉ p.edges := by
      have hst := chi_horiz_step hn p hp r c hr_ge hr_lt hc_lt
      rw [← hw1_eq, ← hw2_eq, hsame, bne_self_eq_false] at hst
      exact of_decide_eq_false hst.symm
    have heq_r : ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) := by omega
    dsimp [r, c] at heq_r
    rw [heq_r, inCellSet_valid A (r - 1) c (by omega) hc_lt,
        inCellSet_valid A r c hr_lt hc_lt] at hbd
    rcases sep_cell u v hadj hnot_p hbd with huS | hvS
    · have ⟨c01, c10, c11⟩ := chi_cell_const hn p hp u (hS_not_p u huS)
      refine ⟨u, huS, ?_, ?_, ?_⟩
      · have hw1_u : w1 = (⟨u.1.1 + 1, by omega⟩, ⟨u.2.1, by omega⟩) := by
          ext; (dsimp [u, r, c]; omega); rfl
        rw [hw1_u]; exact c10.symm
      · unfold inSq cornerToNZ toNZ; dsimp [u, r, c]; omega
      · unfold inSq cornerToNZ toNZ; dsimp [u, r, c]; omega
    · have ⟨c01, _, _⟩ := chi_cell_const hn p hp v (hS_not_p v hvS)
      refine ⟨v, hvS, ?_, ?_, ?_⟩
      · rfl
      · unfold inSq cornerToNZ toNZ; dsimp [v, r, c]; omega
      · unfold inSq cornerToNZ toNZ; dsimp [v, r, c]; omega
  · -- Horizontal left: w2 = (r, c'), w1 = (r, c'+1)
    let r := w2.1.1; let c := w2.2.1
    have hr_ge : 1 ≤ r := by dsimp [r]; omega
    have hr_lt : r < n := by dsimp [r]; omega
    have hc_lt : c < n := by dsimp [c]; omega
    let u : Fin n × Fin n := (⟨r - 1, by omega⟩, ⟨c, hc_lt⟩)
    let v : Fin n × Fin n := (⟨r, hr_lt⟩, ⟨c, hc_lt⟩)
    have hadj : (grid n).Adj u v := grid_adj.mpr (Or.inl ⟨Or.inl (by dsimp [u, v]; omega), rfl⟩)
    have hw2_eq : w2 = (⟨r, by omega⟩, ⟨c, by omega⟩) := by ext <;> rfl
    have hw1_eq : w1 = (⟨r, by omega⟩, ⟨c + 1, by omega⟩) := by ext; exact h2.1; exact h2.2.symm
    have hnot_p : s(u, v) ∉ p.edges := by
      have hst := chi_horiz_step hn p hp r c hr_ge hr_lt hc_lt
      rw [← hw2_eq, ← hw1_eq, hsame, bne_self_eq_false] at hst
      exact of_decide_eq_false hst.symm
    have heq_r : ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) := by omega
    dsimp [r, c] at heq_r
    rw [heq_r, inCellSet_valid A (r - 1) c (by omega) hc_lt,
        inCellSet_valid A r c hr_lt hc_lt] at hbd
    rcases sep_cell u v hadj hnot_p hbd with huS | hvS
    · have ⟨_, _, c11⟩ := chi_cell_const hn p hp u (hS_not_p u huS)
      refine ⟨u, huS, ?_, ?_, ?_⟩
      · have hw1_u : w1 = (⟨u.1.1 + 1, by omega⟩, ⟨u.2.1 + 1, by omega⟩) := by
          ext <;> dsimp [u, r, c] <;> omega
        rw [hw1_u]; exact c11.symm
      · unfold inSq cornerToNZ toNZ; dsimp [u, r, c]; omega
      · unfold inSq cornerToNZ toNZ; dsimp [u, r, c]; omega
    · have ⟨c01, _, _⟩ := chi_cell_const hn p hp v (hS_not_p v hvS)
      refine ⟨v, hvS, ?_, ?_, ?_⟩
      · have hw1_v : w1 = (⟨v.1.1, by omega⟩, ⟨v.2.1 + 1, by omega⟩) := by
          ext <;> dsimp [v, r, c] <;> omega
        rw [hw1_v]; exact c01.symm
      · unfold inSq cornerToNZ toNZ; dsimp [v, r, c]; omega
      · unfold inSq cornerToNZ toNZ; dsimp [v, r, c]; omega
  · -- Vertical down: w1 = (r, c), w2 = (r+1, c)
    let r := w1.1.1; let c := w1.2.1
    have hr_lt : r < n := hw1_int.2.1
    have hc_ge : 1 ≤ c := hw1_int.2.2.1
    have hc_lt : c < n := hw1_int.2.2.2
    let u : Fin n × Fin n := (⟨r, hr_lt⟩, ⟨c - 1, by omega⟩)
    let v : Fin n × Fin n := (⟨r, hr_lt⟩, ⟨c, hc_lt⟩)
    have hadj : (grid n).Adj u v := grid_adj.mpr (Or.inr ⟨Or.inl (by dsimp [u, v]; omega), rfl⟩)
    have hw1_eq : w1 = (⟨r, by omega⟩, ⟨c, by omega⟩) := by ext <;> rfl
    have hw2_eq : w2 = (⟨r + 1, by omega⟩, ⟨c, by omega⟩) := by ext; exact h3.2.symm; exact h3.1.symm
    have hnot_p : s(u, v) ∉ p.edges := by
      have hst := chi_vert_step hn p hp r c hr_lt hc_ge hc_lt
      rw [← hw1_eq, ← hw2_eq, hsame, bne_self_eq_false] at hst
      exact of_decide_eq_false hst.symm
    have heq_c : ((c : ℤ) - 1) = ((c - 1 : ℕ) : ℤ) := by omega
    dsimp [r, c] at heq_c
    rw [heq_c, inCellSet_valid A r (c - 1) hr_lt (by omega),
        inCellSet_valid A r c hr_lt hc_lt] at hbd
    rcases sep_cell u v hadj hnot_p hbd with huS | hvS
    · have ⟨c01, _, _⟩ := chi_cell_const hn p hp u (hS_not_p u huS)
      refine ⟨u, huS, ?_, ?_, ?_⟩
      · have hw1_u : w1 = (⟨u.1.1, by omega⟩, ⟨u.2.1 + 1, by omega⟩) := by
          ext; rfl; (dsimp [u, r, c]; omega)
        rw [hw1_u]; exact c01.symm
      · unfold inSq cornerToNZ toNZ; dsimp [u, r, c]; omega
      · unfold inSq cornerToNZ toNZ; dsimp [u, r, c]; omega
    · refine ⟨v, hvS, rfl, ?_, ?_⟩
      · unfold inSq cornerToNZ toNZ; dsimp [v, r, c]; omega
      · unfold inSq cornerToNZ toNZ; dsimp [v, r, c]; omega
  · -- Vertical up: w2 = (r', c), w1 = (r'+1, c)
    let r := w2.1.1; let c := w2.2.1
    have hr_lt : r < n := by dsimp [r]; omega
    have hc_ge : 1 ≤ c := by dsimp [c]; omega
    have hc_lt : c < n := by dsimp [c]; omega
    let u : Fin n × Fin n := (⟨r, hr_lt⟩, ⟨c - 1, by omega⟩)
    let v : Fin n × Fin n := (⟨r, hr_lt⟩, ⟨c, hc_lt⟩)
    have hadj : (grid n).Adj u v := grid_adj.mpr (Or.inr ⟨Or.inl (by dsimp [u, v]; omega), rfl⟩)
    have hw2_eq : w2 = (⟨r, by omega⟩, ⟨c, by omega⟩) := by ext <;> rfl
    have hw1_eq : w1 = (⟨r + 1, by omega⟩, ⟨c, by omega⟩) := by ext; exact h4.2.symm; exact h4.1
    have hnot_p : s(u, v) ∉ p.edges := by
      have hst := chi_vert_step hn p hp r c hr_lt hc_ge hc_lt
      rw [← hw2_eq, ← hw1_eq, hsame, bne_self_eq_false] at hst
      exact of_decide_eq_false hst.symm
    have heq_c : ((c : ℤ) - 1) = ((c - 1 : ℕ) : ℤ) := by omega
    dsimp [r, c] at heq_c
    rw [heq_c, inCellSet_valid A r (c - 1) hr_lt (by omega),
        inCellSet_valid A r c hr_lt hc_lt] at hbd
    rcases sep_cell u v hadj hnot_p hbd with huS | hvS
    · have ⟨_, _, c11⟩ := chi_cell_const hn p hp u (hS_not_p u huS)
      refine ⟨u, huS, ?_, ?_, ?_⟩
      · have hw1_u : w1 = (⟨u.1.1 + 1, by omega⟩, ⟨u.2.1 + 1, by omega⟩) := by
          ext <;> dsimp [u, r, c] <;> omega
        rw [hw1_u]; exact c11.symm
      · unfold inSq cornerToNZ toNZ; dsimp [u, r, c]; omega
      · unfold inSq cornerToNZ toNZ; dsimp [u, r, c]; omega
    · have ⟨_, c10, _⟩ := chi_cell_const hn p hp v (hS_not_p v hvS)
      refine ⟨v, hvS, ?_, ?_, ?_⟩
      · have hw1_v : w1 = (⟨v.1.1 + 1, by omega⟩, ⟨v.2.1, by omega⟩) := by
          ext <;> dsimp [v, r, c] <;> omega
        rw [hw1_v]; exact c10.symm
      · unfold inSq cornerToNZ toNZ; dsimp [v, r, c]; omega
      · unfold inSq cornerToNZ toNZ; dsimp [v, r, c]; omega

-- Classify ALL diff-chi boundary edges for any bridge e0!
lemma diffChi_iff {n : ℕ} (hn : 2 ≤ n)
    {S : Finset (Fin n × Fin n)}
    (hs : (⟨0, by omega⟩, ⟨0, by omega⟩) ∉ S)
    {p : (grid n).Walk (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)}
    (hp : p.IsPath) (hp_disj : ∀ v ∈ p.support, v ∉ S)
    (hp_uniq : ∀ q : (grid n).Walk _ _, q.IsPath ∧ (∀ v ∈ q.support, v ∉ S) → q = p)
    {e0 : Sym2 (Fin n × Fin n)} (he0 : e0 ∈ p.edges)
    {wU wL : Corner n}
    (hwU_chi : chi p wU = false) (hwL_chi : chi p wL = true)
    {A : Finset (Fin n × Fin n)}
    (hA_def : ∀ z, z ∈ A ↔ (subGraphAvoid n S e0).Reachable (⟨0, by omega⟩, ⟨0, by omega⟩) z)
    (hbd_e0 : bdryAdj A wU wL = true)
    (he0_horiz : ∀ r c (hr1 : 1 ≤ r) (hr2 : r < n) (hc : c < n),
      s((⟨r - 1, by omega⟩, ⟨c, hc⟩), (⟨r, hr2⟩, ⟨c, hc⟩)) = e0 →
      ((⟨r, by omega⟩, ⟨c, by omega⟩) = wU ∧ (⟨r, by omega⟩, ⟨c + 1, by omega⟩) = wL) ∨
      ((⟨r, by omega⟩, ⟨c, by omega⟩) = wL ∧ (⟨r, by omega⟩, ⟨c + 1, by omega⟩) = wU))
    (he0_vert : ∀ r c (hr : r < n) (hc1 : 1 ≤ c) (hc2 : c < n),
      s((⟨r, hr⟩, ⟨c - 1, by omega⟩), (⟨r, hr⟩, ⟨c, hc2⟩)) = e0 →
      ((⟨r, by omega⟩, ⟨c, by omega⟩) = wU ∧ (⟨r + 1, by omega⟩, ⟨c, by omega⟩) = wL) ∨
      ((⟨r, by omega⟩, ⟨c, by omega⟩) = wL ∧ (⟨r + 1, by omega⟩, ⟨c, by omega⟩) = wU))
    (w1 w2 : Corner n) :
    let c00 : Corner n := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let c10 : Corner n := (⟨1, by omega⟩, ⟨0, by omega⟩)
    (bdryAdj A w1 w2 && bne (chi p w1) (chi p w2)) =
      decide ((w1 = c00 ∧ w2 = c10) ∨ (w1 = c10 ∧ w2 = c00) ∨
              (w1 = wU ∧ w2 = wL) ∨ (w1 = wL ∧ w2 = wU)) := by
  intro c00 c10
  have hsA : (⟨0, by omega⟩, ⟨0, by omega⟩) ∈ A :=
    (hA_def _).mpr (SimpleGraph.Reachable.refl _)
  have htA : (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) ∉ A :=
    fun ht => edge_is_bridge hs hp_uniq he0 ((hA_def _).mp ht)
  have hbd_00_10 : bdryAdj A c00 c10 = true := by
    have h := bdryAdj_vert A 0 0 (by omega) (by omega)
    change bdryAdj A c00 c10 = bne (inCellSet A (0 : ℕ) (((0 : ℕ) : ℤ) - 1)) (inCellSet A (0 : ℕ) (0 : ℕ)) at h
    rw [h, inCellSet_valid A 0 0 (by omega) (by omega), decide_eq_true hsA]
    have hL : inCellSet A (0 : ℕ) (((0 : ℕ) : ℤ) - 1) = false := by simp [inCellSet]
    rw [hL]; rfl
  -- Prove forward and backward equivalence
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨hbd, hdiff⟩
    rw [bne_iff_ne] at hdiff
    have interior_must_be_e0 : ∀ u v : Fin n × Fin n, (grid n).Adj u v →
        s(u, v) ∈ p.edges → bne (decide (u ∈ A)) (decide (v ∈ A)) = true → s(u, v) = e0 := by
      intro u v hadj hmem hsep
      by_contra hne
      obtain ⟨hu_sup, hv_sup⟩ := edges_mem_support p hmem
      have huS : u ∉ S := hp_disj u hu_sup
      have hvS : v ∉ S := hp_disj v hv_sup
      have hadj' : (subGraphAvoid n S e0).Adj u v := subGraphAvoid_adj.mpr ⟨hadj, huS, hvS, hne⟩
      have hiff : u ∈ A ↔ v ∈ A := by
        rw [hA_def, hA_def]
        exact ⟨fun h => h.trans (SimpleGraph.Adj.reachable hadj'),
               fun h => h.trans (SimpleGraph.Adj.reachable hadj'.symm)⟩
      by_cases hu : u ∈ A
      · have hv : v ∈ A := hiff.mp hu; simp [hu, hv] at hsep
      · have hv : v ∉ A := fun h => hu (hiff.mpr h); simp [hu, hv] at hsep
    -- Helper on ordered horizontal pair (r, c) -- (r, c+1)
    have horiz_case : ∀ (a b : Corner n), a.1.1 = b.1.1 → a.2.1 + 1 = b.2.1 →
        bne (inCellSet A ((a.1.1 : ℤ) - 1) a.2.1) (inCellSet A a.1.1 a.2.1) = true →
        chi p a ≠ chi p b →
        (a = wU ∧ b = wL) ∨ (a = wL ∧ b = wU) := by
      intro a b hab_r hab_c hsep hne_chi
      let r := a.1.1; let c := a.2.1
      have hc_lt : c < n := by have := b.2.2; dsimp [c]; omega
      by_cases hr0 : r = 0
      · exfalso
        have ea : a = (⟨0, Nat.succ_pos n⟩, a.2) := by ext; exact hr0; rfl
        have eb : b = (⟨0, Nat.succ_pos n⟩, b.2) := by ext; exact hab_r.symm.trans hr0; rfl
        rw [ea, eb, chi_top, chi_top] at hne_chi; exact hne_chi rfl
      · by_cases hrn : r = n
        · exfalso
          by_cases hcn1 : c < n - 1
          · have ea : a = (⟨n, Nat.lt_succ_self n⟩, a.2) := by ext; exact hrn; rfl
            have eb : b = (⟨n, Nat.lt_succ_self n⟩, b.2) := by ext; exact hab_r.symm.trans hrn; rfl
            rw [ea, eb, chi_bot hn p a.2 hc_lt, chi_bot hn p b.2 (by omega)] at hne_chi
            exact hne_chi rfl
          · have hceqn : c = n - 1 := by omega
            have htop_f : inCellSet A ((n : ℤ) - 1) ((n : ℤ) - 1) = false := by
              have h1 : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
              rw [h1, inCellSet_valid A (n - 1) (n - 1) (by omega) (by omega)]
              exact decide_eq_false htA
            have hbot_f : inCellSet A (n : ℤ) ((n : ℤ) - 1) = false := by simp [inCellSet]
            dsimp [r, c] at hrn hceqn
            rw [hrn, hceqn] at hsep
            have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
            rw [hcast, htop_f, hbot_f] at hsep; simp at hsep
        · have hr_lt : r < n := by have := a.1.2; dsimp [r] at *; omega
          have hr_ge : 1 ≤ r := by omega
          let u : Fin n × Fin n := (⟨r - 1, by omega⟩, ⟨c, hc_lt⟩)
          let v : Fin n × Fin n := (⟨r, hr_lt⟩, ⟨c, hc_lt⟩)
          have ea : a = (⟨r, by omega⟩, ⟨c, by omega⟩) := by ext <;> rfl
          have eb : b = (⟨r, by omega⟩, ⟨c + 1, by omega⟩) := by ext; exact hab_r.symm; exact hab_c.symm
          have hmem : s(u, v) ∈ p.edges := by
            have hst := chi_horiz_step hn p hp r c hr_ge hr_lt hc_lt
            rw [← ea, ← eb] at hst
            have htr : bne (chi p a) (chi p b) = true := bne_iff_ne.mpr hne_chi
            rw [htr] at hst; exact of_decide_eq_true hst.symm
          have heq_r : ((a.1.1 : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) := by dsimp [r]; omega
          rw [heq_r, inCellSet_valid A (r - 1) c (by omega) hc_lt,
              inCellSet_valid A r c hr_lt hc_lt] at hsep
          have hadj : (grid n).Adj u v := grid_adj.mpr (Or.inl ⟨Or.inl (by dsimp [u, v]; omega), rfl⟩)
          have he0_eq := interior_must_be_e0 u v hadj hmem hsep
          rcases he0_horiz r c hr_ge hr_lt hc_lt he0_eq with ⟨hU, hL⟩ | ⟨hL, hU⟩
          · exact Or.inl ⟨ea.trans hU, eb.trans hL⟩
          · exact Or.inr ⟨ea.trans hL, eb.trans hU⟩
    -- Helper on ordered vertical pair (r, c) -- (r+1, c)
    have vert_case : ∀ (a b : Corner n), a.2.1 = b.2.1 → a.1.1 + 1 = b.1.1 →
        bne (inCellSet A a.1.1 ((a.2.1 : ℤ) - 1)) (inCellSet A a.1.1 a.2.1) = true →
        chi p a ≠ chi p b →
        (a = c00 ∧ b = c10) ∨ (a = wU ∧ b = wL) ∨ (a = wL ∧ b = wU) := by
      intro a b hab_c hab_r hsep hne_chi
      let r := a.1.1; let c := a.2.1
      have hr_lt : r < n := by have := b.1.2; dsimp [r]; omega
      by_cases hc0 : c = 0
      · by_cases hr0 : r = 0
        · left
          constructor
          · ext; exact hr0; exact hc0
          · ext; (dsimp [c10]; omega); exact hab_c.symm.trans hc0
        · exfalso
          have ea : a = (a.1, ⟨0, Nat.succ_pos n⟩) := by ext; rfl; exact hc0
          have eb : b = (b.1, ⟨0, Nat.succ_pos n⟩) := by ext; rfl; exact hab_c.symm.trans hc0
          rw [ea, eb, chi_left p a.1 (by dsimp [r] at hr0; omega),
              chi_left p b.1 (by omega)] at hne_chi
          exact hne_chi rfl
      · by_cases hcn : c = n
        · exfalso
          by_cases hrn1 : r < n - 1
          · have ea : a = (a.1, ⟨n, Nat.lt_succ_self n⟩) := by ext; rfl; exact hcn
            have eb : b = (b.1, ⟨n, Nat.lt_succ_self n⟩) := by ext; rfl; exact hab_c.symm.trans hcn
            rw [ea, eb, chi_right p a.1 hr_lt, chi_right p b.1 (by omega)] at hne_chi
            exact hne_chi rfl
          · have hreqn : r = n - 1 := by omega
            have hleft_f : inCellSet A ((n : ℤ) - 1) ((n : ℤ) - 1) = false := by
              have h1 : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
              rw [h1, inCellSet_valid A (n - 1) (n - 1) (by omega) (by omega)]
              exact decide_eq_false htA
            have hright_f : inCellSet A ((n : ℤ) - 1) (n : ℤ) = false := by simp [inCellSet]
            dsimp [r, c] at hreqn hcn
            rw [hreqn, hcn] at hsep
            have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
            rw [hcast, hleft_f, hright_f] at hsep; simp at hsep
        · right
          have hc_lt : c < n := by have := a.2.2; dsimp [c] at *; omega
          have hc_ge : 1 ≤ c := by omega
          let u : Fin n × Fin n := (⟨r, hr_lt⟩, ⟨c - 1, by omega⟩)
          let v : Fin n × Fin n := (⟨r, hr_lt⟩, ⟨c, hc_lt⟩)
          have ea : a = (⟨r, by omega⟩, ⟨c, by omega⟩) := by ext <;> rfl
          have eb : b = (⟨r + 1, by omega⟩, ⟨c, by omega⟩) := by ext; exact hab_r.symm; exact hab_c.symm
          have hmem : s(u, v) ∈ p.edges := by
            have hst := chi_vert_step hn p hp r c hr_lt hc_ge hc_lt
            rw [← ea, ← eb] at hst
            have htr : bne (chi p a) (chi p b) = true := bne_iff_ne.mpr hne_chi
            rw [htr] at hst; exact of_decide_eq_true hst.symm
          have heq_c : ((a.2.1 : ℤ) - 1) = ((c - 1 : ℕ) : ℤ) := by dsimp [c]; omega
          rw [heq_c, inCellSet_valid A r (c - 1) hr_lt (by omega),
              inCellSet_valid A r c hr_lt hc_lt] at hsep
          have hadj : (grid n).Adj u v := grid_adj.mpr (Or.inr ⟨Or.inl (by dsimp [u, v]; omega), rfl⟩)
          have he0_eq := interior_must_be_e0 u v hadj hmem hsep
          rcases he0_vert r c hr_lt hc_ge hc_lt he0_eq with ⟨hU, hL⟩ | ⟨hL, hU⟩
          · exact Or.inl ⟨ea.trans hU, eb.trans hL⟩
          · exact Or.inr ⟨ea.trans hL, eb.trans hU⟩
    unfold bdryAdj at hbd
    split_ifs at hbd with h1 h2 h3 h4
    · rcases horiz_case w1 w2 h1.1 h1.2 hbd hdiff with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases horiz_case w2 w1 h2.1.symm h2.2 hbd hdiff.symm with ⟨hU, hL⟩ | ⟨hL, hU⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hL, hU⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hU, hL⟩))
    · rcases vert_case w1 w2 h3.1 h3.2 hbd hdiff with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases vert_case w2 w1 h4.1.symm h4.2 hbd hdiff.symm with ⟨ha, hb⟩ | ⟨hU, hL⟩ | ⟨hL, hU⟩
      · exact Or.inr (Or.inl ⟨hb, ha⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hL, hU⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hU, hL⟩))
  · -- Backward direction
    have hc00_chi : chi p c00 = false := chi_top p _
    have hc10_chi : chi p c10 = true := chi_left p _ (by dsimp [c10]; omega)
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hbd_00_10, by rw [hc00_chi, hc10_chi]; rfl⟩
    · exact ⟨by rw [bdryAdj_symm]; exact hbd_00_10, by rw [hc10_chi, hc00_chi]; rfl⟩
    · exact ⟨hbd_e0, by rw [hwU_chi, hwL_chi]; rfl⟩
    · exact ⟨by rw [bdryAdj_symm]; exact hbd_e0, by rw [hwL_chi, hwU_chi]; rfl⟩

-- Given a bridge e0 with dual corners (wU, wL), prove wU in U0 U cov(KU) and wL in L0 U cov(KL)!
lemma bridge_corners_covered {n : ℕ} (hn : 4 ≤ n)
    {S : Finset (Fin n × Fin n)}
    (hs : (⟨0, by omega⟩, ⟨0, by omega⟩) ∉ S)
    {p : (grid n).Walk (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)}
    (hp : p.IsPath) (hp_disj : ∀ v ∈ p.support, v ∉ S)
    (hp_uniq : ∀ q : (grid n).Walk _ _, q.IsPath ∧ (∀ v ∈ q.support, v ∉ S) → q = p)
    {SU SL KU KL : Finset (ℕ × ℤ)}
    (hSU_mem : ∀ y ∈ S, chi p (tlCorner y) = false → toNZ y ∈ SU)
    (hKU_mem : ∀ q, q ∈ KU ↔ q ∈ SU ∧ Reaches SU (fun x => x.1 = 0 ∨ x.2 = (n : ℤ) - 1) q)
    (hSL_mem : ∀ y ∈ S, chi p (tlCorner y) = true → toNZ y ∈ SL)
    (hKL_mem : ∀ q, q ∈ KL ↔ q ∈ SL ∧ Reaches SL (fun x => x.2 = 0 ∨ x.1 + 1 = n) q)
    (hSU_bd : ∀ q ∈ S, chi p (tlCorner q) = false → q.1.1 + 2 ≤ n ∧ 1 ≤ q.2.1)
    (hSL_bd : ∀ q ∈ S, chi p (tlCorner q) = true → 1 ≤ q.1.1 ∧ q.2.1 + 2 ≤ n)
    {e0 : Sym2 (Fin n × Fin n)} (he0 : e0 ∈ p.edges)
    {wU wL : Corner n}
    (hwU_chi : chi p wU = false) (hwL_chi : chi p wL = true)
    (hwU_inv : 1 ≤ wU.2.1 ∧ wU.1.1 < n)
    (hwL_inv : 1 ≤ wL.1.1 ∧ wL.2.1 < n)
    {A : Finset (Fin n × Fin n)}
    (hA_def : ∀ z, z ∈ A ↔ (subGraphAvoid n S e0).Reachable (⟨0, by omega⟩, ⟨0, by omega⟩) z)
    (hbd_e0 : bdryAdj A wU wL = true)
    (he0_horiz : ∀ r c (hr1 : 1 ≤ r) (hr2 : r < n) (hc : c < n),
      s((⟨r - 1, by omega⟩, ⟨c, hc⟩), (⟨r, hr2⟩, ⟨c, hc⟩)) = e0 →
      ((⟨r, by omega⟩, ⟨c, by omega⟩) = wU ∧ (⟨r, by omega⟩, ⟨c + 1, by omega⟩) = wL) ∨
      ((⟨r, by omega⟩, ⟨c, by omega⟩) = wL ∧ (⟨r, by omega⟩, ⟨c + 1, by omega⟩) = wU))
    (he0_vert : ∀ r c (hr : r < n) (hc1 : 1 ≤ c) (hc2 : c < n),
      s((⟨r, hr⟩, ⟨c - 1, by omega⟩), (⟨r, hr⟩, ⟨c, hc2⟩)) = e0 →
      ((⟨r, by omega⟩, ⟨c, by omega⟩) = wU ∧ (⟨r + 1, by omega⟩, ⟨c, by omega⟩) = wL) ∨
      ((⟨r, by omega⟩, ⟨c, by omega⟩) = wL ∧ (⟨r + 1, by omega⟩, ⟨c, by omega⟩) = wU)) :
    ((wU.1.1 = 0 ∨ wU.2.1 = n ∨ covBy (cornerToNZ wU) KU) ∧
     (wL.2.1 = 0 ∨ wL.1.1 = n ∨ covBy (cornerToNZ wL) KL)) := by
  classical
  let c00 : Corner n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let c10 : Corner n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let idx : Corner n → ℕ := fun w => w.1.1 * (n + 1) + w.2.1
  have hidx : Function.Injective idx := by
    have hmul : ∀ x y r1 r2 : ℕ, r1 < n + 1 → x < y → x * (n + 1) + r1 < y * (n + 1) + r2 := by
      intro x y r1 r2 hr1 hxy
      have h1 : (x + 1) * (n + 1) ≤ y * (n + 1) := Nat.mul_le_mul_right (n + 1) hxy
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    intro a b hab
    dsimp [idx] at hab
    rcases lt_trichotomy a.1.1 b.1.1 with hlt | heq | hgt
    · exfalso; have := hmul a.1.1 b.1.1 a.2.1 b.2.1 a.2.2 hlt; omega
    · ext; exact heq; rw [heq] at hab; omega
    · exfalso; have := hmul b.1.1 a.1.1 b.2.1 a.2.1 b.2.2 hgt; omega
  have hdiff_iff := diffChi_iff (by omega) hs hp hp_disj hp_uniq he0 hwU_chi hwL_chi
    hA_def hbd_e0 he0_horiz he0_vert
  let sameAdj : Corner n → Corner n → Bool := fun w1 w2 => bdryAdj A w1 w2 && (chi p w1 == chi p w2)
  let diffAdj : Corner n → Corner n → Bool := fun w1 w2 => bdryAdj A w1 w2 && bne (chi p w1) (chi p w2)
  have hdeg_split : ∀ w : Corner n,
      (Finset.univ.filter (fun z => sameAdj w z = true)).card +
      (Finset.univ.filter (fun z => diffAdj w z = true)).card =
      (Finset.univ.filter (fun z => bdryAdj A w z = true)).card := by
    intro w
    have hdisj : Disjoint (Finset.univ.filter (fun z => sameAdj w z = true))
        (Finset.univ.filter (fun z => diffAdj w z = true)) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [Finset.mem_filter, sameAdj, diffAdj, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1 h2
      exact h2.2.2 h1.2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext z
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sameAdj, diffAdj]
    cases bdryAdj A w z <;> cases chi p w <;> cases chi p z <;> simp
  have hsame_mod : ∀ w : Corner n,
      (Finset.univ.filter (fun z => sameAdj w z = true)).card % 2 =
      (Finset.univ.filter (fun z => diffAdj w z = true)).card % 2 := by
    intro w
    have hev := bdryAdj_deg_even A w
    have hsp := hdeg_split w
    omega
  have hc00_chi : chi p c00 = false := chi_top p _
  have hc10_chi : chi p c10 = true := chi_left p _ (by dsimp [c10]; omega)
  have hwU_ne_00 : wU ≠ c00 := fun heq => by rw [heq] at hwU_inv; dsimp [c00] at hwU_inv; omega
  -- 1. Prove wU in U0 U cov(KU) via adj0
  let adj0 : Corner n → Corner n → Bool := fun w1 w2 => sameAdj w1 w2 && !(chi p w1)
  have hadj0_irr : ∀ w, adj0 w w = false := fun w => by simp [adj0, sameAdj, bdryAdj_irrefl]
  have hadj0_sym : ∀ w1 w2, adj0 w1 w2 = adj0 w2 w1 := by
    intro w1 w2; dsimp [adj0, sameAdj]; rw [bdryAdj_symm]
    cases bdryAdj A w2 w1 <;> cases chi p w1 <;> cases chi p w2 <;> rfl
  have hadj0_eq_same : ∀ w : Corner n, chi p w = false →
      Finset.univ.filter (fun z => adj0 w z = true) =
      Finset.univ.filter (fun z => sameAdj w z = true) := by
    intro w hw; ext z; simp [adj0, hw]
  have hc00_odd : (Finset.univ.filter (fun z => adj0 c00 z = true)).card % 2 = 1 := by
    rw [hadj0_eq_same c00 hc00_chi, hsame_mod c00]
    have hset : Finset.univ.filter (fun z => diffAdj c00 z = true) = {c10} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, diffAdj]
      rw [hdiff_iff c00 z, decide_eq_true_iff]
      have h1 : c00 ≠ c10 := fun h => by have := congr_arg (fun x : Corner n => x.1.1) h; dsimp [c00, c10] at this; omega
      have h2 : c00 ≠ wU := hwU_ne_00.symm
      have h3 : c00 ≠ wL := fun h => by rw [h] at hc00_chi; rw [hc00_chi] at hwL_chi; cases hwL_chi
      tauto
    rw [hset]; simp
  have hadj0_even : ∀ v : Corner n, v ≠ c00 → v ≠ wU →
      (Finset.univ.filter (fun z => adj0 v z = true)).card % 2 = 0 := by
    intro v hv00 hvU
    by_cases hv_chi : chi p v = false
    · rw [hadj0_eq_same v hv_chi, hsame_mod v]
      have hset : Finset.univ.filter (fun z => diffAdj v z = true) = ∅ := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, diffAdj]
        rw [hdiff_iff v z, decide_eq_true_iff]
        have hv10 : v ≠ c10 := fun h => by rw [h] at hv_chi; rw [hv_chi] at hc10_chi; cases hc10_chi
        have hvL : v ≠ wL := fun h => by rw [h] at hv_chi; rw [hv_chi] at hwL_chi; cases hwL_chi
        tauto
      rw [hset]; simp
    · have hv_t : chi p v = true := Bool.eq_true_of_not_eq_false hv_chi
      have hset : Finset.univ.filter (fun z => adj0 v z = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z _; simp [adj0, hv_t]
      rw [hset]; simp
  have hreachU : ReachesV adj0 wU c00 :=
    reachesV_symm hadj0_sym (even_graph_two_odd_reaches idx hidx adj0 hadj0_irr hadj0_sym c00 wU hc00_odd hadj0_even)
  have hwalkU : ∀ w z : Corner n, ReachesV adj0 w z → z = c00 → (1 ≤ w.2.1 ∧ w.1.1 < n) →
      w.1.1 = 0 ∨ w.2.1 = n ∨ covBy (cornerToNZ w) KU := by
    intro w z hr
    induction hr with
    | refl =>
      intro hz hinv; rw [hz] at hinv; dsimp [c00] at hinv; omega
    | @step w1 w2 _ hadj0 _ ih =>
      intro hz hw1
      by_cases hb1 : w1.1.1 = 0
      · exact Or.inl hb1
      · by_cases hb2 : w1.2.1 = n
        · exact Or.inr (Or.inl hb2)
        · right; right
          have hw1_int : 1 ≤ w1.1.1 ∧ w1.1.1 < n ∧ 1 ≤ w1.2.1 ∧ w1.2.1 < n := by
            have := w1.2.2; omega
          simp only [adj0, sameAdj, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hadj0
          obtain ⟨⟨hbd12, hsame12⟩, hw1_f⟩ := hadj0
          obtain ⟨y, hyS, hy_chi, hsq1, hsq2⟩ :=
            interior_sameChi_step (by omega) hs hp hp_disj he0 hA_def hw1_int hbd12 hsame12
          rw [hw1_f] at hy_chi
          have hy_bd := hSU_bd y hyS hy_chi
          have hy_SU : toNZ y ∈ SU := hSU_mem y hyS hy_chi
          have hw2_inv : 1 ≤ w2.2.1 ∧ w2.1.1 < n := by
            unfold inSq cornerToNZ toNZ at hsq2; omega
          rcases ih hz hw2_inv with hw2_top | hw2_right | ⟨q', hq'KU, hsq'⟩
          · have hy0 : (toNZ y).1 = 0 := by unfold inSq cornerToNZ at hsq2; omega
            have hyKU : toNZ y ∈ KU :=
              (hKU_mem _).mpr ⟨hy_SU, Reaches.base hy_SU (Or.inl hy0)⟩
            exact ⟨toNZ y, hyKU, hsq1⟩
          · have hyn : (toNZ y).2 = (n : ℤ) - 1 := by
              have := y.2.2; unfold inSq cornerToNZ toNZ at hsq2; unfold toNZ; omega
            have hyKU : toNZ y ∈ KU :=
              (hKU_mem _).mpr ⟨hy_SU, Reaches.base hy_SU (Or.inr hyn)⟩
            exact ⟨toNZ y, hyKU, hsq1⟩
          · obtain ⟨_, hrq'⟩ := (hKU_mem q').mp hq'KU
            have hstep8 : Step8 (toNZ y) q' := by
              unfold inSq at hsq2 hsq'; unfold Step8; omega
            have hyKU : toNZ y ∈ KU :=
              (hKU_mem _).mpr ⟨hy_SU, Reaches.step hy_SU hstep8 hrq'⟩
            exact ⟨toNZ y, hyKU, hsq1⟩
  have hresU := hwalkU wU c00 hreachU rfl hwU_inv
  -- 2. Prove wL in L0 U cov(KL) via adj1
  have hresL : wL.2.1 = 0 ∨ wL.1.1 = n ∨ covBy (cornerToNZ wL) KL := by
    by_cases hwL_10 : wL = c10
    · left; rw [hwL_10]
    · let adj1 : Corner n → Corner n → Bool := fun w1 w2 => sameAdj w1 w2 && chi p w1
      have hadj1_irr : ∀ w, adj1 w w = false := fun w => by simp [adj1, sameAdj, bdryAdj_irrefl]
      have hadj1_sym : ∀ w1 w2, adj1 w1 w2 = adj1 w2 w1 := by
        intro w1 w2; dsimp [adj1, sameAdj]; rw [bdryAdj_symm]
        cases bdryAdj A w2 w1 <;> cases chi p w1 <;> cases chi p w2 <;> rfl
      have hadj1_eq_same : ∀ w : Corner n, chi p w = true →
          Finset.univ.filter (fun z => adj1 w z = true) =
          Finset.univ.filter (fun z => sameAdj w z = true) := by
        intro w hw; ext z; simp [adj1, hw]
      have hc10_odd : (Finset.univ.filter (fun z => adj1 c10 z = true)).card % 2 = 1 := by
        rw [hadj1_eq_same c10 hc10_chi, hsame_mod c10]
        have hset : Finset.univ.filter (fun z => diffAdj c10 z = true) = {c00} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, diffAdj]
          rw [hdiff_iff c10 z, decide_eq_true_iff]
          have h1 : c10 ≠ c00 := fun h => by have := congr_arg (fun x : Corner n => x.1.1) h; dsimp [c00, c10] at this; omega
          have h2 : c10 ≠ wU := fun h => by rw [h] at hc10_chi; rw [hc10_chi] at hwU_chi; cases hwU_chi
          have h3 : c10 ≠ wL := Ne.symm hwL_10
          tauto
        rw [hset]; simp
      have hadj1_even : ∀ v : Corner n, v ≠ c10 → v ≠ wL →
          (Finset.univ.filter (fun z => adj1 v z = true)).card % 2 = 0 := by
        intro v hv10 hvL
        by_cases hv_chi : chi p v = true
        · rw [hadj1_eq_same v hv_chi, hsame_mod v]
          have hset : Finset.univ.filter (fun z => diffAdj v z = true) = ∅ := by
            ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, diffAdj]
            rw [hdiff_iff v z, decide_eq_true_iff]
            have hv00 : v ≠ c00 := fun h => by rw [h] at hv_chi; rw [hv_chi] at hc00_chi; cases hc00_chi
            have hvU : v ≠ wU := fun h => by rw [h] at hv_chi; rw [hv_chi] at hwU_chi; cases hwU_chi
            tauto
          rw [hset]; simp
        · have hv_f : chi p v = false := Bool.eq_false_of_not_eq_true hv_chi
          have hset : Finset.univ.filter (fun z => adj1 v z = true) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro z _; simp [adj1, hv_f]
          rw [hset]; simp
      have hreachL : ReachesV adj1 wL c10 :=
        reachesV_symm hadj1_sym (even_graph_two_odd_reaches idx hidx adj1 hadj1_irr hadj1_sym c10 wL hc10_odd hadj1_even)
      have hwalkL : ∀ w z : Corner n, ReachesV adj1 w z → z = c10 → (1 ≤ w.1.1 ∧ w.2.1 < n) →
          w.2.1 = 0 ∨ w.1.1 = n ∨ covBy (cornerToNZ w) KL := by
        intro w z hr
        induction hr with
        | refl =>
          intro hz _; left; rw [hz]
        | @step w1 w2 _ hadj1 _ ih =>
          intro hz hw1
          by_cases hb1 : w1.2.1 = 0
          · exact Or.inl hb1
          · by_cases hb2 : w1.1.1 = n
            · exact Or.inr (Or.inl hb2)
            · right; right
              have hw1_int : 1 ≤ w1.1.1 ∧ w1.1.1 < n ∧ 1 ≤ w1.2.1 ∧ w1.2.1 < n := by
                have := w1.1.2; omega
              simp only [adj1, sameAdj, Bool.and_eq_true, beq_iff_eq] at hadj1
              obtain ⟨⟨hbd12, hsame12⟩, hw1_t⟩ := hadj1
              obtain ⟨y, hyS, hy_chi, hsq1, hsq2⟩ :=
                interior_sameChi_step (by omega) hs hp hp_disj he0 hA_def hw1_int hbd12 hsame12
              rw [hw1_t] at hy_chi
              have hy_bd := hSL_bd y hyS hy_chi
              have hy_SL : toNZ y ∈ SL := hSL_mem y hyS hy_chi
              have hw2_inv : 1 ≤ w2.1.1 ∧ w2.2.1 < n := by
                unfold inSq cornerToNZ toNZ at hsq2; omega
              rcases ih hz hw2_inv with hw2_left | hw2_bot | ⟨q', hq'KL, hsq'⟩
              · have hy0 : (toNZ y).2 = 0 := by
                  unfold inSq cornerToNZ toNZ at hsq2; unfold toNZ; omega
                have hyKL : toNZ y ∈ KL :=
                  (hKL_mem _).mpr ⟨hy_SL, Reaches.base hy_SL (Or.inl hy0)⟩
                exact ⟨toNZ y, hyKL, hsq1⟩
              · have hyn : (toNZ y).1 + 1 = n := by
                  have := y.1.2; unfold inSq cornerToNZ toNZ at hsq2; unfold toNZ; omega
                have hyKL : toNZ y ∈ KL :=
                  (hKL_mem _).mpr ⟨hy_SL, Reaches.base hy_SL (Or.inr hyn)⟩
                exact ⟨toNZ y, hyKL, hsq1⟩
              · obtain ⟨_, hrq'⟩ := (hKL_mem q').mp hq'KL
                have hstep8 : Step8 (toNZ y) q' := by
                  unfold inSq at hsq2 hsq'; unfold Step8; omega
                have hyKL : toNZ y ∈ KL :=
                  (hKL_mem _).mpr ⟨hy_SL, Reaches.step hy_SL hstep8 hrq'⟩
                exact ⟨toNZ y, hyKL, hsq1⟩
      exact hwalkL wL c10 hreachL rfl hwL_inv
  exact ⟨hresU, hresL⟩

-- Discrete IVT on Nat -> Bool
lemma nat_bool_ivt_ft (g : ℕ → Bool) {N : ℕ} (h0 : g 0 = false) (hN : g N = true) :
    ∃ k : ℕ, k < N ∧ g k = false ∧ g (k + 1) = true := by
  induction N with
  | zero => rw [h0] at hN; cases hN
  | succ m ih =>
    by_cases hm : g m = true
    · obtain ⟨k, hk, hkf, hkt⟩ := ih hm
      exact ⟨k, by omega, hkf, hkt⟩
    · have hmf : g m = false := by cases h : g m <;> simp_all
      exact ⟨m, by omega, hmf, hN⟩

lemma nat_bool_ivt_tf (g : ℕ → Bool) {N : ℕ} (h0 : g 0 = true) (hN : g N = false) :
    ∃ k : ℕ, k < N ∧ g k = true ∧ g (k + 1) = false := by
  induction N with
  | zero => rw [h0] at hN; cases hN
  | succ m ih =>
    by_cases hm : g m = false
    · obtain ⟨k, hk, hkt, hkf⟩ := ih hm
      exact ⟨k, by omega, hkt, hkf⟩
    · have hmt : g m = true := by cases h : g m <;> simp_all
      exact ⟨m, by omega, hmt, hN⟩

theorem primal_to_cut_only {n : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n × Fin n)}
    (huniq : UniquePath n S (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)) :
    ∃ KU KL : Finset (ℕ × ℤ), KU.card + KL.card ≤ S.card ∧ CutOnlyInst n KU KL := by
  classical
  obtain ⟨hs, ht, p, ⟨hp_path, hp_disj⟩, hp_uniq'⟩ := huniq
  have hp_uniq : ∀ q : (grid n).Walk _ _, q.IsPath ∧ (∀ v ∈ q.support, v ∉ S) → q = p :=
    fun q hq => hp_uniq' q hq
  let SU_fin := S.filter (fun q => chi p (tlCorner q) == false)
  let SL_fin := S.filter (fun q => chi p (tlCorner q) == true)
  let SU := SU_fin.image toNZ
  let SL := SL_fin.image toNZ
  let KU := SU.filter (fun q => Reaches SU (fun x => x.1 = 0 ∨ x.2 = (n : ℤ) - 1) q)
  let KL := SL.filter (fun q => Reaches SL (fun x => x.2 = 0 ∨ x.1 + 1 = n) q)
  have hSU_mem : ∀ y ∈ S, chi p (tlCorner y) = false → toNZ y ∈ SU :=
    fun y hyS hyf => Finset.mem_image_of_mem toNZ (Finset.mem_filter.mpr ⟨hyS, by simp [hyf]⟩)
  have hKU_mem : ∀ q, q ∈ KU ↔ q ∈ SU ∧ Reaches SU (fun x => x.1 = 0 ∨ x.2 = (n : ℤ) - 1) q :=
    fun q => Finset.mem_filter
  have hSL_mem : ∀ y ∈ S, chi p (tlCorner y) = true → toNZ y ∈ SL :=
    fun y hyS hyt => Finset.mem_image_of_mem toNZ (Finset.mem_filter.mpr ⟨hyS, by simp [hyt]⟩)
  have hKL_mem : ∀ q, q ∈ KL ↔ q ∈ SL ∧ Reaches SL (fun x => x.2 = 0 ∨ x.1 + 1 = n) q :=
    fun q => Finset.mem_filter
  have hcard : KU.card + KL.card ≤ S.card := by
    have h1 : KU.card ≤ SU_fin.card :=
      le_trans (Finset.card_filter_le _ _) Finset.card_image_le
    have h2 : KL.card ≤ SL_fin.card :=
      le_trans (Finset.card_filter_le _ _) Finset.card_image_le
    have hdisj : Disjoint SU_fin SL_fin := by
      rw [Finset.disjoint_left]
      intro q hU hL
      simp only [SU_fin, SL_fin, Finset.mem_filter, beq_iff_eq] at hU hL
      rw [hU.2] at hL; cases hL.2
    have hsub : SU_fin ∪ SL_fin ⊆ S :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at h3
    omega
  have hSU_bd : ∀ q ∈ S, chi p (tlCorner q) = false → q.1.1 + 2 ≤ n ∧ 1 ≤ q.2.1 := by
    intro q hqS hqf
    have hq_not_p : q ∉ p.support := fun hpq => hp_disj q hpq hqS
    have ⟨_, c10, _⟩ := chi_cell_const (by omega) p hp_path q hq_not_p
    constructor
    · by_contra hr_big
      have hr_eq : q.1.1 + 1 = n := by have := q.1.2; omega
      have e1 : (⟨q.1.1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hr_eq
      have hb := chi_bot (by omega) p ⟨q.2.1, by omega⟩ q.2.2
      rw [← e1, c10] at hb
      change chi p (tlCorner q) = true at hb
      rw [hqf] at hb; cases hb
    · by_contra hc_zero
      have hc0 : q.2.1 = 0 := by omega
      have hr_pos : 1 ≤ q.1.1 := by
        by_contra hr0
        apply hs
        have hq_eq : q = (⟨0, by omega⟩, ⟨0, by omega⟩) := by ext <;> simp <;> omega
        rwa [← hq_eq]
      have e2 : tlCorner q = (⟨q.1.1, by omega⟩, ⟨0, Nat.succ_pos n⟩) := by
        unfold tlCorner; ext; rfl; exact hc0
      have hl := chi_left p ⟨q.1.1, by omega⟩ hr_pos
      rw [← e2, hqf] at hl; cases hl
  have hSL_bd : ∀ q ∈ S, chi p (tlCorner q) = true → 1 ≤ q.1.1 ∧ q.2.1 + 2 ≤ n := by
    intro q hqS hqt
    have hq_not_p : q ∉ p.support := fun hpq => hp_disj q hpq hqS
    have ⟨c01, _, _⟩ := chi_cell_const (by omega) p hp_path q hq_not_p
    constructor
    · by_contra hr_zero
      have hr0 : q.1.1 = 0 := by omega
      have e1 : tlCorner q = (⟨0, Nat.succ_pos n⟩, ⟨q.2.1, by omega⟩) := by
        unfold tlCorner; ext; exact hr0; rfl
      have ht0 := chi_top p ⟨q.2.1, by omega⟩
      rw [← e1, hqt] at ht0; cases ht0
    · by_contra hc_big
      have hc_eq : q.2.1 + 1 = n := by have := q.2.2; omega
      have e2 : (⟨q.2.1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hc_eq
      have hr := chi_right p ⟨q.1.1, by omega⟩ q.1.2
      rw [← e2, c01] at hr
      change chi p (tlCorner q) = false at hr
      rw [hqt] at hr; cases hr
  refine ⟨KU, KL, hcard, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- KU bounds
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
    obtain ⟨hxS, hxf⟩ := Finset.mem_filter.mp hx
    simp only [beq_iff_eq] at hxf
    have := hSU_bd x hxS hxf
    have := x.2.2
    unfold toNZ; omega
  · -- KL bounds
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
    obtain ⟨hxS, hxt⟩ := Finset.mem_filter.mp hx
    simp only [beq_iff_eq] at hxt
    have := hSL_bd x hxS hxt
    have := x.1.2
    unfold toNZ; omega
  · -- KU reaches
    intro q hq; exact reaches_self_filter (Finset.mem_filter.mp hq).2
  · -- KL reaches
    intro q hq; exact reaches_self_filter (Finset.mem_filter.mp hq).2
  · -- Column cuts 1 <= c <= n - 1
    intro c hc1 hcn
    let cN := c.toNat
    have hcN_eq : (cN : ℤ) = c := by omega
    have hcN_bounds : 1 ≤ cN ∧ cN < n := by omega
    let g : ℕ → Bool := fun r =>
      if hr : r ≤ n then chi p (⟨r, by omega⟩, ⟨cN, by omega⟩) else true
    have hg0 : g 0 = false := by simp only [g, Nat.zero_le, ↓reduceDIte]; exact chi_top p ⟨cN, by omega⟩
    have hgn : g n = true := by simp only [g, le_refl, ↓reduceDIte]; exact chi_bot (by omega) p ⟨cN, by omega⟩ hcN_bounds.2
    obtain ⟨r, hr_lt, hgf, hgt⟩ := nat_bool_ivt_ft g hg0 hgn
    have hr_le : r ≤ n := by omega
    have hr1_le : r + 1 ≤ n := by omega
    simp only [g, hr_le, hr1_le, ↓reduceDIte] at hgf hgt
    let wU : Corner n := (⟨r, by omega⟩, ⟨cN, by omega⟩)
    let wL : Corner n := (⟨r + 1, by omega⟩, ⟨cN, by omega⟩)
    let u0 : Fin n × Fin n := (⟨r, hr_lt⟩, ⟨cN - 1, by omega⟩)
    let v0 : Fin n × Fin n := (⟨r, hr_lt⟩, ⟨cN, hcN_bounds.2⟩)
    let e0 : Sym2 (Fin n × Fin n) := s(u0, v0)
    have he0 : e0 ∈ p.edges := by
      have hst := chi_vert_step (by omega) p hp_path r cN hr_lt hcN_bounds.1 hcN_bounds.2
      change bne (chi p wU) (chi p wL) = decide (e0 ∈ p.edges) at hst
      rw [hgf, hgt] at hst; exact of_decide_eq_true hst.symm
    let A := Finset.univ.filter (fun z => (subGraphAvoid n S e0).Reachable (⟨0, by omega⟩, ⟨0, by omega⟩) z)
    have hA_def : ∀ z, z ∈ A ↔ (subGraphAvoid n S e0).Reachable (⟨0, by omega⟩, ⟨0, by omega⟩) z := by
      intro z; simp [A]
    have hbd_e0 : bdryAdj A wU wL = true := by
      have hv := bdryAdj_vert A r cN hr_lt (by omega)
      change bdryAdj A wU wL = bne (inCellSet A r ((cN : ℤ) - 1)) (inCellSet A r cN) at hv
      have heq_c : ((cN : ℤ) - 1) = ((cN - 1 : ℕ) : ℤ) := by omega
      rw [hv, heq_c, inCellSet_valid A r (cN - 1) hr_lt (by omega),
          inCellSet_valid A r cN hr_lt hcN_bounds.2]
      rcases bridge_endpoints_split hs hp_path hp_disj hp_uniq he0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have huA : u0 ∈ A := (hA_def u0).mpr h1
        have hvA : v0 ∉ A := fun h => h2 ((hA_def v0).mp h)
        simp [u0, v0] at huA hvA; simp [huA, hvA]
      · have hvA : v0 ∈ A := (hA_def v0).mpr h1
        have huA : u0 ∉ A := fun h => h2 ((hA_def u0).mp h)
        simp [u0, v0] at huA hvA; simp [huA, hvA]
    have he0_horiz : ∀ r' c' (hr1' : 1 ≤ r') (hr2' : r' < n) (hc' : c' < n),
        s((⟨r' - 1, by omega⟩, ⟨c', hc'⟩), (⟨r', hr2'⟩, ⟨c', hc'⟩)) = e0 →
        ((⟨r', by omega⟩, ⟨c', by omega⟩) = wU ∧ (⟨r', by omega⟩, ⟨c' + 1, by omega⟩) = wL) ∨
        ((⟨r', by omega⟩, ⟨c', by omega⟩) = wL ∧ (⟨r', by omega⟩, ⟨c' + 1, by omega⟩) = wU) := by
      intro r' c' hr1' hr2' hc' heq
      exfalso
      simp only [e0, u0, v0, Sym2.eq_iff, Prod.ext_iff, Fin.ext_iff] at heq
      omega
    have he0_vert : ∀ r' c' (hr' : r' < n) (hc1' : 1 ≤ c') (hc2' : c' < n),
        s((⟨r', hr'⟩, ⟨c' - 1, by omega⟩), (⟨r', hr'⟩, ⟨c', hc2'⟩)) = e0 →
        ((⟨r', by omega⟩, ⟨c', by omega⟩) = wU ∧ (⟨r' + 1, by omega⟩, ⟨c', by omega⟩) = wL) ∨
        ((⟨r', by omega⟩, ⟨c', by omega⟩) = wL ∧ (⟨r' + 1, by omega⟩, ⟨c', by omega⟩) = wU) := by
      intro r' c' hr' hc1' hc2' heq
      simp only [e0, u0, v0, Sym2.eq_iff, Prod.ext_iff, Fin.ext_iff] at heq
      have hrc : r' = r ∧ c' = cN := by omega
      left; constructor
      · ext; exact hrc.1; exact hrc.2
      · ext; (dsimp [wL]; omega); exact hrc.2
    obtain ⟨hcovU, hcovL⟩ := bridge_corners_covered hn hs hp_path hp_disj hp_uniq
      hSU_mem hKU_mem hSL_mem hKL_mem hSU_bd hSL_bd he0 hgf hgt
      ⟨by dsimp [wU]; exact hcN_bounds.1, by dsimp [wU]; exact hr_lt⟩
      ⟨by dsimp [wL]; omega, by dsimp [wL]; exact hcN_bounds.2⟩
      hA_def hbd_e0 he0_horiz he0_vert
    refine ⟨r, hr1_le, ?_, ?_⟩
    · rcases hcovU with hr0 | hcn_bad | hcov
      · exact Or.inl hr0
      · dsimp [wU] at hcn_bad; omega
      · right; unfold cornerToNZ at hcov; dsimp [wU] at hcov; rwa [hcN_eq] at hcov
    · rcases hcovL with hc0_bad | hrn | hcov
      · dsimp [wL] at hc0_bad; omega
      · exact Or.inl hrn
      · right; unfold cornerToNZ at hcov; dsimp [wL] at hcov; rwa [hcN_eq] at hcov
  · -- Row cuts 1 <= r <= n - 1
    intro r hr1 hrn
    let g : ℕ → Bool := fun c =>
      if hc : c ≤ n then chi p (⟨r, by omega⟩, ⟨c, by omega⟩) else false
    have hg0 : g 0 = true := by simp only [g, Nat.zero_le, ↓reduceDIte]; exact chi_left p ⟨r, by omega⟩ hr1
    have hgn : g n = false := by simp only [g, le_refl, ↓reduceDIte]; exact chi_right p ⟨r, by omega⟩ (by dsimp; omega)
    obtain ⟨c, hc_lt, hgt, hgf⟩ := nat_bool_ivt_tf g hg0 hgn
    have hc_le : c ≤ n := by omega
    have hc1_le : c + 1 ≤ n := by omega
    simp only [g, hc_le, hc1_le, ↓reduceDIte] at hgt hgf
    let wL : Corner n := (⟨r, by omega⟩, ⟨c, by omega⟩)
    let wU : Corner n := (⟨r, by omega⟩, ⟨c + 1, by omega⟩)
    let u0 : Fin n × Fin n := (⟨r - 1, by omega⟩, ⟨c, hc_lt⟩)
    let v0 : Fin n × Fin n := (⟨r, by omega⟩, ⟨c, hc_lt⟩)
    let e0 : Sym2 (Fin n × Fin n) := s(u0, v0)
    have he0 : e0 ∈ p.edges := by
      have hst := chi_horiz_step (by omega) p hp_path r c hr1 (by omega) hc_lt
      change bne (chi p wL) (chi p wU) = decide (e0 ∈ p.edges) at hst
      rw [hgt, hgf] at hst; exact of_decide_eq_true hst.symm
    let A := Finset.univ.filter (fun z => (subGraphAvoid n S e0).Reachable (⟨0, by omega⟩, ⟨0, by omega⟩) z)
    have hA_def : ∀ z, z ∈ A ↔ (subGraphAvoid n S e0).Reachable (⟨0, by omega⟩, ⟨0, by omega⟩) z := by
      intro z; simp [A]
    have hbd_e0 : bdryAdj A wU wL = true := by
      rw [bdryAdj_symm]
      have hh := bdryAdj_horiz A r c (by omega) hc_lt
      change bdryAdj A wL wU = bne (inCellSet A ((r : ℤ) - 1) c) (inCellSet A r c) at hh
      have heq_r : ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) := by omega
      rw [hh, heq_r, inCellSet_valid A (r - 1) c (by omega) hc_lt,
          inCellSet_valid A r c (by omega) hc_lt]
      rcases bridge_endpoints_split hs hp_path hp_disj hp_uniq he0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have huA : u0 ∈ A := (hA_def u0).mpr h1
        have hvA : v0 ∉ A := fun h => h2 ((hA_def v0).mp h)
        simp [u0, v0] at huA hvA; simp [huA, hvA]
      · have hvA : v0 ∈ A := (hA_def v0).mpr h1
        have huA : u0 ∉ A := fun h => h2 ((hA_def u0).mp h)
        simp [u0, v0] at huA hvA; simp [huA, hvA]
    have he0_horiz : ∀ r' c' (hr1' : 1 ≤ r') (hr2' : r' < n) (hc' : c' < n),
        s((⟨r' - 1, by omega⟩, ⟨c', hc'⟩), (⟨r', hr2'⟩, ⟨c', hc'⟩)) = e0 →
        ((⟨r', by omega⟩, ⟨c', by omega⟩) = wU ∧ (⟨r', by omega⟩, ⟨c' + 1, by omega⟩) = wL) ∨
        ((⟨r', by omega⟩, ⟨c', by omega⟩) = wL ∧ (⟨r', by omega⟩, ⟨c' + 1, by omega⟩) = wU) := by
      intro r' c' hr1' hr2' hc' heq
      simp only [e0, u0, v0, Sym2.eq_iff, Prod.ext_iff, Fin.ext_iff] at heq
      have hrc : r' = r ∧ c' = c := by omega
      right; constructor
      · ext; exact hrc.1; exact hrc.2
      · ext; exact hrc.1; (dsimp [wU]; omega)
    have he0_vert : ∀ r' c' (hr' : r' < n) (hc1' : 1 ≤ c') (hc2' : c' < n),
        s((⟨r', hr'⟩, ⟨c' - 1, by omega⟩), (⟨r', hr'⟩, ⟨c', hc2'⟩)) = e0 →
        ((⟨r', by omega⟩, ⟨c', by omega⟩) = wU ∧ (⟨r' + 1, by omega⟩, ⟨c', by omega⟩) = wL) ∨
        ((⟨r', by omega⟩, ⟨c', by omega⟩) = wL ∧ (⟨r' + 1, by omega⟩, ⟨c', by omega⟩) = wU) := by
      intro r' c' hr' hc1' hc2' heq
      exfalso
      simp only [e0, u0, v0, Sym2.eq_iff, Prod.ext_iff, Fin.ext_iff] at heq
      omega
    obtain ⟨hcovU, hcovL⟩ := bridge_corners_covered hn hs hp_path hp_disj hp_uniq
      hSU_mem hKU_mem hSL_mem hKL_mem hSU_bd hSL_bd he0 hgf hgt
      ⟨by dsimp [wU]; omega, by dsimp [wU]; omega⟩
      ⟨by dsimp [wL]; exact hr1, by dsimp [wL]; exact hc_lt⟩
      hA_def hbd_e0 he0_horiz he0_vert
    refine ⟨(c : ℤ), by omega, by omega, ?_, ?_⟩
    · rcases hcovU with hr0_bad | hcn | hcov
      · dsimp [wU] at hr0_bad; omega
      · left; dsimp [wU] at hcn; omega
      · right; unfold cornerToNZ at hcov; dsimp [wU] at hcov; exact hcov
    · rcases hcovL with hc0 | hrn_bad | hcov
      · left; dsimp [wL] at hc0; omega
      · dsimp [wL] at hrn_bad; omega
      · right; unfold cornerToNZ at hcov; dsimp [wL] at hcov; exact hcov


end Mo499752Part2

namespace Mo499752Part3

open OMA.S_mo_499752 Mo499752Part2

lemma stepDown {n : ℕ} (r c : ℕ) (hr : r + 1 < n) (hc : c < n) :
    (grid n).Adj (⟨r, by omega⟩, ⟨c, hc⟩) (⟨r + 1, hr⟩, ⟨c, hc⟩) :=
  grid_adj.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)

lemma stepRight {n : ℕ} (r c : ℕ) (hr : r < n) (hc : c + 1 < n) :
    (grid n).Adj (⟨r, hr⟩, ⟨c, by omega⟩) (⟨r, hr⟩, ⟨c + 1, hc⟩) :=
  grid_adj.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)

-- Monotone walks (coordinate sum strictly increases) are automatically simple paths
def MonoWalk {n : ℕ} : ∀ {u v : Fin n × Fin n}, (grid n).Walk u v → Prop
  | _, _, .nil => True
  | _, _, @SimpleGraph.Walk.cons _ _ a b _ _ rest =>
      a.1.1 + a.2.1 < b.1.1 + b.2.1 ∧ MonoWalk rest

lemma monoWalk_support_gt {n : ℕ} {u v : Fin n × Fin n} {w : (grid n).Walk u v}
    (hm : MonoWalk w) : ∀ x ∈ w.support.tail, u.1.1 + u.2.1 < x.1.1 + x.2.1 := by
  induction w with
  | nil => simp
  | @cons a b c _ rest ih =>
    obtain ⟨hab, hrest⟩ := hm
    intro x hx
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
    rw [← rest.cons_tail_support] at hx
    rcases List.mem_cons.mp hx with rfl | htail
    · exact hab
    · have := ih hrest x htail
      omega

lemma monoWalk_isPath {n : ℕ} {u v : Fin n × Fin n} {w : (grid n).Walk u v}
    (hm : MonoWalk w) : w.IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  induction w with
  | nil => simp
  | @cons a b c _ rest ih =>
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons]
    refine ⟨?_, ih hm.2⟩
    intro ha
    have hlt := monoWalk_support_gt hm a (by simpa [SimpleGraph.Walk.support_cons] using ha)
    omega

lemma monoWalk_append {n : ℕ} {u v z : Fin n × Fin n}
    (w1 : (grid n).Walk u v) (w2 : (grid n).Walk v z)
    (h1 : MonoWalk w1) (h2 : MonoWalk w2) : MonoWalk (w1.append w2) := by
  induction w1 with
  | nil => simpa [MonoWalk] using h2
  | @cons a b c _ rest ih => exact ⟨h1.1, ih w2 h1.2 h2⟩

lemma mem_support_append {n : ℕ} {u v z x : Fin n × Fin n}
    (w1 : (grid n).Walk u v) (w2 : (grid n).Walk v z)
    (hx : x ∈ (w1.append w2).support) : x ∈ w1.support ∨ x ∈ w2.support := by
  induction w1 with
  | nil => exact Or.inr (by simpa using hx)
  | @cons a b _ h rest ih =>
    change x ∈ (SimpleGraph.Walk.cons h (rest.append w2)).support at hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact Or.inl List.mem_cons_self
    · rcases ih w2 hrest with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem a h1)
      · exact Or.inr h2

-- Lower bound for n = 2: 1 <= S.card
lemma lower_bound_n2 {S : Finset (Fin 2 × Fin 2)}
    (huniq : UniquePath 2 S (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩)) :
    1 ≤ S.card := by
  by_contra hlt
  have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
  subst hS
  obtain ⟨_, _, p, _, hp_uniq⟩ := huniq
  let w1 : (grid 2).Walk (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) :=
    .cons (stepRight 0 0 (by omega) (by omega))
      (.cons (stepDown 0 1 (by omega) (by omega)) .nil)
  let w2 : (grid 2).Walk (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) :=
    .cons (stepDown 0 0 (by omega) (by omega))
      (.cons (stepRight 1 0 (by omega) (by omega)) .nil)
  have hw1 : w1 = p := hp_uniq w1 ⟨monoWalk_isPath ⟨by dsimp; omega, ⟨by dsimp; omega, trivial⟩⟩, by simp⟩
  have hw2 : w2 = p := hp_uniq w2 ⟨monoWalk_isPath ⟨by dsimp; omega, ⟨by dsimp; omega, trivial⟩⟩, by simp⟩
  have heq : w1.support = w2.support := congr_arg SimpleGraph.Walk.support (hw1.trans hw2.symm)
  simp [w1, w2] at heq

-- Lower bound for n = 3: 2 <= S.card
lemma lower_bound_n3 {S : Finset (Fin 3 × Fin 3)}
    (huniq : UniquePath 3 S (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨2, by omega⟩, ⟨2, by omega⟩)) :
    2 ≤ S.card := by
  by_contra hlt
  have hcard : S.card ≤ 1 := by omega
  obtain ⟨hs, ht, p, _, hp_uniq⟩ := huniq
  let u00 : Fin 3 × Fin 3 := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let u01 : Fin 3 × Fin 3 := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let u02 : Fin 3 × Fin 3 := (⟨0, by omega⟩, ⟨2, by omega⟩)
  let u10 : Fin 3 × Fin 3 := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let u11 : Fin 3 × Fin 3 := (⟨1, by omega⟩, ⟨1, by omega⟩)
  let u12 : Fin 3 × Fin 3 := (⟨1, by omega⟩, ⟨2, by omega⟩)
  let u20 : Fin 3 × Fin 3 := (⟨2, by omega⟩, ⟨0, by omega⟩)
  let u21 : Fin 3 × Fin 3 := (⟨2, by omega⟩, ⟨1, by omega⟩)
  let u22 : Fin 3 × Fin 3 := (⟨2, by omega⟩, ⟨2, by omega⟩)
  let pTop : (grid 3).Walk u00 u22 :=
    .cons (stepRight 0 0 (by omega) (by omega))
      (.cons (stepRight 0 1 (by omega) (by omega))
        (.cons (stepDown 0 2 (by omega) (by omega))
          (.cons (stepDown 1 2 (by omega) (by omega)) .nil)))
  let pBot : (grid 3).Walk u00 u22 :=
    .cons (stepDown 0 0 (by omega) (by omega))
      (.cons (stepDown 1 0 (by omega) (by omega))
        (.cons (stepRight 2 0 (by omega) (by omega))
          (.cons (stepRight 2 1 (by omega) (by omega)) .nil)))
  let pMid1 : (grid 3).Walk u00 u22 :=
    .cons (stepRight 0 0 (by omega) (by omega))
      (.cons (stepDown 0 1 (by omega) (by omega))
        (.cons (stepRight 1 1 (by omega) (by omega))
          (.cons (stepDown 1 2 (by omega) (by omega)) .nil)))
  let pMid3 : (grid 3).Walk u00 u22 :=
    .cons (stepDown 0 0 (by omega) (by omega))
      (.cons (stepRight 1 0 (by omega) (by omega))
        (.cons (stepDown 1 1 (by omega) (by omega))
          (.cons (stepRight 2 1 (by omega) (by omega)) .nil)))
  have hpTop : pTop.IsPath := monoWalk_isPath ⟨by dsimp [u00]; omega, ⟨by dsimp; omega, ⟨by dsimp; omega, ⟨by dsimp [u22]; omega, trivial⟩⟩⟩⟩
  have hpBot : pBot.IsPath := monoWalk_isPath ⟨by dsimp [u00]; omega, ⟨by dsimp; omega, ⟨by dsimp; omega, ⟨by dsimp [u22]; omega, trivial⟩⟩⟩⟩
  have hpMid1 : pMid1.IsPath := monoWalk_isPath ⟨by dsimp [u00]; omega, ⟨by dsimp; omega, ⟨by dsimp; omega, ⟨by dsimp [u22]; omega, trivial⟩⟩⟩⟩
  have hpMid3 : pMid3.IsPath := monoWalk_isPath ⟨by dsimp [u00]; omega, ⟨by dsimp; omega, ⟨by dsimp; omega, ⟨by dsimp [u22]; omega, trivial⟩⟩⟩⟩
  have huniq_mem : ∀ x y : Fin 3 × Fin 3, x ∈ S → y ≠ x → y ∉ S := by
    intro x y hx hyx hyS
    exact hyx (Finset.card_le_one.mp hcard y hyS x hx)
  by_cases h11 : u11 ∈ S
  · have h01 : u01 ∉ S := huniq_mem u11 u01 h11 (by dsimp [u01, u11]; decide)
    have h02 : u02 ∉ S := huniq_mem u11 u02 h11 (by dsimp [u02, u11]; decide)
    have h12 : u12 ∉ S := huniq_mem u11 u12 h11 (by dsimp [u12, u11]; decide)
    have h10 : u10 ∉ S := huniq_mem u11 u10 h11 (by dsimp [u10, u11]; decide)
    have h20 : u20 ∉ S := huniq_mem u11 u20 h11 (by dsimp [u20, u11]; decide)
    have h21 : u21 ∉ S := huniq_mem u11 u21 h11 (by dsimp [u21, u11]; decide)
    have e1 : pTop = p := hp_uniq pTop ⟨hpTop, by
      simp only [pTop, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro v (rfl | rfl | rfl | rfl | rfl) <;> assumption⟩
    have e2 : pBot = p := hp_uniq pBot ⟨hpBot, by
      simp only [pBot, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro v (rfl | rfl | rfl | rfl | rfl) <;> assumption⟩
    have heq := congr_arg SimpleGraph.Walk.support (e1.trans e2.symm)
    simp [pTop, pBot] at heq
  · by_cases hb : u10 ∈ S ∨ u20 ∈ S ∨ u21 ∈ S
    · have htop_disj : u01 ∉ S ∧ u02 ∉ S ∧ u12 ∉ S := by
        rcases hb with hx | hx | hx
        · exact ⟨huniq_mem u10 u01 hx (by dsimp [u10, u01]; decide),
                 huniq_mem u10 u02 hx (by dsimp [u10, u02]; decide),
                 huniq_mem u10 u12 hx (by dsimp [u10, u12]; decide)⟩
        · exact ⟨huniq_mem u20 u01 hx (by dsimp [u20, u01]; decide),
                 huniq_mem u20 u02 hx (by dsimp [u20, u02]; decide),
                 huniq_mem u20 u12 hx (by dsimp [u20, u12]; decide)⟩
        · exact ⟨huniq_mem u21 u01 hx (by dsimp [u21, u01]; decide),
                 huniq_mem u21 u02 hx (by dsimp [u21, u02]; decide),
                 huniq_mem u21 u12 hx (by dsimp [u21, u12]; decide)⟩
      obtain ⟨h01, h02, h12⟩ := htop_disj
      have e1 : pTop = p := hp_uniq pTop ⟨hpTop, by
        simp only [pTop, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro v (rfl | rfl | rfl | rfl | rfl) <;> assumption⟩
      have e2 : pMid1 = p := hp_uniq pMid1 ⟨hpMid1, by
        simp only [pMid1, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro v (rfl | rfl | rfl | rfl | rfl) <;> assumption⟩
      have heq := congr_arg SimpleGraph.Walk.support (e1.trans e2.symm)
      simp [pTop, pMid1] at heq
    · simp only [not_or] at hb
      obtain ⟨h10, h20, h21⟩ := hb
      have e1 : pBot = p := hp_uniq pBot ⟨hpBot, by
        simp only [pBot, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro v (rfl | rfl | rfl | rfl | rfl) <;> assumption⟩
      have e2 : pMid3 = p := hp_uniq pMid3 ⟨hpMid3, by
        simp only [pMid3, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro v (rfl | rfl | rfl | rfl | rfl) <;> assumption⟩
      have heq := congr_arg SimpleGraph.Walk.support (e1.trans e2.symm)
      simp [pBot, pMid3] at heq

-- Top-Right Boundary Walk and General Uniqueness Machinery
def horizWalk (n : ℕ) (hn : 2 ≤ n) (c : ℕ) (hc : c < n) :
    (grid n).Walk (⟨0, by omega⟩, ⟨c, hc⟩) (⟨0, by omega⟩, ⟨n - 1, by omega⟩) :=
  if h : c + 1 < n then
    .cons (stepRight 0 c (by omega) h) (horizWalk n hn (c + 1) h)
  else
    have hc_eq : (⟨c, hc⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    hc_eq ▸ .nil
termination_by n - c

lemma horizWalk_mono (n : ℕ) (hn : 2 ≤ n) (c : ℕ) (hc : c < n) :
    MonoWalk (horizWalk n hn c hc) := by
  unfold horizWalk
  split_ifs with h
  · exact ⟨by dsimp; omega, horizWalk_mono n hn (c + 1) h⟩
  · have hc_eq : (⟨c, hc⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    cases hc_eq
    trivial
termination_by n - c

lemma horizWalk_support_top (n : ℕ) (hn : 2 ≤ n) (c : ℕ) (hc : c < n) :
    ∀ z ∈ (horizWalk n hn c hc).support, z.1.1 = 0 := by
  unfold horizWalk
  split_ifs with h
  · intro z hz
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hrest
    · rfl
    · exact horizWalk_support_top n hn (c + 1) h z hrest
  · have hc_eq : (⟨c, hc⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    cases hc_eq
    simp
termination_by n - c

def vertWalk (n : ℕ) (hn : 2 ≤ n) (r : ℕ) (hr : r < n) :
    (grid n).Walk (⟨r, hr⟩, ⟨n - 1, by omega⟩) (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) :=
  if h : r + 1 < n then
    .cons (stepDown r (n - 1) h (by omega)) (vertWalk n hn (r + 1) h)
  else
    have hr_eq : (⟨r, hr⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    hr_eq ▸ .nil
termination_by n - r

lemma vertWalk_mono (n : ℕ) (hn : 2 ≤ n) (r : ℕ) (hr : r < n) :
    MonoWalk (vertWalk n hn r hr) := by
  unfold vertWalk
  split_ifs with h
  · exact ⟨by dsimp; omega, vertWalk_mono n hn (r + 1) h⟩
  · have hr_eq : (⟨r, hr⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    cases hr_eq
    trivial
termination_by n - r

lemma vertWalk_support_right (n : ℕ) (hn : 2 ≤ n) (r : ℕ) (hr : r < n) :
    ∀ z ∈ (vertWalk n hn r hr).support, z.2.1 = n - 1 := by
  unfold vertWalk
  split_ifs with h
  · intro z hz
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hrest
    · rfl
    · exact vertWalk_support_right n hn (r + 1) h z hrest
  · have hr_eq : (⟨r, hr⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    cases hr_eq
    simp
termination_by n - r

def trWalk (n : ℕ) (hn : 2 ≤ n) :
    (grid n).Walk (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) :=
  (horizWalk n hn 0 (by omega)).append (vertWalk n hn 0 (by omega))

lemma trWalk_isPath (n : ℕ) (hn : 2 ≤ n) : (trWalk n hn).IsPath :=
  monoWalk_isPath (monoWalk_append _ _ (horizWalk_mono n hn 0 (by omega)) (vertWalk_mono n hn 0 (by omega)))

lemma trWalk_support_tr (n : ℕ) (hn : 2 ≤ n) :
    ∀ z ∈ (trWalk n hn).support, z.1.1 = 0 ∨ z.2.1 = n - 1 := by
  intro z hz
  rcases mem_support_append _ _ hz with h1 | h2
  · exact Or.inl (horizWalk_support_top n hn 0 (by omega) z h1)
  · exact Or.inr (vertWalk_support_right n hn 0 (by omega) z h2)

lemma tr_sum_inj {n : ℕ} {a b : Fin n × Fin n}
    (ha : a.1.1 = 0 ∨ a.2.1 = n - 1) (hb : b.1.1 = 0 ∨ b.2.1 = n - 1)
    (hsum : a.1.1 + a.2.1 = b.1.1 + b.2.1) : a = b := by
  have := a.1.2; have := a.2.2; have := b.1.2; have := b.2.2
  ext <;> rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega

lemma tr_walk_unique {n : ℕ} {u t : Fin n × Fin n}
    (q1 q2 : (grid n).Walk u t)
    (hp1 : q1.IsPath) (hp2 : q2.IsPath)
    (hb1 : ∀ z ∈ q1.support, z.1.1 = 0 ∨ z.2.1 = n - 1)
    (hb2 : ∀ z ∈ q2.support, z.1.1 = 0 ∨ z.2.1 = n - 1)
    (hm1 : ∀ z ∈ q1.support, u.1.1 + u.2.1 ≤ z.1.1 + z.2.1)
    (hm2 : ∀ z ∈ q2.support, u.1.1 + u.2.1 ≤ z.1.1 + z.2.1) :
    q1 = q2 := by
  induction q1 with
  | nil =>
    cases q2 with
    | nil => rfl
    | @cons _ z _ hadj2 rest2 =>
      exfalso
      have hnd : (SimpleGraph.Walk.cons hadj2 rest2).support.Nodup := by rwa [← SimpleGraph.Walk.isPath_def]
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 rest2.end_mem_support
  | @cons a z1 _ hadj1 rest1 ih =>
    cases q2 with
    | nil =>
      exfalso
      have hnd : (SimpleGraph.Walk.cons hadj1 rest1).support.Nodup := by rwa [← SimpleGraph.Walk.isPath_def]
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 rest1.end_mem_support
    | @cons _ z2 _ hadj2 rest2 =>
      have hnd1 : (SimpleGraph.Walk.cons hadj1 rest1).support.Nodup := by rwa [← SimpleGraph.Walk.isPath_def]
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd1
      have hnd2 : (SimpleGraph.Walk.cons hadj2 rest2).support.Nodup := by rwa [← SimpleGraph.Walk.isPath_def]
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
      have hz1_mem : z1 ∈ (SimpleGraph.Walk.cons hadj1 rest1).support :=
        List.mem_cons_of_mem a rest1.start_mem_support
      have hz2_mem : z2 ∈ (SimpleGraph.Walk.cons hadj2 rest2).support :=
        List.mem_cons_of_mem a rest2.start_mem_support
      have hz1_sum : z1.1.1 + z1.2.1 = a.1.1 + a.2.1 + 1 := by
        have hge := hm1 z1 hz1_mem
        rcases grid_adj.mp hadj1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := congr_arg Fin.val h2; omega
        · have := congr_arg Fin.val h2; omega
      have hz2_sum : z2.1.1 + z2.2.1 = a.1.1 + a.2.1 + 1 := by
        have hge := hm2 z2 hz2_mem
        rcases grid_adj.mp hadj2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := congr_arg Fin.val h2; omega
        · have := congr_arg Fin.val h2; omega
      have hz_eq : z1 = z2 :=
        tr_sum_inj (hb1 z1 hz1_mem) (hb2 z2 hz2_mem) (hz1_sum.trans hz2_sum.symm)
      subst hz_eq
      have ha_tr : a.1.1 = 0 ∨ a.2.1 = n - 1 := hb1 a List.mem_cons_self
      have hm1' : ∀ x ∈ rest1.support, z1.1.1 + z1.2.1 ≤ x.1.1 + x.2.1 := by
        intro x hx
        have hx_mem : x ∈ (SimpleGraph.Walk.cons hadj1 rest1).support := List.mem_cons_of_mem a hx
        have hge := hm1 x hx_mem
        have hne_sum : a.1.1 + a.2.1 ≠ x.1.1 + x.2.1 := fun heq =>
          hnd1.1 (tr_sum_inj ha_tr (hb1 x hx_mem) heq ▸ hx)
        omega
      have hm2' : ∀ x ∈ rest2.support, z1.1.1 + z1.2.1 ≤ x.1.1 + x.2.1 := by
        intro x hx
        have hx_mem : x ∈ (SimpleGraph.Walk.cons hadj2 rest2).support := List.mem_cons_of_mem a hx
        have hge := hm2 x hx_mem
        have hne_sum : a.1.1 + a.2.1 ≠ x.1.1 + x.2.1 := fun heq =>
          hnd2.1 (tr_sum_inj ha_tr (hb2 x hx_mem) heq ▸ hx)
        omega
      have hp1' : rest1.IsPath := by rw [SimpleGraph.Walk.isPath_def]; exact hnd1.2
      have hp2' : rest2.IsPath := by rw [SimpleGraph.Walk.isPath_def]; exact hnd2.2
      have hrest : rest1 = rest2 := ih rest2 hp1' hp2'
        (fun x hx => hb1 x (List.mem_cons_of_mem a hx))
        (fun x hx => hb2 x (List.mem_cons_of_mem a hx))
        hm1' hm2'
      rw [hrest]

lemma walk_avoids_deg1 {n : ℕ} {a b : Fin n × Fin n} {S : Finset (Fin n × Fin n)}
    (q : (grid n).Walk a b) (hp : q.IsPath) (hdisj : ∀ z ∈ q.support, z ∉ S)
    (x w0 : Fin n × Fin n) (hxa : x ≠ a) (hxb : x ≠ b)
    (hdeg1 : ∀ z, (grid n).Adj x z → z ∉ S → z = w0) :
    x ∉ q.support := by
  induction q with
  | nil =>
    simp [SimpleGraph.Walk.support_nil, hxa]
  | @cons u v _ hadj rest ih =>
    have hnd : (SimpleGraph.Walk.cons hadj rest).support.Nodup := by rwa [← SimpleGraph.Walk.isPath_def]
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    by_cases hxv : x = v
    · subst hxv
      cases rest with
      | nil => exact absurd rfl hxb
      | @cons _ y _ hadj2 rest2 =>
        exfalso
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        have huS : u ∉ S := hdisj u List.mem_cons_self
        have hyS : y ∉ S := hdisj y (List.mem_cons_of_mem u (List.mem_cons_of_mem x rest2.start_mem_support))
        have huw : u = w0 := hdeg1 u hadj.symm huS
        have hyw : y = w0 := hdeg1 y hadj2 hyS
        have huy : u = y := huw.trans hyw.symm
        exact hnd.1 (List.mem_cons_of_mem x (huy ▸ rest2.start_mem_support))
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      have hp' : rest.IsPath := by rw [SimpleGraph.Walk.isPath_def]; exact hnd.2
      exact ⟨hxa, ih hp' (fun z hz => hdisj z (List.mem_cons_of_mem u hz)) hxv hxb⟩

lemma walk_avoids_ocean {n : ℕ} {a b : Fin n × Fin n}
    (q : (grid n).Walk a b) (hp : q.IsPath)
    (O : Fin n × Fin n → Prop) (hoa : ¬ O a)
    (hstep : ∀ u v, u ∈ q.support → v ∈ q.support → (grid n).Adj u v → ¬ O u → O v → u = b) :
    ∀ z ∈ q.support, ¬ O z := by
  induction q with
  | nil =>
    intro z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    rwa [hz]
  | @cons u v w hadj rest ih =>
    have hnd : (SimpleGraph.Walk.cons hadj rest).support.Nodup := by rwa [← SimpleGraph.Walk.isPath_def]
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hov : ¬ O v := by
      intro hv
      have hub : u = w := hstep u v List.mem_cons_self
        (List.mem_cons_of_mem u rest.start_mem_support) hadj hoa hv
      exact hnd.1 (hub ▸ rest.end_mem_support)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hrest
    · exact hoa
    · have hp' : rest.IsPath := by rw [SimpleGraph.Walk.isPath_def]; exact hnd.2
      exact ih hp' hov
        (fun x y hx hy => hstep x y (List.mem_cons_of_mem u hx) (List.mem_cons_of_mem u hy))
        z hrest

lemma uniquePath_of_tr_forced {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n × Fin n))
    (hS_int : ∀ z ∈ S, 1 ≤ z.1.1 ∧ z.2.1 ≤ n - 2)
    (hforce : ∀ q : (grid n).Walk (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩),
      q.IsPath → (∀ z ∈ q.support, z ∉ S) → ∀ z ∈ q.support, z.1.1 = 0 ∨ z.2.1 = n - 1) :
    UniquePath n S (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) := by
  have hs : (⟨0, by omega⟩, ⟨0, by omega⟩) ∉ S := fun h => by
    have := (hS_int _ h).1; dsimp at this; omega
  have ht : (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) ∉ S := fun h => by
    have := (hS_int _ h).2; dsimp at this; omega
  refine ⟨hs, ht, trWalk n hn, ⟨trWalk_isPath n hn, ?_⟩, ?_⟩
  · intro z hz hmem
    have hb := hS_int z hmem
    rcases trWalk_support_tr n hn z hz with h0 | hn1 <;> omega
  · rintro q ⟨hq_path, hq_disj⟩
    exact tr_walk_unique q (trWalk n hn) hq_path (trWalk_isPath n hn)
      (hforce q hq_path hq_disj) (trWalk_support_tr n hn)
      (fun z _ => by dsimp; omega) (fun z _ => by dsimp; omega)

lemma upper_bound_n2 :
    ∃ S : Finset (Fin 2 × Fin 2), S.card = 1 ∧
      UniquePath 2 S (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) := by
  let S : Finset (Fin 2 × Fin 2) := {(⟨1, by omega⟩, ⟨0, by omega⟩)}
  refine ⟨S, rfl, uniquePath_of_tr_forced (by omega) S ?_ ?_⟩
  · intro z hz; simp [S] at hz; subst hz; dsimp; omega
  · intro q _ hq_disj z hz
    have hzS : z ∉ S := hq_disj z hz
    have := z.1.2; have := z.2.2
    by_contra hnot
    apply hzS
    simp only [S, Finset.mem_singleton]
    ext <;> dsimp <;> omega

lemma upper_bound_n3 :
    ∃ S : Finset (Fin 3 × Fin 3), S.card = 2 ∧
      UniquePath 3 S (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨2, by omega⟩, ⟨2, by omega⟩) := by
  let S : Finset (Fin 3 × Fin 3) := {(⟨1, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨1, by omega⟩)}
  refine ⟨S, by decide, uniquePath_of_tr_forced (by omega) S ?_ ?_⟩
  · intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> (dsimp; omega)
  · intro q hq_path hq_disj
    let O : Fin 3 × Fin 3 → Prop := fun z => 1 ≤ z.1.1 ∧ z.2.1 ≤ 1 ∧ z ∉ S
    have hno := walk_avoids_ocean q hq_path O (by dsimp [O]; omega) ?_
    · intro z hz
      have hzO := hno z hz
      have hzS := hq_disj z hz
      have := z.2.2
      by_contra hnot
      exact hzO ⟨by omega, by omega, hzS⟩
    · intro u v hu hv hadj hnu hvO
      have huS := hq_disj u hu
      have hu_tr : u.1.1 = 0 ∨ u.2.1 = 2 := by
        have := u.2.2
        by_contra hnot
        exact hnu ⟨by omega, by omega, huS⟩
      obtain ⟨hv1, hv2, hvS⟩ := hvO
      have hv_not1 : v.1.1 ≠ 1 := by
        intro h1
        apply hvS
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        by_cases hc0 : v.2.1 = 0
        · left; ext; exact h1; exact hc0
        · right; ext; exact h1; (dsimp; omega)
      rcases grid_adj.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h2v := congr_arg Fin.val h2
        have := u.1.2; have := v.1.2
        ext <;> dsimp <;> omega
      · have h2v := congr_arg Fin.val h2
        have := u.1.2; have := v.1.2
        ext <;> dsimp <;> omega

lemma upper_bound_n4 :
    ∃ S : Finset (Fin 4 × Fin 4), S.card = 4 ∧
      UniquePath 4 S (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨3, by omega⟩, ⟨3, by omega⟩) := by
  let S : Finset (Fin 4 × Fin 4) := {
    (⟨1, by omega⟩, ⟨0, by omega⟩),
    (⟨1, by omega⟩, ⟨1, by omega⟩),
    (⟨1, by omega⟩, ⟨2, by omega⟩),
    (⟨2, by omega⟩, ⟨2, by omega⟩)
  }
  refine ⟨S, by decide, uniquePath_of_tr_forced (by omega) S ?_ ?_⟩
  · intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> (dsimp; omega)
  · intro q hq_path hq_disj
    let O : Fin 4 × Fin 4 → Prop := fun z => 1 ≤ z.1.1 ∧ z.2.1 ≤ 2 ∧ z ∉ S
    have hno := walk_avoids_ocean q hq_path O (by dsimp [O]; omega) ?_
    · intro z hz
      have hzO := hno z hz
      have hzS := hq_disj z hz
      have := z.2.2
      by_contra hnot
      exact hzO ⟨by omega, by omega, hzS⟩
    · intro u v hu hv hadj hnu hvO
      have huS := hq_disj u hu
      have hu_tr : u.1.1 = 0 ∨ u.2.1 = 3 := by
        have := u.2.2
        by_contra hnot
        exact hnu ⟨by omega, by omega, huS⟩
      obtain ⟨hv1, hv2, hvS⟩ := hvO
      have hv_not1 : v.1.1 ≠ 1 := by
        intro h1
        apply hvS
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        by_cases hc0 : v.2.1 = 0
        · left; ext; exact h1; exact hc0
        · by_cases hc1 : v.2.1 = 1
          · right; left; ext; exact h1; exact hc1
          · right; right; left; ext; exact h1; (dsimp; omega)
      have hv_not22 : ¬ (v.1.1 = 2 ∧ v.2.1 = 2) := by
        rintro ⟨hr2, hc2⟩
        apply hvS
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        right; right; right; ext; exact hr2; exact hc2
      rcases grid_adj.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h2v := congr_arg Fin.val h2
        have := u.1.2; have := v.1.2
        ext <;> dsimp <;> omega
      · have h2v := congr_arg Fin.val h2
        have := u.1.2; have := v.1.2
        ext <;> dsimp <;> omega

lemma upper_bound_ge5 (n : ℕ) (hn : 5 ≤ n) :
    ∃ S : Finset (Fin n × Fin n), S.card = 2 * n - 5 ∧
      UniquePath n S (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) := by
  let f1 : Fin (n - 3) → Fin n × Fin n := fun c => (⟨1, by omega⟩, ⟨c.1, by omega⟩)
  let f3 : Fin (n - 4) → Fin n × Fin n := fun r => (⟨r.1 + 3, by omega⟩, ⟨n - 2, by omega⟩)
  let B1 : Finset (Fin n × Fin n) := Finset.univ.image f1
  let B2 : Finset (Fin n × Fin n) := {(⟨2, by omega⟩, ⟨n - 3, by omega⟩), (⟨1, by omega⟩, ⟨n - 2, by omega⟩)}
  let B3 : Finset (Fin n × Fin n) := Finset.univ.image f3
  let S : Finset (Fin n × Fin n) := (B1 ∪ B2) ∪ B3
  have hf1_inj : Function.Injective f1 := by
    intro a b h; simp only [f1, Prod.mk.injEq, Fin.ext_iff] at h; exact Fin.ext h.2
  have hf3_inj : Function.Injective f3 := by
    intro a b h; simp only [f3, Prod.mk.injEq, Fin.ext_iff] at h; ext; omega
  have hB1_mem : ∀ z : Fin n × Fin n, z ∈ B1 ↔ z.1.1 = 1 ∧ z.2.1 < n - 3 := by
    intro z; simp only [B1, Finset.mem_image, Finset.mem_univ, true_and, f1]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨rfl, c.2⟩
    · rintro ⟨h1, h2⟩; refine ⟨⟨z.2.1, h2⟩, ?_⟩; ext; exact h1.symm; rfl
  have hB2_mem : ∀ z : Fin n × Fin n, z ∈ B2 ↔
      (z.1.1 = 2 ∧ z.2.1 = n - 3) ∨ (z.1.1 = 1 ∧ z.2.1 = n - 2) := by
    intro z; simp only [B2, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
  have hB3_mem : ∀ z : Fin n × Fin n, z ∈ B3 ↔ 3 ≤ z.1.1 ∧ z.1.1 ≤ n - 2 ∧ z.2.1 = n - 2 := by
    intro z; simp only [B3, Finset.mem_image, Finset.mem_univ, true_and, f3]
    constructor
    · rintro ⟨r, rfl⟩; dsimp; have := r.2; omega
    · rintro ⟨h1, h2, h3⟩; refine ⟨⟨z.1.1 - 3, by omega⟩, ?_⟩
      ext; (dsimp; omega); exact h3.symm
  have hS_mem : ∀ z : Fin n × Fin n, z ∈ S ↔
      (z.1.1 = 1 ∧ z.2.1 < n - 3) ∨ (z.1.1 = 2 ∧ z.2.1 = n - 3) ∨
      (z.1.1 = 1 ∧ z.2.1 = n - 2) ∨ (3 ≤ z.1.1 ∧ z.1.1 ≤ n - 2 ∧ z.2.1 = n - 2) := by
    intro z
    simp only [S, Finset.mem_union, hB1_mem, hB2_mem, hB3_mem]
    tauto
  have hcard : S.card = 2 * n - 5 := by
    have hd12 : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]; intro z h1 h2
      rw [hB1_mem] at h1; rw [hB2_mem] at h2; omega
    have hd123 : Disjoint (B1 ∪ B2) B3 := by
      rw [Finset.disjoint_left]; intro z h12 h3
      rw [Finset.mem_union, hB1_mem, hB2_mem] at h12; rw [hB3_mem] at h3; omega
    have hc1 : B1.card = n - 3 := by
      rw [Finset.card_image_of_injective _ hf1_inj, Finset.card_univ, Fintype.card_fin]
    have hc2 : B2.card = 2 := by
      apply Finset.card_pair
      intro h; have := congr_arg (fun p : Fin n × Fin n => p.1.1) h; dsimp at this; omega
    have hc3 : B3.card = n - 4 := by
      rw [Finset.card_image_of_injective _ hf3_inj, Finset.card_univ, Fintype.card_fin]
    dsimp [S]
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, hc1, hc2, hc3]
    omega
  refine ⟨S, hcard, uniquePath_of_tr_forced (by omega) S ?_ ?_⟩
  · intro z hz; rw [hS_mem] at hz; omega
  · intro q hq_path hq_disj
    let leaf1 : Fin n × Fin n := (⟨1, by omega⟩, ⟨n - 3, by omega⟩)
    let leaf2 : Fin n × Fin n := (⟨2, by omega⟩, ⟨n - 2, by omega⟩)
    have hleaf1_not : leaf1 ∉ q.support := by
      apply walk_avoids_deg1 q hq_path hq_disj leaf1 (⟨0, by omega⟩, ⟨n - 3, by omega⟩)
      · intro h; have := congr_arg (fun p : Fin n × Fin n => p.1.1) h; dsimp [leaf1] at this; omega
      · intro h; have := congr_arg (fun p : Fin n × Fin n => p.1.1) h; dsimp [leaf1] at this; omega
      · intro z hadj hzS
        rw [hS_mem] at hzS
        rcases grid_adj.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h2v := congr_arg Fin.val h2; dsimp [leaf1] at h1 h2v
          ext <;> dsimp <;> omega
        · exfalso; have h2v := congr_arg Fin.val h2; dsimp [leaf1] at h1 h2v; omega
    have hleaf2_not : leaf2 ∉ q.support := by
      apply walk_avoids_deg1 q hq_path hq_disj leaf2 (⟨2, by omega⟩, ⟨n - 1, by omega⟩)
      · intro h; have := congr_arg (fun p : Fin n × Fin n => p.1.1) h; dsimp [leaf2] at this; omega
      · intro h; have := congr_arg (fun p : Fin n × Fin n => p.2.1) h; dsimp [leaf2] at this; omega
      · intro z hadj hzS
        rw [hS_mem] at hzS
        rcases grid_adj.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exfalso; have h2v := congr_arg Fin.val h2; dsimp [leaf2] at h1 h2v; omega
        · have h2v := congr_arg Fin.val h2; dsimp [leaf2] at h1 h2v
          have := z.2.2; ext <;> dsimp <;> omega
    let O : Fin n × Fin n → Prop := fun z =>
      1 ≤ z.1.1 ∧ z.2.1 ≤ n - 2 ∧ z ∉ S ∧ z ≠ leaf1 ∧ z ≠ leaf2
    have hno := walk_avoids_ocean q hq_path O (by dsimp [O]; omega) ?_
    · intro z hz
      have hzO := hno z hz
      have hzS := hq_disj z hz
      have hz1 : z ≠ leaf1 := fun h => hleaf1_not (h ▸ hz)
      have hz2 : z ≠ leaf2 := fun h => hleaf2_not (h ▸ hz)
      have := z.2.2
      by_contra hnot
      exact hzO ⟨by omega, by omega, hzS, hz1, hz2⟩
    · intro u v hu hv hadj hnu hvO
      have huS := hq_disj u hu
      have hu1 : u ≠ leaf1 := fun h => hleaf1_not (h ▸ hu)
      have hu2 : u ≠ leaf2 := fun h => hleaf2_not (h ▸ hu)
      have hu_tr : u.1.1 = 0 ∨ u.2.1 = n - 1 := by
        have := u.2.2
        by_contra hnot
        exact hnu ⟨by omega, by omega, huS, hu1, hu2⟩
      obtain ⟨hv_r, hv_c, hvS, hv1, hv2⟩ := hvO
      rw [hS_mem] at hvS
      have hv1_coord : ¬ (v.1.1 = 1 ∧ v.2.1 = n - 3) := fun ⟨a, b⟩ =>
        hv1 (by ext; exact a; exact b)
      have hv2_coord : ¬ (v.1.1 = 2 ∧ v.2.1 = n - 2) := fun ⟨a, b⟩ =>
        hv2 (by ext; exact a; exact b)
      rcases grid_adj.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h2v := congr_arg Fin.val h2
        have := u.1.2; have := v.1.2
        ext <;> dsimp <;> omega
      · have h2v := congr_arg Fin.val h2
        have := u.1.2; have := v.1.2
        ext <;> dsimp <;> omega

theorem upper_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ S : Finset (Fin n × Fin n), S.card = f n ∧
      UniquePath n S (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) := by
  by_cases h2 : n = 2
  · subst h2; simpa [f] using upper_bound_n2
  · by_cases h3 : n = 3
    · subst h3; simpa [f] using upper_bound_n3
    · by_cases h4 : n = 4
      · subst h4; simpa [f] using upper_bound_n4
      · have h5 : 5 ≤ n := by omega
        have hf : f n = 2 * n - 5 := by unfold f; simp [h2, h3, h4]
        rw [hf]
        exact upper_bound_ge5 n h5


end Mo499752Part3

theorem OMA.solution : type_of% @OMA.S_mo_499752.main := by
  intro n hn
  refine ⟨Mo499752Part3.upper_bound n hn, ?_⟩
  rintro k ⟨S, rfl, huniq⟩
  by_cases h2 : n = 2
  · subst h2
    simpa [OMA.S_mo_499752.f] using Mo499752Part3.lower_bound_n2 huniq
  · by_cases h3 : n = 3
    · subst h3
      simpa [OMA.S_mo_499752.f] using Mo499752Part3.lower_bound_n3 huniq
    · have hn4 : 4 ≤ n := by omega
      obtain ⟨KU, KL, hcard, hinst⟩ := Mo499752Part2.primal_to_cut_only hn4 huniq
      have hcut := Mo499752Part1.cut_only_theorem hn4 hinst
      unfold OMA.S_mo_499752.f
      simp only [h2, h3, ↓reduceIte]
      omega
