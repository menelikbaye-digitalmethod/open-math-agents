import OMAStatements.S_mo_195054

namespace MO195054

open Classical
open OMA.S_mo_195054

/-- Discrete axis-parallel rectangle `[a, b) × [c, d)` in `ℤ × ℤ`. -/
private structure DRect where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

private def DRect.Nondeg (r : DRect) : Prop := r.a < r.b ∧ r.c < r.d

private def DRect.Bounded (M : ℤ) (r : DRect) : Prop :=
  -M ≤ r.a ∧ r.b ≤ M ∧ -M ≤ r.c ∧ r.d ≤ M

private def DRect.mem (r : DRect) (p q : ℤ) : Prop :=
  r.a ≤ p ∧ p < r.b ∧ r.c ≤ q ∧ q < r.d

private def DRect.flipY (r : DRect) : DRect := ⟨r.a, r.b, -r.d, -r.c⟩

private def DRect.trans (r : DRect) : DRect := ⟨r.c, r.d, r.a, r.b⟩

private def q34 {n : ℕ} (D : Fin n → DRect) (p q : ℤ) : Prop :=
  ∃ i : Fin n, (D i).mem p q

private def q29 {n : ℕ} (D : Fin n → DRect) : Prop :=
  ∀ p q : ℤ, q34 D p q → (Finset.univ.filter (fun i => (D i).mem p q)).card = 2

private def q33 (G : ℤ → ℤ → Prop) (q u v : ℤ) : Prop :=
  u < v ∧ (∀ p, u ≤ p → p < v → G p q) ∧ ¬ G (u - 1) q ∧ ¬ G v q

private def q31 (G : ℤ → ℤ → Prop) (r : DRect) : Prop :=
  r.c < r.d ∧ (∀ q, r.c ≤ q → q < r.d → q33 G q r.a r.b) ∧
    ¬ q33 G (r.c - 1) r.a r.b ∧ ¬ q33 G r.d r.a r.b

private noncomputable def q30 (G : ℤ → ℤ → Prop) (M : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.Icc (-M) M) ×ˢ ((Finset.Icc (-M) M) ×ˢ (Finset.Icc (-M) M))).filter
    (fun x => q33 G x.1 x.2.1 x.2.2 ∧ ¬ q33 G (x.1 - 1) x.2.1 x.2.2)

private noncomputable def q32 (G : ℤ → ℤ → Prop) (M : ℤ) : Finset DRect :=
  ((((Finset.Icc (-M) M) ×ˢ (Finset.Icc (-M) M)) ×ˢ
    ((Finset.Icc (-M) M) ×ˢ (Finset.Icc (-M) M))).image
      (fun x => DRect.mk x.1.1 x.1.2 x.2.1 x.2.2)).filter (q31 G)

/-! ### 1D maximal interval helpers -/

private lemma q11 (P : ℤ → Prop) (M x : ℤ)
    (hb : ∀ k, P k → -M ≤ k) :
    ∀ d : ℕ, ∀ u : ℤ, u ≤ x → u - (-M) = d → (∀ k, u ≤ k → k ≤ x → P k) →
      ∃ u₀ : ℤ, -M ≤ u₀ ∧ u₀ ≤ x ∧ (∀ k, u₀ ≤ k → k ≤ x → P k) ∧ ¬ P (u₀ - 1) := by
  intro d
  induction d with
  | zero =>
    intro u hux hd hP
    refine ⟨u, by omega, hux, hP, ?_⟩
    intro h
    have := hb (u - 1) h
    omega
  | succ d ih =>
    intro u hux hd hP
    by_cases hprev : P (u - 1)
    · apply ih (u - 1) (by omega) (by omega)
      intro k hk1 hk2
      by_cases hkeq : k = u - 1
      · rw [hkeq]; exact hprev
      · exact hP k (by omega) hk2
    · exact ⟨u, by omega, hux, hP, hprev⟩

private lemma q9 (P : ℤ → Prop) (M x : ℤ)
    (hb : ∀ k, P k → k < M) :
    ∀ d : ℕ, ∀ v : ℤ, x < v → M - v = d → (∀ k, x ≤ k → k < v → P k) →
      ∃ v₀ : ℤ, x < v₀ ∧ v₀ ≤ M ∧ (∀ k, x ≤ k → k < v₀ → P k) ∧ ¬ P v₀ := by
  intro d
  induction d with
  | zero =>
    intro v hxv hd hP
    refine ⟨v, hxv, by omega, hP, ?_⟩
    intro h
    have := hb v h
    omega
  | succ d ih =>
    intro v hxv hd hP
    by_cases hnext : P v
    · apply ih (v + 1) (by omega) (by omega)
      intro k hk1 hk2
      by_cases hkeq : k = v
      · rw [hkeq]; exact hnext
      · exact hP k hk1 (by omega)
    · exact ⟨v, hxv, by omega, hP, hnext⟩

private lemma q3 (P : ℤ → Prop) (M : ℤ)
    (hb : ∀ k, P k → -M ≤ k ∧ k < M) (x : ℤ) (hx : P x) :
    ∃ u v : ℤ, -M ≤ u ∧ u ≤ x ∧ x < v ∧ v ≤ M ∧
      (∀ k, u ≤ k → k < v → P k) ∧ ¬ P (u - 1) ∧ ¬ P v := by
  have hxB := hb x hx
  rcases q11 P M x (fun k hk => (hb k hk).1) (x - (-M)).toNat x le_rfl
      (by omega) (fun k hk1 hk2 => by have heq : k = x := by omega
                                      rw [heq]; exact hx) with
    ⟨u, hu1, hu2, huP, huN⟩
  rcases q9 P M x (fun k hk => (hb k hk).2) (M - (x + 1)).toNat (x + 1)
      (by omega) (by omega) (fun k hk1 hk2 => by have heq : k = x := by omega
                                                 rw [heq]; exact hx) with
    ⟨v, hv1, hv2, hvP, hvN⟩
  refine ⟨u, v, hu1, hu2, hv1, hv2, ?_, huN, hvN⟩
  intro k hk1 hk2
  by_cases hkx : k ≤ x
  · exact huP k hk1 hkx
  · exact hvP k (by omega) hk2

private lemma q4 (P : ℤ → Prop) {u₁ v₁ u₂ v₂ x : ℤ}
    (h₁ : (∀ k, u₁ ≤ k → k < v₁ → P k) ∧ ¬ P (u₁ - 1) ∧ ¬ P v₁)
    (h₂ : (∀ k, u₂ ≤ k → k < v₂ → P k) ∧ ¬ P (u₂ - 1) ∧ ¬ P v₂)
    (hx₁ : u₁ ≤ x ∧ x < v₁) (hx₂ : u₂ ≤ x ∧ x < v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h₂.2.1 (h₁.1 (u₂ - 1) (by omega) (by omega))
    · exact h₁.2.1 (h₂.1 (u₁ - 1) (by omega) (by omega))
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h₁.2.2 (h₂.1 v₁ (by omega) (by omega))
    · exact h₂.2.2 (h₁.1 v₂ (by omega) (by omega))

private lemma q17 {G : ℤ → ℤ → Prop} {q u₁ v₁ u₂ v₂ p : ℤ}
    (h₁ : q33 G q u₁ v₁) (h₂ : q33 G q u₂ v₂)
    (hp₁ : u₁ ≤ p ∧ p < v₁) (hp₂ : u₂ ≤ p ∧ p < v₂) :
    u₁ = u₂ ∧ v₁ = v₂ :=
  q4 (fun k => G k q) ⟨h₁.2.1, h₁.2.2.1, h₁.2.2.2⟩
    ⟨h₂.2.1, h₂.2.2.1, h₂.2.2.2⟩ hp₁ hp₂

/-! ### Properties of `q32` and `q30` -/

private lemma q14 (G : ℤ → ℤ → Prop) (M : ℤ)
    (hG : ∀ p q, G p q → -M ≤ p ∧ p < M ∧ -M ≤ q ∧ q < M) (r : DRect) :
    r ∈ q32 G M ↔ q31 G r := by
  unfold q32
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro hr
    refine ⟨?_, hr⟩
    have hcd : r.c < r.d := hr.1
    have hrun := hr.2.1 r.c le_rfl hcd
    have hab : r.a < r.b := hrun.1
    have h1 := hG r.a r.c (hrun.2.1 r.a le_rfl hab)
    have h2 := hG (r.b - 1) (r.d - 1)
      ((hr.2.1 (r.d - 1) (by omega) (by omega)).2.1 (r.b - 1) (by omega) (by omega))
    rw [Finset.mem_image]
    refine ⟨((r.a, r.b), (r.c, r.d)), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega

private lemma q13 (G : ℤ → ℤ → Prop) (M : ℤ)
    (hG : ∀ p q, G p q → -M ≤ p ∧ p < M ∧ -M ≤ q ∧ q < M) (x : ℤ × ℤ × ℤ) :
    x ∈ q30 G M ↔ q33 G x.1 x.2.1 x.2.2 ∧ ¬ q33 G (x.1 - 1) x.2.1 x.2.2 := by
  unfold q30
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro hx
    refine ⟨?_, hx⟩
    have hab : x.2.1 < x.2.2 := hx.1.1
    have h1 := hG x.2.1 x.1 (hx.1.2.1 x.2.1 le_rfl hab)
    have h2 := hG (x.2.2 - 1) x.1 (hx.1.2.1 (x.2.2 - 1) (by omega) (by omega))
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega

private lemma q16 (G : ℤ → ℤ → Prop) (M : ℤ) {r : DRect}
    (hr : r ∈ q32 G M) : r.Nondeg := by
  unfold q32 at hr
  rw [Finset.mem_filter] at hr
  exact ⟨(hr.2.2.1 r.c le_rfl hr.2.1).1, hr.2.1⟩

private lemma q12 (G : ℤ → ℤ → Prop) (M : ℤ) {r₁ r₂ : DRect}
    (h₁ : r₁ ∈ q32 G M) (h₂ : r₂ ∈ q32 G M) {p q : ℤ}
    (hp₁ : r₁.mem p q) (hp₂ : r₂.mem p q) : r₁ = r₂ := by
  unfold q32 at h₁ h₂
  rw [Finset.mem_filter] at h₁ h₂
  have hab := q17 (h₁.2.2.1 q hp₁.2.2.1 hp₁.2.2.2) (h₂.2.2.1 q hp₂.2.2.1 hp₂.2.2.2)
    ⟨hp₁.1, hp₁.2.1⟩ ⟨hp₂.1, hp₂.2.1⟩
  rcases r₁ with ⟨a₁, b₁, c₁, d₁⟩
  rcases r₂ with ⟨a₂, b₂, c₂, d₂⟩
  simp only at hab hp₁ hp₂
  rcases hab with ⟨rfl, rfl⟩
  have hcd := q4 (fun k => q33 G k a₁ b₁)
    ⟨h₁.2.2.1, h₁.2.2.2.1, h₁.2.2.2.2⟩ ⟨h₂.2.2.1, h₂.2.2.2.1, h₂.2.2.2.2⟩
    ⟨hp₁.2.2.1, hp₁.2.2.2⟩ ⟨hp₂.2.2.1, hp₂.2.2.2⟩
  dsimp only at hcd
  rcases hcd with ⟨rfl, rfl⟩
  rfl

private lemma q21 (G : ℤ → ℤ → Prop) (M : ℤ)
    (hG : ∀ p q, G p q → -M ≤ p ∧ p < M ∧ -M ≤ q ∧ q < M) (p q : ℤ) :
    (∃ r ∈ q32 G M, r.mem p q) ↔ G p q := by
  constructor
  · rintro ⟨r, hr, hmem⟩
    rw [q14 G M hG] at hr
    exact (hr.2.1 q hmem.2.2.1 hmem.2.2.2).2.1 p hmem.1 hmem.2.1
  · intro hpq
    rcases q3 (fun k => G k q) M
        (fun k hk => ⟨(hG k q hk).1, (hG k q hk).2.1⟩) p hpq with
      ⟨u, v, _, hup, hpv, _, huvP, huN, hvN⟩
    have hrun : q33 G q u v := ⟨by omega, huvP, huN, hvN⟩
    have hrunB : ∀ k, q33 G k u v → -M ≤ k ∧ k < M := by
      intro k hk
      have := hG u k (hk.2.1 u le_rfl hk.1)
      exact ⟨this.2.2.1, this.2.2.2⟩
    rcases q3 (fun k => q33 G k u v) M hrunB q hrun with
      ⟨c, d, _, hcq, hqd, _, hcdP, hcN, hdN⟩
    refine ⟨⟨u, v, c, d⟩, ?_, hup, hpv, hcq, hqd⟩
    rw [q14 G M hG]
    exact ⟨by dsimp only; omega, hcdP, hcN, hdN⟩

private lemma q1 (G : ℤ → ℤ → Prop) (M : ℤ)
    (hG : ∀ p q, G p q → -M ≤ p ∧ p < M ∧ -M ≤ q ∧ q < M) :
    (q32 G M).card = (q30 G M).card := by
  apply Finset.card_bij (fun r _ => (r.c, r.a, r.b))
  · intro r hr
    rw [q14 G M hG] at hr
    rw [q13 G M hG]
    exact ⟨hr.2.1 r.c le_rfl hr.1, hr.2.2.1⟩
  · intro r₁ h₁ r₂ h₂ heq
    rw [q14 G M hG] at h₁ h₂
    simp only [Prod.mk.injEq] at heq
    rcases r₁ with ⟨a₁, b₁, c₁, d₁⟩
    rcases r₂ with ⟨a₂, b₂, c₂, d₂⟩
    simp only at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    have hcd := q4 (fun k => q33 G k a₁ b₁)
      ⟨h₁.2.1, h₁.2.2.1, h₁.2.2.2⟩ ⟨h₂.2.1, h₂.2.2.1, h₂.2.2.2⟩
      ⟨le_rfl, h₁.1⟩ ⟨le_rfl, h₂.1⟩
    dsimp only at hcd
    rw [hcd.2]
  · intro x hx
    rw [q13 G M hG] at hx
    rcases x with ⟨q, u, v⟩
    dsimp only at hx
    have hrunB : ∀ k, q33 G k u v → -M ≤ k ∧ k < M := by
      intro k hk
      have := hG u k (hk.2.1 u le_rfl hk.1)
      exact ⟨this.2.2.1, this.2.2.2⟩
    rcases q3 (fun k => q33 G k u v) M hrunB q hx.1 with
      ⟨c, d, _, hcq, hqd, _, hcdP, hcN, hdN⟩
    have hc_eq : c = q := by
      by_contra hne
      exact hx.2 (hcdP (q - 1) (by omega) (by omega))
    subst hc_eq
    refine ⟨⟨u, v, c, d⟩, ?_, rfl⟩
    rw [q14 G M hG]
    exact ⟨hqd, hcdP, hcN, hdN⟩

private lemma q7 (G : ℤ → ℤ → Prop) (M : ℤ)
    (hG : ∀ p q, G p q → -M ≤ p ∧ p < M ∧ -M ≤ q ∧ q < M) :
    (q32 (fun p q => G p (-q - 1)) M).card = (q32 G M).card := by
  have hG' : ∀ p q, G p (-q - 1) → -M ≤ p ∧ p < M ∧ -M ≤ q ∧ q < M := by
    intro p q h
    have := hG p (-q - 1) h
    omega
  have hrun_iff : ∀ q u v, q33 (fun p q => G p (-q - 1)) q u v ↔ q33 G (-q - 1) u v := by
    intro q u v; rfl
  have hrect_iff : ∀ r : DRect, q31 (fun p q => G p (-q - 1)) r ↔ q31 G r.flipY := by
    intro r
    unfold q31 DRect.flipY
    simp only [hrun_iff]
    constructor
    · rintro ⟨hcd, hmid, hbot, htop⟩
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro q hq1 hq2
        have h := hmid (-q - 1) (by omega) (by omega)
        have heq : -(-q - 1) - 1 = q := by omega
        rwa [heq] at h
      · simpa using htop
      · have heq : -(r.c - 1) - 1 = -r.c := by omega
        rwa [heq] at hbot
    · rintro ⟨hcd, hmid, hbot, htop⟩
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro q hq1 hq2
        exact hmid (-q - 1) (by omega) (by omega)
      · have heq : -(r.c - 1) - 1 = -r.c := by omega
        rwa [heq]
      · simpa using hbot
  apply Finset.card_bij (fun r _ => r.flipY)
  · intro r hr
    rw [q14 _ M hG'] at hr
    rw [q14 _ M hG]
    exact (hrect_iff r).1 hr
  · intro r₁ _ r₂ _ h
    rcases r₁ with ⟨a₁, b₁, c₁, d₁⟩
    rcases r₂ with ⟨a₂, b₂, c₂, d₂⟩
    simp only [DRect.flipY, DRect.mk.injEq] at h
    rcases h with ⟨rfl, rfl, h1, h2⟩
    have : c₁ = c₂ := by omega
    have : d₁ = d₂ := by omega
    subst_vars; rfl
  · intro r hr
    rw [q14 _ M hG] at hr
    refine ⟨r.flipY, ?_, ?_⟩
    · rw [q14 _ M hG']
      rw [hrect_iff]
      have hff : r.flipY.flipY = r := by
        rcases r with ⟨a, b, c, d⟩
        simp [DRect.flipY]
      rwa [hff]
    · rcases r with ⟨a, b, c, d⟩
      simp [DRect.flipY]

/-! ### Double counting and core charging inequality -/

private lemma q10 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (R : α → β → Prop) (Q : β → Prop)
    (hQ : ∀ a ∈ A, ∀ b ∈ B, R a b → Q b)
    (huniq : ∀ b ∈ B, ∀ a₁ ∈ A, ∀ a₂ ∈ A, R a₁ b → R a₂ b → a₁ = a₂) :
    ∑ a ∈ A, (B.filter (R a)).card ≤ (B.filter Q).card := by
  have h1 : ∀ a ∈ A, (B.filter (R a)).card = ∑ b ∈ B, if R a b then 1 else 0 := by
    intro a _; rw [Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.card_filter]
  apply Finset.sum_le_sum
  intro b hb
  by_cases h : ∃ a ∈ A, R a b
  · rcases h with ⟨a₀, ha₀, hR₀⟩
    rw [if_pos (hQ a₀ ha₀ b hb hR₀)]
    rw [← Finset.card_filter]
    have hsub : A.filter (fun a => R a b) ⊆ {a₀} := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_singleton]
      exact huniq b hb a ha.1 a₀ ha₀ ha.2 hR₀
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · push Not at h
    have : (∑ a ∈ A, if R a b then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun a ha => if_neg (h a ha)
    rw [this]
    exact Nat.zero_le _

private def q28 {n : ℕ} (D : Fin n → DRect) (i : Fin n) : Prop :=
  ¬ q34 D ((D i).b - 1) (D i).d ∧ q34 D (D i).b (D i).d ∧ q34 D (D i).b ((D i).d - 1)

private def q26 {n : ℕ} (D : Fin n → DRect) (i : Fin n) : Prop :=
  q34 D ((D i).a - 1) (D i).d ∧ ¬ q34 D (D i).a (D i).d ∧ q34 D ((D i).a - 1) ((D i).d - 1)

private def q24 {n : ℕ} (D : Fin n → DRect) (x : ℤ × ℤ × ℤ) (i : Fin n) : Prop :=
  (D i).c = x.1 ∧ x.2.1 ≤ (D i).a ∧ (D i).b ≤ x.2.2

private def q27 {n : ℕ} (D : Fin n → DRect) (x : ℤ × ℤ × ℤ) (i : Fin n) : Prop :=
  (D i).d = x.1 ∧ (D i).b = x.2.1 ∧ q28 D i

private def q25 {n : ℕ} (D : Fin n → DRect) (x : ℤ × ℤ × ℤ) (i : Fin n) : Prop :=
  (D i).d = x.1 ∧ (D i).a = x.2.2 ∧ q26 D i

private lemma q2 {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : s.card = t.card) : (s \ t).card = (t \ s).card := by
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm] at h2
  omega

private lemma q6 {n : ℕ} (D : Fin n → DRect) (M : ℤ)
    (hG : ∀ p q, q34 D p q → -M ≤ p ∧ p < M ∧ -M ≤ q ∧ q < M)
    (h2 : q29 D) {x : ℤ × ℤ × ℤ} (hx : x ∈ q30 (q34 D) M) :
    2 ≤ (Finset.univ.filter (q24 D x)).card +
        (Finset.univ.filter (q27 D x)).card +
        (Finset.univ.filter (q25 D x)).card := by
  rw [q13 (q34 D) M hG] at hx
  rcases x with ⟨q, u, v⟩
  dsimp only at hx
  rcases hx with ⟨⟨huv, hrow, hleft0, hright0⟩, hnotprev⟩
  have hfit : ∀ (i : Fin n) (p : ℤ), u ≤ p → p < v → (D i).mem p q →
      u ≤ (D i).a ∧ (D i).b ≤ v := by
    intro i p hp1 hp2 ⟨ha, hb, hc, hd⟩
    constructor
    · by_contra hlt
      exact hleft0 ⟨i, by omega, by omega, hc, hd⟩
    · by_contra hgt
      exact hright0 ⟨i, by omega, by omega, hc, hd⟩
  by_cases hcaseA : ∃ p, u ≤ p ∧ p < v ∧ ¬ q34 D p (q - 1)
  · rcases hcaseA with ⟨p, hp1, hp2, hno⟩
    let S := Finset.univ.filter (fun i => (D i).mem p q)
    have hScard : S.card = 2 := h2 p q (hrow p hp1 hp2)
    have hsub : S ⊆ Finset.univ.filter (q24 D (q, u, v)) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      rcases hi.2 with ⟨ha, hb, hc, hd⟩
      refine ⟨Finset.mem_univ _, ?_, hfit i p hp1 hp2 ⟨ha, hb, hc, hd⟩⟩
      by_contra hne
      exact hno ⟨i, ha, hb, by omega, by omega⟩
    have hle := Finset.card_le_card hsub
    omega
  · push Not at hcaseA
    have hprev_or : q34 D (u - 1) (q - 1) ∨ q34 D v (q - 1) := by
      by_contra hneither
      push Not at hneither
      exact hnotprev ⟨huv, hcaseA, hneither.1, hneither.2⟩
    rcases hprev_or with hSW | hSE
    · -- Case B: corner (u, q)
      have hSE' : q34 D u (q - 1) := hcaseA u le_rfl huv
      have hNE' : q34 D u q := hrow u le_rfl huv
      let S_SW := Finset.univ.filter (fun i => (D i).mem (u - 1) (q - 1))
      let S_SE := Finset.univ.filter (fun i => (D i).mem u (q - 1))
      let S_NE := Finset.univ.filter (fun i => (D i).mem u q)
      have hcSW : S_SW.card = 2 := h2 (u - 1) (q - 1) hSW
      have hcSE : S_SE.card = 2 := h2 u (q - 1) hSE'
      have hcNE : S_NE.card = 2 := h2 u q hNE'
      have hd_eq : ∀ i ∈ S_SW, (D i).d = q := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rcases hi.2 with ⟨ha, hb, hc, hd⟩
        by_contra hne
        exact hleft0 ⟨i, ha, hb, by omega, by omega⟩
      have hsub1 : S_SW \ S_SE ⊆ Finset.univ.filter (q27 D (q, u, v)) := by
        intro i hi
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hi
        have hd := hd_eq i (by rw [Finset.mem_filter]; exact hi.1)
        rcases hi.1.2 with ⟨ha, hb, hc, hdi⟩
        have hnotSE : ¬ (D i).mem u (q - 1) := fun hm => hi.2 ⟨Finset.mem_univ _, hm⟩
        have hbeq : (D i).b = u := by
          by_contra hne
          exact hnotSE ⟨by omega, by omega, hc, hdi⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hd, hbeq, ?_⟩
        unfold q28
        rw [hbeq, hd]
        exact ⟨hleft0, hNE', hSE'⟩
      have hsub2 : S_SW ∩ S_SE ⊆ S_SE \ S_NE := by
        intro i hi
        rw [Finset.mem_inter] at hi
        rw [Finset.mem_sdiff]
        refine ⟨hi.2, ?_⟩
        intro hmemNE
        rw [Finset.mem_filter] at hmemNE
        have hd := hd_eq i hi.1
        rcases hmemNE.2 with ⟨_, _, _, hdi⟩
        omega
      have hsub3 : S_NE \ S_SE ⊆ Finset.univ.filter (q24 D (q, u, v)) := by
        intro i hi
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hi
        rcases hi.1.2 with ⟨ha, hb, hc, hd⟩
        have hnotSE : ¬ (D i).mem u (q - 1) := fun hm => hi.2 ⟨Finset.mem_univ _, hm⟩
        have hceq : (D i).c = q := by
          by_contra hne
          exact hnotSE ⟨ha, hb, by omega, by omega⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hceq, hfit i u le_rfl huv ⟨ha, hb, hc, hd⟩⟩
      have h1 := Finset.card_le_card hsub1
      have h2' := Finset.card_le_card hsub2
      have h3 := Finset.card_le_card hsub3
      have hdiff := q2 (hcSE.trans hcNE.symm)
      have hpart := Finset.card_sdiff_add_card_inter S_SW S_SE
      omega
    · -- Case C: corner (v, q)
      have hSW' : q34 D (v - 1) (q - 1) := hcaseA (v - 1) (by omega) (by omega)
      have hNW' : q34 D (v - 1) q := hrow (v - 1) (by omega) (by omega)
      let S_SE := Finset.univ.filter (fun i => (D i).mem v (q - 1))
      let S_SW := Finset.univ.filter (fun i => (D i).mem (v - 1) (q - 1))
      let S_NW := Finset.univ.filter (fun i => (D i).mem (v - 1) q)
      have hcSE : S_SE.card = 2 := h2 v (q - 1) hSE
      have hcSW : S_SW.card = 2 := h2 (v - 1) (q - 1) hSW'
      have hcNW : S_NW.card = 2 := h2 (v - 1) q hNW'
      have hd_eq : ∀ i ∈ S_SE, (D i).d = q := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rcases hi.2 with ⟨ha, hb, hc, hd⟩
        by_contra hne
        exact hright0 ⟨i, ha, hb, by omega, by omega⟩
      have hsub1 : S_SE \ S_SW ⊆ Finset.univ.filter (q25 D (q, u, v)) := by
        intro i hi
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hi
        have hd := hd_eq i (by rw [Finset.mem_filter]; exact hi.1)
        rcases hi.1.2 with ⟨ha, hb, hc, hdi⟩
        have hnotSW : ¬ (D i).mem (v - 1) (q - 1) := fun hm => hi.2 ⟨Finset.mem_univ _, hm⟩
        have haeq : (D i).a = v := by
          by_contra hne
          exact hnotSW ⟨by omega, by omega, hc, hdi⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hd, haeq, ?_⟩
        unfold q26
        rw [haeq, hd]
        exact ⟨hNW', hright0, hSW'⟩
      have hsub2 : S_SE ∩ S_SW ⊆ S_SW \ S_NW := by
        intro i hi
        rw [Finset.mem_inter] at hi
        rw [Finset.mem_sdiff]
        refine ⟨hi.2, ?_⟩
        intro hmemNW
        rw [Finset.mem_filter] at hmemNW
        have hd := hd_eq i hi.1
        rcases hmemNW.2 with ⟨_, _, _, hdi⟩
        omega
      have hsub3 : S_NW \ S_SW ⊆ Finset.univ.filter (q24 D (q, u, v)) := by
        intro i hi
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hi
        rcases hi.1.2 with ⟨ha, hb, hc, hd⟩
        have hnotSW : ¬ (D i).mem (v - 1) (q - 1) := fun hm => hi.2 ⟨Finset.mem_univ _, hm⟩
        have hceq : (D i).c = q := by
          by_contra hne
          exact hnotSW ⟨ha, hb, by omega, by omega⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hceq, hfit i (v - 1) (by omega) (by omega) ⟨ha, hb, hc, hd⟩⟩
      have h1 := Finset.card_le_card hsub1
      have h2' := Finset.card_le_card hsub2
      have h3 := Finset.card_le_card hsub3
      have hdiff := q2 (hcSW.trans hcNW.symm)
      have hpart := Finset.card_sdiff_add_card_inter S_SE S_SW
      omega

private lemma q20 {n : ℕ} (D : Fin n → DRect) (M : ℤ)
    (hb : ∀ i, (D i).Bounded M) :
    ∀ p q, q34 D p q → -M ≤ p ∧ p < M ∧ -M ≤ q ∧ q < M := by
  rintro p q ⟨i, h1, h2, h3, h4⟩
  rcases hb i with ⟨hb1, hb2, hb3, hb4⟩
  omega

private lemma q8 {n : ℕ} (D : Fin n → DRect) (M : ℤ)
    (hnd : ∀ i, (D i).Nondeg) (hb : ∀ i, (D i).Bounded M) (h2 : q29 D) :
    2 * (q32 (q34 D) M).card ≤
      n + (Finset.univ.filter (q28 D)).card + (Finset.univ.filter (q26 D)).card := by
  have hG := q20 D M hb
  rw [q1 (q34 D) M hG]
  have hdem : 2 * (q30 (q34 D) M).card ≤
      (∑ x ∈ q30 (q34 D) M, (Finset.univ.filter (q24 D x)).card) +
      (∑ x ∈ q30 (q34 D) M, (Finset.univ.filter (q27 D x)).card) +
      (∑ x ∈ q30 (q34 D) M, (Finset.univ.filter (q25 D x)).card) := by
    calc 2 * (q30 (q34 D) M).card
        = ∑ _x ∈ q30 (q34 D) M, 2 := by simp [mul_comm]
      _ ≤ ∑ x ∈ q30 (q34 D) M,
            ((Finset.univ.filter (q24 D x)).card +
             (Finset.univ.filter (q27 D x)).card +
             (Finset.univ.filter (q25 D x)).card) :=
          Finset.sum_le_sum fun x hx => q6 D M hG h2 hx
      _ = _ := by simp [Finset.sum_add_distrib]
  have hbot : ∑ x ∈ q30 (q34 D) M, (Finset.univ.filter (q24 D x)).card ≤ n := by
    have hle := q10 (q30 (q34 D) M) (Finset.univ : Finset (Fin n))
      (q24 D) (fun _ => True) (fun _ _ _ _ _ => trivial) ?_
    · simpa using hle
    · intro i _ x₁ hx₁ x₂ hx₂ h₁ h₂
      rw [q13 (q34 D) M hG] at hx₁ hx₂
      rcases x₁ with ⟨q₁, u₁, v₁⟩
      rcases x₂ with ⟨q₂, u₂, v₂⟩
      dsimp only [q24] at hx₁ hx₂ h₁ h₂
      rcases h₁ with ⟨hq₁, hu₁, hv₁⟩
      rcases h₂ with ⟨hq₂, hu₂, hv₂⟩
      have hq : q₁ = q₂ := by omega
      subst hq
      have hndi := (hnd i).1
      have huv := q17 hx₁.1 hx₂.1 ⟨hu₁, by omega⟩ ⟨hu₂, by omega⟩
      rcases huv with ⟨rfl, rfl⟩
      rfl
  have htr : ∑ x ∈ q30 (q34 D) M, (Finset.univ.filter (q27 D x)).card ≤
      (Finset.univ.filter (q28 D)).card := by
    apply q10 (q30 (q34 D) M) Finset.univ (q27 D) (q28 D)
    · intro _ _ _ _ h; exact h.2.2
    · intro i _ x₁ hx₁ x₂ hx₂ h₁ h₂
      rw [q13 (q34 D) M hG] at hx₁ hx₂
      rcases x₁ with ⟨q₁, u₁, v₁⟩
      rcases x₂ with ⟨q₂, u₂, v₂⟩
      dsimp only [q27] at hx₁ hx₂ h₁ h₂
      rcases h₁ with ⟨hq₁, hu₁, _⟩
      rcases h₂ with ⟨hq₂, hu₂, _⟩
      have hq : q₁ = q₂ := by omega
      have hu : u₁ = u₂ := by omega
      subst hq; subst hu
      have huv := q17 hx₁.1 hx₂.1 ⟨le_rfl, hx₁.1.1⟩ ⟨le_rfl, hx₂.1.1⟩
      rw [huv.2]
  have htl : ∑ x ∈ q30 (q34 D) M, (Finset.univ.filter (q25 D x)).card ≤
      (Finset.univ.filter (q26 D)).card := by
    apply q10 (q30 (q34 D) M) Finset.univ (q25 D) (q26 D)
    · intro _ _ _ _ h; exact h.2.2
    · intro i _ x₁ hx₁ x₂ hx₂ h₁ h₂
      rw [q13 (q34 D) M hG] at hx₁ hx₂
      rcases x₁ with ⟨q₁, u₁, v₁⟩
      rcases x₂ with ⟨q₂, u₂, v₂⟩
      dsimp only [q25] at hx₁ hx₂ h₁ h₂
      rcases h₁ with ⟨hq₁, hv₁, _⟩
      rcases h₂ with ⟨hq₂, hv₂, _⟩
      have hq : q₁ = q₂ := by omega
      have hv : v₁ = v₂ := by omega
      subst hq; subst hv
      have hu1v : u₁ < v₁ := hx₁.1.1
      have hu2v : u₂ < v₁ := hx₂.1.1
      have huv := q17 hx₁.1 hx₂.1 (p := v₁ - 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      rw [huv.1]
  omega

/-! ### Combining the 4 symmetries -/

private lemma q0 {n : ℕ} (P Q : Fin n → Prop)
    (h : ∀ i, ¬ (P i ∧ Q i)) :
    (Finset.univ.filter P).card + (Finset.univ.filter Q).card ≤ n := by
  have hdisj : Disjoint (Finset.univ.filter P) (Finset.univ.filter Q) := by
    rw [Finset.disjoint_left]
    intro i hiP hiQ
    rw [Finset.mem_filter] at hiP hiQ
    exact h i ⟨hiP.2, hiQ.2⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  exact le_trans (Finset.card_le_univ _) (by simp)

private lemma q22 {n : ℕ} (D : Fin n → DRect) (p q : ℤ) :
    q34 (fun i => (D i).flipY) p q ↔ q34 D p (-q - 1) := by
  constructor
  · rintro ⟨i, h1, h2, h3, h4⟩
    dsimp only [DRect.flipY] at h1 h2 h3 h4
    exact ⟨i, h1, h2, by omega, by omega⟩
  · rintro ⟨i, h1, h2, h3, h4⟩
    refine ⟨i, ?_⟩
    dsimp only [DRect.mem, DRect.flipY]
    omega

private lemma q23 {n : ℕ} (D : Fin n → DRect) (p q : ℤ) :
    q34 (fun i => (D i).trans) p q ↔ q34 D q p := by
  constructor
  · rintro ⟨i, h1, h2, h3, h4⟩
    exact ⟨i, h3, h4, h1, h2⟩
  · rintro ⟨i, h1, h2, h3, h4⟩
    exact ⟨i, h3, h4, h1, h2⟩

private lemma q18 {n : ℕ} {D : Fin n → DRect} (h2 : q29 D) :
    q29 (fun i => (D i).flipY) := by
  intro p q hpq
  have hfilt : Finset.univ.filter (fun i => (D i).flipY.mem p q) =
      Finset.univ.filter (fun i => (D i).mem p (-q - 1)) := by
    apply Finset.filter_congr
    intro i _
    dsimp only [DRect.mem, DRect.flipY]
    omega
  rw [hfilt]
  exact h2 p (-q - 1) ((q22 D p q).1 hpq)

private lemma q19 {n : ℕ} {D : Fin n → DRect} (h2 : q29 D) :
    q29 (fun i => (D i).trans) := by
  intro p q hpq
  have hfilt : Finset.univ.filter (fun i => (D i).trans.mem p q) =
      Finset.univ.filter (fun i => (D i).mem q p) := by
    apply Finset.filter_congr
    intro i _
    dsimp only [DRect.mem, DRect.trans]
    tauto
  rw [hfilt]
  exact h2 q p ((q23 D p q).1 hpq)

private lemma q15 {n : ℕ} (D : Fin n → DRect) (M : ℤ)
    (hnd : ∀ i, (D i).Nondeg) (hb : ∀ i, (D i).Bounded M) (h2 : q29 D) :
    ∃ S : Finset DRect, S.card ≤ n ∧
      (∀ r ∈ S, r.Nondeg) ∧
      (∀ r₁ ∈ S, ∀ r₂ ∈ S, ∀ p q, r₁.mem p q → r₂.mem p q → r₁ = r₂) ∧
      (∀ p q, (∃ r ∈ S, r.mem p q) ↔ q34 D p q) := by
  let D_fy := fun i => (D i).flipY
  let D_t := fun i => (D i).trans
  let D_tfy := fun i => (D_t i).flipY
  have hnd_fy : ∀ i, (D_fy i).Nondeg := fun i => by
    rcases hnd i with ⟨h1, h2⟩
    dsimp only [D_fy, DRect.Nondeg, DRect.flipY]; omega
  have hb_fy : ∀ i, (D_fy i).Bounded M := fun i => by
    rcases hb i with ⟨h1, h2, h3, h4⟩
    dsimp only [D_fy, DRect.Bounded, DRect.flipY]; omega
  have hnd_t : ∀ i, (D_t i).Nondeg := fun i => by
    rcases hnd i with ⟨h1, h2⟩
    dsimp only [D_t, DRect.Nondeg, DRect.trans]; omega
  have hb_t : ∀ i, (D_t i).Bounded M := fun i => by
    rcases hb i with ⟨h1, h2, h3, h4⟩
    dsimp only [D_t, DRect.Bounded, DRect.trans]; omega
  have hnd_tfy : ∀ i, (D_tfy i).Nondeg := fun i => by
    rcases hnd_t i with ⟨h1, h2⟩
    dsimp only [D_tfy, DRect.Nondeg, DRect.flipY]; omega
  have hb_tfy : ∀ i, (D_tfy i).Bounded M := fun i => by
    rcases hb_t i with ⟨h1, h2, h3, h4⟩
    dsimp only [D_tfy, DRect.Bounded, DRect.flipY]; omega
  have h2_fy : q29 D_fy := q18 h2
  have h2_t : q29 D_t := q19 h2
  have h2_tfy : q29 D_tfy := q18 h2_t
  have ineq1 := q8 D M hnd hb h2
  have ineq2 := q8 D_fy M hnd_fy hb_fy h2_fy
  have ineq3 := q8 D_t M hnd_t hb_t h2_t
  have ineq4 := q8 D_tfy M hnd_tfy hb_tfy h2_tfy
  have heq_fy : (q32 (q34 D_fy) M).card = (q32 (q34 D) M).card := by
    have hfun : q34 D_fy = fun p q => q34 D p (-q - 1) := by
      funext p q; exact propext (q22 D p q)
    rw [hfun]
    exact q7 (q34 D) M (q20 D M hb)
  have heq_tfy : (q32 (q34 D_tfy) M).card = (q32 (q34 D_t) M).card := by
    have hfun : q34 D_tfy = fun p q => q34 D_t p (-q - 1) := by
      funext p q; exact propext (q22 D_t p q)
    rw [hfun]
    exact q7 (q34 D_t) M (q20 D_t M hb_t)
  rw [heq_fy] at ineq2
  rw [heq_tfy] at ineq4
  have hpair1 : (Finset.univ.filter (q28 D)).card +
      (Finset.univ.filter (q28 D_t)).card ≤ n := by
    apply q0
    intro i ⟨hA, hB⟩
    have h1 : q34 D (D i).b ((D i).d - 1) := hA.2.2
    have h2' : ¬ q34 D_t ((D_t i).b - 1) (D_t i).d := hB.1
    dsimp only [D_t] at h2'
    rw [q23] at h2'
    dsimp only [DRect.trans] at h2'
    exact h2' h1
  have hpair2 : (Finset.univ.filter (q28 D_fy)).card +
      (Finset.univ.filter (q26 D_t)).card ≤ n := by
    apply q0
    intro i ⟨hA, hB⟩
    have h1 : q34 D_fy (D_fy i).b ((D_fy i).d - 1) := hA.2.2
    have h2' : ¬ q34 D_t (D_t i).a (D_t i).d := hB.2.1
    dsimp only [D_fy] at h1
    rw [q22] at h1
    dsimp only [DRect.flipY] at h1
    dsimp only [D_t] at h2'
    rw [q23] at h2'
    dsimp only [DRect.trans] at h2'
    have heq : -(-(D i).c - 1) - 1 = (D i).c := by omega
    rw [heq] at h1
    exact h2' h1
  have hpair3 : (Finset.univ.filter (q26 D)).card +
      (Finset.univ.filter (q28 D_tfy)).card ≤ n := by
    apply q0
    intro i ⟨hA, hB⟩
    have h1 : ¬ q34 D (D i).a (D i).d := hA.2.1
    have h2' : q34 D_tfy (D_tfy i).b ((D_tfy i).d - 1) := hB.2.2
    dsimp only [D_tfy] at h2'
    rw [q22] at h2'
    dsimp only [D_t] at h2'
    rw [q23] at h2'
    dsimp only [DRect.flipY, DRect.trans] at h2'
    have heq : -(-(D i).a - 1) - 1 = (D i).a := by omega
    rw [heq] at h2'
    exact h1 h2'
  have hpair4 : (Finset.univ.filter (q26 D_fy)).card +
      (Finset.univ.filter (q26 D_tfy)).card ≤ n := by
    apply q0
    intro i ⟨hA, hB⟩
    have h1 : q34 D_fy ((D_fy i).a - 1) ((D_fy i).d - 1) := hA.2.2
    have h2' : ¬ q34 D_tfy (D_tfy i).a (D_tfy i).d := hB.2.1
    dsimp only [D_fy] at h1
    rw [q22] at h1
    dsimp only [DRect.flipY] at h1
    dsimp only [D_tfy] at h2'
    rw [q22] at h2'
    dsimp only [D_t] at h2'
    rw [q23] at h2'
    dsimp only [DRect.flipY, DRect.trans] at h2'
    have heq1 : -(-(D i).c - 1) - 1 = (D i).c := by omega
    have heq2 : -(-(D i).a) - 1 = (D i).a - 1 := by omega
    rw [heq1] at h1
    rw [heq2] at h2'
    exact h2' h1
  have hsum : (q32 (q34 D) M).card ≤ n ∨ (q32 (q34 D_t) M).card ≤ n := by omega
  rcases hsum with hH | hV
  · refine ⟨q32 (q34 D) M, hH, ?_, ?_, ?_⟩
    · intro r hr; exact q16 (q34 D) M hr
    · intro r₁ h₁ r₂ h₂ p q hp₁ hp₂; exact q12 (q34 D) M h₁ h₂ hp₁ hp₂
    · intro p q; exact q21 (q34 D) M (q20 D M hb) p q
  · refine ⟨(q32 (q34 D_t) M).image DRect.trans, ?_, ?_, ?_, ?_⟩
    · exact le_trans Finset.card_image_le hV
    · intro r hr
      rw [Finset.mem_image] at hr
      rcases hr with ⟨r', hr', rfl⟩
      have := q16 (q34 D_t) M hr'
      unfold DRect.Nondeg DRect.trans at *; exact ⟨this.2, this.1⟩
    · intro r₁ h₁ r₂ h₂ p q hp₁ hp₂
      rw [Finset.mem_image] at h₁ h₂
      rcases h₁ with ⟨r₁', hr₁', rfl⟩
      rcases h₂ with ⟨r₂', hr₂', rfl⟩
      have heq := q12 (q34 D_t) M hr₁' hr₂'
        (p := q) (q := p) ⟨hp₁.2.2.1, hp₁.2.2.2, hp₁.1, hp₁.2.1⟩
        ⟨hp₂.2.2.1, hp₂.2.2.2, hp₂.1, hp₂.2.1⟩
      rw [heq]
    · intro p q
      constructor
      · rintro ⟨r, hr, hmem⟩
        rw [Finset.mem_image] at hr
        rcases hr with ⟨r', hr', rfl⟩
        have hgt : q34 D_t q p :=
          (q21 (q34 D_t) M (q20 D_t M hb_t) q p).1
            ⟨r', hr', hmem.2.2.1, hmem.2.2.2, hmem.1, hmem.2.1⟩
        exact (q23 D q p).1 hgt
      · intro hpq
        have hgt : q34 D_t q p := (q23 D q p).2 hpq
        rcases (q21 (q34 D_t) M (q20 D_t M hb_t) q p).2 hgt with
          ⟨r', hr', hmem'⟩
        refine ⟨r'.trans, Finset.mem_image_of_mem _ hr', ?_⟩
        exact ⟨hmem'.2.2.1, hmem'.2.2.2, hmem'.1, hmem'.2.1⟩

/-! ### Real-to-discrete bridge -/

private lemma q5 {K : ℕ} (f : Fin K ↪o ℝ) {a b : ℕ}
    (hab : a < b) (hb : b < K) {t : ℝ}
    (ht1 : f ⟨a, by omega⟩ ≤ t) (ht2 : t ≤ f ⟨b, hb⟩) :
    ∃ (p : ℕ) (hp : p + 1 < K), a ≤ p ∧ p < b ∧
      f ⟨p, by omega⟩ ≤ t ∧ t ≤ f ⟨p + 1, hp⟩ := by
  induction b with
  | zero => omega
  | succ b' ih =>
    by_cases h : f ⟨b', by omega⟩ ≤ t
    · exact ⟨b', hb, by omega, by omega, h, ht2⟩
    · push Not at h
      have ha' : a < b' := by
        by_contra hge
        have heq : a = b' := by omega
        subst heq
        linarith
      rcases ih ha' (by omega) ht1 (le_of_lt h) with ⟨p, hp, hp1, hp2, hp3, hp4⟩
      exact ⟨p, hp, hp1, by omega, hp3, hp4⟩

private lemma real_main : ∀ (n : ℕ) (R : Fin n → Rect), (∀ i, (R i).Nondeg) →
    (∀ p : ℝ × ℝ, (∀ i, p ∉ (R i).clos \ (R i).inter) → (∃ i, p ∈ (R i).clos) →
      {i : Fin n | p ∈ (R i).inter}.ncard = 2) →
    ∃ m ≤ n, ∃ S : Fin m → Rect, (∀ j, (S j).Nondeg) ∧
      (∀ j k, j ≠ k → Disjoint (S j).inter (S k).inter) ∧
      (⋃ j, (S j).clos) = ⋃ i, (R i).clos := by
  intro n R hnd h2fold
  let xsFin : Finset ℝ := Finset.univ.biUnion (fun i : Fin n => {(R i).a, (R i).b})
  let ysFin : Finset ℝ := Finset.univ.biUnion (fun i : Fin n => {(R i).c, (R i).d})
  let K := xsFin.card
  let L := ysFin.card
  let xs : Fin K ↪o ℝ := xsFin.orderEmbOfFin rfl
  let ys : Fin L ↪o ℝ := ysFin.orderEmbOfFin rfl
  have hxs_range : ∀ t ∈ xsFin, ∃ idx : Fin K, xs idx = t := by
    intro t ht
    have hmem : t ∈ Set.range xs := by
      rw [Finset.range_orderEmbOfFin]; exact ht
    exact hmem
  have hys_range : ∀ t ∈ ysFin, ∃ idx : Fin L, ys idx = t := by
    intro t ht
    have hmem : t ∈ Set.range ys := by
      rw [Finset.range_orderEmbOfFin]; exact ht
    exact hmem
  have hax : ∀ i : Fin n, ∃ idx : Fin K, xs idx = (R i).a := fun i =>
    hxs_range _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp⟩)
  have hbx : ∀ i : Fin n, ∃ idx : Fin K, xs idx = (R i).b := fun i =>
    hxs_range _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp⟩)
  have hcy : ∀ i : Fin n, ∃ idx : Fin L, ys idx = (R i).c := fun i =>
    hys_range _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp⟩)
  have hdy : ∀ i : Fin n, ∃ idx : Fin L, ys idx = (R i).d := fun i =>
    hys_range _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp⟩)
  let ia : Fin n → Fin K := fun i => (hax i).choose
  let ib : Fin n → Fin K := fun i => (hbx i).choose
  let ic : Fin n → Fin L := fun i => (hcy i).choose
  let id' : Fin n → Fin L := fun i => (hdy i).choose
  have hia : ∀ i, xs (ia i) = (R i).a := fun i => (hax i).choose_spec
  have hib : ∀ i, xs (ib i) = (R i).b := fun i => (hbx i).choose_spec
  have hic : ∀ i, ys (ic i) = (R i).c := fun i => (hcy i).choose_spec
  have hid : ∀ i, ys (id' i) = (R i).d := fun i => (hdy i).choose_spec
  let D : Fin n → DRect := fun i => ⟨(ia i : ℤ), (ib i : ℤ), (ic i : ℤ), (id' i : ℤ)⟩
  let M : ℤ := max (K : ℤ) (L : ℤ)
  have hD_nd : ∀ i, (D i).Nondeg := by
    intro i
    have h1 : ia i < ib i := by
      rw [← xs.lt_iff_lt, hia, hib]; exact (hnd i).1
    have h2 : ic i < id' i := by
      rw [← ys.lt_iff_lt, hic, hid]; exact (hnd i).2
    exact ⟨Int.ofNat_lt.2 h1, Int.ofNat_lt.2 h2⟩
  have hD_bd : ∀ i, (D i).Bounded M := by
    intro i
    have h1 := (ia i).isLt
    have h2 := (ib i).isLt
    have h3 := (ic i).isLt
    have h4 := (id' i).isLt
    dsimp only [DRect.Bounded, D, M]
    omega
  have hD_range : ∀ i, 0 ≤ (D i).a ∧ (D i).b < (K : ℤ) ∧ 0 ≤ (D i).c ∧ (D i).d < (L : ℤ) := by
    intro i
    have h2 := (ib i).isLt
    have h4 := (id' i).isLt
    dsimp only [D]
    omega
  have hD_2fold : q29 D := by
    intro p q ⟨i₀, hi₀⟩
    rcases hi₀ with ⟨hi₀1, hi₀2, hi₀3, hi₀4⟩
    have hr₀ := hD_range i₀
    have hp0 : 0 ≤ p := by omega
    have hq0 : 0 ≤ q := by omega
    have hpK : p.toNat + 1 < K := by omega
    have hqL : q.toNat + 1 < L := by omega
    let x1 : ℝ := xs ⟨p.toNat, by omega⟩
    let x2 : ℝ := xs ⟨p.toNat + 1, hpK⟩
    let y1 : ℝ := ys ⟨q.toNat, by omega⟩
    let y2 : ℝ := ys ⟨q.toNat + 1, hqL⟩
    have hxlt : x1 < x2 := xs.strictMono (by show p.toNat < p.toNat + 1; omega)
    have hylt : y1 < y2 := ys.strictMono (by show q.toNat < q.toNat + 1; omega)
    let pt : ℝ × ℝ := ((x1 + x2) / 2, (y1 + y2) / 2)
    have hpt_x : x1 < pt.1 ∧ pt.1 < x2 := ⟨by dsimp [pt]; linarith, by dsimp [pt]; linarith⟩
    have hpt_y : y1 < pt.2 ∧ pt.2 < y2 := ⟨by dsimp [pt]; linarith, by dsimp [pt]; linarith⟩
    have hmem_iff : ∀ i : Fin n, (D i).mem p q ↔ pt ∈ (R i).inter := by
      intro i
      simp only [DRect.mem, D, Rect.inter, Set.mem_ofPred_eq, ← hia, ← hib, ← hic, ← hid]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        have h1' : xs (ia i) ≤ x1 := xs.monotone (by show (ia i).val ≤ p.toNat; omega)
        have h2' : x2 ≤ xs (ib i) := xs.monotone (by show p.toNat + 1 ≤ (ib i).val; omega)
        have h3' : ys (ic i) ≤ y1 := ys.monotone (by show (ic i).val ≤ q.toNat; omega)
        have h4' : y2 ≤ ys (id' i) := ys.monotone (by show q.toNat + 1 ≤ (id' i).val; omega)
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4⟩
        have h1' : (ia i).val ≤ p.toNat := by
          by_contra hgt
          have : x2 ≤ xs (ia i) := xs.monotone (by show p.toNat + 1 ≤ (ia i).val; omega)
          linarith
        have h2' : p.toNat + 1 ≤ (ib i).val := by
          by_contra hgt
          have : xs (ib i) ≤ x1 := xs.monotone (by show (ib i).val ≤ p.toNat; omega)
          linarith
        have h3' : (ic i).val ≤ q.toNat := by
          by_contra hgt
          have : y2 ≤ ys (ic i) := ys.monotone (by show q.toNat + 1 ≤ (ic i).val; omega)
          linarith
        have h4' : q.toNat + 1 ≤ (id' i).val := by
          by_contra hgt
          have : ys (id' i) ≤ y1 := ys.monotone (by show (id' i).val ≤ q.toNat; omega)
          linarith
        omega
    have hnotbd : ∀ i : Fin n, pt ∉ (R i).clos \ (R i).inter := by
      intro i ⟨hclos, hnotint⟩
      apply hnotint
      simp only [Rect.clos, Set.mem_ofPred_eq, ← hia, ← hib, ← hic, ← hid] at hclos
      simp only [Rect.inter, Set.mem_ofPred_eq, ← hia, ← hib, ← hic, ← hid]
      have hne_x : ∀ idx : Fin K, xs idx ≠ pt.1 := by
        intro idx heq
        by_cases hle : idx.val ≤ p.toNat
        · have : xs idx ≤ x1 := xs.monotone hle
          linarith
        · have : x2 ≤ xs idx := xs.monotone (by show p.toNat + 1 ≤ idx.val; omega)
          linarith
      have hne_y : ∀ idx : Fin L, ys idx ≠ pt.2 := by
        intro idx heq
        by_cases hle : idx.val ≤ q.toNat
        · have : ys idx ≤ y1 := ys.monotone hle
          linarith
        · have : y2 ≤ ys idx := ys.monotone (by show q.toNat + 1 ≤ idx.val; omega)
          linarith
      refine ⟨lt_of_le_of_ne hclos.1 (hne_x (ia i)),
              lt_of_le_of_ne hclos.2.1 (hne_x (ib i)).symm,
              lt_of_le_of_ne hclos.2.2.1 (hne_y (ic i)),
              lt_of_le_of_ne hclos.2.2.2 (hne_y (id' i)).symm⟩
    have hex_clos : ∃ i, pt ∈ (R i).clos := by
      refine ⟨i₀, ?_⟩
      have hint := (hmem_iff i₀).1 ⟨hi₀1, hi₀2, hi₀3, hi₀4⟩
      exact ⟨le_of_lt hint.1, le_of_lt hint.2.1, le_of_lt hint.2.2.1, le_of_lt hint.2.2.2⟩
    have hncard := h2fold pt hnotbd hex_clos
    have hseteq : {i : Fin n | pt ∈ (R i).inter} =
        ((Finset.univ.filter (fun i => (D i).mem p q) : Finset (Fin n)) : Set (Fin n)) := by
      ext i
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hmem_iff i).symm
    rw [hseteq, Set.ncard_coe_finset] at hncard
    exact hncard
  rcases q15 D M hD_nd hD_bd hD_2fold with ⟨SD, hSD_card, hSD_nd, hSD_disj, hSD_cov⟩
  have hSD_range : ∀ r ∈ SD, 0 ≤ r.a ∧ r.b < (K : ℤ) ∧ 0 ≤ r.c ∧ r.d < (L : ℤ) := by
    intro r hr
    rcases hSD_nd r hr with ⟨hnd1, hnd2⟩
    have h1 : q34 D r.a r.c := (hSD_cov r.a r.c).1 ⟨r, hr, le_rfl, hnd1, le_rfl, hnd2⟩
    have h2 : q34 D (r.b - 1) (r.d - 1) :=
      (hSD_cov (r.b - 1) (r.d - 1)).1 ⟨r, hr, by omega, by omega, by omega, by omega⟩
    rcases h1 with ⟨i₁, hi₁1, hi₁2, hi₁3, hi₁4⟩
    rcases h2 with ⟨i₂, hi₂1, hi₂2, hi₂3, hi₂4⟩
    have hr₁ := hD_range i₁
    have hr₂ := hD_range i₂
    omega
  let e : Fin SD.card ≃ {r // r ∈ SD} := SD.equivFin.symm
  let toReal (r : {r // r ∈ SD}) : Rect :=
    let hr := hSD_range r.1 r.2
    let hndr := hSD_nd r.1 r.2
    ⟨xs ⟨r.1.a.toNat, by rcases hndr with ⟨h1, _⟩; omega⟩,
     xs ⟨r.1.b.toNat, by rcases hndr with ⟨h1, _⟩; omega⟩,
     ys ⟨r.1.c.toNat, by rcases hndr with ⟨_, h2⟩; omega⟩,
     ys ⟨r.1.d.toNat, by rcases hndr with ⟨_, h2⟩; omega⟩⟩
  let S : Fin SD.card → Rect := fun j => toReal (e j)
  refine ⟨SD.card, hSD_card, S, ?_, ?_, ?_⟩
  · -- Nondegenerate
    intro j
    rcases hSD_nd (e j).1 (e j).2 with ⟨hnd1, hnd2⟩
    have hrj := hSD_range (e j).1 (e j).2
    refine ⟨xs.strictMono ?_, ys.strictMono ?_⟩
    · show (e j).1.a.toNat < (e j).1.b.toNat; omega
    · show (e j).1.c.toNat < (e j).1.d.toNat; omega
  · -- Pairwise disjoint interiors
    intro j k hjk
    rw [Set.disjoint_left]
    intro pt hptj hptk
    have hrj := hSD_range (e j).1 (e j).2
    have hrk := hSD_range (e k).1 (e k).2
    rcases hSD_nd (e j).1 (e j).2 with ⟨hndj1, hndj2⟩
    rcases hSD_nd (e k).1 (e k).2 with ⟨hndk1, hndk2⟩
    have hx_ab : (e j).1.a.toNat < (e k).1.b.toNat ∧ (e k).1.a.toNat < (e j).1.b.toNat := by
      constructor
      · have hlt : xs ⟨(e j).1.a.toNat, by omega⟩ < xs ⟨(e k).1.b.toNat, by omega⟩ :=
          lt_trans hptj.1 hptk.2.1
        exact xs.lt_iff_lt.1 hlt
      · have hlt : xs ⟨(e k).1.a.toNat, by omega⟩ < xs ⟨(e j).1.b.toNat, by omega⟩ :=
          lt_trans hptk.1 hptj.2.1
        exact xs.lt_iff_lt.1 hlt
    have hy_cd : (e j).1.c.toNat < (e k).1.d.toNat ∧ (e k).1.c.toNat < (e j).1.d.toNat := by
      constructor
      · have hlt : ys ⟨(e j).1.c.toNat, by omega⟩ < ys ⟨(e k).1.d.toNat, by omega⟩ :=
          lt_trans hptj.2.2.1 hptk.2.2.2
        exact ys.lt_iff_lt.1 hlt
      · have hlt : ys ⟨(e k).1.c.toNat, by omega⟩ < ys ⟨(e j).1.d.toNat, by omega⟩ :=
          lt_trans hptk.2.2.1 hptj.2.2.2
        exact ys.lt_iff_lt.1 hlt
    let p : ℤ := max (e j).1.a (e k).1.a
    let q : ℤ := max (e j).1.c (e k).1.c
    have hmemj : (e j).1.mem p q := ⟨le_max_left _ _, by omega, le_max_left _ _, by omega⟩
    have hmemk : (e k).1.mem p q := ⟨le_max_right _ _, by omega, le_max_right _ _, by omega⟩
    have heq_r : (e j).1 = (e k).1 := hSD_disj (e j).1 (e j).2 (e k).1 (e k).2 p q hmemj hmemk
    have heq_sub : e j = e k := Subtype.ext heq_r
    exact hjk (e.injective heq_sub)
  · -- Closed union equality
    have hclos_iff : ∀ (r : DRect) (hndr : r.Nondeg)
        (hrr : 0 ≤ r.a ∧ r.b < (K : ℤ) ∧ 0 ≤ r.c ∧ r.d < (L : ℤ)) (pt : ℝ × ℝ),
        (xs ⟨r.a.toNat, by rcases hndr with ⟨h1, _⟩; omega⟩ ≤ pt.1 ∧
         pt.1 ≤ xs ⟨r.b.toNat, by rcases hndr with ⟨h1, _⟩; omega⟩ ∧
         ys ⟨r.c.toNat, by rcases hndr with ⟨_, h2⟩; omega⟩ ≤ pt.2 ∧
         pt.2 ≤ ys ⟨r.d.toNat, by rcases hndr with ⟨_, h2⟩; omega⟩) ↔
        ∃ p q : ℕ, ∃ (hp : p + 1 < K) (hq : q + 1 < L),
          r.mem (p : ℤ) (q : ℤ) ∧
          xs ⟨p, by omega⟩ ≤ pt.1 ∧ pt.1 ≤ xs ⟨p + 1, hp⟩ ∧
          ys ⟨q, by omega⟩ ≤ pt.2 ∧ pt.2 ≤ ys ⟨q + 1, hq⟩ := by
      intro r ⟨hnd1, hnd2⟩ hrr pt
      constructor
      · rintro ⟨hx1, hx2, hy1, hy2⟩
        rcases q5 xs (a := r.a.toNat) (b := r.b.toNat)
            (by omega) (by omega) hx1 hx2 with ⟨p, hp, hp1, hp2, hpx1, hpx2⟩
        rcases q5 ys (a := r.c.toNat) (b := r.d.toNat)
            (by omega) (by omega) hy1 hy2 with ⟨q, hq, hq1, hq2, hqy1, hqy2⟩
        refine ⟨p, q, hp, hq, ⟨by omega, by omega, by omega, by omega⟩,
          hpx1, hpx2, hqy1, hqy2⟩
      · rintro ⟨p, q, hp, hq, ⟨hm1, hm2, hm3, hm4⟩, hpx1, hpx2, hqy1, hqy2⟩
        have hxa : xs ⟨r.a.toNat, by omega⟩ ≤ xs ⟨p, by omega⟩ :=
          xs.monotone (by show r.a.toNat ≤ p; omega)
        have hxb : xs ⟨p + 1, hp⟩ ≤ xs ⟨r.b.toNat, by omega⟩ :=
          xs.monotone (by show p + 1 ≤ r.b.toNat; omega)
        have hyc : ys ⟨r.c.toNat, by omega⟩ ≤ ys ⟨q, by omega⟩ :=
          ys.monotone (by show r.c.toNat ≤ q; omega)
        have hyd : ys ⟨q + 1, hq⟩ ≤ ys ⟨r.d.toNat, by omega⟩ :=
          ys.monotone (by show q + 1 ≤ r.d.toNat; omega)
        exact ⟨le_trans hxa hpx1, le_trans hpx2 hxb, le_trans hyc hqy1, le_trans hqy2 hyd⟩
    ext pt
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      have h1 := (hclos_iff (e j).1 (hSD_nd _ (e j).2) (hSD_range _ (e j).2) pt).1 hj
      rcases h1 with ⟨p, q, hp, hq, hmem, hpx1, hpx2, hqy1, hqy2⟩
      rcases (hSD_cov (p : ℤ) (q : ℤ)).1 ⟨(e j).1, (e j).2, hmem⟩ with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have h2 := (hclos_iff (D i) (hD_nd i) (hD_range i) pt).2
        ⟨p, q, hp, hq, hi, hpx1, hpx2, hqy1, hqy2⟩
      simpa only [Rect.clos, Set.mem_ofPred_eq, D, Int.toNat_natCast, Fin.eta, hia, hib, hic, hid]
        using h2
    · rintro ⟨i, hi⟩
      have hi' : xs ⟨(D i).a.toNat, by rcases hD_nd i with ⟨h1, _⟩; have := hD_range i; omega⟩ ≤ pt.1 ∧
          pt.1 ≤ xs ⟨(D i).b.toNat, by rcases hD_nd i with ⟨h1, _⟩; have := hD_range i; omega⟩ ∧
          ys ⟨(D i).c.toNat, by rcases hD_nd i with ⟨_, h2⟩; have := hD_range i; omega⟩ ≤ pt.2 ∧
          pt.2 ≤ ys ⟨(D i).d.toNat, by rcases hD_nd i with ⟨_, h2⟩; have := hD_range i; omega⟩ := by
        simpa only [Rect.clos, Set.mem_ofPred_eq, D, Int.toNat_natCast, Fin.eta, hia, hib, hic, hid]
          using hi
      rcases (hclos_iff (D i) (hD_nd i) (hD_range i) pt).1 hi' with
        ⟨p, q, hp, hq, hmem, hpx1, hpx2, hqy1, hqy2⟩
      rcases (hSD_cov (p : ℤ) (q : ℤ)).2 ⟨i, hmem⟩ with ⟨r, hr, hrmem⟩
      refine ⟨e.symm ⟨r, hr⟩, ?_⟩
      have heq : e (e.symm ⟨r, hr⟩) = ⟨r, hr⟩ := e.apply_symm_apply _
      show pt ∈ (toReal (e (e.symm ⟨r, hr⟩))).clos
      rw [heq]
      exact (hclos_iff r (hSD_nd r hr) (hSD_range r hr) pt).2
        ⟨p, q, hp, hq, hrmem, hpx1, hpx2, hqy1, hqy2⟩

end MO195054

theorem OMA.solution : type_of% @OMA.S_mo_195054.main := MO195054.real_main
