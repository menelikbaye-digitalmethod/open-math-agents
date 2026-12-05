import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R2

namespace OMA.S142rc

/-- The cyclic pair set. -/
def Lset (m : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => ∃ c ∈ A, ∃ d ∈ A,
    Nat.ModEq m (p.1 + c) (2 * p.2) ∧
    Nat.ModEq m (p.2 + d) (2 * c))

/-- The increasing progression pair set. -/
def Rset (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => p.1 < p.2 ∧
    ∀ i ∈ Finset.range 4, p.1 + i * (p.2 - p.1) ∈ A)

/-- Reverse an increasing progression: send its first two terms to its last two, reversed. -/
def flipMap (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 3 * (p.2 - p.1), p.1 + 2 * (p.2 - p.1))

lemma mem_L {N m : ℕ} {A : Finset ℕ} (hm : 2 * N < m) (hA : A ⊆ Finset.Icc 1 N) (a b : ℕ) :
    (a, b) ∈ Lset m A ↔
      a ∈ A ∧ b ∈ A ∧ ∃ c ∈ A, ∃ d ∈ A, a + c = 2 * b ∧ b + d = 2 * c := by
  simp only [Lset, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨ha, hb⟩, c, hc, d, hd, h1, h2⟩
    have ha' := Finset.mem_Icc.mp (hA ha)
    have hb' := Finset.mem_Icc.mp (hA hb)
    have hc' := Finset.mem_Icc.mp (hA hc)
    have hd' := Finset.mem_Icc.mp (hA hd)
    exact ⟨ha, hb, c, hc, d, hd, h1.eq_of_lt_of_lt (by omega) (by omega),
      h2.eq_of_lt_of_lt (by omega) (by omega)⟩
  · rintro ⟨ha, hb, c, hc, d, hd, h1, h2⟩
    refine ⟨⟨ha, hb⟩, c, hc, d, hd, ?_, ?_⟩
    · rw [h1]
    · rw [h2]

lemma mem_R {A : Finset ℕ} (x y : ℕ) :
    (x, y) ∈ Rset A ↔
      x ∈ A ∧ y ∈ A ∧ x < y ∧ x + 2 * (y - x) ∈ A ∧ x + 3 * (y - x) ∈ A := by
  simp only [Rset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨hx, hy⟩, hlt, h⟩
    exact ⟨hx, hy, hlt, h 2 (by norm_num), h 3 (by norm_num)⟩
  · rintro ⟨hx, hy, hlt, h2, h3⟩
    refine ⟨⟨hx, hy⟩, hlt, ?_⟩
    intro i hi
    interval_cases i
    · have e : x + 0 * (y - x) = x := by omega
      rw [e]; exact hx
    · have e : x + 1 * (y - x) = y := by omega
      rw [e]; exact hy
    · exact h2
    · exact h3

lemma L_eq {N m : ℕ} {A : Finset ℕ} (hm : 2 * N < m) (hA : A ⊆ Finset.Icc 1 N) :
    Lset m A = A.image (fun x : ℕ => (x, x)) ∪ (Rset A ∪ (Rset A).image flipMap) := by
  ext ⟨a, b⟩
  rw [mem_L hm hA]
  constructor
  · rintro ⟨ha, hb, c, hc, d, hd, h1, h2⟩
    rcases lt_trichotomy a b with hlt | heq | hgt
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
      rw [mem_R]
      refine ⟨ha, hb, hlt, ?_, ?_⟩
      · have e : a + 2 * (b - a) = c := by omega
        rw [e]; exact hc
      · have e : a + 3 * (b - a) = d := by omega
        rw [e]; exact hd
    · subst heq
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_image.mpr ⟨(d, c), ?_, ?_⟩
      · rw [mem_R]
        refine ⟨hd, hc, by omega, ?_, ?_⟩
        · have e : d + 2 * (c - d) = b := by omega
          rw [e]; exact hb
        · have e : d + 3 * (c - d) = a := by omega
          rw [e]; exact ha
      · have e1 : d + 3 * (c - d) = a := by omega
        have e2 : d + 2 * (c - d) = b := by omega
        show (d + 3 * (c - d), d + 2 * (c - d)) = (a, b)
        rw [e1, e2]
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp h
      simp only [Prod.mk.injEq] at hxe
      obtain ⟨rfl, rfl⟩ := hxe
      exact ⟨hx, hx, x, hx, x, hx, by omega, by omega⟩
    · rcases Finset.mem_union.mp h with h | h
      · rw [mem_R] at h
        obtain ⟨ha, hb, hlt, h2, h3⟩ := h
        exact ⟨ha, hb, _, h2, _, h3, by omega, by omega⟩
      · obtain ⟨⟨x, y⟩, hxy, hxe⟩ := Finset.mem_image.mp h
        rw [mem_R] at hxy
        obtain ⟨hx, hy, hlt, h2, h3⟩ := hxy
        simp only [flipMap, Prod.mk.injEq] at hxe
        obtain ⟨e1, e2⟩ := hxe
        subst e1 e2
        exact ⟨h3, h2, y, hy, x, hx, by omega, by omega⟩

lemma card_diag (A : Finset ℕ) : (A.image (fun x : ℕ => (x, x))).card = A.card :=
  Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)

lemma card_flip (A : Finset ℕ) : ((Rset A).image flipMap).card = (Rset A).card := by
  apply Finset.card_image_of_injOn
  rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' h
  have h1 := (mem_R x y).mp (Finset.mem_coe.mp hxy)
  have h2 := (mem_R x' y').mp (Finset.mem_coe.mp hxy')
  obtain ⟨-, -, hlt, -, -⟩ := h1
  obtain ⟨-, -, hlt', -, -⟩ := h2
  simp only [flipMap, Prod.mk.injEq] at h ⊢
  obtain ⟨e1, e2⟩ := h
  constructor <;> omega

lemma disj_RR (A : Finset ℕ) : Disjoint (Rset A) ((Rset A).image flipMap) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  rw [mem_R] at h1
  obtain ⟨-, -, hab, -, -⟩ := h1
  obtain ⟨⟨x, y⟩, hxy, hxe⟩ := Finset.mem_image.mp h2
  rw [mem_R] at hxy
  obtain ⟨-, -, hlt, -, -⟩ := hxy
  simp only [flipMap, Prod.mk.injEq] at hxe
  obtain ⟨e1, e2⟩ := hxe
  omega

lemma disj_D (A : Finset ℕ) :
    Disjoint (A.image (fun x : ℕ => (x, x))) (Rset A ∪ (Rset A).image flipMap) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  obtain ⟨z, -, hze⟩ := Finset.mem_image.mp h1
  simp only [Prod.mk.injEq] at hze
  obtain ⟨ez1, ez2⟩ := hze
  rcases Finset.mem_union.mp h2 with h | h
  · rw [mem_R] at h
    obtain ⟨-, -, hab, -, -⟩ := h
    omega
  · obtain ⟨⟨x, y⟩, hxy, hxe⟩ := Finset.mem_image.mp h
    rw [mem_R] at hxy
    obtain ⟨-, -, hlt, -, -⟩ := hxy
    simp only [flipMap, Prod.mk.injEq] at hxe
    obtain ⟨e1, e2⟩ := hxe
    omega

lemma count {N m : ℕ} {A : Finset ℕ} (hm : 2 * N < m) (hA : A ⊆ Finset.Icc 1 N) :
    (Lset m A).card = A.card + 2 * (Rset A).card := by
  rw [L_eq hm hA, Finset.card_union_of_disjoint (disj_D A),
    Finset.card_union_of_disjoint (disj_RR A), card_diag, card_flip]
  omega

end OMA.S142rc

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2.H2 := by
  intro N m A hm hA
  exact OMA.S142rc.count hm hA
