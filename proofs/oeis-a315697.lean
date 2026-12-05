import OMAStatements.S_oeis_a315697

namespace P_oeis_a315697

open PowerSeries Finset OMA.S_oeis_a315697

def c0 : Fin 12 → ℤ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => -4
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => -3
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => -2
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => -2
  | ⟨8, _⟩ => 0
  | ⟨9, _⟩ => -1
  | ⟨10, _⟩ => 0
  | ⟨11, _⟩ => -1

def c1 : Fin 12 → ℤ
  | ⟨0, _⟩ => -2
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => -2
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => 2
  | ⟨8, _⟩ => 0
  | ⟨9, _⟩ => 2
  | ⟨10, _⟩ => 1
  | ⟨11, _⟩ => 1

def c2 : Fin 12 → ℤ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => -7
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => -6
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => -5
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => -4
  | ⟨8, _⟩ => 0
  | ⟨9, _⟩ => -3
  | ⟨10, _⟩ => -1
  | ⟨11, _⟩ => -2

def c3 : Fin 12 → ℤ
  | ⟨0, _⟩ => -4
  | ⟨1, _⟩ => 7
  | ⟨2, _⟩ => -3
  | ⟨3, _⟩ => 6
  | ⟨4, _⟩ => -2
  | ⟨5, _⟩ => 5
  | ⟨6, _⟩ => -1
  | ⟨7, _⟩ => 4
  | ⟨8, _⟩ => 0
  | ⟨9, _⟩ => 3
  | ⟨10, _⟩ => 1
  | ⟨11, _⟩ => 2

def c4 : Fin 12 → ℤ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => -4
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => -4
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => -3
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => -2
  | ⟨8, _⟩ => 0
  | ⟨9, _⟩ => -2
  | ⟨10, _⟩ => -1
  | ⟨11, _⟩ => -1

def c5 : Fin 12 → ℤ
  | ⟨0, _⟩ => -3
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => -2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => -1
  | ⟨7, _⟩ => 2
  | ⟨8, _⟩ => 0
  | ⟨9, _⟩ => 1
  | ⟨10, _⟩ => 0
  | ⟨11, _⟩ => 1


def L (y : ℤ) (j : Fin 12) : ℤ := max ((-7) * y + c0 j) ((8) * y + c1 j)
def Mv (y : ℤ) (j : Fin 12) : ℤ := max ((-12) * y + c2 j) ((12) * y + c3 j)
def Rv (y : ℤ) (j : Fin 12) : ℤ := max ((-8) * y + c4 j) ((7) * y + c5 j)

def D (v : ℤ × ℤ × Fin 12) : ℤ :=
  max (-v.1 + L v.2.1 v.2.2) (max (Mv v.2.1 v.2.2) (v.1 + Rv v.2.1 v.2.2))

lemma D_le_iff (v : ℤ × ℤ × Fin 12) (d : ℤ) :
    D v ≤ d ↔
      -v.1 + ((-7) * v.2.1 + c0 v.2.2) ≤ d ∧
      -v.1 + ((8) * v.2.1 + c1 v.2.2) ≤ d ∧
      (-12) * v.2.1 + c2 v.2.2 ≤ d ∧
      (12) * v.2.1 + c3 v.2.2 ≤ d ∧
      v.1 + ((-8) * v.2.1 + c4 v.2.2) ≤ d ∧
      v.1 + ((7) * v.2.1 + c5 v.2.2) ≤ d := by
  simp only [D, L, Mv, Rv, max_le_iff, add_max]
  tauto

lemma q9d (v : ℤ × ℤ × Fin 12) :
    D v = -v.1 + ((-7) * v.2.1 + c0 v.2.2) ∨
    D v = -v.1 + ((8) * v.2.1 + c1 v.2.2) ∨
    D v = (-12) * v.2.1 + c2 v.2.2 ∨
    D v = (12) * v.2.1 + c3 v.2.2 ∨
    D v = v.1 + ((-8) * v.2.1 + c4 v.2.2) ∨
    D v = v.1 + ((7) * v.2.1 + c5 v.2.2) := by
  simp only [D, L, Mv, Rv]
  omega

lemma D_v0 : D v0 = 0 := by
  decide

lemma D_nonneg (v : ℤ × ℤ × Fin 12) : 0 ≤ D v := by
  rcases v with ⟨x, y, j⟩
  fin_cases j <;> simp only [D, L, Mv, Rv, c0, c1, c2, c3, c4, c5] <;> omega

lemma D_eq_zero_imp (v : ℤ × ℤ × Fin 12) (h : D v = 0) : v = v0 := by
  rcases v with ⟨x, y, j⟩
  fin_cases j <;> simp only [D, L, Mv, Rv, v0, c0, c1, c2, c3, c4, c5, Prod.mk.injEq] at h ⊢ <;> first | omega | exact ⟨by omega, by omega, by decide⟩

lemma lip_edges : ∀ e ∈ E,
    ((-1) * e.2.2.1 + (-7) * e.2.2.2 + c0 e.2.1 ≤ c0 e.1 + 1 ∧
     (-1) * e.2.2.1 + (8) * e.2.2.2 + c1 e.2.1 ≤ c1 e.1 + 1 ∧
     (-12) * e.2.2.2 + c2 e.2.1 ≤ c2 e.1 + 1 ∧
     (12) * e.2.2.2 + c3 e.2.1 ≤ c3 e.1 + 1 ∧
     1 * e.2.2.1 + (-8) * e.2.2.2 + c4 e.2.1 ≤ c4 e.1 + 1 ∧
     1 * e.2.2.1 + (7) * e.2.2.2 + c5 e.2.1 ≤ c5 e.1 + 1) ∧
    ((-1) * (-e.2.2.1) + (-7) * (-e.2.2.2) + c0 e.1 ≤ c0 e.2.1 + 1 ∧
     (-1) * (-e.2.2.1) + (8) * (-e.2.2.2) + c1 e.1 ≤ c1 e.2.1 + 1 ∧
     (-12) * (-e.2.2.2) + c2 e.1 ≤ c2 e.2.1 + 1 ∧
     (12) * (-e.2.2.2) + c3 e.1 ≤ c3 e.2.1 + 1 ∧
     1 * (-e.2.2.1) + (-8) * (-e.2.2.2) + c4 e.1 ≤ c4 e.2.1 + 1 ∧
     1 * (-e.2.2.1) + (7) * (-e.2.2.2) + c5 e.1 ≤ c5 e.2.1 + 1) := by
  decide

lemma D_R_le {u v : ℤ × ℤ × Fin 12} (h : R u v) : D v ≤ D u + 1 := by
  rcases h with ⟨e, he, h1, h2, h3, h4⟩
  have hlip := (lip_edges e he).1
  have hself := (D_le_iff u (D u)).1 le_rfl
  rw [D_le_iff]
  rw [h1] at hself
  rw [h2, h3, h4]
  omega

lemma D_R_le_rev {u v : ℤ × ℤ × Fin 12} (h : R v u) : D v ≤ D u + 1 := by
  rcases h with ⟨e, he, h1, h2, h3, h4⟩
  have hlip := (lip_edges e he).2
  have hself := (D_le_iff u (D u)).1 le_rfl
  rw [D_le_iff]
  rw [h2, h3, h4] at hself
  rw [h1]
  omega

lemma D_adj_le {u v : ℤ × ℤ × Fin 12} (h : G.Adj u v) : D v ≤ D u + 1 := by
  rcases h.2 with h1 | h2
  · exact D_R_le h1
  · exact D_R_le_rev h2

lemma D_le_walk_length {u v : ℤ × ℤ × Fin 12} (w : G.Walk u v) : D v ≤ D u + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab _ ih =>
    have h1 : D b ≤ D a + 1 := D_adj_le hab
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

lemma q9b (x y : ℤ) (i j : Fin 12) (sx sy : ℤ)
    (he : (i, j, -sx, -sy) ∈ E) (hne : i ≠ j ∨ sx ≠ 0 ∨ sy ≠ 0) :
    G.Adj (x + sx, y + sy, i) (x, y, j) := by
  refine ⟨?_, Or.inl ⟨(i, j, -sx, -sy), he, rfl, rfl, by dsimp; omega, by dsimp; omega⟩⟩
  intro h
  rcases Prod.mk.inj h with ⟨h1, h2⟩
  rcases Prod.mk.inj h2 with ⟨h3, h4⟩
  omega

lemma q9a (x y : ℤ) (j i : Fin 12) (dx dy : ℤ)
    (he : (j, i, dx, dy) ∈ E) (hne : j ≠ i ∨ dx ≠ 0 ∨ dy ≠ 0) :
    G.Adj (x + dx, y + dy, i) (x, y, j) := by
  refine ⟨?_, Or.inr ⟨(j, i, dx, dy), he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  rcases Prod.mk.inj h with ⟨h1, h2⟩
  rcases Prod.mk.inj h2 with ⟨h3, h4⟩
  omega

lemma exists_parent (v : ℤ × ℤ × Fin 12) (hv : v ≠ v0) :
    ∃ u, G.Adj u v ∧ D u ≤ D v - 1 := by
  rcases v with ⟨x, y, j⟩
  have hself := (D_le_iff (x, y, j) (D (x, y, j))).1 le_rfl
  match j with
  | ⟨0, _⟩ =>
    rcases q9d (x, y, ⟨0, by decide⟩) with hk | hk | hk | hk | hk | hk
    · -- facet 0
      by_cases h1 : D (x + (0), y + (0), 2) ≤ D (x, y, ⟨0, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 2), q9a x y 0 2 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 0), q9a x y 0 0 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 1
      by_cases h1 : D (x + (-1), y + (-1), 1) ≤ D (x, y, ⟨0, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (-1), 1), q9b x y 1 0 (-1) (-1) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 0), q9a x y 0 0 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 2
      by_cases h1 : D (x + (-1), y + (0), 2) ≤ D (x, y, ⟨0, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 2), q9b x y 2 0 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 2), q9a x y 0 2 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 3
      refine ⟨(x + (-1), y + (-1), 1), q9b x y 1 0 (-1) (-1) (by decide) (by decide), ?_⟩
      rw [D_le_iff, hk]; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 4
      by_cases h1 : D (x + (-1), y + (0), 0) ≤ D (x, y, ⟨0, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 0), q9b x y 0 0 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (-1), y + (0), 2), q9b x y 2 0 (-1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 5
      by_cases h1 : D (x + (-1), y + (-1), 1) ≤ D (x, y, ⟨0, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (-1), 1), q9b x y 1 0 (-1) (-1) (by decide) (by decide), h1⟩
      · refine ⟨(x + (-1), y + (0), 0), q9b x y 0 0 (-1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
  | ⟨1, _⟩ =>
    rcases q9d (x, y, ⟨1, by decide⟩) with hk | hk | hk | hk | hk | hk
    · -- facet 0
      by_cases h1 : D (x + (1), y + (0), 1) ≤ D (x, y, ⟨1, by decide⟩) - 1
      · exact ⟨(x + (1), y + (0), 1), q9a x y 1 1 (1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (1), 0), q9a x y 1 0 (1) (1) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 1
      by_cases h1 : D (x + (1), y + (0), 1) ≤ D (x, y, ⟨1, by decide⟩) - 1
      · exact ⟨(x + (1), y + (0), 1), q9a x y 1 1 (1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 3), q9a x y 1 3 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 2
      refine ⟨(x + (1), y + (1), 0), q9a x y 1 0 (1) (1) (by decide) (by decide), ?_⟩
      rw [D_le_iff, hk]; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 3
      by_cases h1 : D (x + (0), y + (0), 3) ≤ D (x, y, ⟨1, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 3), q9a x y 1 3 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 3), q9a x y 1 3 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 4
      by_cases h1 : D (x + (-1), y + (0), 1) ≤ D (x, y, ⟨1, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 1), q9b x y 1 1 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (1), 0), q9a x y 1 0 (1) (1) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 5
      by_cases h1 : D (x + (-1), y + (0), 1) ≤ D (x, y, ⟨1, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 1), q9b x y 1 1 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 3), q9a x y 1 3 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
  | ⟨2, _⟩ =>
    rcases q9d (x, y, ⟨2, by decide⟩) with hk | hk | hk | hk | hk | hk
    · -- facet 0
      by_cases h1 : D (x + (0), y + (0), 4) ≤ D (x, y, ⟨2, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 4), q9a x y 2 4 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 2), q9a x y 2 2 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 1
      by_cases h1 : D (x + (1), y + (0), 0) ≤ D (x, y, ⟨2, by decide⟩) - 1
      · exact ⟨(x + (1), y + (0), 0), q9a x y 2 0 (1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 2), q9a x y 2 2 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 2
      refine ⟨(x + (0), y + (0), 4), q9a x y 2 4 (0) (0) (by decide) (by decide), ?_⟩
      rw [D_le_iff, hk]; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 3
      by_cases h1 : D (x + (0), y + (0), 0) ≤ D (x, y, ⟨2, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 0), q9b x y 0 2 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 0), q9a x y 2 0 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 4
      by_cases h1 : D (x + (-1), y + (0), 2) ≤ D (x, y, ⟨2, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 2), q9b x y 2 2 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 4), q9a x y 2 4 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 5
      by_cases h1 : D (x + (-1), y + (0), 2) ≤ D (x, y, ⟨2, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 2), q9b x y 2 2 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 0), q9b x y 0 2 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
  | ⟨3, _⟩ =>
    rcases q9d (x, y, ⟨3, by decide⟩) with hk | hk | hk | hk | hk | hk
    · -- facet 0
      by_cases h1 : D (x + (0), y + (0), 1) ≤ D (x, y, ⟨3, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 1), q9b x y 1 3 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 3), q9a x y 3 3 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 1
      by_cases h1 : D (x + (0), y + (0), 5) ≤ D (x, y, ⟨3, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 5), q9a x y 3 5 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 3), q9a x y 3 3 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 2
      by_cases h1 : D (x + (-1), y + (0), 1) ≤ D (x, y, ⟨3, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 1), q9b x y 1 3 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 1), q9b x y 1 3 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 3
      refine ⟨(x + (0), y + (0), 5), q9a x y 3 5 (0) (0) (by decide) (by decide), ?_⟩
      rw [D_le_iff, hk]; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 4
      by_cases h1 : D (x + (-1), y + (0), 1) ≤ D (x, y, ⟨3, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 1), q9b x y 1 3 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (-1), y + (0), 3), q9b x y 3 3 (-1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 5
      by_cases h1 : D (x + (-1), y + (0), 3) ≤ D (x, y, ⟨3, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 3), q9b x y 3 3 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 5), q9a x y 3 5 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
  | ⟨4, _⟩ =>
    rcases q9d (x, y, ⟨4, by decide⟩) with hk | hk | hk | hk | hk | hk
    · -- facet 0
      by_cases h1 : D (x + (1), y + (0), 4) ≤ D (x, y, ⟨4, by decide⟩) - 1
      · exact ⟨(x + (1), y + (0), 4), q9a x y 4 4 (1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 6), q9a x y 4 6 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 1
      by_cases h1 : D (x + (0), y + (0), 2) ≤ D (x, y, ⟨4, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 2), q9b x y 2 4 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 4), q9a x y 4 4 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 2
      by_cases h1 : D (x + (0), y + (0), 6) ≤ D (x, y, ⟨4, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 6), q9a x y 4 6 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 6), q9a x y 4 6 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 3
      refine ⟨(x + (0), y + (0), 2), q9b x y 2 4 (0) (0) (by decide) (by decide), ?_⟩
      rw [D_le_iff, hk]; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 4
      by_cases h1 : D (x + (-1), y + (0), 4) ≤ D (x, y, ⟨4, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 4), q9b x y 4 4 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 6), q9a x y 4 6 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 5
      by_cases h1 : D (x + (-1), y + (0), 4) ≤ D (x, y, ⟨4, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 4), q9b x y 4 4 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 2), q9b x y 2 4 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
  | ⟨5, _⟩ =>
    rcases q9d (x, y, ⟨5, by decide⟩) with hk | hk | hk | hk | hk | hk
    · -- facet 0
      by_cases h1 : D (x + (0), y + (0), 3) ≤ D (x, y, ⟨5, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 3), q9b x y 3 5 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 5), q9a x y 5 5 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 1
      by_cases h1 : D (x + (0), y + (0), 7) ≤ D (x, y, ⟨5, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 7), q9a x y 5 7 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 5), q9a x y 5 5 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 2
      refine ⟨(x + (0), y + (0), 3), q9b x y 3 5 (0) (0) (by decide) (by decide), ?_⟩
      rw [D_le_iff, hk]; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 3
      by_cases h1 : D (x + (-1), y + (0), 7) ≤ D (x, y, ⟨5, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 7), q9b x y 7 5 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 7), q9a x y 5 7 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 4
      by_cases h1 : D (x + (-1), y + (0), 5) ≤ D (x, y, ⟨5, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 5), q9b x y 5 5 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 3), q9b x y 3 5 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 5
      by_cases h1 : D (x + (-1), y + (0), 5) ≤ D (x, y, ⟨5, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 5), q9b x y 5 5 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (-1), y + (0), 7), q9b x y 7 5 (-1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
  | ⟨6, _⟩ =>
    rcases q9d (x, y, ⟨6, by decide⟩) with hk | hk | hk | hk | hk | hk
    · -- facet 0
      by_cases h1 : D (x + (0), y + (0), 8) ≤ D (x, y, ⟨6, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 8), q9a x y 6 8 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 6), q9a x y 6 6 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 1
      by_cases h1 : D (x + (0), y + (0), 4) ≤ D (x, y, ⟨6, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 4), q9b x y 4 6 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 6), q9a x y 6 6 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 2
      by_cases h1 : D (x + (-1), y + (0), 8) ≤ D (x, y, ⟨6, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 8), q9b x y 8 6 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 8), q9a x y 6 8 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 3
      by_cases h1 : D (x + (-1), y + (0), 4) ≤ D (x, y, ⟨6, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 4), q9b x y 4 6 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 4), q9b x y 4 6 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 4
      by_cases h1 : D (x + (-1), y + (0), 6) ≤ D (x, y, ⟨6, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 6), q9b x y 6 6 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (-1), y + (0), 8), q9b x y 8 6 (-1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 5
      by_cases h1 : D (x + (-1), y + (0), 4) ≤ D (x, y, ⟨6, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 4), q9b x y 4 6 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (-1), y + (0), 6), q9b x y 6 6 (-1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
  | ⟨7, _⟩ =>
    rcases q9d (x, y, ⟨7, by decide⟩) with hk | hk | hk | hk | hk | hk
    · -- facet 0
      by_cases h1 : D (x + (1), y + (0), 5) ≤ D (x, y, ⟨7, by decide⟩) - 1
      · exact ⟨(x + (1), y + (0), 5), q9a x y 7 5 (1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 7), q9a x y 7 7 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 1
      by_cases h1 : D (x + (1), y + (0), 7) ≤ D (x, y, ⟨7, by decide⟩) - 1
      · exact ⟨(x + (1), y + (0), 7), q9a x y 7 7 (1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 9), q9a x y 7 9 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 2
      by_cases h1 : D (x + (0), y + (0), 5) ≤ D (x, y, ⟨7, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 5), q9b x y 5 7 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 5), q9a x y 7 5 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 3
      by_cases h1 : D (x + (0), y + (0), 9) ≤ D (x, y, ⟨7, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 9), q9a x y 7 9 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 9), q9a x y 7 9 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 4
      by_cases h1 : D (x + (-1), y + (0), 7) ≤ D (x, y, ⟨7, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 7), q9b x y 7 7 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 5), q9b x y 5 7 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 5
      by_cases h1 : D (x + (-1), y + (0), 7) ≤ D (x, y, ⟨7, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 7), q9b x y 7 7 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 9), q9a x y 7 9 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
  | ⟨8, _⟩ =>
    have hxy : ¬ (x = 0 ∧ y = 0) := by intro ⟨hx, hy⟩; apply hv; subst hx hy; rfl
    rcases q9d (x, y, ⟨8, by decide⟩) with hk | hk | hk | hk | hk | hk
    · -- facet 0
      by_cases h1 : D (x + (1), y + (0), 8) ≤ D (x, y, ⟨8, by decide⟩) - 1
      · exact ⟨(x + (1), y + (0), 8), q9a x y 8 8 (1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 10), q9a x y 8 10 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 1
      by_cases h1 : D (x + (1), y + (0), 6) ≤ D (x, y, ⟨8, by decide⟩) - 1
      · exact ⟨(x + (1), y + (0), 6), q9a x y 8 6 (1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 8), q9a x y 8 8 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 2
      by_cases h1 : D (x + (0), y + (0), 10) ≤ D (x, y, ⟨8, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 10), q9a x y 8 10 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 10), q9a x y 8 10 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 3
      by_cases h1 : D (x + (0), y + (0), 6) ≤ D (x, y, ⟨8, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 6), q9b x y 6 8 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 6), q9a x y 8 6 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 4
      by_cases h1 : D (x + (-1), y + (0), 8) ≤ D (x, y, ⟨8, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 8), q9b x y 8 8 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 10), q9a x y 8 10 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 5
      by_cases h1 : D (x + (-1), y + (0), 8) ≤ D (x, y, ⟨8, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 8), q9b x y 8 8 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 6), q9b x y 6 8 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
  | ⟨9, _⟩ =>
    rcases q9d (x, y, ⟨9, by decide⟩) with hk | hk | hk | hk | hk | hk
    · -- facet 0
      by_cases h1 : D (x + (0), y + (0), 7) ≤ D (x, y, ⟨9, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 7), q9b x y 7 9 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 9), q9a x y 9 9 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 1
      by_cases h1 : D (x + (0), y + (0), 11) ≤ D (x, y, ⟨9, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 11), q9a x y 9 11 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 9), q9a x y 9 9 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 2
      by_cases h1 : D (x + (-1), y + (0), 7) ≤ D (x, y, ⟨9, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 7), q9b x y 7 9 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 7), q9b x y 7 9 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 3
      by_cases h1 : D (x + (-1), y + (0), 11) ≤ D (x, y, ⟨9, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 11), q9b x y 11 9 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 11), q9a x y 9 11 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 4
      by_cases h1 : D (x + (-1), y + (0), 7) ≤ D (x, y, ⟨9, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 7), q9b x y 7 9 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (-1), y + (0), 9), q9b x y 9 9 (-1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 5
      by_cases h1 : D (x + (-1), y + (0), 9) ≤ D (x, y, ⟨9, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 9), q9b x y 9 9 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (-1), y + (0), 11), q9b x y 11 9 (-1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
  | ⟨10, _⟩ =>
    rcases q9d (x, y, ⟨10, by decide⟩) with hk | hk | hk | hk | hk | hk
    · -- facet 0
      by_cases h1 : D (x + (0), y + (0), 11) ≤ D (x, y, ⟨10, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 11), q9a x y 10 11 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 10), q9a x y 10 10 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 1
      by_cases h1 : D (x + (0), y + (0), 8) ≤ D (x, y, ⟨10, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 8), q9b x y 8 10 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 10), q9a x y 10 10 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 2
      by_cases h1 : D (x + (-1), y + (0), 11) ≤ D (x, y, ⟨10, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 11), q9b x y 11 10 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 11), q9a x y 10 11 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 3
      by_cases h1 : D (x + (-1), y + (0), 8) ≤ D (x, y, ⟨10, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 8), q9b x y 8 10 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 8), q9b x y 8 10 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 4
      by_cases h1 : D (x + (-1), y + (0), 10) ≤ D (x, y, ⟨10, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 10), q9b x y 10 10 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (-1), y + (0), 11), q9b x y 11 10 (-1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 5
      by_cases h1 : D (x + (-1), y + (0), 8) ≤ D (x, y, ⟨10, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 8), q9b x y 8 10 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (-1), y + (0), 10), q9b x y 10 10 (-1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
  | ⟨11, _⟩ =>
    rcases q9d (x, y, ⟨11, by decide⟩) with hk | hk | hk | hk | hk | hk
    · -- facet 0
      by_cases h1 : D (x + (1), y + (0), 9) ≤ D (x, y, ⟨11, by decide⟩) - 1
      · exact ⟨(x + (1), y + (0), 9), q9a x y 11 9 (1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 11), q9a x y 11 11 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 1
      by_cases h1 : D (x + (1), y + (0), 10) ≤ D (x, y, ⟨11, by decide⟩) - 1
      · exact ⟨(x + (1), y + (0), 10), q9a x y 11 10 (1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 11), q9a x y 11 11 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 2
      by_cases h1 : D (x + (0), y + (0), 9) ≤ D (x, y, ⟨11, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 9), q9b x y 9 11 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 9), q9a x y 11 9 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 3
      by_cases h1 : D (x + (0), y + (0), 10) ≤ D (x, y, ⟨11, by decide⟩) - 1
      · exact ⟨(x + (0), y + (0), 10), q9b x y 10 11 (0) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (1), y + (0), 10), q9a x y 11 10 (1) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 4
      by_cases h1 : D (x + (-1), y + (0), 11) ≤ D (x, y, ⟨11, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 11), q9b x y 11 11 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 9), q9b x y 9 11 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega
    · -- facet 5
      by_cases h1 : D (x + (-1), y + (0), 11) ≤ D (x, y, ⟨11, by decide⟩) - 1
      · exact ⟨(x + (-1), y + (0), 11), q9b x y 11 11 (-1) (0) (by decide) (by decide), h1⟩
      · refine ⟨(x + (0), y + (0), 10), q9b x y 10 11 (0) (0) (by decide) (by decide), ?_⟩
        rw [D_le_iff, hk] at h1 ⊢; simp only [c0, c1, c2, c3, c4, c5] at *; omega

lemma exists_walk_D : ∀ n : ℕ, ∀ v : ℤ × ℤ × Fin 12, D v = n → ∃ w : G.Walk v0 v, w.length = n := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have h0 : v = v0 := D_eq_zero_imp v (by simpa using hv)
    subst h0
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    intro v hv
    have hne : v ≠ v0 := by
      intro h; subst h; rw [D_v0] at hv; omega
    obtain ⟨u, hadj, hdu⟩ := exists_parent v hne
    have hdv : D v ≤ D u + 1 := D_adj_le hadj
    have hdu_eq : D u = n := by omega
    obtain ⟨w, hw⟩ := ih u hdu_eq
    exact ⟨w.concat hadj, by simp [hw]⟩

lemma dist_eq_D (v : ℤ × ℤ × Fin 12) : G.dist v0 v = (D v).toNat := by
  have hnn := D_nonneg v
  obtain ⟨w, hw⟩ := exists_walk_D (D v).toNat v (by omega)
  have hreach : G.Reachable v0 v := ⟨w⟩
  have hle : G.dist v0 v ≤ (D v).toNat := by
    calc G.dist v0 v ≤ w.length := SimpleGraph.dist_le w
      _ = (D v).toNat := hw
  obtain ⟨w', hw'⟩ := hreach.exists_walk_length_eq_dist
  have hge : D v ≤ w'.length := by
    have := D_le_walk_length w'
    rw [D_v0, zero_add] at this
    exact this
  omega

def q9c (n : ℕ) (j : Fin 12) (y : ℤ) : ℕ :=
  if Mv y j > n then 0
  else if Mv y j = n then
    if L y j - n ≤ n - Rv y j then ((n - Rv y j) - (L y j - n) + 1).toNat else 0
  else
    if L y j - n < n - Rv y j then 2
    else if L y j - n = n - Rv y j then 1
    else 0

lemma card_slice (n : ℕ) (j : Fin 12) (y : ℤ) :
    ((Finset.Icc (L y j - n) (n - Rv y j)).filter (fun x => D (x, y, j) = n)).card =
      q9c n j y := by
  unfold q9c
  split_ifs with h1 h2 h3 h4 h5
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    simp only [D]
    omega
  · have hfilt : (Finset.Icc (L y j - n) (n - Rv y j)).filter (fun x => D (x, y, j) = n) =
        Finset.Icc (L y j - n) (n - Rv y j) := by
      rw [Finset.filter_eq_self]
      intro x hx
      rw [Finset.mem_Icc] at hx
      simp only [D]
      omega
    rw [hfilt, Int.card_Icc]
    congr 1; omega
  · have hemp : Finset.Icc (L y j - n) (n - Rv y j) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]; omega
    simp [hemp]
  · have hfilt : (Finset.Icc (L y j - n) (n - Rv y j)).filter (fun x => D (x, y, j) = n) =
        {L y j - n, n - Rv y j} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      simp only [D]
      constructor
      · rintro ⟨⟨_, _⟩, hD⟩; omega
      · rintro (rfl | rfl) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hfilt, Finset.card_pair (by omega)]
  · have hfilt : (Finset.Icc (L y j - n) (n - Rv y j)).filter (fun x => D (x, y, j) = n) =
        {L y j - n} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      simp only [D]
      constructor
      · rintro ⟨⟨_, _⟩, hD⟩; omega
      · rintro rfl; refine ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hfilt, Finset.card_singleton]
  · have hemp : Finset.Icc (L y j - n) (n - Rv y j) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]; omega
    simp [hemp]

def kLo (j : Fin 12) (r : Fin 12) : ℤ := -(((r : ℤ) - c2 j) / 12)
def kHi (j : Fin 12) (r : Fin 12) : ℤ := ((r : ℤ) - c3 j) / 12

lemma k_bounds : ∀ (j : Fin 12) (r : Fin 12),
    (-1 ≤ kLo j r ∧ kLo j r ≤ 1) ∧
    (-1 ≤ kHi j r ∧ kHi j r ≤ 1) ∧
    (-12) * (kLo j r - 1) + c2 j > (r : ℤ) ∧
    (-12) * kLo j r + c2 j ≤ (r : ℤ) ∧
    (-12) * (kLo j r + 1) + c2 j < (r : ℤ) ∧
    (12) * (kHi j r + 1) + c3 j > (r : ℤ) ∧
    (12) * kHi j r + c3 j ≤ (r : ℤ) ∧
    (12) * (kHi j r - 1) + c3 j < (r : ℤ) ∧
    (-12) * (-2 + kLo j r) + c2 j ≥ (12) * (-2 + kLo j r) + c3 j ∧
    (12) * (2 + kHi j r) + c3 j ≥ (-12) * (2 + kHi j r) + c2 j ∧
    (-7) * (-2 + kLo j r) + c0 j ≥ (8) * (-2 + kLo j r) + c1 j ∧
    (-8) * (-2 + kLo j r) + c4 j ≥ (7) * (-2 + kLo j r) + c5 j ∧
    (8) * (2 + kHi j r) + c1 j ≥ (-7) * (2 + kHi j r) + c0 j ∧
    (7) * (2 + kHi j r) + c5 j ≥ (-8) * (2 + kHi j r) + c4 j ∧
    ((-7) + (-8)) * (-2 + kLo j r) + (c0 j + c4 j) < 2 * (2 * 12 + (r : ℤ)) ∧
    ((-7) + (7)) * (-2 + kLo j r) + (c0 j + c5 j) < 2 * (2 * 12 + (r : ℤ)) ∧
    ((8) + (-8)) * (-2 + kLo j r) + (c1 j + c4 j) < 2 * (2 * 12 + (r : ℤ)) ∧
    ((8) + (7)) * (-2 + kLo j r) + (c1 j + c5 j) < 2 * (2 * 12 + (r : ℤ)) ∧
    ((-7) + (-8)) * (2 + kHi j r) + (c0 j + c4 j) < 2 * (2 * 12 + (r : ℤ)) ∧
    ((-7) + (7)) * (2 + kHi j r) + (c0 j + c5 j) < 2 * (2 * 12 + (r : ℤ)) ∧
    ((8) + (-8)) * (2 + kHi j r) + (c1 j + c4 j) < 2 * (2 * 12 + (r : ℤ)) ∧
    ((8) + (7)) * (2 + kHi j r) + (c1 j + c5 j) < 2 * (2 * 12 + (r : ℤ)) := by
  decide

def mkVert (y : ℤ) (j : Fin 12) : ℤ ↪ ℤ × ℤ × Fin 12 :=
  ⟨fun x => (x, y, j), fun _ _ h => (Prod.mk.inj h).1⟩

lemma mkVert_apply (y : ℤ) (j : Fin 12) (x : ℤ) : mkVert y j x = (x, y, j) := rfl

lemma a_eq_sum_slice (n : ℕ) :
    a n = ∑ j : Fin 12, ∑ y ∈ Finset.Icc (-((n / 12 : ℕ) : ℤ) - 1) (((n / 12 : ℕ) : ℤ) + 1), q9c n j y := by
  let Sfin : Finset (ℤ × ℤ × Fin 12) :=
    (Finset.univ : Finset (Fin 12)).biUnion fun j =>
      (Finset.Icc (-((n / 12 : ℕ) : ℤ) - 1) (((n / 12 : ℕ) : ℤ) + 1)).biUnion fun y =>
        ((Finset.Icc (L y j - n) (n - Rv y j)).filter (fun x => D (x, y, j) = n)).map (mkVert y j)
  have hset : (Sfin : Set (ℤ × ℤ × Fin 12)) = {v : ℤ × ℤ × Fin 12 | G.dist v0 v = n} := by
    ext ⟨x, y, j⟩
    simp only [Finset.mem_coe, Set.mem_setOf_eq, Sfin, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_Icc, Finset.mem_map, Finset.mem_filter, mkVert_apply, Prod.mk.injEq]
    rw [dist_eq_D]
    have hnn := D_nonneg (x, y, j)
    constructor
    · rintro ⟨j', y', _, x', ⟨_, hD⟩, rfl, rfl, rfl⟩
      omega
    · intro hdist
      have hD : D (x, y, j) = n := by omega
      have hL : L y j - n ≤ x := by simp only [D] at hD; omega
      have hR : x ≤ n - Rv y j := by simp only [D] at hD; omega
      have hM : Mv y j ≤ n := by simp only [D] at hD; omega
      have hk := k_bounds j ⟨n % 12, Nat.mod_lt n (by decide)⟩
      have hmod_cast : ((⟨n % 12, Nat.mod_lt n (by decide)⟩ : Fin 12) : ℤ) = (n % 12 : ℤ) := rfl
      rw [hmod_cast] at hk
      have hdiv : (n : ℤ) = 12 * ((n / 12 : ℕ) : ℤ) + (n % 12 : ℤ) := by omega
      have hy : -((n / 12 : ℕ) : ℤ) - 1 ≤ y ∧ y ≤ ((n / 12 : ℕ) : ℤ) + 1 := by
        simp only [Mv] at hM
        omega
      exact ⟨j, y, hy, x, ⟨⟨hL, hR⟩, hD⟩, rfl, rfl, rfl⟩
  unfold a
  rw [← hset, Set.ncard_coe_finset]
  dsimp only [Sfin]
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro y _
      rw [Finset.card_map, card_slice]
    · intro y1 _ y2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_map, mkVert_apply] at hv1 hv2
      rcases hv1 with ⟨_, _, rfl⟩
      rcases hv2 with ⟨_, _, h⟩
      exact hne (congrArg (fun p => p.2.1) h).symm
  · intro j1 _ j2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_biUnion, Finset.mem_map, mkVert_apply] at hv1 hv2
    rcases hv1 with ⟨_, _, _, _, rfl⟩
    rcases hv2 with ⟨_, _, _, _, h⟩
    exact hne (congrArg (fun p => p.2.2) h).symm

def slopeJR (j : Fin 12) (r : Fin 12) : ℤ :=
  4 +
  (if (-12) * kLo j r + c2 j = (r : ℤ) then 2 * 12 + (-7) + (-8) else 0) +
  (if (12) * kHi j r + c3 j = (r : ℤ) then 2 * 12 - (8) - (7) else 0)

def constJR (j : Fin 12) (r : Fin 12) : ℤ :=
  2 * (kHi j r - kLo j r - 1) +
  (if (-12) * kLo j r + c2 j = (r : ℤ) then 2 * (r : ℤ) - ((-7) + (-8)) * kLo j r - c0 j - c4 j + 1 else 2) +
  (if (12) * kHi j r + c3 j = (r : ℤ) then 2 * (r : ℤ) - ((8) + (7)) * kHi j r - c1 j - c5 j + 1 else 2)

lemma sum_q9c_linear (j : Fin 12) (r : Fin 12) (q : ℕ) (hq : 2 ≤ q) :
    (∑ y ∈ Finset.Icc (-(q : ℤ) - 1) ((q : ℤ) + 1), (q9c (12 * q + r.1) j y : ℤ)) =
      slopeJR j r * (q : ℤ) + constJR j r := by
  have hk := k_bounds j r
  set yLo : ℤ := -(q : ℤ) + kLo j r
  set yHi : ℤ := (q : ℤ) + kHi j r
  set n : ℕ := 12 * q + r.1
  have hn_cast : (n : ℤ) = 12 * (q : ℤ) + (r : ℤ) := by omega
  have hyLo_ge : -(q : ℤ) - 1 ≤ yLo := by omega
  have hyHi_le : yHi ≤ (q : ℤ) + 1 := by omega
  have hy_ord : yLo + 1 ≤ yHi := by omega
  have hsub : Finset.Icc yLo yHi ⊆ Finset.Icc (-(q : ℤ) - 1) ((q : ℤ) + 1) := by
    intro y hy; rw [Finset.mem_Icc] at hy ⊢; omega
  have hzero : ∀ y ∈ Finset.Icc (-(q : ℤ) - 1) ((q : ℤ) + 1), y ∉ Finset.Icc yLo yHi →
      (q9c n j y : ℤ) = 0 := by
    intro y _ hnot
    rw [Finset.mem_Icc] at hnot
    have hgt : Mv y j > (n : ℤ) := by
      simp only [Mv]
      omega
    simp [q9c, hgt]
  rw [← Finset.sum_subset hsub hzero]
  have hIcc_split : Finset.Icc yLo yHi = insert yLo (insert yHi (Finset.Icc (yLo + 1) (yHi - 1))) := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_split, Finset.sum_insert, Finset.sum_insert]
  · have hLR_lt : ∀ y : ℤ, yLo ≤ y → y ≤ yHi → L y j + Rv y j < 2 * (n : ℤ) := by
      intro y hy1 hy2
      have hq2 : (2 : ℤ) ≤ (q : ℤ) := by omega
      simp only [L, Rv]
      omega
    have hint : ∑ y ∈ Finset.Icc (yLo + 1) (yHi - 1), (q9c n j y : ℤ) =
        2 * (2 * (q : ℤ) + kHi j r - kLo j r - 1) := by
      have hval : ∀ y ∈ Finset.Icc (yLo + 1) (yHi - 1), (q9c n j y : ℤ) = 2 := by
        intro y hy
        rw [Finset.mem_Icc] at hy
        have hMlt : Mv y j < (n : ℤ) := by
          simp only [Mv]; omega
        have hLR := hLR_lt y (by omega) (by omega)
        have h1 : ¬ Mv y j > (n : ℤ) := by omega
        have h2 : ¬ Mv y j = (n : ℤ) := by omega
        have h3 : L y j - (n : ℤ) < (n : ℤ) - Rv y j := by omega
        simp [q9c, h1, h2, h3]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, Int.card_Icc]
      simp only [nsmul_eq_mul]
      omega
    have hLo : (q9c n j yLo : ℤ) =
        if (-12) * kLo j r + c2 j = (r : ℤ) then
          (2 * 12 + (-7) + (-8)) * (q : ℤ) + (2 * (r : ℤ) - ((-7) + (-8)) * kLo j r - c0 j - c4 j + 1)
        else 2 := by
      have hMvLo : Mv yLo j = 12 * (q : ℤ) + ((-12) * kLo j r + c2 j) := by
        simp only [Mv]; omega
      have hLLo : L yLo j = (-7) * yLo + c0 j := by
        simp only [L]; omega
      have hRLo : Rv yLo j = (-8) * yLo + c4 j := by
        simp only [Rv]; omega
      have hLR := hLR_lt yLo le_rfl (by omega)
      have hnotgt : ¬ Mv yLo j > (n : ℤ) := by omega
      split_ifs with heq
      · have hMeq : Mv yLo j = (n : ℤ) := by omega
        have hle : L yLo j - (n : ℤ) ≤ (n : ℤ) - Rv yLo j := by omega
        rw [q9c, if_neg hnotgt, if_pos hMeq, if_pos hle]
        omega
      · have hMneq : ¬ Mv yLo j = (n : ℤ) := by omega
        have hlt : L yLo j - (n : ℤ) < (n : ℤ) - Rv yLo j := by omega
        rw [q9c, if_neg hnotgt, if_neg hMneq, if_pos hlt]
        norm_num
    have hHi : (q9c n j yHi : ℤ) =
        if (12) * kHi j r + c3 j = (r : ℤ) then
          (2 * 12 - (8) - (7)) * (q : ℤ) + (2 * (r : ℤ) - ((8) + (7)) * kHi j r - c1 j - c5 j + 1)
        else 2 := by
      have hMvHi : Mv yHi j = 12 * (q : ℤ) + ((12) * kHi j r + c3 j) := by
        simp only [Mv]; omega
      have hLHi : L yHi j = (8) * yHi + c1 j := by
        simp only [L]; omega
      have hRHi : Rv yHi j = (7) * yHi + c5 j := by
        simp only [Rv]; omega
      have hLR := hLR_lt yHi (by omega) le_rfl
      have hnotgt : ¬ Mv yHi j > (n : ℤ) := by omega
      split_ifs with heq
      · have hMeq : Mv yHi j = (n : ℤ) := by omega
        have hle : L yHi j - (n : ℤ) ≤ (n : ℤ) - Rv yHi j := by omega
        rw [q9c, if_neg hnotgt, if_pos hMeq, if_pos hle]
        omega
      · have hMneq : ¬ Mv yHi j = (n : ℤ) := by omega
        have hlt : L yHi j - (n : ℤ) < (n : ℤ) - Rv yHi j := by omega
        rw [q9c, if_neg hnotgt, if_neg hMneq, if_pos hlt]
        norm_num
    rw [hint, hLo, hHi]
    unfold slopeJR constJR
    split_ifs <;> ring
  · simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

def B : Fin 12 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 6
  | ⟨2, _⟩ => 12
  | ⟨3, _⟩ => 17
  | ⟨4, _⟩ => 23
  | ⟨5, _⟩ => 28
  | ⟨6, _⟩ => 33
  | ⟨7, _⟩ => 38
  | ⟨8, _⟩ => 43
  | ⟨9, _⟩ => 49
  | ⟨10, _⟩ => 54
  | ⟨11, _⟩ => 60

lemma sum_slope_const : ∀ r : Fin 12,
    (∑ j : Fin 12, slopeJR j r) = (66 : ℤ) ∧
    (∑ j : Fin 12, constJR j r) = (B r : ℤ) := by
  decide

lemma a_small : ∀ n : Fin (2 * 12),
    (∑ j : Fin 12, ∑ y ∈ Finset.Icc (-((n.1 / 12 : ℕ) : ℤ) - 1) (((n.1 / 12 : ℕ) : ℤ) + 1), q9c n.1 j y) =
      if n.1 = 0 then 1 else 66 * (n.1 / 12) + B ⟨n.1 % 12, Nat.mod_lt n.1 (by decide)⟩ := by
  decide

lemma a_formula (n : ℕ) :
    a n = if n = 0 then 1 else 66 * (n / 12) + B ⟨n % 12, Nat.mod_lt n (by decide)⟩ := by
  by_cases hlt : n < 2 * 12
  · rw [a_eq_sum_slice]
    exact a_small ⟨n, hlt⟩
  · have hq : 2 ≤ n / 12 := by omega
    have hne : n ≠ 0 := by omega
    rw [if_neg hne]
    set q := n / 12
    set r : Fin 12 := ⟨n % 12, Nat.mod_lt n (by decide)⟩
    have hr_val : r.1 = n % 12 := rfl
    have hn : n = 12 * q + r.1 := by rw [hr_val]; omega
    have hcast : (a n : ℤ) = (66 : ℤ) * (q : ℤ) + (B r : ℤ) := by
      rw [a_eq_sum_slice]
      simp only [Nat.cast_sum]
      have h1 : ∀ j : Fin 12,
          (∑ y ∈ Finset.Icc (-((n / 12 : ℕ) : ℤ) - 1) (((n / 12 : ℕ) : ℤ) + 1), (q9c n j y : ℤ)) =
            slopeJR j r * (q : ℤ) + constJR j r := by
        intro j
        change (∑ y ∈ Finset.Icc (-(q : ℤ) - 1) ((q : ℤ) + 1), (q9c n j y : ℤ)) = _
        rw [hn]
        exact sum_q9c_linear j r q hq
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [(sum_slope_const r).1, (sum_slope_const r).2]
    omega

lemma a_add_P (n : ℕ) (hn : 1 ≤ n) : a (n + 12) = a n + 66 := by
  rw [a_formula (n + 12), a_formula n, if_neg (by omega), if_neg (by omega)]
  have hdiv : (n + 12) / 12 = n / 12 + 1 := by omega
  have hmod : (n + 12) % 12 = n % 12 := by omega
  simp only [hdiv, hmod]
  ring

lemma a_rec : ∀ n : ℕ, 8 < n → (a n : ℤ) = 2 * a (n - 1) - a (n - 2) - a (n - 6) + 2 * a (n - 7) - a (n - 8) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hgt
    by_cases hle : n ≤ 8 + 12
    · interval_cases n <;> simp [a_formula, B]
    · have hm : 8 < n - 12 := by omega
      have hih := ih (n - 12) (by omega) hm
      have hstep : ∀ k : ℕ, k ≤ 8 → (a (n - k) : ℤ) = (a (n - 12 - k) : ℤ) + 66 := by
        intro k hk
        have h1 : n - k = (n - 12 - k) + 12 := by omega
        rw [h1, a_add_P (n - 12 - k) (by omega)]
        push_cast; ring
      have h0 := hstep 0 (by omega)
      simp only [Nat.sub_zero] at h0
      have h1 := hstep 1 (by omega); have h2 := hstep 2 (by omega); have h3 := hstep 3 (by omega); have h4 := hstep 4 (by omega); have h5 := hstep 5 (by omega); have h6 := hstep 6 (by omega); have h7 := hstep 7 (by omega); have h8 := hstep 8 (by omega); 
      omega

lemma coeff_mul_C_mul_X_pow (A : PowerSeries ℚ) (c : ℚ) (k n : ℕ) :
    PowerSeries.coeff n (A * (C c * (X : PowerSeries ℚ) ^ k)) =
      if k ≤ n then c * PowerSeries.coeff (n - k) A else 0 := by
  have h : A * (C c * (X : PowerSeries ℚ) ^ k) = C c * (A * (X : PowerSeries ℚ) ^ k) := by ring
  rw [h, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  split_ifs <;> ring

lemma a_gf :
    PowerSeries.mk (fun n => (a n : ℚ)) * (((X ^ 6 + 1) * (X - 1) ^ 2)) = (X ^ 8 + 4 * X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 + 4 * X + 1) := by
  have hD : (((X ^ 6 + 1) * (X - 1) ^ 2) : PowerSeries ℚ) = C (1 : ℚ) * (X : PowerSeries ℚ) ^ 0 + C (-2 : ℚ) * (X : PowerSeries ℚ) ^ 1 + C (1 : ℚ) * (X : PowerSeries ℚ) ^ 2 + C (1 : ℚ) * (X : PowerSeries ℚ) ^ 6 + C (-2 : ℚ) * (X : PowerSeries ℚ) ^ 7 + C (1 : ℚ) * (X : PowerSeries ℚ) ^ 8 := by
    simp only [map_neg, map_ofNat, map_one]; ring
  have hN : (X ^ 8 + 4 * X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 + 4 * X + 1 : PowerSeries ℚ) = C (1 : ℚ) * (X : PowerSeries ℚ) ^ 0 + C (4 : ℚ) * (X : PowerSeries ℚ) ^ 1 + C (1 : ℚ) * (X : PowerSeries ℚ) ^ 2 + C (-1 : ℚ) * (X : PowerSeries ℚ) ^ 3 + C (1 : ℚ) * (X : PowerSeries ℚ) ^ 4 + C (-1 : ℚ) * (X : PowerSeries ℚ) ^ 5 + C (1 : ℚ) * (X : PowerSeries ℚ) ^ 6 + C (4 : ℚ) * (X : PowerSeries ℚ) ^ 7 + C (1 : ℚ) * (X : PowerSeries ℚ) ^ 8 := by
    simp only [map_neg, map_ofNat, map_one]; ring
  rw [hD, hN]
  ext n
  simp only [mul_add, map_add, coeff_mul_C_mul_X_pow, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_mk]
  by_cases hgt : 8 < n
  · have hrec := a_rec n hgt
    have hrecQ : ((a n : ℤ) : ℚ) = ((2 * a (n - 1) - a (n - 2) - a (n - 6) + 2 * a (n - 7) - a (n - 8) : ℤ) : ℚ) := by exact_mod_cast hrec
    push_cast at hrecQ
    simp only [show ¬ n = 0 by omega, show ¬ n = 1 by omega, show ¬ n = 2 by omega, show ¬ n = 3 by omega, show ¬ n = 4 by omega, show ¬ n = 5 by omega, show ¬ n = 6 by omega, show ¬ n = 7 by omega, show ¬ n = 8 by omega,
      show 0 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega, show 8 ≤ n by omega, ↓reduceIte, Nat.sub_zero]
    linarith
  · interval_cases n <;> simp [a_formula, B] <;> norm_num

end P_oeis_a315697

theorem OMA.solution : type_of% @OMA.S_oeis_a315697.main :=
  ⟨P_oeis_a315697.a_gf, P_oeis_a315697.a_rec⟩
