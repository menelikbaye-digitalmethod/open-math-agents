import OMAStatements.S_oeis_a315549

namespace OMA.S_oeis_a315549

open PowerSeries

private def c1 : Fin 12 → ℤ
  | ⟨0, _⟩ => 7
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 5
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 4
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => 4
  | ⟨8, _⟩ => 2
  | ⟨9, _⟩ => 3
  | ⟨10, _⟩ => 2
  | ⟨11, _⟩ => 3
private def c2 : Fin 12 → ℤ
  | ⟨0, _⟩ => 5
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 4
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => 3
  | ⟨8, _⟩ => 1
  | ⟨9, _⟩ => 3
  | ⟨10, _⟩ => 2
  | ⟨11, _⟩ => 2
private def c3 : Fin 12 → ℤ
  | ⟨0, _⟩ => (-5)
  | ⟨1, _⟩ => (-5)
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => (-4)
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => (-4)
  | ⟨6, _⟩ => (-1)
  | ⟨7, _⟩ => (-3)
  | ⟨8, _⟩ => (-1)
  | ⟨9, _⟩ => (-3)
  | ⟨10, _⟩ => (-2)
  | ⟨11, _⟩ => (-2)
private def c4 : Fin 12 → ℤ
  | ⟨0, _⟩ => (-7)
  | ⟨1, _⟩ => (-5)
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => (-5)
  | ⟨4, _⟩ => (-1)
  | ⟨5, _⟩ => (-4)
  | ⟨6, _⟩ => (-1)
  | ⟨7, _⟩ => (-4)
  | ⟨8, _⟩ => (-2)
  | ⟨9, _⟩ => (-3)
  | ⟨10, _⟩ => (-2)
  | ⟨11, _⟩ => (-3)
private def c5 : Fin 12 → ℤ
  | ⟨0, _⟩ => 11
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 9
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 8
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 7
  | ⟨8, _⟩ => 3
  | ⟨9, _⟩ => 6
  | ⟨10, _⟩ => 4
  | ⟨11, _⟩ => 5
private def c6 : Fin 12 → ℤ
  | ⟨0, _⟩ => (-11)
  | ⟨1, _⟩ => (-10)
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => (-9)
  | ⟨4, _⟩ => (-1)
  | ⟨5, _⟩ => (-8)
  | ⟨6, _⟩ => (-2)
  | ⟨7, _⟩ => (-7)
  | ⟨8, _⟩ => (-3)
  | ⟨9, _⟩ => (-6)
  | ⟨10, _⟩ => (-4)
  | ⟨11, _⟩ => (-5)

private def L1 (x y : ℤ) (s : Fin 12) : ℤ := -x - 7 * y + c1 s
private def L2 (x y : ℤ) (s : Fin 12) : ℤ := x - 6 * y + c2 s
private def L3 (x y : ℤ) (s : Fin 12) : ℤ := -x + 6 * y + c3 s
private def L4 (x y : ℤ) (s : Fin 12) : ℤ := x + 7 * y + c4 s
private def L5 (_x y : ℤ) (s : Fin 12) : ℤ := -12 * y + c5 s
private def L6 (_x y : ℤ) (s : Fin 12) : ℤ := 12 * y + c6 s

private def dZ (x y : ℤ) (s : Fin 12) : ℤ :=
  max (max (L1 x y s) (L2 x y s))
    (max (max (L3 x y s) (L4 x y s)) (max (L5 x y s) (L6 x y s)))

private lemma dZ_v0 : dZ 0 0 (2 : Fin 12) = 0 := by decide

private lemma dZ_pos (x y : ℤ) (s : Fin 12) (hne : (x, y, s) ≠ v0) : 1 ≤ dZ x y s := by
  have hxy : s = (2 : Fin 12) → x ≠ 0 ∨ y ≠ 0 := by
    intro hs
    by_contra h
    push Not at h
    apply hne
    rcases h with ⟨rfl, rfl⟩
    subst hs; rfl
  fin_cases s <;>
    (simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at *; (try have := hxy rfl); omega)

private lemma dZ_nonneg (x y : ℤ) (s : Fin 12) : 0 ≤ dZ x y s := by
  by_cases h : (x, y, s) = v0
  · dsimp [v0] at h
    rcases Prod.mk.inj h with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact le_of_eq dZ_v0.symm
  · linarith [dZ_pos x y s h]

private lemma max6_cases (a b c d e f : ℤ) :
    (max (max a b) (max (max c d) (max e f)) = a ∧ b ≤ a ∧ c ≤ a ∧ d ≤ a ∧ e ≤ a ∧ f ≤ a) ∨
    (max (max a b) (max (max c d) (max e f)) = b ∧ a ≤ b ∧ c ≤ b ∧ d ≤ b ∧ e ≤ b ∧ f ≤ b) ∨
    (max (max a b) (max (max c d) (max e f)) = c ∧ a ≤ c ∧ b ≤ c ∧ d ≤ c ∧ e ≤ c ∧ f ≤ c) ∨
    (max (max a b) (max (max c d) (max e f)) = d ∧ a ≤ d ∧ b ≤ d ∧ c ≤ d ∧ e ≤ d ∧ f ≤ d) ∨
    (max (max a b) (max (max c d) (max e f)) = e ∧ a ≤ e ∧ b ≤ e ∧ c ≤ e ∧ d ≤ e ∧ f ≤ e) ∨
    (max (max a b) (max (max c d) (max e f)) = f ∧ a ≤ f ∧ b ≤ f ∧ c ≤ f ∧ d ≤ f ∧ e ≤ f) := by
  rcases le_total (max a b) (max (max c d) (max e f)) with hA | hA
  · rw [max_eq_right hA]
    rcases le_total (max c d) (max e f) with hB | hB
    · rw [max_eq_right hB]
      rcases le_total e f with hC | hC
      · rw [max_eq_right hC]; right; right; right; right; right; omega
      · rw [max_eq_left hC]; right; right; right; right; left; omega
    · rw [max_eq_left hB]
      rcases le_total c d with hC | hC
      · rw [max_eq_right hC]; right; right; right; left; omega
      · rw [max_eq_left hC]; right; right; left; omega
  · rw [max_eq_left hA]
    rcases le_total a b with hB | hB
    · rw [max_eq_right hB]; right; left; omega
    · rw [max_eq_left hB]; left; omega

private lemma dZ_cases (x y : ℤ) (s : Fin 12) :
    (dZ x y s = L1 x y s ∧ L2 x y s ≤ L1 x y s ∧ L3 x y s ≤ L1 x y s ∧ L4 x y s ≤ L1 x y s ∧ L5 x y s ≤ L1 x y s ∧ L6 x y s ≤ L1 x y s) ∨
    (dZ x y s = L2 x y s ∧ L1 x y s ≤ L2 x y s ∧ L3 x y s ≤ L2 x y s ∧ L4 x y s ≤ L2 x y s ∧ L5 x y s ≤ L2 x y s ∧ L6 x y s ≤ L2 x y s) ∨
    (dZ x y s = L3 x y s ∧ L1 x y s ≤ L3 x y s ∧ L2 x y s ≤ L3 x y s ∧ L4 x y s ≤ L3 x y s ∧ L5 x y s ≤ L3 x y s ∧ L6 x y s ≤ L3 x y s) ∨
    (dZ x y s = L4 x y s ∧ L1 x y s ≤ L4 x y s ∧ L2 x y s ≤ L4 x y s ∧ L3 x y s ≤ L4 x y s ∧ L5 x y s ≤ L4 x y s ∧ L6 x y s ≤ L4 x y s) ∨
    (dZ x y s = L5 x y s ∧ L1 x y s ≤ L5 x y s ∧ L2 x y s ≤ L5 x y s ∧ L3 x y s ≤ L5 x y s ∧ L4 x y s ≤ L5 x y s ∧ L6 x y s ≤ L5 x y s) ∨
    (dZ x y s = L6 x y s ∧ L1 x y s ≤ L6 x y s ∧ L2 x y s ≤ L6 x y s ∧ L3 x y s ≤ L6 x y s ∧ L4 x y s ≤ L6 x y s ∧ L5 x y s ≤ L6 x y s) :=
  max6_cases _ _ _ _ _ _

private lemma edge_lip : ∀ e ∈ E,
    (-e.2.2.1 - 7 * e.2.2.2 + c1 e.2.1 ≤ c1 e.1 + 1 ∧
     e.2.2.1 - 6 * e.2.2.2 + c2 e.2.1 ≤ c2 e.1 + 1 ∧
     -e.2.2.1 + 6 * e.2.2.2 + c3 e.2.1 ≤ c3 e.1 + 1 ∧
     e.2.2.1 + 7 * e.2.2.2 + c4 e.2.1 ≤ c4 e.1 + 1 ∧
     -12 * e.2.2.2 + c5 e.2.1 ≤ c5 e.1 + 1 ∧
     12 * e.2.2.2 + c6 e.2.1 ≤ c6 e.1 + 1 ∧
     e.2.2.1 + 7 * e.2.2.2 + c1 e.1 ≤ c1 e.2.1 + 1 ∧
     -e.2.2.1 + 6 * e.2.2.2 + c2 e.1 ≤ c2 e.2.1 + 1 ∧
     e.2.2.1 - 6 * e.2.2.2 + c3 e.1 ≤ c3 e.2.1 + 1 ∧
     -e.2.2.1 - 7 * e.2.2.2 + c4 e.1 ≤ c4 e.2.1 + 1 ∧
     12 * e.2.2.2 + c5 e.1 ≤ c5 e.2.1 + 1 ∧
     -12 * e.2.2.2 + c6 e.1 ≤ c6 e.2.1 + 1) := by decide

private lemma max_le_add_one {a1 b1 a2 b2 : ℤ} (h1 : a1 ≤ a2 + 1) (h2 : b1 ≤ b2 + 1) :
    max a1 b1 ≤ max a2 b2 + 1 := by omega

private lemma dZ_adj_le {u v : ℤ × ℤ × Fin 12} (h : G.Adj u v) :
    dZ v.1 v.2.1 v.2.2 ≤ dZ u.1 u.2.1 u.2.2 + 1 := by
  simp only [G, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨e, he, h1, h2, h3, h4⟩ | ⟨e, he, h1, h2, h3, h4⟩
  · have hlip := edge_lip e he
    dsimp [dZ]
    refine max_le_add_one (max_le_add_one ?_ ?_) (max_le_add_one (max_le_add_one ?_ ?_) (max_le_add_one ?_ ?_)) <;>
      · simp only [L1, L2, L3, L4, L5, L6, h1, h2, h3, h4]; omega
  · have hlip := edge_lip e he
    dsimp [dZ]
    refine max_le_add_one (max_le_add_one ?_ ?_) (max_le_add_one (max_le_add_one ?_ ?_) (max_le_add_one ?_ ?_)) <;>
      · simp only [L1, L2, L3, L4, L5, L6, h1, h2, h3, h4]; omega

private lemma adj_edge (x y : ℤ) (s s' : Fin 12) (dx dy : ℤ)
    (h : (s, s', dx, dy) ∈ E ∨ (s', s, -dx, -dy) ∈ E)
    (hne : dx ≠ 0 ∨ dy ≠ 0 ∨ s' ≠ s) :
    G.Adj (x + dx, y + dy, s') (x, y, s) := by
  simp only [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, ?_⟩
  · intro heq
    have h1 : x + dx = x := congrArg Prod.fst heq
    have h2 : y + dy = y := congrArg (fun p => p.2.1) heq
    have h3 : s' = s := congrArg (fun p => p.2.2) heq
    rcases hne with hne | hne | hne
    · omega
    · omega
    · exact hne h3
  · rcases h with h | h
    · right; exact ⟨(s, s', dx, dy), h, rfl, rfl, rfl, rfl⟩
    · left; exact ⟨(s', s, -dx, -dy), h, rfl, rfl, by dsimp; omega, by dsimp; omega⟩

private lemma exists_pred_0 (x y : ℤ) (hne : (x, y, (0 : Fin 12)) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, (0 : Fin 12)) ∧ dZ u.1 u.2.1 u.2.2 + 1 ≤ dZ x y (0 : Fin 12) := by
  rcases dZ_cases x y (0 : Fin 12) with h | h | h | h | h | h
  ·
    by_cases he0 : L2 (x + 1) (y + 0) (0 : Fin 12) + 1 ≤ L1 x y (0 : Fin 12) ∧ L4 (x + 1) (y + 0) (0 : Fin 12) + 1 ≤ L1 x y (0 : Fin 12) ∧ L5 (x + 1) (y + 0) (0 : Fin 12) + 1 ≤ L1 x y (0 : Fin 12) ∧ L6 (x + 1) (y + 0) (0 : Fin 12) + 1 ≤ L1 x y (0 : Fin 12)
    · refine ⟨(x + 1, y + 0, (0 : Fin 12)), adj_edge x y (0 : Fin 12) (0 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (1 : Fin 12)), adj_edge x y (0 : Fin 12) (1 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (0 : Fin 12) + 1 ≤ L2 x y (0 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (0 : Fin 12) + 1 ≤ L2 x y (0 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (0 : Fin 12) + 1 ≤ L2 x y (0 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (0 : Fin 12) + 1 ≤ L2 x y (0 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (0 : Fin 12)), adj_edge x y (0 : Fin 12) (0 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (1 : Fin 12)), adj_edge x y (0 : Fin 12) (1 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L2 (x + 1) (y + 0) (0 : Fin 12) + 1 ≤ L3 x y (0 : Fin 12) ∧ L4 (x + 1) (y + 0) (0 : Fin 12) + 1 ≤ L3 x y (0 : Fin 12) ∧ L5 (x + 1) (y + 0) (0 : Fin 12) + 1 ≤ L3 x y (0 : Fin 12) ∧ L6 (x + 1) (y + 0) (0 : Fin 12) + 1 ≤ L3 x y (0 : Fin 12)
    · refine ⟨(x + 1, y + 0, (0 : Fin 12)), adj_edge x y (0 : Fin 12) (0 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + (-1), (2 : Fin 12)), adj_edge x y (0 : Fin 12) (2 : Fin 12) 0 (-1) (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (0 : Fin 12) + 1 ≤ L4 x y (0 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (0 : Fin 12) + 1 ≤ L4 x y (0 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (0 : Fin 12) + 1 ≤ L4 x y (0 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (0 : Fin 12) + 1 ≤ L4 x y (0 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (0 : Fin 12)), adj_edge x y (0 : Fin 12) (0 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + (-1), (2 : Fin 12)), adj_edge x y (0 : Fin 12) (2 : Fin 12) (-1) (-1) (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  · refine ⟨(x + (-1), y + 0, (1 : Fin 12)), adj_edge x y (0 : Fin 12) (1 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
    simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + (-1)) (2 : Fin 12) + 1 ≤ L6 x y (0 : Fin 12) ∧ L2 (x + (-1)) (y + (-1)) (2 : Fin 12) + 1 ≤ L6 x y (0 : Fin 12) ∧ L3 (x + (-1)) (y + (-1)) (2 : Fin 12) + 1 ≤ L6 x y (0 : Fin 12) ∧ L5 (x + (-1)) (y + (-1)) (2 : Fin 12) + 1 ≤ L6 x y (0 : Fin 12)
    · refine ⟨(x + (-1), y + (-1), (2 : Fin 12)), adj_edge x y (0 : Fin 12) (2 : Fin 12) (-1) (-1) (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + (-1), (2 : Fin 12)), adj_edge x y (0 : Fin 12) (2 : Fin 12) 0 (-1) (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
private lemma exists_pred_1 (x y : ℤ) (hne : (x, y, (1 : Fin 12)) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, (1 : Fin 12)) ∧ dZ u.1 u.2.1 u.2.2 + 1 ≤ dZ x y (1 : Fin 12) := by
  rcases dZ_cases x y (1 : Fin 12) with h | h | h | h | h | h
  ·
    by_cases he0 : L2 (x + 1) (y + 0) (1 : Fin 12) + 1 ≤ L1 x y (1 : Fin 12) ∧ L4 (x + 1) (y + 0) (1 : Fin 12) + 1 ≤ L1 x y (1 : Fin 12) ∧ L5 (x + 1) (y + 0) (1 : Fin 12) + 1 ≤ L1 x y (1 : Fin 12) ∧ L6 (x + 1) (y + 0) (1 : Fin 12) + 1 ≤ L1 x y (1 : Fin 12)
    · refine ⟨(x + 1, y + 0, (1 : Fin 12)), adj_edge x y (1 : Fin 12) (1 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (3 : Fin 12)), adj_edge x y (1 : Fin 12) (3 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (1 : Fin 12) + 1 ≤ L2 x y (1 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (1 : Fin 12) + 1 ≤ L2 x y (1 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (1 : Fin 12) + 1 ≤ L2 x y (1 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (1 : Fin 12) + 1 ≤ L2 x y (1 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (1 : Fin 12)), adj_edge x y (1 : Fin 12) (1 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (3 : Fin 12)), adj_edge x y (1 : Fin 12) (3 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 1) (y + 0) (0 : Fin 12) + 1 ≤ L3 x y (1 : Fin 12) ∧ L2 (x + 1) (y + 0) (0 : Fin 12) + 1 ≤ L3 x y (1 : Fin 12) ∧ L5 (x + 1) (y + 0) (0 : Fin 12) + 1 ≤ L3 x y (1 : Fin 12)
    · refine ⟨(x + 1, y + 0, (0 : Fin 12)), adj_edge x y (1 : Fin 12) (0 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (1 : Fin 12)), adj_edge x y (1 : Fin 12) (1 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 1) (y + 0) (0 : Fin 12) + 1 ≤ L4 x y (1 : Fin 12) ∧ L2 (x + 1) (y + 0) (0 : Fin 12) + 1 ≤ L4 x y (1 : Fin 12) ∧ L5 (x + 1) (y + 0) (0 : Fin 12) + 1 ≤ L4 x y (1 : Fin 12)
    · refine ⟨(x + 1, y + 0, (0 : Fin 12)), adj_edge x y (1 : Fin 12) (0 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (1 : Fin 12)), adj_edge x y (1 : Fin 12) (1 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (3 : Fin 12) + 1 ≤ L5 x y (1 : Fin 12) ∧ L3 (x + 0) (y + 0) (3 : Fin 12) + 1 ≤ L5 x y (1 : Fin 12) ∧ L4 (x + 0) (y + 0) (3 : Fin 12) + 1 ≤ L5 x y (1 : Fin 12) ∧ L6 (x + 0) (y + 0) (3 : Fin 12) + 1 ≤ L5 x y (1 : Fin 12)
    · refine ⟨(x + 0, y + 0, (3 : Fin 12)), adj_edge x y (1 : Fin 12) (3 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (3 : Fin 12)), adj_edge x y (1 : Fin 12) (3 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  · refine ⟨(x + 1, y + 0, (0 : Fin 12)), adj_edge x y (1 : Fin 12) (0 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
    simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h ⊢; omega
private lemma exists_pred_2 (x y : ℤ) (hne : (x, y, (2 : Fin 12)) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, (2 : Fin 12)) ∧ dZ u.1 u.2.1 u.2.2 + 1 ≤ dZ x y (2 : Fin 12) := by
  have hxy0 : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h; push Not at h; apply hne; rcases h with ⟨rfl, rfl⟩; rfl
  rcases dZ_cases x y (2 : Fin 12) with h | h | h | h | h | h
  ·
    by_cases he0 : L2 (x + 1) (y + 1) (0 : Fin 12) + 1 ≤ L1 x y (2 : Fin 12) ∧ L3 (x + 1) (y + 1) (0 : Fin 12) + 1 ≤ L1 x y (2 : Fin 12) ∧ L4 (x + 1) (y + 1) (0 : Fin 12) + 1 ≤ L1 x y (2 : Fin 12) ∧ L6 (x + 1) (y + 1) (0 : Fin 12) + 1 ≤ L1 x y (2 : Fin 12)
    · refine ⟨(x + 1, y + 1, (0 : Fin 12)), adj_edge x y (2 : Fin 12) (0 : Fin 12) 1 1 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (2 : Fin 12)), adj_edge x y (2 : Fin 12) (2 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 1) (0 : Fin 12) + 1 ≤ L2 x y (2 : Fin 12) ∧ L3 (x + 0) (y + 1) (0 : Fin 12) + 1 ≤ L2 x y (2 : Fin 12) ∧ L4 (x + 0) (y + 1) (0 : Fin 12) + 1 ≤ L2 x y (2 : Fin 12) ∧ L6 (x + 0) (y + 1) (0 : Fin 12) + 1 ≤ L2 x y (2 : Fin 12)
    · refine ⟨(x + 0, y + 1, (0 : Fin 12)), adj_edge x y (2 : Fin 12) (0 : Fin 12) 0 1 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (2 : Fin 12)), adj_edge x y (2 : Fin 12) (2 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L2 (x + 1) (y + 0) (2 : Fin 12) + 1 ≤ L3 x y (2 : Fin 12) ∧ L4 (x + 1) (y + 0) (2 : Fin 12) + 1 ≤ L3 x y (2 : Fin 12) ∧ L5 (x + 1) (y + 0) (2 : Fin 12) + 1 ≤ L3 x y (2 : Fin 12) ∧ L6 (x + 1) (y + 0) (2 : Fin 12) + 1 ≤ L3 x y (2 : Fin 12)
    · refine ⟨(x + 1, y + 0, (2 : Fin 12)), adj_edge x y (2 : Fin 12) (2 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (4 : Fin 12)), adj_edge x y (2 : Fin 12) (4 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (2 : Fin 12) + 1 ≤ L4 x y (2 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (2 : Fin 12) + 1 ≤ L4 x y (2 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (2 : Fin 12) + 1 ≤ L4 x y (2 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (2 : Fin 12) + 1 ≤ L4 x y (2 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (2 : Fin 12)), adj_edge x y (2 : Fin 12) (2 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (4 : Fin 12)), adj_edge x y (2 : Fin 12) (4 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 1) (0 : Fin 12) + 1 ≤ L5 x y (2 : Fin 12) ∧ L3 (x + 0) (y + 1) (0 : Fin 12) + 1 ≤ L5 x y (2 : Fin 12) ∧ L4 (x + 0) (y + 1) (0 : Fin 12) + 1 ≤ L5 x y (2 : Fin 12) ∧ L6 (x + 0) (y + 1) (0 : Fin 12) + 1 ≤ L5 x y (2 : Fin 12)
    · refine ⟨(x + 0, y + 1, (0 : Fin 12)), adj_edge x y (2 : Fin 12) (0 : Fin 12) 0 1 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 1, (0 : Fin 12)), adj_edge x y (2 : Fin 12) (0 : Fin 12) 1 1 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (4 : Fin 12) + 1 ≤ L6 x y (2 : Fin 12) ∧ L2 (x + 0) (y + 0) (4 : Fin 12) + 1 ≤ L6 x y (2 : Fin 12) ∧ L3 (x + 0) (y + 0) (4 : Fin 12) + 1 ≤ L6 x y (2 : Fin 12) ∧ L5 (x + 0) (y + 0) (4 : Fin 12) + 1 ≤ L6 x y (2 : Fin 12)
    · refine ⟨(x + 0, y + 0, (4 : Fin 12)), adj_edge x y (2 : Fin 12) (4 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (4 : Fin 12)), adj_edge x y (2 : Fin 12) (4 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
private lemma exists_pred_3 (x y : ℤ) (hne : (x, y, (3 : Fin 12)) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, (3 : Fin 12)) ∧ dZ u.1 u.2.1 u.2.2 + 1 ≤ dZ x y (3 : Fin 12) := by
  rcases dZ_cases x y (3 : Fin 12) with h | h | h | h | h | h
  ·
    by_cases he0 : L2 (x + 1) (y + 0) (3 : Fin 12) + 1 ≤ L1 x y (3 : Fin 12) ∧ L4 (x + 1) (y + 0) (3 : Fin 12) + 1 ≤ L1 x y (3 : Fin 12) ∧ L5 (x + 1) (y + 0) (3 : Fin 12) + 1 ≤ L1 x y (3 : Fin 12) ∧ L6 (x + 1) (y + 0) (3 : Fin 12) + 1 ≤ L1 x y (3 : Fin 12)
    · refine ⟨(x + 1, y + 0, (3 : Fin 12)), adj_edge x y (3 : Fin 12) (3 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (5 : Fin 12)), adj_edge x y (3 : Fin 12) (5 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (3 : Fin 12) + 1 ≤ L2 x y (3 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (3 : Fin 12) + 1 ≤ L2 x y (3 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (3 : Fin 12) + 1 ≤ L2 x y (3 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (3 : Fin 12) + 1 ≤ L2 x y (3 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (3 : Fin 12)), adj_edge x y (3 : Fin 12) (3 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (5 : Fin 12)), adj_edge x y (3 : Fin 12) (5 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (1 : Fin 12) + 1 ≤ L3 x y (3 : Fin 12) ∧ L2 (x + 0) (y + 0) (1 : Fin 12) + 1 ≤ L3 x y (3 : Fin 12) ∧ L4 (x + 0) (y + 0) (1 : Fin 12) + 1 ≤ L3 x y (3 : Fin 12) ∧ L5 (x + 0) (y + 0) (1 : Fin 12) + 1 ≤ L3 x y (3 : Fin 12)
    · refine ⟨(x + 0, y + 0, (1 : Fin 12)), adj_edge x y (3 : Fin 12) (1 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (3 : Fin 12)), adj_edge x y (3 : Fin 12) (3 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (1 : Fin 12) + 1 ≤ L4 x y (3 : Fin 12) ∧ L2 (x + (-1)) (y + 0) (1 : Fin 12) + 1 ≤ L4 x y (3 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (1 : Fin 12) + 1 ≤ L4 x y (3 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (1 : Fin 12) + 1 ≤ L4 x y (3 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (1 : Fin 12)), adj_edge x y (3 : Fin 12) (1 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (3 : Fin 12)), adj_edge x y (3 : Fin 12) (3 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (5 : Fin 12) + 1 ≤ L5 x y (3 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (5 : Fin 12) + 1 ≤ L5 x y (3 : Fin 12) ∧ L4 (x + (-1)) (y + 0) (5 : Fin 12) + 1 ≤ L5 x y (3 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (5 : Fin 12) + 1 ≤ L5 x y (3 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (5 : Fin 12)), adj_edge x y (3 : Fin 12) (5 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (5 : Fin 12)), adj_edge x y (3 : Fin 12) (5 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (1 : Fin 12) + 1 ≤ L6 x y (3 : Fin 12) ∧ L2 (x + (-1)) (y + 0) (1 : Fin 12) + 1 ≤ L6 x y (3 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (1 : Fin 12) + 1 ≤ L6 x y (3 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (1 : Fin 12) + 1 ≤ L6 x y (3 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (1 : Fin 12)), adj_edge x y (3 : Fin 12) (1 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (1 : Fin 12)), adj_edge x y (3 : Fin 12) (1 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
private lemma exists_pred_4 (x y : ℤ) (hne : (x, y, (4 : Fin 12)) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, (4 : Fin 12)) ∧ dZ u.1 u.2.1 u.2.2 + 1 ≤ dZ x y (4 : Fin 12) := by
  rcases dZ_cases x y (4 : Fin 12) with h | h | h | h | h | h
  ·
    by_cases he0 : L2 (x + 0) (y + 0) (2 : Fin 12) + 1 ≤ L1 x y (4 : Fin 12) ∧ L3 (x + 0) (y + 0) (2 : Fin 12) + 1 ≤ L1 x y (4 : Fin 12) ∧ L4 (x + 0) (y + 0) (2 : Fin 12) + 1 ≤ L1 x y (4 : Fin 12) ∧ L6 (x + 0) (y + 0) (2 : Fin 12) + 1 ≤ L1 x y (4 : Fin 12)
    · refine ⟨(x + 0, y + 0, (2 : Fin 12)), adj_edge x y (4 : Fin 12) (2 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (4 : Fin 12)), adj_edge x y (4 : Fin 12) (4 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (2 : Fin 12) + 1 ≤ L2 x y (4 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (2 : Fin 12) + 1 ≤ L2 x y (4 : Fin 12) ∧ L4 (x + (-1)) (y + 0) (2 : Fin 12) + 1 ≤ L2 x y (4 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (2 : Fin 12) + 1 ≤ L2 x y (4 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (2 : Fin 12)), adj_edge x y (4 : Fin 12) (2 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (4 : Fin 12)), adj_edge x y (4 : Fin 12) (4 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L2 (x + 1) (y + 0) (4 : Fin 12) + 1 ≤ L3 x y (4 : Fin 12) ∧ L4 (x + 1) (y + 0) (4 : Fin 12) + 1 ≤ L3 x y (4 : Fin 12) ∧ L5 (x + 1) (y + 0) (4 : Fin 12) + 1 ≤ L3 x y (4 : Fin 12) ∧ L6 (x + 1) (y + 0) (4 : Fin 12) + 1 ≤ L3 x y (4 : Fin 12)
    · refine ⟨(x + 1, y + 0, (4 : Fin 12)), adj_edge x y (4 : Fin 12) (4 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (6 : Fin 12)), adj_edge x y (4 : Fin 12) (6 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (4 : Fin 12) + 1 ≤ L4 x y (4 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (4 : Fin 12) + 1 ≤ L4 x y (4 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (4 : Fin 12) + 1 ≤ L4 x y (4 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (4 : Fin 12) + 1 ≤ L4 x y (4 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (4 : Fin 12)), adj_edge x y (4 : Fin 12) (4 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (6 : Fin 12)), adj_edge x y (4 : Fin 12) (6 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (2 : Fin 12) + 1 ≤ L5 x y (4 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (2 : Fin 12) + 1 ≤ L5 x y (4 : Fin 12) ∧ L4 (x + (-1)) (y + 0) (2 : Fin 12) + 1 ≤ L5 x y (4 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (2 : Fin 12) + 1 ≤ L5 x y (4 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (2 : Fin 12)), adj_edge x y (4 : Fin 12) (2 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (2 : Fin 12)), adj_edge x y (4 : Fin 12) (2 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (6 : Fin 12) + 1 ≤ L6 x y (4 : Fin 12) ∧ L2 (x + (-1)) (y + 0) (6 : Fin 12) + 1 ≤ L6 x y (4 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (6 : Fin 12) + 1 ≤ L6 x y (4 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (6 : Fin 12) + 1 ≤ L6 x y (4 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (6 : Fin 12)), adj_edge x y (4 : Fin 12) (6 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (6 : Fin 12)), adj_edge x y (4 : Fin 12) (6 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
private lemma exists_pred_5 (x y : ℤ) (hne : (x, y, (5 : Fin 12)) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, (5 : Fin 12)) ∧ dZ u.1 u.2.1 u.2.2 + 1 ≤ dZ x y (5 : Fin 12) := by
  rcases dZ_cases x y (5 : Fin 12) with h | h | h | h | h | h
  ·
    by_cases he0 : L2 (x + 1) (y + 0) (5 : Fin 12) + 1 ≤ L1 x y (5 : Fin 12) ∧ L4 (x + 1) (y + 0) (5 : Fin 12) + 1 ≤ L1 x y (5 : Fin 12) ∧ L5 (x + 1) (y + 0) (5 : Fin 12) + 1 ≤ L1 x y (5 : Fin 12) ∧ L6 (x + 1) (y + 0) (5 : Fin 12) + 1 ≤ L1 x y (5 : Fin 12)
    · refine ⟨(x + 1, y + 0, (5 : Fin 12)), adj_edge x y (5 : Fin 12) (5 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (7 : Fin 12)), adj_edge x y (5 : Fin 12) (7 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (5 : Fin 12) + 1 ≤ L2 x y (5 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (5 : Fin 12) + 1 ≤ L2 x y (5 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (5 : Fin 12) + 1 ≤ L2 x y (5 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (5 : Fin 12) + 1 ≤ L2 x y (5 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (5 : Fin 12)), adj_edge x y (5 : Fin 12) (5 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (7 : Fin 12)), adj_edge x y (5 : Fin 12) (7 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 1) (y + 0) (3 : Fin 12) + 1 ≤ L3 x y (5 : Fin 12) ∧ L2 (x + 1) (y + 0) (3 : Fin 12) + 1 ≤ L3 x y (5 : Fin 12) ∧ L4 (x + 1) (y + 0) (3 : Fin 12) + 1 ≤ L3 x y (5 : Fin 12) ∧ L5 (x + 1) (y + 0) (3 : Fin 12) + 1 ≤ L3 x y (5 : Fin 12)
    · refine ⟨(x + 1, y + 0, (3 : Fin 12)), adj_edge x y (5 : Fin 12) (3 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (5 : Fin 12)), adj_edge x y (5 : Fin 12) (5 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (3 : Fin 12) + 1 ≤ L4 x y (5 : Fin 12) ∧ L2 (x + 0) (y + 0) (3 : Fin 12) + 1 ≤ L4 x y (5 : Fin 12) ∧ L3 (x + 0) (y + 0) (3 : Fin 12) + 1 ≤ L4 x y (5 : Fin 12) ∧ L5 (x + 0) (y + 0) (3 : Fin 12) + 1 ≤ L4 x y (5 : Fin 12)
    · refine ⟨(x + 0, y + 0, (3 : Fin 12)), adj_edge x y (5 : Fin 12) (3 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (5 : Fin 12)), adj_edge x y (5 : Fin 12) (5 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (7 : Fin 12) + 1 ≤ L5 x y (5 : Fin 12) ∧ L3 (x + 0) (y + 0) (7 : Fin 12) + 1 ≤ L5 x y (5 : Fin 12) ∧ L4 (x + 0) (y + 0) (7 : Fin 12) + 1 ≤ L5 x y (5 : Fin 12) ∧ L6 (x + 0) (y + 0) (7 : Fin 12) + 1 ≤ L5 x y (5 : Fin 12)
    · refine ⟨(x + 0, y + 0, (7 : Fin 12)), adj_edge x y (5 : Fin 12) (7 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (7 : Fin 12)), adj_edge x y (5 : Fin 12) (7 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (3 : Fin 12) + 1 ≤ L6 x y (5 : Fin 12) ∧ L2 (x + 0) (y + 0) (3 : Fin 12) + 1 ≤ L6 x y (5 : Fin 12) ∧ L3 (x + 0) (y + 0) (3 : Fin 12) + 1 ≤ L6 x y (5 : Fin 12) ∧ L5 (x + 0) (y + 0) (3 : Fin 12) + 1 ≤ L6 x y (5 : Fin 12)
    · refine ⟨(x + 0, y + 0, (3 : Fin 12)), adj_edge x y (5 : Fin 12) (3 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (3 : Fin 12)), adj_edge x y (5 : Fin 12) (3 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
private lemma exists_pred_6 (x y : ℤ) (hne : (x, y, (6 : Fin 12)) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, (6 : Fin 12)) ∧ dZ u.1 u.2.1 u.2.2 + 1 ≤ dZ x y (6 : Fin 12) := by
  rcases dZ_cases x y (6 : Fin 12) with h | h | h | h | h | h
  ·
    by_cases he0 : L2 (x + 1) (y + 0) (4 : Fin 12) + 1 ≤ L1 x y (6 : Fin 12) ∧ L3 (x + 1) (y + 0) (4 : Fin 12) + 1 ≤ L1 x y (6 : Fin 12) ∧ L4 (x + 1) (y + 0) (4 : Fin 12) + 1 ≤ L1 x y (6 : Fin 12) ∧ L6 (x + 1) (y + 0) (4 : Fin 12) + 1 ≤ L1 x y (6 : Fin 12)
    · refine ⟨(x + 1, y + 0, (4 : Fin 12)), adj_edge x y (6 : Fin 12) (4 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (6 : Fin 12)), adj_edge x y (6 : Fin 12) (6 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (4 : Fin 12) + 1 ≤ L2 x y (6 : Fin 12) ∧ L3 (x + 0) (y + 0) (4 : Fin 12) + 1 ≤ L2 x y (6 : Fin 12) ∧ L4 (x + 0) (y + 0) (4 : Fin 12) + 1 ≤ L2 x y (6 : Fin 12) ∧ L6 (x + 0) (y + 0) (4 : Fin 12) + 1 ≤ L2 x y (6 : Fin 12)
    · refine ⟨(x + 0, y + 0, (4 : Fin 12)), adj_edge x y (6 : Fin 12) (4 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (6 : Fin 12)), adj_edge x y (6 : Fin 12) (6 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L2 (x + 1) (y + 0) (6 : Fin 12) + 1 ≤ L3 x y (6 : Fin 12) ∧ L4 (x + 1) (y + 0) (6 : Fin 12) + 1 ≤ L3 x y (6 : Fin 12) ∧ L5 (x + 1) (y + 0) (6 : Fin 12) + 1 ≤ L3 x y (6 : Fin 12) ∧ L6 (x + 1) (y + 0) (6 : Fin 12) + 1 ≤ L3 x y (6 : Fin 12)
    · refine ⟨(x + 1, y + 0, (6 : Fin 12)), adj_edge x y (6 : Fin 12) (6 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (8 : Fin 12)), adj_edge x y (6 : Fin 12) (8 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (6 : Fin 12) + 1 ≤ L4 x y (6 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (6 : Fin 12) + 1 ≤ L4 x y (6 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (6 : Fin 12) + 1 ≤ L4 x y (6 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (6 : Fin 12) + 1 ≤ L4 x y (6 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (6 : Fin 12)), adj_edge x y (6 : Fin 12) (6 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (8 : Fin 12)), adj_edge x y (6 : Fin 12) (8 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (4 : Fin 12) + 1 ≤ L5 x y (6 : Fin 12) ∧ L3 (x + 0) (y + 0) (4 : Fin 12) + 1 ≤ L5 x y (6 : Fin 12) ∧ L4 (x + 0) (y + 0) (4 : Fin 12) + 1 ≤ L5 x y (6 : Fin 12) ∧ L6 (x + 0) (y + 0) (4 : Fin 12) + 1 ≤ L5 x y (6 : Fin 12)
    · refine ⟨(x + 0, y + 0, (4 : Fin 12)), adj_edge x y (6 : Fin 12) (4 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (4 : Fin 12)), adj_edge x y (6 : Fin 12) (4 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (8 : Fin 12) + 1 ≤ L6 x y (6 : Fin 12) ∧ L2 (x + 0) (y + 0) (8 : Fin 12) + 1 ≤ L6 x y (6 : Fin 12) ∧ L3 (x + 0) (y + 0) (8 : Fin 12) + 1 ≤ L6 x y (6 : Fin 12) ∧ L5 (x + 0) (y + 0) (8 : Fin 12) + 1 ≤ L6 x y (6 : Fin 12)
    · refine ⟨(x + 0, y + 0, (8 : Fin 12)), adj_edge x y (6 : Fin 12) (8 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (8 : Fin 12)), adj_edge x y (6 : Fin 12) (8 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
private lemma exists_pred_7 (x y : ℤ) (hne : (x, y, (7 : Fin 12)) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, (7 : Fin 12)) ∧ dZ u.1 u.2.1 u.2.2 + 1 ≤ dZ x y (7 : Fin 12) := by
  rcases dZ_cases x y (7 : Fin 12) with h | h | h | h | h | h
  ·
    by_cases he0 : L2 (x + 1) (y + 0) (7 : Fin 12) + 1 ≤ L1 x y (7 : Fin 12) ∧ L4 (x + 1) (y + 0) (7 : Fin 12) + 1 ≤ L1 x y (7 : Fin 12) ∧ L5 (x + 1) (y + 0) (7 : Fin 12) + 1 ≤ L1 x y (7 : Fin 12) ∧ L6 (x + 1) (y + 0) (7 : Fin 12) + 1 ≤ L1 x y (7 : Fin 12)
    · refine ⟨(x + 1, y + 0, (7 : Fin 12)), adj_edge x y (7 : Fin 12) (7 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (9 : Fin 12)), adj_edge x y (7 : Fin 12) (9 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (7 : Fin 12) + 1 ≤ L2 x y (7 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (7 : Fin 12) + 1 ≤ L2 x y (7 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (7 : Fin 12) + 1 ≤ L2 x y (7 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (7 : Fin 12) + 1 ≤ L2 x y (7 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (7 : Fin 12)), adj_edge x y (7 : Fin 12) (7 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (9 : Fin 12)), adj_edge x y (7 : Fin 12) (9 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (5 : Fin 12) + 1 ≤ L3 x y (7 : Fin 12) ∧ L2 (x + 0) (y + 0) (5 : Fin 12) + 1 ≤ L3 x y (7 : Fin 12) ∧ L4 (x + 0) (y + 0) (5 : Fin 12) + 1 ≤ L3 x y (7 : Fin 12) ∧ L5 (x + 0) (y + 0) (5 : Fin 12) + 1 ≤ L3 x y (7 : Fin 12)
    · refine ⟨(x + 0, y + 0, (5 : Fin 12)), adj_edge x y (7 : Fin 12) (5 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (7 : Fin 12)), adj_edge x y (7 : Fin 12) (7 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (5 : Fin 12) + 1 ≤ L4 x y (7 : Fin 12) ∧ L2 (x + (-1)) (y + 0) (5 : Fin 12) + 1 ≤ L4 x y (7 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (5 : Fin 12) + 1 ≤ L4 x y (7 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (5 : Fin 12) + 1 ≤ L4 x y (7 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (5 : Fin 12)), adj_edge x y (7 : Fin 12) (5 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (7 : Fin 12)), adj_edge x y (7 : Fin 12) (7 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (9 : Fin 12) + 1 ≤ L5 x y (7 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (9 : Fin 12) + 1 ≤ L5 x y (7 : Fin 12) ∧ L4 (x + (-1)) (y + 0) (9 : Fin 12) + 1 ≤ L5 x y (7 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (9 : Fin 12) + 1 ≤ L5 x y (7 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (9 : Fin 12)), adj_edge x y (7 : Fin 12) (9 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (9 : Fin 12)), adj_edge x y (7 : Fin 12) (9 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (5 : Fin 12) + 1 ≤ L6 x y (7 : Fin 12) ∧ L2 (x + (-1)) (y + 0) (5 : Fin 12) + 1 ≤ L6 x y (7 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (5 : Fin 12) + 1 ≤ L6 x y (7 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (5 : Fin 12) + 1 ≤ L6 x y (7 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (5 : Fin 12)), adj_edge x y (7 : Fin 12) (5 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (5 : Fin 12)), adj_edge x y (7 : Fin 12) (5 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
private lemma exists_pred_8 (x y : ℤ) (hne : (x, y, (8 : Fin 12)) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, (8 : Fin 12)) ∧ dZ u.1 u.2.1 u.2.2 + 1 ≤ dZ x y (8 : Fin 12) := by
  rcases dZ_cases x y (8 : Fin 12) with h | h | h | h | h | h
  ·
    by_cases he0 : L2 (x + 0) (y + 0) (6 : Fin 12) + 1 ≤ L1 x y (8 : Fin 12) ∧ L3 (x + 0) (y + 0) (6 : Fin 12) + 1 ≤ L1 x y (8 : Fin 12) ∧ L4 (x + 0) (y + 0) (6 : Fin 12) + 1 ≤ L1 x y (8 : Fin 12) ∧ L6 (x + 0) (y + 0) (6 : Fin 12) + 1 ≤ L1 x y (8 : Fin 12)
    · refine ⟨(x + 0, y + 0, (6 : Fin 12)), adj_edge x y (8 : Fin 12) (6 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (8 : Fin 12)), adj_edge x y (8 : Fin 12) (8 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (6 : Fin 12) + 1 ≤ L2 x y (8 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (6 : Fin 12) + 1 ≤ L2 x y (8 : Fin 12) ∧ L4 (x + (-1)) (y + 0) (6 : Fin 12) + 1 ≤ L2 x y (8 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (6 : Fin 12) + 1 ≤ L2 x y (8 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (6 : Fin 12)), adj_edge x y (8 : Fin 12) (6 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (8 : Fin 12)), adj_edge x y (8 : Fin 12) (8 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L2 (x + 1) (y + 0) (8 : Fin 12) + 1 ≤ L3 x y (8 : Fin 12) ∧ L4 (x + 1) (y + 0) (8 : Fin 12) + 1 ≤ L3 x y (8 : Fin 12) ∧ L5 (x + 1) (y + 0) (8 : Fin 12) + 1 ≤ L3 x y (8 : Fin 12) ∧ L6 (x + 1) (y + 0) (8 : Fin 12) + 1 ≤ L3 x y (8 : Fin 12)
    · refine ⟨(x + 1, y + 0, (8 : Fin 12)), adj_edge x y (8 : Fin 12) (8 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (10 : Fin 12)), adj_edge x y (8 : Fin 12) (10 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (8 : Fin 12) + 1 ≤ L4 x y (8 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (8 : Fin 12) + 1 ≤ L4 x y (8 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (8 : Fin 12) + 1 ≤ L4 x y (8 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (8 : Fin 12) + 1 ≤ L4 x y (8 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (8 : Fin 12)), adj_edge x y (8 : Fin 12) (8 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (10 : Fin 12)), adj_edge x y (8 : Fin 12) (10 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (6 : Fin 12) + 1 ≤ L5 x y (8 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (6 : Fin 12) + 1 ≤ L5 x y (8 : Fin 12) ∧ L4 (x + (-1)) (y + 0) (6 : Fin 12) + 1 ≤ L5 x y (8 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (6 : Fin 12) + 1 ≤ L5 x y (8 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (6 : Fin 12)), adj_edge x y (8 : Fin 12) (6 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (6 : Fin 12)), adj_edge x y (8 : Fin 12) (6 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (10 : Fin 12) + 1 ≤ L6 x y (8 : Fin 12) ∧ L2 (x + (-1)) (y + 0) (10 : Fin 12) + 1 ≤ L6 x y (8 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (10 : Fin 12) + 1 ≤ L6 x y (8 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (10 : Fin 12) + 1 ≤ L6 x y (8 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (10 : Fin 12)), adj_edge x y (8 : Fin 12) (10 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (10 : Fin 12)), adj_edge x y (8 : Fin 12) (10 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
private lemma exists_pred_9 (x y : ℤ) (hne : (x, y, (9 : Fin 12)) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, (9 : Fin 12)) ∧ dZ u.1 u.2.1 u.2.2 + 1 ≤ dZ x y (9 : Fin 12) := by
  rcases dZ_cases x y (9 : Fin 12) with h | h | h | h | h | h
  ·
    by_cases he0 : L2 (x + 1) (y + 0) (9 : Fin 12) + 1 ≤ L1 x y (9 : Fin 12) ∧ L4 (x + 1) (y + 0) (9 : Fin 12) + 1 ≤ L1 x y (9 : Fin 12) ∧ L5 (x + 1) (y + 0) (9 : Fin 12) + 1 ≤ L1 x y (9 : Fin 12) ∧ L6 (x + 1) (y + 0) (9 : Fin 12) + 1 ≤ L1 x y (9 : Fin 12)
    · refine ⟨(x + 1, y + 0, (9 : Fin 12)), adj_edge x y (9 : Fin 12) (9 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (11 : Fin 12)), adj_edge x y (9 : Fin 12) (11 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (9 : Fin 12) + 1 ≤ L2 x y (9 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (9 : Fin 12) + 1 ≤ L2 x y (9 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (9 : Fin 12) + 1 ≤ L2 x y (9 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (9 : Fin 12) + 1 ≤ L2 x y (9 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (9 : Fin 12)), adj_edge x y (9 : Fin 12) (9 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (11 : Fin 12)), adj_edge x y (9 : Fin 12) (11 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 1) (y + 0) (7 : Fin 12) + 1 ≤ L3 x y (9 : Fin 12) ∧ L2 (x + 1) (y + 0) (7 : Fin 12) + 1 ≤ L3 x y (9 : Fin 12) ∧ L4 (x + 1) (y + 0) (7 : Fin 12) + 1 ≤ L3 x y (9 : Fin 12) ∧ L5 (x + 1) (y + 0) (7 : Fin 12) + 1 ≤ L3 x y (9 : Fin 12)
    · refine ⟨(x + 1, y + 0, (7 : Fin 12)), adj_edge x y (9 : Fin 12) (7 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (9 : Fin 12)), adj_edge x y (9 : Fin 12) (9 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (7 : Fin 12) + 1 ≤ L4 x y (9 : Fin 12) ∧ L2 (x + 0) (y + 0) (7 : Fin 12) + 1 ≤ L4 x y (9 : Fin 12) ∧ L3 (x + 0) (y + 0) (7 : Fin 12) + 1 ≤ L4 x y (9 : Fin 12) ∧ L5 (x + 0) (y + 0) (7 : Fin 12) + 1 ≤ L4 x y (9 : Fin 12)
    · refine ⟨(x + 0, y + 0, (7 : Fin 12)), adj_edge x y (9 : Fin 12) (7 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (9 : Fin 12)), adj_edge x y (9 : Fin 12) (9 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (11 : Fin 12) + 1 ≤ L5 x y (9 : Fin 12) ∧ L3 (x + 0) (y + 0) (11 : Fin 12) + 1 ≤ L5 x y (9 : Fin 12) ∧ L4 (x + 0) (y + 0) (11 : Fin 12) + 1 ≤ L5 x y (9 : Fin 12) ∧ L6 (x + 0) (y + 0) (11 : Fin 12) + 1 ≤ L5 x y (9 : Fin 12)
    · refine ⟨(x + 0, y + 0, (11 : Fin 12)), adj_edge x y (9 : Fin 12) (11 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (11 : Fin 12)), adj_edge x y (9 : Fin 12) (11 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (7 : Fin 12) + 1 ≤ L6 x y (9 : Fin 12) ∧ L2 (x + 0) (y + 0) (7 : Fin 12) + 1 ≤ L6 x y (9 : Fin 12) ∧ L3 (x + 0) (y + 0) (7 : Fin 12) + 1 ≤ L6 x y (9 : Fin 12) ∧ L5 (x + 0) (y + 0) (7 : Fin 12) + 1 ≤ L6 x y (9 : Fin 12)
    · refine ⟨(x + 0, y + 0, (7 : Fin 12)), adj_edge x y (9 : Fin 12) (7 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (7 : Fin 12)), adj_edge x y (9 : Fin 12) (7 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
private lemma exists_pred_10 (x y : ℤ) (hne : (x, y, (10 : Fin 12)) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, (10 : Fin 12)) ∧ dZ u.1 u.2.1 u.2.2 + 1 ≤ dZ x y (10 : Fin 12) := by
  rcases dZ_cases x y (10 : Fin 12) with h | h | h | h | h | h
  ·
    by_cases he0 : L2 (x + 1) (y + 0) (8 : Fin 12) + 1 ≤ L1 x y (10 : Fin 12) ∧ L3 (x + 1) (y + 0) (8 : Fin 12) + 1 ≤ L1 x y (10 : Fin 12) ∧ L4 (x + 1) (y + 0) (8 : Fin 12) + 1 ≤ L1 x y (10 : Fin 12) ∧ L6 (x + 1) (y + 0) (8 : Fin 12) + 1 ≤ L1 x y (10 : Fin 12)
    · refine ⟨(x + 1, y + 0, (8 : Fin 12)), adj_edge x y (10 : Fin 12) (8 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (10 : Fin 12)), adj_edge x y (10 : Fin 12) (10 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (8 : Fin 12) + 1 ≤ L2 x y (10 : Fin 12) ∧ L3 (x + 0) (y + 0) (8 : Fin 12) + 1 ≤ L2 x y (10 : Fin 12) ∧ L4 (x + 0) (y + 0) (8 : Fin 12) + 1 ≤ L2 x y (10 : Fin 12) ∧ L6 (x + 0) (y + 0) (8 : Fin 12) + 1 ≤ L2 x y (10 : Fin 12)
    · refine ⟨(x + 0, y + 0, (8 : Fin 12)), adj_edge x y (10 : Fin 12) (8 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (10 : Fin 12)), adj_edge x y (10 : Fin 12) (10 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L2 (x + 1) (y + 0) (10 : Fin 12) + 1 ≤ L3 x y (10 : Fin 12) ∧ L4 (x + 1) (y + 0) (10 : Fin 12) + 1 ≤ L3 x y (10 : Fin 12) ∧ L5 (x + 1) (y + 0) (10 : Fin 12) + 1 ≤ L3 x y (10 : Fin 12) ∧ L6 (x + 1) (y + 0) (10 : Fin 12) + 1 ≤ L3 x y (10 : Fin 12)
    · refine ⟨(x + 1, y + 0, (10 : Fin 12)), adj_edge x y (10 : Fin 12) (10 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (11 : Fin 12)), adj_edge x y (10 : Fin 12) (11 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (10 : Fin 12) + 1 ≤ L4 x y (10 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (10 : Fin 12) + 1 ≤ L4 x y (10 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (10 : Fin 12) + 1 ≤ L4 x y (10 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (10 : Fin 12) + 1 ≤ L4 x y (10 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (10 : Fin 12)), adj_edge x y (10 : Fin 12) (10 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (11 : Fin 12)), adj_edge x y (10 : Fin 12) (11 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (8 : Fin 12) + 1 ≤ L5 x y (10 : Fin 12) ∧ L3 (x + 0) (y + 0) (8 : Fin 12) + 1 ≤ L5 x y (10 : Fin 12) ∧ L4 (x + 0) (y + 0) (8 : Fin 12) + 1 ≤ L5 x y (10 : Fin 12) ∧ L6 (x + 0) (y + 0) (8 : Fin 12) + 1 ≤ L5 x y (10 : Fin 12)
    · refine ⟨(x + 0, y + 0, (8 : Fin 12)), adj_edge x y (10 : Fin 12) (8 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (8 : Fin 12)), adj_edge x y (10 : Fin 12) (8 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (11 : Fin 12) + 1 ≤ L6 x y (10 : Fin 12) ∧ L2 (x + 0) (y + 0) (11 : Fin 12) + 1 ≤ L6 x y (10 : Fin 12) ∧ L3 (x + 0) (y + 0) (11 : Fin 12) + 1 ≤ L6 x y (10 : Fin 12) ∧ L5 (x + 0) (y + 0) (11 : Fin 12) + 1 ≤ L6 x y (10 : Fin 12)
    · refine ⟨(x + 0, y + 0, (11 : Fin 12)), adj_edge x y (10 : Fin 12) (11 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (11 : Fin 12)), adj_edge x y (10 : Fin 12) (11 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
private lemma exists_pred_11 (x y : ℤ) (hne : (x, y, (11 : Fin 12)) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, (11 : Fin 12)) ∧ dZ u.1 u.2.1 u.2.2 + 1 ≤ dZ x y (11 : Fin 12) := by
  rcases dZ_cases x y (11 : Fin 12) with h | h | h | h | h | h
  ·
    by_cases he0 : L2 (x + 0) (y + 0) (10 : Fin 12) + 1 ≤ L1 x y (11 : Fin 12) ∧ L3 (x + 0) (y + 0) (10 : Fin 12) + 1 ≤ L1 x y (11 : Fin 12) ∧ L4 (x + 0) (y + 0) (10 : Fin 12) + 1 ≤ L1 x y (11 : Fin 12) ∧ L6 (x + 0) (y + 0) (10 : Fin 12) + 1 ≤ L1 x y (11 : Fin 12)
    · refine ⟨(x + 0, y + 0, (10 : Fin 12)), adj_edge x y (11 : Fin 12) (10 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (11 : Fin 12)), adj_edge x y (11 : Fin 12) (11 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (10 : Fin 12) + 1 ≤ L2 x y (11 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (10 : Fin 12) + 1 ≤ L2 x y (11 : Fin 12) ∧ L4 (x + (-1)) (y + 0) (10 : Fin 12) + 1 ≤ L2 x y (11 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (10 : Fin 12) + 1 ≤ L2 x y (11 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (10 : Fin 12)), adj_edge x y (11 : Fin 12) (10 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (11 : Fin 12)), adj_edge x y (11 : Fin 12) (11 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + 0) (y + 0) (9 : Fin 12) + 1 ≤ L3 x y (11 : Fin 12) ∧ L2 (x + 0) (y + 0) (9 : Fin 12) + 1 ≤ L3 x y (11 : Fin 12) ∧ L4 (x + 0) (y + 0) (9 : Fin 12) + 1 ≤ L3 x y (11 : Fin 12) ∧ L5 (x + 0) (y + 0) (9 : Fin 12) + 1 ≤ L3 x y (11 : Fin 12)
    · refine ⟨(x + 0, y + 0, (9 : Fin 12)), adj_edge x y (11 : Fin 12) (9 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 1, y + 0, (11 : Fin 12)), adj_edge x y (11 : Fin 12) (11 : Fin 12) 1 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (9 : Fin 12) + 1 ≤ L4 x y (11 : Fin 12) ∧ L2 (x + (-1)) (y + 0) (9 : Fin 12) + 1 ≤ L4 x y (11 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (9 : Fin 12) + 1 ≤ L4 x y (11 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (9 : Fin 12) + 1 ≤ L4 x y (11 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (9 : Fin 12)), adj_edge x y (11 : Fin 12) (9 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + (-1), y + 0, (11 : Fin 12)), adj_edge x y (11 : Fin 12) (11 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (10 : Fin 12) + 1 ≤ L5 x y (11 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (10 : Fin 12) + 1 ≤ L5 x y (11 : Fin 12) ∧ L4 (x + (-1)) (y + 0) (10 : Fin 12) + 1 ≤ L5 x y (11 : Fin 12) ∧ L6 (x + (-1)) (y + 0) (10 : Fin 12) + 1 ≤ L5 x y (11 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (10 : Fin 12)), adj_edge x y (11 : Fin 12) (10 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (10 : Fin 12)), adj_edge x y (11 : Fin 12) (10 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
  ·
    by_cases he0 : L1 (x + (-1)) (y + 0) (9 : Fin 12) + 1 ≤ L6 x y (11 : Fin 12) ∧ L2 (x + (-1)) (y + 0) (9 : Fin 12) + 1 ≤ L6 x y (11 : Fin 12) ∧ L3 (x + (-1)) (y + 0) (9 : Fin 12) + 1 ≤ L6 x y (11 : Fin 12) ∧ L5 (x + (-1)) (y + 0) (9 : Fin 12) + 1 ≤ L6 x y (11 : Fin 12)
    · refine ⟨(x + (-1), y + 0, (9 : Fin 12)), adj_edge x y (11 : Fin 12) (9 : Fin 12) (-1) 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega
    ·
      refine ⟨(x + 0, y + 0, (9 : Fin 12)), adj_edge x y (11 : Fin 12) (9 : Fin 12) 0 0 (by decide) (by decide), ?_⟩
      simp only [dZ, L1, L2, L3, L4, L5, L6, c1, c2, c3, c4, c5, c6] at h he0 ⊢; omega

private lemma exists_pred (x y : ℤ) (s : Fin 12) (hne : (x, y, s) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, s) ∧ dZ u.1 u.2.1 u.2.2 + 1 ≤ dZ x y s := by
  fin_cases s
  · exact exists_pred_0 x y hne
  · exact exists_pred_1 x y hne
  · exact exists_pred_2 x y hne
  · exact exists_pred_3 x y hne
  · exact exists_pred_4 x y hne
  · exact exists_pred_5 x y hne
  · exact exists_pred_6 x y hne
  · exact exists_pred_7 x y hne
  · exact exists_pred_8 x y hne
  · exact exists_pred_9 x y hne
  · exact exists_pred_10 x y hne
  · exact exists_pred_11 x y hne

private lemma dZ_le_walk_length {u v : ℤ × ℤ × Fin 12} (p : G.Walk u v) :
    dZ v.1 v.2.1 v.2.2 ≤ dZ u.1 u.2.1 u.2.2 + (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have h1 := dZ_adj_le hab
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private lemma reachable_and_dist_le (n : ℕ) :
    ∀ v : ℤ × ℤ × Fin 12, dZ v.1 v.2.1 v.2.2 = (n : ℤ) → G.Reachable v0 v ∧ G.dist v0 v ≤ n := by
  induction n with
  | zero =>
    intro v hv
    have hv0 : v = v0 := by
      by_contra hne
      have := dZ_pos v.1 v.2.1 v.2.2 hne
      omega
    subst hv0
    exact ⟨SimpleGraph.Reachable.refl v0, by simp⟩
  | succ k ih =>
    intro v hv
    have hne : v ≠ v0 := by
      intro heq
      subst heq
      have hv0 := dZ_v0
      dsimp [v0] at hv
      rw [hv0] at hv
      omega
    obtain ⟨u, hadj, hstep⟩ := exists_pred v.1 v.2.1 v.2.2 hne
    have hup : dZ v.1 v.2.1 v.2.2 ≤ dZ u.1 u.2.1 u.2.2 + 1 := dZ_adj_le hadj
    have hu_eq : dZ u.1 u.2.1 u.2.2 = (k : ℤ) := by omega
    obtain ⟨hreach, hdle⟩ := ih u hu_eq
    have hreach' : G.Reachable v0 v := hreach.trans hadj.reachable
    refine ⟨hreach', ?_⟩
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    let hwalk : G.Walk v0 v := p.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    have hle := SimpleGraph.dist_le hwalk
    simp only [hwalk, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil] at hle
    omega

private lemma G_dist_eq (v : ℤ × ℤ × Fin 12) :
    G.dist v0 v = (dZ v.1 v.2.1 v.2.2).toNat := by
  have hnn := dZ_nonneg v.1 v.2.1 v.2.2
  have hcast : ((dZ v.1 v.2.1 v.2.2).toNat : ℤ) = dZ v.1 v.2.1 v.2.2 := Int.toNat_of_nonneg hnn
  obtain ⟨hreach, hle⟩ := reachable_and_dist_le (dZ v.1 v.2.1 v.2.2).toNat v hcast.symm
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hge := dZ_le_walk_length p
  have hv0 := dZ_v0
  dsimp [v0] at hge
  rw [hv0, zero_add] at hge
  have hge' : (dZ v.1 v.2.1 v.2.2).toNat ≤ p.length := by
    have : ((dZ v.1 v.2.1 v.2.2).toNat : ℤ) ≤ (p.length : ℤ) := by rw [hcast]; exact hge
    exact_mod_cast this
  omega

private def yLo (n : ℕ) (s : Fin 12) : ℤ := -(((n : ℤ) - c5 s) / 12)
private def yHi (n : ℕ) (s : Fin 12) : ℤ := ((n : ℤ) - c6 s) / 12
private def xLo (n : ℕ) (y : ℤ) (s : Fin 12) : ℤ := max (-7 * y + c1 s - (n : ℤ)) (6 * y + c3 s - (n : ℤ))
private def xHi (n : ℕ) (y : ℤ) (s : Fin 12) : ℤ := min ((n : ℤ) + 6 * y - c2 s) ((n : ℤ) - 7 * y - c4 s)

private def yIntLo (n : ℕ) (s : Fin 12) : ℤ :=
  if -12 * yLo n s + c5 s = (n : ℤ) then yLo n s + 1 else yLo n s
private def yIntHi (n : ℕ) (s : Fin 12) : ℤ :=
  if 12 * yHi n s + c6 s = (n : ℤ) then yHi n s - 1 else yHi n s
private def botCard (n : ℕ) (s : Fin 12) : ℕ :=
  if -12 * yLo n s + c5 s = (n : ℤ) then (xHi n (yLo n s) s + 1 - xLo n (yLo n s) s).toNat else 0
private def topCard (n : ℕ) (s : Fin 12) : ℕ :=
  if 12 * yHi n s + c6 s = (n : ℤ) then (xHi n (yHi n s) s + 1 - xLo n (yHi n s) s).toNat else 0
private def intCard (n : ℕ) (s : Fin 12) : ℕ :=
  2 * (yIntHi n s + 1 - yIntLo n s).toNat
private def sliceCard (n : ℕ) (s : Fin 12) : ℕ :=
  botCard n s + intCard n s + topCard n s
private def aFun (n : ℕ) : ℕ :=
  if n = 0 then 1 else ∑ s : Fin 12, sliceCard n s

private lemma dZ_le_iff (n : ℕ) (x y : ℤ) (s : Fin 12) :
    dZ x y s ≤ (n : ℤ) ↔ yLo n s ≤ y ∧ y ≤ yHi n s ∧ xLo n y s ≤ x ∧ x ≤ xHi n y s := by
  dsimp [dZ, L1, L2, L3, L4, L5, L6, yLo, yHi, xLo, xHi]
  omega

private lemma interior_xLo_lt_xHi (n : ℕ) (hn : 1 ≤ n) (s : Fin 12) (y : ℤ)
    (h1 : -12 * y + c5 s < (n : ℤ)) (h2 : 12 * y + c6 s < (n : ℤ)) :
    xLo n y s < xHi n y s := by
  fin_cases s <;> simp only [xLo, xHi, c1, c2, c3, c4, c5, c6] at h1 h2 ⊢ <;> omega

private lemma c5_add_c6_le (s : Fin 12) : c5 s + c6 s ≤ 0 := by
  fin_cases s <;> decide

private noncomputable def rowFinset (n : ℕ) (s : Fin 12) (y : ℤ) : Finset ℤ :=
  if -12 * y + c5 s = (n : ℤ) ∨ 12 * y + c6 s = (n : ℤ) then
    Finset.Icc (xLo n y s) (xHi n y s)
  else
    {xLo n y s, xHi n y s}

private lemma mem_rowFinset_iff (n : ℕ) (hn : 1 ≤ n) (s : Fin 12) (y : ℤ)
    (hy1 : yLo n s ≤ y) (hy2 : y ≤ yHi n s) (x : ℤ) :
    x ∈ rowFinset n s y ↔ dZ x y s = (n : ℤ) := by
  have hy_bot : -12 * y + c5 s ≤ (n : ℤ) := by dsimp [yLo] at hy1; omega
  have hy_top : 12 * y + c6 s ≤ (n : ℤ) := by dsimp [yHi] at hy2; omega
  unfold rowFinset
  split_ifs with hbd
  · simp only [Finset.mem_Icc]
    have hle := dZ_le_iff n x y s
    dsimp [dZ, L1, L2, L3, L4, L5, L6, xLo, xHi] at hle ⊢
    omega
  · push Not at hbd
    have hlt := interior_xLo_lt_xHi n hn s y (by omega) (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hle := dZ_le_iff n x y s
    dsimp [dZ, L1, L2, L3, L4, L5, L6, xLo, xHi] at hle hlt ⊢
    omega

private lemma card_rowFinset (n : ℕ) (hn : 1 ≤ n) (s : Fin 12) (y : ℤ)
    (hy1 : yLo n s ≤ y) (hy2 : y ≤ yHi n s) :
    (rowFinset n s y).card =
      if -12 * y + c5 s = (n : ℤ) ∨ 12 * y + c6 s = (n : ℤ) then
        (xHi n y s + 1 - xLo n y s).toNat
      else 2 := by
  have hy_bot : -12 * y + c5 s ≤ (n : ℤ) := by dsimp [yLo] at hy1; omega
  have hy_top : 12 * y + c6 s ≤ (n : ℤ) := by dsimp [yHi] at hy2; omega
  unfold rowFinset
  split_ifs with hbd
  · exact Int.card_Icc _ _
  · push Not at hbd
    have hlt := interior_xLo_lt_xHi n hn s y (by omega) (by omega)
    exact Finset.card_pair (ne_of_lt hlt)

private lemma sum_rowFinset_eq_sliceCard (n : ℕ) (hn : 1 ≤ n) (s : Fin 12) :
    ∑ y ∈ Finset.Icc (yLo n s) (yHi n s), (rowFinset n s y).card = sliceCard n s := by
  have hc56 := c5_add_c6_le s
  have hbot_le : -12 * yLo n s + c5 s = (n : ℤ) → yLo n s ≤ yHi n s := by
    intro h1; dsimp [yLo, yHi] at h1 ⊢; omega
  have htop_le : 12 * yHi n s + c6 s = (n : ℤ) → yLo n s ≤ yHi n s := by
    intro h1; dsimp [yLo, yHi] at h1 ⊢; omega
  have hne_ends : (-12 * yLo n s + c5 s = (n : ℤ) ∧ 12 * yHi n s + c6 s = (n : ℤ)) → yLo n s < yHi n s := by
    intro ⟨h1, h2⟩; omega
  have hcongr : ∑ y ∈ Finset.Icc (yLo n s) (yHi n s), (rowFinset n s y).card =
      ∑ y ∈ Finset.Icc (yLo n s) (yHi n s),
        (if -12 * y + c5 s = (n : ℤ) ∨ 12 * y + c6 s = (n : ℤ) then
          (xHi n y s + 1 - xLo n y s).toNat else 2) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [Finset.mem_Icc] at hy
    exact card_rowFinset n hn s y hy.1 hy.2
  rw [hcongr]
  have h_inner_eq : ∀ y ∈ Finset.Icc (yIntLo n s) (yIntHi n s),
      (if -12 * y + c5 s = (n : ℤ) ∨ 12 * y + c6 s = (n : ℤ) then
        (xHi n y s + 1 - xLo n y s).toNat else 2) = 2 := by
    intro y hy
    simp only [Finset.mem_Icc, yIntLo, yIntHi] at hy
    rw [if_neg]
    dsimp [yLo, yHi] at hy
    split_ifs at hy <;> omega
  have hsum_int : ∑ y ∈ Finset.Icc (yIntLo n s) (yIntHi n s),
      (if -12 * y + c5 s = (n : ℤ) ∨ 12 * y + c6 s = (n : ℤ) then
        (xHi n y s + 1 - xLo n y s).toNat else 2) = intCard n s := by
    rw [Finset.sum_congr rfl h_inner_eq, Finset.sum_const, smul_eq_mul, mul_comm, Int.card_Icc]
    rfl
  unfold sliceCard botCard topCard
  by_cases hbot : -12 * yLo n s + c5 s = (n : ℤ) <;>
    by_cases htop : 12 * yHi n s + c6 s = (n : ℤ)
  · have hlt := hne_ends ⟨hbot, htop⟩
    have hset : Finset.Icc (yLo n s) (yHi n s) =
        insert (yLo n s) (insert (yHi n s) (Finset.Icc (yIntLo n s) (yIntHi n s))) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert, yIntLo, yIntHi, hbot, htop, ↓reduceIte]; omega
    have hnot1 : yLo n s ∉ insert (yHi n s) (Finset.Icc (yIntLo n s) (yIntHi n s)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, yIntLo, yIntHi, hbot, htop, ↓reduceIte]; omega
    have hnot2 : yHi n s ∉ Finset.Icc (yIntLo n s) (yIntHi n s) := by
      simp only [Finset.mem_Icc, yIntLo, yIntHi, hbot, htop, ↓reduceIte]; omega
    rw [hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2, hsum_int]
    simp only [hbot, htop, true_or, or_true, ↓reduceIte]
    omega
  · have hle := hbot_le hbot
    have hset : Finset.Icc (yLo n s) (yHi n s) =
        insert (yLo n s) (Finset.Icc (yIntLo n s) (yIntHi n s)) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert, yIntLo, yIntHi, hbot, htop, ↓reduceIte]; omega
    have hnot1 : yLo n s ∉ Finset.Icc (yIntLo n s) (yIntHi n s) := by
      simp only [Finset.mem_Icc, yIntLo, yIntHi, hbot, htop, ↓reduceIte]; omega
    rw [hset, Finset.sum_insert hnot1, hsum_int]
    simp only [hbot, htop, true_or, ↓reduceIte]
    omega
  · have hle := htop_le htop
    have hset : Finset.Icc (yLo n s) (yHi n s) =
        insert (yHi n s) (Finset.Icc (yIntLo n s) (yIntHi n s)) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert, yIntLo, yIntHi, hbot, htop, ↓reduceIte]; omega
    have hnot2 : yHi n s ∉ Finset.Icc (yIntLo n s) (yIntHi n s) := by
      simp only [Finset.mem_Icc, yIntLo, yIntHi, hbot, htop, ↓reduceIte]; omega
    rw [hset, Finset.sum_insert hnot2, hsum_int]
    simp only [hbot, htop, or_true, ↓reduceIte]
    omega
  · have hset : Finset.Icc (yLo n s) (yHi n s) = Finset.Icc (yIntLo n s) (yIntHi n s) := by
      ext y; simp only [Finset.mem_Icc, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    rw [hset, hsum_int]
    simp only [hbot, htop, ↓reduceIte]
    omega

private lemma a_eq_aFun (n : ℕ) : a n = aFun n := by
  unfold a aFun
  by_cases hn0 : n = 0
  · subst hn0
    simp only [↓reduceIte]
    have hset : {v : ℤ × ℤ × Fin 12 | G.dist v0 v = 0} = {v0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, G_dist_eq]
      constructor
      · intro h
        by_contra hne
        have := dZ_pos v.1 v.2.1 v.2.2 hne
        omega
      · rintro rfl
        have := dZ_v0
        dsimp [v0]
        omega
    rw [hset, Set.ncard_singleton]
  · simp only [hn0, ↓reduceIte]
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let F : Finset (ℤ × ℤ × Fin 12) :=
      Finset.univ.biUnion fun s : Fin 12 =>
        (Finset.Icc (yLo n s) (yHi n s)).biUnion fun y =>
          (rowFinset n s y).image fun x => (x, y, s)
    have hset : {v : ℤ × ℤ × Fin 12 | G.dist v0 v = n} = (F : Set (ℤ × ℤ × Fin 12)) := by
      ext ⟨x, y, s⟩
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, F, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_Icc, Finset.mem_image, Prod.mk.injEq, G_dist_eq]
      have hnn := dZ_nonneg x y s
      constructor
      · intro h
        have hd : dZ x y s = (n : ℤ) := by omega
        have hle := (dZ_le_iff n x y s).mp (le_of_eq hd)
        refine ⟨s, y, ⟨hle.1, hle.2.1⟩, x, ?_, rfl, rfl, rfl⟩
        exact (mem_rowFinset_iff n hn s y hle.1 hle.2.1 x).mpr hd
      · rintro ⟨s', y', ⟨hy1, hy2⟩, x', hx', rfl, rfl, rfl⟩
        have hd := (mem_rowFinset_iff n hn s' y' hy1 hy2 x').mp hx'
        omega
    rw [hset, Set.ncard_coe_finset]
    have hdisj1 : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 12)) : Set (Fin 12)) fun s =>
        (Finset.Icc (yLo n s) (yHi n s)).biUnion fun y =>
          (rowFinset n s y).image fun x => (x, y, s) := by
      intro s1 _ s2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_biUnion, Finset.mem_image] at hv1 hv2
      rcases hv1 with ⟨_, _, _, _, rfl⟩
      rcases hv2 with ⟨_, _, _, _, heq⟩
      exact hne (congrArg (fun p => p.2.2) heq).symm
    rw [Finset.card_biUnion hdisj1]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hdisj2 : Set.PairwiseDisjoint ((Finset.Icc (yLo n s) (yHi n s)) : Set ℤ) fun y =>
        (rowFinset n s y).image fun x => (x, y, s) := by
      intro y1 _ y2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_image] at hv1 hv2
      rcases hv1 with ⟨_, _, rfl⟩
      rcases hv2 with ⟨_, _, heq⟩
      exact hne (congrArg (fun p => p.2.1) heq).symm
    rw [Finset.card_biUnion hdisj2]
    have hcard_img : ∀ y ∈ Finset.Icc (yLo n s) (yHi n s),
        ((rowFinset n s y).image fun x => (x, y, s)).card = (rowFinset n s y).card := by
      intro y _
      exact Finset.card_image_of_injective _ fun a b h => congrArg Prod.fst h
    rw [Finset.sum_congr rfl hcard_img, sum_rowFinset_eq_sliceCard n hn s]

private lemma aFun_pos_eq (n : ℕ) (hn : 1 ≤ n) :
    aFun n = sliceCard n (0 : Fin 12) + sliceCard n (1 : Fin 12) + sliceCard n (2 : Fin 12) + sliceCard n (3 : Fin 12) + sliceCard n (4 : Fin 12) + sliceCard n (5 : Fin 12) + sliceCard n (6 : Fin 12) + sliceCard n (7 : Fin 12) + sliceCard n (8 : Fin 12) + sliceCard n (9 : Fin 12) + sliceCard n (10 : Fin 12) + sliceCard n (11 : Fin 12) := by
  have hn0 : n ≠ 0 := by omega
  unfold aFun
  rw [if_neg hn0]
  have huniv : (Finset.univ : Finset (Fin 12)) = {(0 : Fin 12), (1 : Fin 12), (2 : Fin 12), (3 : Fin 12), (4 : Fin 12), (5 : Fin 12), (6 : Fin 12), (7 : Fin 12), (8 : Fin 12), (9 : Fin 12), (10 : Fin 12), (11 : Fin 12)} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  omega

private lemma aFun_mod_0 (q : ℕ) (hq : 1 ≤ q) :
    (aFun (12 * q + 0) : ℤ) = 70 * (q : ℤ) + 0 := by
  have hs0 : (sliceCard (12 * q + 0) (0 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 0) (0 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 0) (0 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 0) (0 : Fin 12) + c5 (0 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 0) (0 : Fin 12) + c6 (0 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs1 : (sliceCard (12 * q + 0) (1 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 0) (1 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 0) (1 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 0) (1 : Fin 12) + c5 (1 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 0) (1 : Fin 12) + c6 (1 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs2 : (sliceCard (12 * q + 0) (2 : Fin 12) : ℤ) = 26 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 0) (2 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 0) (2 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : -12 * yLo (12 * q + 0) (2 : Fin 12) + c5 (2 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ) := by simp only [hy1, c5]; omega
    have htop : 12 * yHi (12 * q + 0) (2 : Fin 12) + c6 (2 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs3 : (sliceCard (12 * q + 0) (3 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 0) (3 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 0) (3 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 0) (3 : Fin 12) + c5 (3 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 0) (3 : Fin 12) + c6 (3 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs4 : (sliceCard (12 * q + 0) (4 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 0) (4 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 0) (4 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 0) (4 : Fin 12) + c5 (4 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 0) (4 : Fin 12) + c6 (4 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs5 : (sliceCard (12 * q + 0) (5 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 0) (5 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 0) (5 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 0) (5 : Fin 12) + c5 (5 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 0) (5 : Fin 12) + c6 (5 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs6 : (sliceCard (12 * q + 0) (6 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 0) (6 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 0) (6 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 0) (6 : Fin 12) + c5 (6 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 0) (6 : Fin 12) + c6 (6 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs7 : (sliceCard (12 * q + 0) (7 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 0) (7 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 0) (7 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 0) (7 : Fin 12) + c5 (7 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 0) (7 : Fin 12) + c6 (7 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs8 : (sliceCard (12 * q + 0) (8 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 0) (8 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 0) (8 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 0) (8 : Fin 12) + c5 (8 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 0) (8 : Fin 12) + c6 (8 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs9 : (sliceCard (12 * q + 0) (9 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 0) (9 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 0) (9 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 0) (9 : Fin 12) + c5 (9 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 0) (9 : Fin 12) + c6 (9 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs10 : (sliceCard (12 * q + 0) (10 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 0) (10 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 0) (10 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 0) (10 : Fin 12) + c5 (10 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 0) (10 : Fin 12) + c6 (10 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs11 : (sliceCard (12 * q + 0) (11 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 0) (11 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 0) (11 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 0) (11 : Fin 12) + c5 (11 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 0) (11 : Fin 12) + c6 (11 : Fin 12) = ((12 * q + 0 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hpos : 1 ≤ 12 * q + 0 := by omega
  rw [aFun_pos_eq (12 * q + 0) hpos]
  push_cast
  omega

private lemma aFun_mod_1 (q : ℕ) (hq : 1 ≤ q) :
    (aFun (12 * q + 1) : ℤ) = 70 * (q : ℤ) + 6 := by
  have hs0 : (sliceCard (12 * q + 1) (0 : Fin 12) : ℤ) = 15 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 1) (0 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 1) (0 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 1) (0 : Fin 12) + c5 (0 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : 12 * yHi (12 * q + 1) (0 : Fin 12) + c6 (0 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs1 : (sliceCard (12 * q + 1) (1 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 1) (1 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 1) (1 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 1) (1 : Fin 12) + c5 (1 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 1) (1 : Fin 12) + c6 (1 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs2 : (sliceCard (12 * q + 1) (2 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 1) (2 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 1) (2 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 1) (2 : Fin 12) + c5 (2 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 1) (2 : Fin 12) + c6 (2 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs3 : (sliceCard (12 * q + 1) (3 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 1) (3 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 1) (3 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 1) (3 : Fin 12) + c5 (3 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 1) (3 : Fin 12) + c6 (3 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs4 : (sliceCard (12 * q + 1) (4 : Fin 12) : ℤ) = 15 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 1) (4 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 1) (4 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : -12 * yLo (12 * q + 1) (4 : Fin 12) + c5 (4 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 1) (4 : Fin 12) + c6 (4 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs5 : (sliceCard (12 * q + 1) (5 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 1) (5 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 1) (5 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 1) (5 : Fin 12) + c5 (5 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 1) (5 : Fin 12) + c6 (5 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs6 : (sliceCard (12 * q + 1) (6 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 1) (6 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 1) (6 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 1) (6 : Fin 12) + c5 (6 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 1) (6 : Fin 12) + c6 (6 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs7 : (sliceCard (12 * q + 1) (7 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 1) (7 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 1) (7 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 1) (7 : Fin 12) + c5 (7 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 1) (7 : Fin 12) + c6 (7 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs8 : (sliceCard (12 * q + 1) (8 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 1) (8 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 1) (8 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 1) (8 : Fin 12) + c5 (8 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 1) (8 : Fin 12) + c6 (8 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs9 : (sliceCard (12 * q + 1) (9 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 1) (9 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 1) (9 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 1) (9 : Fin 12) + c5 (9 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 1) (9 : Fin 12) + c6 (9 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs10 : (sliceCard (12 * q + 1) (10 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 1) (10 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 1) (10 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 1) (10 : Fin 12) + c5 (10 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 1) (10 : Fin 12) + c6 (10 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs11 : (sliceCard (12 * q + 1) (11 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 1) (11 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 1) (11 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 1) (11 : Fin 12) + c5 (11 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 1) (11 : Fin 12) + c6 (11 : Fin 12) = ((12 * q + 1 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hpos : 1 ≤ 12 * q + 1 := by omega
  rw [aFun_pos_eq (12 * q + 1) hpos]
  push_cast
  omega

private lemma aFun_mod_2 (q : ℕ) (hq : 1 ≤ q) :
    (aFun (12 * q + 2) : ℤ) = 70 * (q : ℤ) + 11 := by
  have hs0 : (sliceCard (12 * q + 2) (0 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 2) (0 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 2) (0 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 2) (0 : Fin 12) + c5 (0 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 2) (0 : Fin 12) + c6 (0 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs1 : (sliceCard (12 * q + 2) (1 : Fin 12) : ℤ) = 15 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 2) (1 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 2) (1 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 2) (1 : Fin 12) + c5 (1 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : 12 * yHi (12 * q + 2) (1 : Fin 12) + c6 (1 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs2 : (sliceCard (12 * q + 2) (2 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 2) (2 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 2) (2 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 2) (2 : Fin 12) + c5 (2 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 2) (2 : Fin 12) + c6 (2 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs3 : (sliceCard (12 * q + 2) (3 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 2) (3 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 2) (3 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 2) (3 : Fin 12) + c5 (3 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 2) (3 : Fin 12) + c6 (3 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs4 : (sliceCard (12 * q + 2) (4 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 2) (4 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 2) (4 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 2) (4 : Fin 12) + c5 (4 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 2) (4 : Fin 12) + c6 (4 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs5 : (sliceCard (12 * q + 2) (5 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 2) (5 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 2) (5 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 2) (5 : Fin 12) + c5 (5 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 2) (5 : Fin 12) + c6 (5 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs6 : (sliceCard (12 * q + 2) (6 : Fin 12) : ℤ) = 15 * (q : ℤ) + 3 := by
    have hy1 : yLo (12 * q + 2) (6 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 2) (6 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : -12 * yLo (12 * q + 2) (6 : Fin 12) + c5 (6 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 2) (6 : Fin 12) + c6 (6 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs7 : (sliceCard (12 * q + 2) (7 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 2) (7 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 2) (7 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 2) (7 : Fin 12) + c5 (7 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 2) (7 : Fin 12) + c6 (7 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs8 : (sliceCard (12 * q + 2) (8 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 2) (8 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 2) (8 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 2) (8 : Fin 12) + c5 (8 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 2) (8 : Fin 12) + c6 (8 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs9 : (sliceCard (12 * q + 2) (9 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 2) (9 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 2) (9 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 2) (9 : Fin 12) + c5 (9 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 2) (9 : Fin 12) + c6 (9 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs10 : (sliceCard (12 * q + 2) (10 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 2) (10 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 2) (10 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 2) (10 : Fin 12) + c5 (10 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 2) (10 : Fin 12) + c6 (10 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs11 : (sliceCard (12 * q + 2) (11 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 2) (11 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 2) (11 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 2) (11 : Fin 12) + c5 (11 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 2) (11 : Fin 12) + c6 (11 : Fin 12) = ((12 * q + 2 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hpos : 1 ≤ 12 * q + 2 := by omega
  rw [aFun_pos_eq (12 * q + 2) hpos]
  push_cast
  omega

private lemma aFun_mod_3 (q : ℕ) (hq : 1 ≤ q) :
    (aFun (12 * q + 3) : ℤ) = 70 * (q : ℤ) + 17 := by
  have hs0 : (sliceCard (12 * q + 3) (0 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 3) (0 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 3) (0 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 3) (0 : Fin 12) + c5 (0 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 3) (0 : Fin 12) + c6 (0 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs1 : (sliceCard (12 * q + 3) (1 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 3) (1 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 3) (1 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 3) (1 : Fin 12) + c5 (1 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 3) (1 : Fin 12) + c6 (1 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs2 : (sliceCard (12 * q + 3) (2 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 3) (2 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 3) (2 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 3) (2 : Fin 12) + c5 (2 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 3) (2 : Fin 12) + c6 (2 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs3 : (sliceCard (12 * q + 3) (3 : Fin 12) : ℤ) = 15 * (q : ℤ) + 3 := by
    have hy1 : yLo (12 * q + 3) (3 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 3) (3 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 3) (3 : Fin 12) + c5 (3 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : 12 * yHi (12 * q + 3) (3 : Fin 12) + c6 (3 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs4 : (sliceCard (12 * q + 3) (4 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 3) (4 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 3) (4 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 3) (4 : Fin 12) + c5 (4 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 3) (4 : Fin 12) + c6 (4 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs5 : (sliceCard (12 * q + 3) (5 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 3) (5 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 3) (5 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 3) (5 : Fin 12) + c5 (5 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 3) (5 : Fin 12) + c6 (5 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs6 : (sliceCard (12 * q + 3) (6 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 3) (6 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 3) (6 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 3) (6 : Fin 12) + c5 (6 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 3) (6 : Fin 12) + c6 (6 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs7 : (sliceCard (12 * q + 3) (7 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 3) (7 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 3) (7 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 3) (7 : Fin 12) + c5 (7 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 3) (7 : Fin 12) + c6 (7 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs8 : (sliceCard (12 * q + 3) (8 : Fin 12) : ℤ) = 15 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 3) (8 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 3) (8 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : -12 * yLo (12 * q + 3) (8 : Fin 12) + c5 (8 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 3) (8 : Fin 12) + c6 (8 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs9 : (sliceCard (12 * q + 3) (9 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 3) (9 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 3) (9 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 3) (9 : Fin 12) + c5 (9 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 3) (9 : Fin 12) + c6 (9 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs10 : (sliceCard (12 * q + 3) (10 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 3) (10 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 3) (10 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 3) (10 : Fin 12) + c5 (10 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 3) (10 : Fin 12) + c6 (10 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs11 : (sliceCard (12 * q + 3) (11 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 3) (11 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 3) (11 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 3) (11 : Fin 12) + c5 (11 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 3) (11 : Fin 12) + c6 (11 : Fin 12) = ((12 * q + 3 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hpos : 1 ≤ 12 * q + 3 := by omega
  rw [aFun_pos_eq (12 * q + 3) hpos]
  push_cast
  omega

private lemma aFun_mod_4 (q : ℕ) (hq : 1 ≤ q) :
    (aFun (12 * q + 4) : ℤ) = 70 * (q : ℤ) + 23 := by
  have hs0 : (sliceCard (12 * q + 4) (0 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 4) (0 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 4) (0 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 4) (0 : Fin 12) + c5 (0 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 4) (0 : Fin 12) + c6 (0 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs1 : (sliceCard (12 * q + 4) (1 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 4) (1 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 4) (1 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 4) (1 : Fin 12) + c5 (1 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 4) (1 : Fin 12) + c6 (1 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs2 : (sliceCard (12 * q + 4) (2 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 4) (2 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 4) (2 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 4) (2 : Fin 12) + c5 (2 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 4) (2 : Fin 12) + c6 (2 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs3 : (sliceCard (12 * q + 4) (3 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 4) (3 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 4) (3 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 4) (3 : Fin 12) + c5 (3 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 4) (3 : Fin 12) + c6 (3 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs4 : (sliceCard (12 * q + 4) (4 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 4) (4 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 4) (4 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 4) (4 : Fin 12) + c5 (4 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 4) (4 : Fin 12) + c6 (4 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs5 : (sliceCard (12 * q + 4) (5 : Fin 12) : ℤ) = 15 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 4) (5 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 4) (5 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 4) (5 : Fin 12) + c5 (5 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : 12 * yHi (12 * q + 4) (5 : Fin 12) + c6 (5 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs6 : (sliceCard (12 * q + 4) (6 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 4) (6 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 4) (6 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 4) (6 : Fin 12) + c5 (6 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 4) (6 : Fin 12) + c6 (6 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs7 : (sliceCard (12 * q + 4) (7 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 4) (7 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 4) (7 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 4) (7 : Fin 12) + c5 (7 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 4) (7 : Fin 12) + c6 (7 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs8 : (sliceCard (12 * q + 4) (8 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 4) (8 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 4) (8 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 4) (8 : Fin 12) + c5 (8 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 4) (8 : Fin 12) + c6 (8 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs9 : (sliceCard (12 * q + 4) (9 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 4) (9 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 4) (9 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 4) (9 : Fin 12) + c5 (9 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 4) (9 : Fin 12) + c6 (9 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs10 : (sliceCard (12 * q + 4) (10 : Fin 12) : ℤ) = 15 * (q : ℤ) + 5 := by
    have hy1 : yLo (12 * q + 4) (10 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 4) (10 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : -12 * yLo (12 * q + 4) (10 : Fin 12) + c5 (10 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 4) (10 : Fin 12) + c6 (10 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs11 : (sliceCard (12 * q + 4) (11 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 4) (11 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 4) (11 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 4) (11 : Fin 12) + c5 (11 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 4) (11 : Fin 12) + c6 (11 : Fin 12) = ((12 * q + 4 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hpos : 1 ≤ 12 * q + 4 := by omega
  rw [aFun_pos_eq (12 * q + 4) hpos]
  push_cast
  omega

private lemma aFun_mod_5 (q : ℕ) (hq : 1 ≤ q) :
    (aFun (12 * q + 5) : ℤ) = 70 * (q : ℤ) + 29 := by
  have hs0 : (sliceCard (12 * q + 5) (0 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 5) (0 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 5) (0 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 5) (0 : Fin 12) + c5 (0 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 5) (0 : Fin 12) + c6 (0 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs1 : (sliceCard (12 * q + 5) (1 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 5) (1 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 5) (1 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 5) (1 : Fin 12) + c5 (1 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 5) (1 : Fin 12) + c6 (1 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs2 : (sliceCard (12 * q + 5) (2 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 5) (2 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 5) (2 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 5) (2 : Fin 12) + c5 (2 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 5) (2 : Fin 12) + c6 (2 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs3 : (sliceCard (12 * q + 5) (3 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 5) (3 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 5) (3 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 5) (3 : Fin 12) + c5 (3 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 5) (3 : Fin 12) + c6 (3 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs4 : (sliceCard (12 * q + 5) (4 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 5) (4 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 5) (4 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 5) (4 : Fin 12) + c5 (4 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 5) (4 : Fin 12) + c6 (4 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs5 : (sliceCard (12 * q + 5) (5 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 5) (5 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 5) (5 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 5) (5 : Fin 12) + c5 (5 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 5) (5 : Fin 12) + c6 (5 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs6 : (sliceCard (12 * q + 5) (6 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 5) (6 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 5) (6 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 5) (6 : Fin 12) + c5 (6 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 5) (6 : Fin 12) + c6 (6 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs7 : (sliceCard (12 * q + 5) (7 : Fin 12) : ℤ) = 15 * (q : ℤ) + 5 := by
    have hy1 : yLo (12 * q + 5) (7 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 5) (7 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 5) (7 : Fin 12) + c5 (7 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : 12 * yHi (12 * q + 5) (7 : Fin 12) + c6 (7 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs8 : (sliceCard (12 * q + 5) (8 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 5) (8 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 5) (8 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 5) (8 : Fin 12) + c5 (8 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 5) (8 : Fin 12) + c6 (8 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs9 : (sliceCard (12 * q + 5) (9 : Fin 12) : ℤ) = 4 * (q : ℤ) + 0 := by
    have hy1 : yLo (12 * q + 5) (9 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 5) (9 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 5) (9 : Fin 12) + c5 (9 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 5) (9 : Fin 12) + c6 (9 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs10 : (sliceCard (12 * q + 5) (10 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 5) (10 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 5) (10 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 5) (10 : Fin 12) + c5 (10 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 5) (10 : Fin 12) + c6 (10 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs11 : (sliceCard (12 * q + 5) (11 : Fin 12) : ℤ) = 15 * (q : ℤ) + 6 := by
    have hy1 : yLo (12 * q + 5) (11 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 5) (11 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : -12 * yLo (12 * q + 5) (11 : Fin 12) + c5 (11 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 5) (11 : Fin 12) + c6 (11 : Fin 12) = ((12 * q + 5 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hpos : 1 ≤ 12 * q + 5 := by omega
  rw [aFun_pos_eq (12 * q + 5) hpos]
  push_cast
  omega

private lemma aFun_mod_6 (q : ℕ) (hq : 1 ≤ q) :
    (aFun (12 * q + 6) : ℤ) = 70 * (q : ℤ) + 35 := by
  have hs0 : (sliceCard (12 * q + 6) (0 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 6) (0 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 6) (0 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 6) (0 : Fin 12) + c5 (0 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 6) (0 : Fin 12) + c6 (0 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs1 : (sliceCard (12 * q + 6) (1 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 6) (1 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 6) (1 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 6) (1 : Fin 12) + c5 (1 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 6) (1 : Fin 12) + c6 (1 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs2 : (sliceCard (12 * q + 6) (2 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 6) (2 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 6) (2 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 6) (2 : Fin 12) + c5 (2 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 6) (2 : Fin 12) + c6 (2 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs3 : (sliceCard (12 * q + 6) (3 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 6) (3 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 6) (3 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 6) (3 : Fin 12) + c5 (3 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 6) (3 : Fin 12) + c6 (3 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs4 : (sliceCard (12 * q + 6) (4 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 6) (4 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 6) (4 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 6) (4 : Fin 12) + c5 (4 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 6) (4 : Fin 12) + c6 (4 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs5 : (sliceCard (12 * q + 6) (5 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 6) (5 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 6) (5 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 6) (5 : Fin 12) + c5 (5 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 6) (5 : Fin 12) + c6 (5 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs6 : (sliceCard (12 * q + 6) (6 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 6) (6 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 6) (6 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 6) (6 : Fin 12) + c5 (6 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 6) (6 : Fin 12) + c6 (6 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs7 : (sliceCard (12 * q + 6) (7 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 6) (7 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 6) (7 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 6) (7 : Fin 12) + c5 (7 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 6) (7 : Fin 12) + c6 (7 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs8 : (sliceCard (12 * q + 6) (8 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 6) (8 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 6) (8 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 6) (8 : Fin 12) + c5 (8 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 6) (8 : Fin 12) + c6 (8 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs9 : (sliceCard (12 * q + 6) (9 : Fin 12) : ℤ) = 26 * (q : ℤ) + 13 := by
    have hy1 : yLo (12 * q + 6) (9 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 6) (9 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : -12 * yLo (12 * q + 6) (9 : Fin 12) + c5 (9 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ) := by simp only [hy1, c5]; omega
    have htop : 12 * yHi (12 * q + 6) (9 : Fin 12) + c6 (9 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs10 : (sliceCard (12 * q + 6) (10 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 6) (10 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 6) (10 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 6) (10 : Fin 12) + c5 (10 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 6) (10 : Fin 12) + c6 (10 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs11 : (sliceCard (12 * q + 6) (11 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 6) (11 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 6) (11 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 6) (11 : Fin 12) + c5 (11 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 6) (11 : Fin 12) + c6 (11 : Fin 12) = ((12 * q + 6 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hpos : 1 ≤ 12 * q + 6 := by omega
  rw [aFun_pos_eq (12 * q + 6) hpos]
  push_cast
  omega

private lemma aFun_mod_7 (q : ℕ) (hq : 1 ≤ q) :
    (aFun (12 * q + 7) : ℤ) = 70 * (q : ℤ) + 41 := by
  have hs0 : (sliceCard (12 * q + 7) (0 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 7) (0 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 7) (0 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 7) (0 : Fin 12) + c5 (0 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 7) (0 : Fin 12) + c6 (0 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs1 : (sliceCard (12 * q + 7) (1 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 7) (1 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 7) (1 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 7) (1 : Fin 12) + c5 (1 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 7) (1 : Fin 12) + c6 (1 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs2 : (sliceCard (12 * q + 7) (2 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 7) (2 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 7) (2 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 7) (2 : Fin 12) + c5 (2 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 7) (2 : Fin 12) + c6 (2 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs3 : (sliceCard (12 * q + 7) (3 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 7) (3 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 7) (3 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 7) (3 : Fin 12) + c5 (3 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 7) (3 : Fin 12) + c6 (3 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs4 : (sliceCard (12 * q + 7) (4 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 7) (4 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 7) (4 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 7) (4 : Fin 12) + c5 (4 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 7) (4 : Fin 12) + c6 (4 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs5 : (sliceCard (12 * q + 7) (5 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 7) (5 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 7) (5 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 7) (5 : Fin 12) + c5 (5 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 7) (5 : Fin 12) + c6 (5 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs6 : (sliceCard (12 * q + 7) (6 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 7) (6 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 7) (6 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 7) (6 : Fin 12) + c5 (6 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 7) (6 : Fin 12) + c6 (6 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs7 : (sliceCard (12 * q + 7) (7 : Fin 12) : ℤ) = 15 * (q : ℤ) + 10 := by
    have hy1 : yLo (12 * q + 7) (7 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 7) (7 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : -12 * yLo (12 * q + 7) (7 : Fin 12) + c5 (7 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 7) (7 : Fin 12) + c6 (7 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs8 : (sliceCard (12 * q + 7) (8 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 7) (8 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 7) (8 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 7) (8 : Fin 12) + c5 (8 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 7) (8 : Fin 12) + c6 (8 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs9 : (sliceCard (12 * q + 7) (9 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 7) (9 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 7) (9 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 7) (9 : Fin 12) + c5 (9 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 7) (9 : Fin 12) + c6 (9 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs10 : (sliceCard (12 * q + 7) (10 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 7) (10 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 7) (10 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 7) (10 : Fin 12) + c5 (10 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 7) (10 : Fin 12) + c6 (10 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs11 : (sliceCard (12 * q + 7) (11 : Fin 12) : ℤ) = 15 * (q : ℤ) + 9 := by
    have hy1 : yLo (12 * q + 7) (11 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 7) (11 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 7) (11 : Fin 12) + c5 (11 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : 12 * yHi (12 * q + 7) (11 : Fin 12) + c6 (11 : Fin 12) = ((12 * q + 7 : ℕ) : ℤ) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hpos : 1 ≤ 12 * q + 7 := by omega
  rw [aFun_pos_eq (12 * q + 7) hpos]
  push_cast
  omega

private lemma aFun_mod_8 (q : ℕ) (hq : 1 ≤ q) :
    (aFun (12 * q + 8) : ℤ) = 70 * (q : ℤ) + 47 := by
  have hs0 : (sliceCard (12 * q + 8) (0 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 8) (0 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 8) (0 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 8) (0 : Fin 12) + c5 (0 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 8) (0 : Fin 12) + c6 (0 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs1 : (sliceCard (12 * q + 8) (1 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 8) (1 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 8) (1 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 8) (1 : Fin 12) + c5 (1 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 8) (1 : Fin 12) + c6 (1 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs2 : (sliceCard (12 * q + 8) (2 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 8) (2 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 8) (2 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 8) (2 : Fin 12) + c5 (2 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 8) (2 : Fin 12) + c6 (2 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs3 : (sliceCard (12 * q + 8) (3 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 8) (3 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 8) (3 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 8) (3 : Fin 12) + c5 (3 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 8) (3 : Fin 12) + c6 (3 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs4 : (sliceCard (12 * q + 8) (4 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 8) (4 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 8) (4 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 8) (4 : Fin 12) + c5 (4 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 8) (4 : Fin 12) + c6 (4 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs5 : (sliceCard (12 * q + 8) (5 : Fin 12) : ℤ) = 15 * (q : ℤ) + 11 := by
    have hy1 : yLo (12 * q + 8) (5 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 8) (5 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : -12 * yLo (12 * q + 8) (5 : Fin 12) + c5 (5 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 8) (5 : Fin 12) + c6 (5 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs6 : (sliceCard (12 * q + 8) (6 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 8) (6 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 8) (6 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 8) (6 : Fin 12) + c5 (6 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 8) (6 : Fin 12) + c6 (6 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs7 : (sliceCard (12 * q + 8) (7 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 8) (7 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 8) (7 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 8) (7 : Fin 12) + c5 (7 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 8) (7 : Fin 12) + c6 (7 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs8 : (sliceCard (12 * q + 8) (8 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 8) (8 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 8) (8 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 8) (8 : Fin 12) + c5 (8 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 8) (8 : Fin 12) + c6 (8 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs9 : (sliceCard (12 * q + 8) (9 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 8) (9 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 8) (9 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 8) (9 : Fin 12) + c5 (9 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 8) (9 : Fin 12) + c6 (9 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs10 : (sliceCard (12 * q + 8) (10 : Fin 12) : ℤ) = 15 * (q : ℤ) + 10 := by
    have hy1 : yLo (12 * q + 8) (10 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 8) (10 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 8) (10 : Fin 12) + c5 (10 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : 12 * yHi (12 * q + 8) (10 : Fin 12) + c6 (10 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs11 : (sliceCard (12 * q + 8) (11 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 8) (11 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 8) (11 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 8) (11 : Fin 12) + c5 (11 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 8) (11 : Fin 12) + c6 (11 : Fin 12) = ((12 * q + 8 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hpos : 1 ≤ 12 * q + 8 := by omega
  rw [aFun_pos_eq (12 * q + 8) hpos]
  push_cast
  omega

private lemma aFun_mod_9 (q : ℕ) (hq : 1 ≤ q) :
    (aFun (12 * q + 9) : ℤ) = 70 * (q : ℤ) + 53 := by
  have hs0 : (sliceCard (12 * q + 9) (0 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 9) (0 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 9) (0 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 9) (0 : Fin 12) + c5 (0 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 9) (0 : Fin 12) + c6 (0 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs1 : (sliceCard (12 * q + 9) (1 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 9) (1 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 9) (1 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 9) (1 : Fin 12) + c5 (1 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 9) (1 : Fin 12) + c6 (1 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs2 : (sliceCard (12 * q + 9) (2 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 9) (2 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 9) (2 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 9) (2 : Fin 12) + c5 (2 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 9) (2 : Fin 12) + c6 (2 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs3 : (sliceCard (12 * q + 9) (3 : Fin 12) : ℤ) = 15 * (q : ℤ) + 12 := by
    have hy1 : yLo (12 * q + 9) (3 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 9) (3 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : -12 * yLo (12 * q + 9) (3 : Fin 12) + c5 (3 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 9) (3 : Fin 12) + c6 (3 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs4 : (sliceCard (12 * q + 9) (4 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 9) (4 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 9) (4 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 9) (4 : Fin 12) + c5 (4 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 9) (4 : Fin 12) + c6 (4 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs5 : (sliceCard (12 * q + 9) (5 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 9) (5 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 9) (5 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 9) (5 : Fin 12) + c5 (5 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 9) (5 : Fin 12) + c6 (5 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs6 : (sliceCard (12 * q + 9) (6 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 9) (6 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 9) (6 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 9) (6 : Fin 12) + c5 (6 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 9) (6 : Fin 12) + c6 (6 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs7 : (sliceCard (12 * q + 9) (7 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 9) (7 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 9) (7 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 9) (7 : Fin 12) + c5 (7 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 9) (7 : Fin 12) + c6 (7 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs8 : (sliceCard (12 * q + 9) (8 : Fin 12) : ℤ) = 15 * (q : ℤ) + 11 := by
    have hy1 : yLo (12 * q + 9) (8 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 9) (8 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 9) (8 : Fin 12) + c5 (8 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : 12 * yHi (12 * q + 9) (8 : Fin 12) + c6 (8 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs9 : (sliceCard (12 * q + 9) (9 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 9) (9 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 9) (9 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 9) (9 : Fin 12) + c5 (9 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 9) (9 : Fin 12) + c6 (9 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs10 : (sliceCard (12 * q + 9) (10 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 9) (10 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 9) (10 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 9) (10 : Fin 12) + c5 (10 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 9) (10 : Fin 12) + c6 (10 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs11 : (sliceCard (12 * q + 9) (11 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 9) (11 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 9) (11 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 9) (11 : Fin 12) + c5 (11 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 9) (11 : Fin 12) + c6 (11 : Fin 12) = ((12 * q + 9 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hpos : 1 ≤ 12 * q + 9 := by omega
  rw [aFun_pos_eq (12 * q + 9) hpos]
  push_cast
  omega

private lemma aFun_mod_10 (q : ℕ) (hq : 1 ≤ q) :
    (aFun (12 * q + 10) : ℤ) = 70 * (q : ℤ) + 59 := by
  have hs0 : (sliceCard (12 * q + 10) (0 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 10) (0 : Fin 12) = -((q : ℤ) + (-1)) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 10) (0 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 10) (0 : Fin 12) + c5 (0 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 10) (0 : Fin 12) + c6 (0 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs1 : (sliceCard (12 * q + 10) (1 : Fin 12) : ℤ) = 15 * (q : ℤ) + 13 := by
    have hy1 : yLo (12 * q + 10) (1 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 10) (1 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : -12 * yLo (12 * q + 10) (1 : Fin 12) + c5 (1 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 10) (1 : Fin 12) + c6 (1 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs2 : (sliceCard (12 * q + 10) (2 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 10) (2 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 10) (2 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 10) (2 : Fin 12) + c5 (2 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 10) (2 : Fin 12) + c6 (2 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs3 : (sliceCard (12 * q + 10) (3 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 10) (3 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 10) (3 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 10) (3 : Fin 12) + c5 (3 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 10) (3 : Fin 12) + c6 (3 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs4 : (sliceCard (12 * q + 10) (4 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 10) (4 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 10) (4 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 10) (4 : Fin 12) + c5 (4 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 10) (4 : Fin 12) + c6 (4 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs5 : (sliceCard (12 * q + 10) (5 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 10) (5 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 10) (5 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 10) (5 : Fin 12) + c5 (5 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 10) (5 : Fin 12) + c6 (5 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs6 : (sliceCard (12 * q + 10) (6 : Fin 12) : ℤ) = 15 * (q : ℤ) + 12 := by
    have hy1 : yLo (12 * q + 10) (6 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 10) (6 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 10) (6 : Fin 12) + c5 (6 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : 12 * yHi (12 * q + 10) (6 : Fin 12) + c6 (6 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs7 : (sliceCard (12 * q + 10) (7 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 10) (7 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 10) (7 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 10) (7 : Fin 12) + c5 (7 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 10) (7 : Fin 12) + c6 (7 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs8 : (sliceCard (12 * q + 10) (8 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 10) (8 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 10) (8 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 10) (8 : Fin 12) + c5 (8 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 10) (8 : Fin 12) + c6 (8 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs9 : (sliceCard (12 * q + 10) (9 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 10) (9 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 10) (9 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 10) (9 : Fin 12) + c5 (9 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 10) (9 : Fin 12) + c6 (9 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs10 : (sliceCard (12 * q + 10) (10 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 10) (10 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 10) (10 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 10) (10 : Fin 12) + c5 (10 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 10) (10 : Fin 12) + c6 (10 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs11 : (sliceCard (12 * q + 10) (11 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 10) (11 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 10) (11 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 10) (11 : Fin 12) + c5 (11 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 10) (11 : Fin 12) + c6 (11 : Fin 12) = ((12 * q + 10 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hpos : 1 ≤ 12 * q + 10 := by omega
  rw [aFun_pos_eq (12 * q + 10) hpos]
  push_cast
  omega

private lemma aFun_mod_11 (q : ℕ) (hq : 1 ≤ q) :
    (aFun (12 * q + 11) : ℤ) = 70 * (q : ℤ) + 64 := by
  have hs0 : (sliceCard (12 * q + 11) (0 : Fin 12) : ℤ) = 15 * (q : ℤ) + 13 := by
    have hy1 : yLo (12 * q + 11) (0 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 11) (0 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : -12 * yLo (12 * q + 11) (0 : Fin 12) + c5 (0 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 11) (0 : Fin 12) + c6 (0 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs1 : (sliceCard (12 * q + 11) (1 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 11) (1 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 11) (1 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 11) (1 : Fin 12) + c5 (1 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 11) (1 : Fin 12) + c6 (1 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs2 : (sliceCard (12 * q + 11) (2 : Fin 12) : ℤ) = 4 * (q : ℤ) + 2 := by
    have hy1 : yLo (12 * q + 11) (2 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 11) (2 : Fin 12) = (q : ℤ) + 0 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 11) (2 : Fin 12) + c5 (2 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 11) (2 : Fin 12) + c6 (2 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs3 : (sliceCard (12 * q + 11) (3 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 11) (3 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 11) (3 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 11) (3 : Fin 12) + c5 (3 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 11) (3 : Fin 12) + c6 (3 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs4 : (sliceCard (12 * q + 11) (4 : Fin 12) : ℤ) = 15 * (q : ℤ) + 13 := by
    have hy1 : yLo (12 * q + 11) (4 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 11) (4 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 11) (4 : Fin 12) + c5 (4 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : 12 * yHi (12 * q + 11) (4 : Fin 12) + c6 (4 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2, xLo, xHi, c1, c2, c3, c4]
    omega
  have hs5 : (sliceCard (12 * q + 11) (5 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 11) (5 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 11) (5 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 11) (5 : Fin 12) + c5 (5 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 11) (5 : Fin 12) + c6 (5 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs6 : (sliceCard (12 * q + 11) (6 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 11) (6 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 11) (6 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 11) (6 : Fin 12) + c5 (6 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 11) (6 : Fin 12) + c6 (6 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs7 : (sliceCard (12 * q + 11) (7 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 11) (7 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 11) (7 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 11) (7 : Fin 12) + c5 (7 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 11) (7 : Fin 12) + c6 (7 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs8 : (sliceCard (12 * q + 11) (8 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 11) (8 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 11) (8 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 11) (8 : Fin 12) + c5 (8 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 11) (8 : Fin 12) + c6 (8 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs9 : (sliceCard (12 * q + 11) (9 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 11) (9 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 11) (9 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 11) (9 : Fin 12) + c5 (9 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 11) (9 : Fin 12) + c6 (9 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs10 : (sliceCard (12 * q + 11) (10 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 11) (10 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 11) (10 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 11) (10 : Fin 12) + c5 (10 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 11) (10 : Fin 12) + c6 (10 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hs11 : (sliceCard (12 * q + 11) (11 : Fin 12) : ℤ) = 4 * (q : ℤ) + 4 := by
    have hy1 : yLo (12 * q + 11) (11 : Fin 12) = -((q : ℤ) + 0) := by simp only [yLo, c5]; omega
    have hy2 : yHi (12 * q + 11) (11 : Fin 12) = (q : ℤ) + 1 := by simp only [yHi, c6]; omega
    have hbot : ¬ (-12 * yLo (12 * q + 11) (11 : Fin 12) + c5 (11 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy1, c5]; omega
    have htop : ¬ (12 * yHi (12 * q + 11) (11 : Fin 12) + c6 (11 : Fin 12) = ((12 * q + 11 : ℕ) : ℤ)) := by simp only [hy2, c6]; omega
    simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi, hbot, htop, ↓reduceIte]
    simp only [hy1, hy2]
    omega
  have hpos : 1 ≤ 12 * q + 11 := by omega
  rw [aFun_pos_eq (12 * q + 11) hpos]
  push_cast
  omega


private lemma aFun_rec (n : ℕ) (hn : 10 < n) :
    (1 : ℤ) * (aFun (n - 0) : ℤ) + ((-1) : ℤ) * (aFun (n - 1) : ℤ) + ((-1) : ℤ) * (aFun (n - 3) : ℤ) + (1 : ℤ) * (aFun (n - 4) : ℤ) + (1 : ℤ) * (aFun (n - 6) : ℤ) + ((-1) : ℤ) * (aFun (n - 7) : ℤ) + ((-1) : ℤ) * (aFun (n - 9) : ℤ) + (1 : ℤ) * (aFun (n - 10) : ℤ) = 0 := by
  by_cases hsm : n ≤ 23
  · have ha1 : aFun 1 = 6 := by rw [aFun_pos_eq 1 (by omega)]; decide
    have ha2 : aFun 2 = 11 := by rw [aFun_pos_eq 2 (by omega)]; decide
    have ha3 : aFun 3 = 17 := by rw [aFun_pos_eq 3 (by omega)]; decide
    have ha4 : aFun 4 = 23 := by rw [aFun_pos_eq 4 (by omega)]; decide
    have ha5 : aFun 5 = 29 := by rw [aFun_pos_eq 5 (by omega)]; decide
    have ha6 : aFun 6 = 35 := by rw [aFun_pos_eq 6 (by omega)]; decide
    have ha7 : aFun 7 = 41 := by rw [aFun_pos_eq 7 (by omega)]; decide
    have ha8 : aFun 8 = 47 := by rw [aFun_pos_eq 8 (by omega)]; decide
    have ha9 : aFun 9 = 53 := by rw [aFun_pos_eq 9 (by omega)]; decide
    have ha10 : aFun 10 = 59 := by rw [aFun_pos_eq 10 (by omega)]; decide
    have ha11 : aFun 11 = 64 := by rw [aFun_pos_eq 11 (by omega)]; decide
    have ha12 : aFun 12 = 70 := by rw [aFun_pos_eq 12 (by omega)]; decide
    have ha13 : aFun 13 = 76 := by rw [aFun_pos_eq 13 (by omega)]; decide
    have ha14 : aFun 14 = 81 := by rw [aFun_pos_eq 14 (by omega)]; decide
    have ha15 : aFun 15 = 87 := by rw [aFun_pos_eq 15 (by omega)]; decide
    have ha16 : aFun 16 = 93 := by rw [aFun_pos_eq 16 (by omega)]; decide
    have ha17 : aFun 17 = 99 := by rw [aFun_pos_eq 17 (by omega)]; decide
    have ha18 : aFun 18 = 105 := by rw [aFun_pos_eq 18 (by omega)]; decide
    have ha19 : aFun 19 = 111 := by rw [aFun_pos_eq 19 (by omega)]; decide
    have ha20 : aFun 20 = 117 := by rw [aFun_pos_eq 20 (by omega)]; decide
    have ha21 : aFun 21 = 123 := by rw [aFun_pos_eq 21 (by omega)]; decide
    have ha22 : aFun 22 = 129 := by rw [aFun_pos_eq 22 (by omega)]; decide
    have ha23 : aFun 23 = 134 := by rw [aFun_pos_eq 23 (by omega)]; decide
    interval_cases n <;> simp only [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23] <;> norm_num
  · let q : ℕ := n / 12
    let r : ℕ := n % 12
    have hr : r < 12 := Nat.mod_lt n (by omega)
    have hnq : n = 12 * q + r := by omega
    have hq_ge : 2 ≤ q := by omega
    match hrm : r with
    | 0 =>
      have hj0 : n - 0 = 12 * q + 0 := by omega
      rw [hj0, aFun_mod_0 q (by omega)]
      have hj1 : n - 1 = 12 * (q - 1) + 11 := by omega
      rw [hj1, aFun_mod_11 (q - 1) (by omega)]
      have hj3 : n - 3 = 12 * (q - 1) + 9 := by omega
      rw [hj3, aFun_mod_9 (q - 1) (by omega)]
      have hj4 : n - 4 = 12 * (q - 1) + 8 := by omega
      rw [hj4, aFun_mod_8 (q - 1) (by omega)]
      have hj6 : n - 6 = 12 * (q - 1) + 6 := by omega
      rw [hj6, aFun_mod_6 (q - 1) (by omega)]
      have hj7 : n - 7 = 12 * (q - 1) + 5 := by omega
      rw [hj7, aFun_mod_5 (q - 1) (by omega)]
      have hj9 : n - 9 = 12 * (q - 1) + 3 := by omega
      rw [hj9, aFun_mod_3 (q - 1) (by omega)]
      have hj10 : n - 10 = 12 * (q - 1) + 2 := by omega
      rw [hj10, aFun_mod_2 (q - 1) (by omega)]
      omega
    | 1 =>
      have hj0 : n - 0 = 12 * q + 1 := by omega
      rw [hj0, aFun_mod_1 q (by omega)]
      have hj1 : n - 1 = 12 * q + 0 := by omega
      rw [hj1, aFun_mod_0 q (by omega)]
      have hj3 : n - 3 = 12 * (q - 1) + 10 := by omega
      rw [hj3, aFun_mod_10 (q - 1) (by omega)]
      have hj4 : n - 4 = 12 * (q - 1) + 9 := by omega
      rw [hj4, aFun_mod_9 (q - 1) (by omega)]
      have hj6 : n - 6 = 12 * (q - 1) + 7 := by omega
      rw [hj6, aFun_mod_7 (q - 1) (by omega)]
      have hj7 : n - 7 = 12 * (q - 1) + 6 := by omega
      rw [hj7, aFun_mod_6 (q - 1) (by omega)]
      have hj9 : n - 9 = 12 * (q - 1) + 4 := by omega
      rw [hj9, aFun_mod_4 (q - 1) (by omega)]
      have hj10 : n - 10 = 12 * (q - 1) + 3 := by omega
      rw [hj10, aFun_mod_3 (q - 1) (by omega)]
      omega
    | 2 =>
      have hj0 : n - 0 = 12 * q + 2 := by omega
      rw [hj0, aFun_mod_2 q (by omega)]
      have hj1 : n - 1 = 12 * q + 1 := by omega
      rw [hj1, aFun_mod_1 q (by omega)]
      have hj3 : n - 3 = 12 * (q - 1) + 11 := by omega
      rw [hj3, aFun_mod_11 (q - 1) (by omega)]
      have hj4 : n - 4 = 12 * (q - 1) + 10 := by omega
      rw [hj4, aFun_mod_10 (q - 1) (by omega)]
      have hj6 : n - 6 = 12 * (q - 1) + 8 := by omega
      rw [hj6, aFun_mod_8 (q - 1) (by omega)]
      have hj7 : n - 7 = 12 * (q - 1) + 7 := by omega
      rw [hj7, aFun_mod_7 (q - 1) (by omega)]
      have hj9 : n - 9 = 12 * (q - 1) + 5 := by omega
      rw [hj9, aFun_mod_5 (q - 1) (by omega)]
      have hj10 : n - 10 = 12 * (q - 1) + 4 := by omega
      rw [hj10, aFun_mod_4 (q - 1) (by omega)]
      omega
    | 3 =>
      have hj0 : n - 0 = 12 * q + 3 := by omega
      rw [hj0, aFun_mod_3 q (by omega)]
      have hj1 : n - 1 = 12 * q + 2 := by omega
      rw [hj1, aFun_mod_2 q (by omega)]
      have hj3 : n - 3 = 12 * q + 0 := by omega
      rw [hj3, aFun_mod_0 q (by omega)]
      have hj4 : n - 4 = 12 * (q - 1) + 11 := by omega
      rw [hj4, aFun_mod_11 (q - 1) (by omega)]
      have hj6 : n - 6 = 12 * (q - 1) + 9 := by omega
      rw [hj6, aFun_mod_9 (q - 1) (by omega)]
      have hj7 : n - 7 = 12 * (q - 1) + 8 := by omega
      rw [hj7, aFun_mod_8 (q - 1) (by omega)]
      have hj9 : n - 9 = 12 * (q - 1) + 6 := by omega
      rw [hj9, aFun_mod_6 (q - 1) (by omega)]
      have hj10 : n - 10 = 12 * (q - 1) + 5 := by omega
      rw [hj10, aFun_mod_5 (q - 1) (by omega)]
      omega
    | 4 =>
      have hj0 : n - 0 = 12 * q + 4 := by omega
      rw [hj0, aFun_mod_4 q (by omega)]
      have hj1 : n - 1 = 12 * q + 3 := by omega
      rw [hj1, aFun_mod_3 q (by omega)]
      have hj3 : n - 3 = 12 * q + 1 := by omega
      rw [hj3, aFun_mod_1 q (by omega)]
      have hj4 : n - 4 = 12 * q + 0 := by omega
      rw [hj4, aFun_mod_0 q (by omega)]
      have hj6 : n - 6 = 12 * (q - 1) + 10 := by omega
      rw [hj6, aFun_mod_10 (q - 1) (by omega)]
      have hj7 : n - 7 = 12 * (q - 1) + 9 := by omega
      rw [hj7, aFun_mod_9 (q - 1) (by omega)]
      have hj9 : n - 9 = 12 * (q - 1) + 7 := by omega
      rw [hj9, aFun_mod_7 (q - 1) (by omega)]
      have hj10 : n - 10 = 12 * (q - 1) + 6 := by omega
      rw [hj10, aFun_mod_6 (q - 1) (by omega)]
      omega
    | 5 =>
      have hj0 : n - 0 = 12 * q + 5 := by omega
      rw [hj0, aFun_mod_5 q (by omega)]
      have hj1 : n - 1 = 12 * q + 4 := by omega
      rw [hj1, aFun_mod_4 q (by omega)]
      have hj3 : n - 3 = 12 * q + 2 := by omega
      rw [hj3, aFun_mod_2 q (by omega)]
      have hj4 : n - 4 = 12 * q + 1 := by omega
      rw [hj4, aFun_mod_1 q (by omega)]
      have hj6 : n - 6 = 12 * (q - 1) + 11 := by omega
      rw [hj6, aFun_mod_11 (q - 1) (by omega)]
      have hj7 : n - 7 = 12 * (q - 1) + 10 := by omega
      rw [hj7, aFun_mod_10 (q - 1) (by omega)]
      have hj9 : n - 9 = 12 * (q - 1) + 8 := by omega
      rw [hj9, aFun_mod_8 (q - 1) (by omega)]
      have hj10 : n - 10 = 12 * (q - 1) + 7 := by omega
      rw [hj10, aFun_mod_7 (q - 1) (by omega)]
      omega
    | 6 =>
      have hj0 : n - 0 = 12 * q + 6 := by omega
      rw [hj0, aFun_mod_6 q (by omega)]
      have hj1 : n - 1 = 12 * q + 5 := by omega
      rw [hj1, aFun_mod_5 q (by omega)]
      have hj3 : n - 3 = 12 * q + 3 := by omega
      rw [hj3, aFun_mod_3 q (by omega)]
      have hj4 : n - 4 = 12 * q + 2 := by omega
      rw [hj4, aFun_mod_2 q (by omega)]
      have hj6 : n - 6 = 12 * q + 0 := by omega
      rw [hj6, aFun_mod_0 q (by omega)]
      have hj7 : n - 7 = 12 * (q - 1) + 11 := by omega
      rw [hj7, aFun_mod_11 (q - 1) (by omega)]
      have hj9 : n - 9 = 12 * (q - 1) + 9 := by omega
      rw [hj9, aFun_mod_9 (q - 1) (by omega)]
      have hj10 : n - 10 = 12 * (q - 1) + 8 := by omega
      rw [hj10, aFun_mod_8 (q - 1) (by omega)]
      omega
    | 7 =>
      have hj0 : n - 0 = 12 * q + 7 := by omega
      rw [hj0, aFun_mod_7 q (by omega)]
      have hj1 : n - 1 = 12 * q + 6 := by omega
      rw [hj1, aFun_mod_6 q (by omega)]
      have hj3 : n - 3 = 12 * q + 4 := by omega
      rw [hj3, aFun_mod_4 q (by omega)]
      have hj4 : n - 4 = 12 * q + 3 := by omega
      rw [hj4, aFun_mod_3 q (by omega)]
      have hj6 : n - 6 = 12 * q + 1 := by omega
      rw [hj6, aFun_mod_1 q (by omega)]
      have hj7 : n - 7 = 12 * q + 0 := by omega
      rw [hj7, aFun_mod_0 q (by omega)]
      have hj9 : n - 9 = 12 * (q - 1) + 10 := by omega
      rw [hj9, aFun_mod_10 (q - 1) (by omega)]
      have hj10 : n - 10 = 12 * (q - 1) + 9 := by omega
      rw [hj10, aFun_mod_9 (q - 1) (by omega)]
      omega
    | 8 =>
      have hj0 : n - 0 = 12 * q + 8 := by omega
      rw [hj0, aFun_mod_8 q (by omega)]
      have hj1 : n - 1 = 12 * q + 7 := by omega
      rw [hj1, aFun_mod_7 q (by omega)]
      have hj3 : n - 3 = 12 * q + 5 := by omega
      rw [hj3, aFun_mod_5 q (by omega)]
      have hj4 : n - 4 = 12 * q + 4 := by omega
      rw [hj4, aFun_mod_4 q (by omega)]
      have hj6 : n - 6 = 12 * q + 2 := by omega
      rw [hj6, aFun_mod_2 q (by omega)]
      have hj7 : n - 7 = 12 * q + 1 := by omega
      rw [hj7, aFun_mod_1 q (by omega)]
      have hj9 : n - 9 = 12 * (q - 1) + 11 := by omega
      rw [hj9, aFun_mod_11 (q - 1) (by omega)]
      have hj10 : n - 10 = 12 * (q - 1) + 10 := by omega
      rw [hj10, aFun_mod_10 (q - 1) (by omega)]
      omega
    | 9 =>
      have hj0 : n - 0 = 12 * q + 9 := by omega
      rw [hj0, aFun_mod_9 q (by omega)]
      have hj1 : n - 1 = 12 * q + 8 := by omega
      rw [hj1, aFun_mod_8 q (by omega)]
      have hj3 : n - 3 = 12 * q + 6 := by omega
      rw [hj3, aFun_mod_6 q (by omega)]
      have hj4 : n - 4 = 12 * q + 5 := by omega
      rw [hj4, aFun_mod_5 q (by omega)]
      have hj6 : n - 6 = 12 * q + 3 := by omega
      rw [hj6, aFun_mod_3 q (by omega)]
      have hj7 : n - 7 = 12 * q + 2 := by omega
      rw [hj7, aFun_mod_2 q (by omega)]
      have hj9 : n - 9 = 12 * q + 0 := by omega
      rw [hj9, aFun_mod_0 q (by omega)]
      have hj10 : n - 10 = 12 * (q - 1) + 11 := by omega
      rw [hj10, aFun_mod_11 (q - 1) (by omega)]
      omega
    | 10 =>
      have hj0 : n - 0 = 12 * q + 10 := by omega
      rw [hj0, aFun_mod_10 q (by omega)]
      have hj1 : n - 1 = 12 * q + 9 := by omega
      rw [hj1, aFun_mod_9 q (by omega)]
      have hj3 : n - 3 = 12 * q + 7 := by omega
      rw [hj3, aFun_mod_7 q (by omega)]
      have hj4 : n - 4 = 12 * q + 6 := by omega
      rw [hj4, aFun_mod_6 q (by omega)]
      have hj6 : n - 6 = 12 * q + 4 := by omega
      rw [hj6, aFun_mod_4 q (by omega)]
      have hj7 : n - 7 = 12 * q + 3 := by omega
      rw [hj7, aFun_mod_3 q (by omega)]
      have hj9 : n - 9 = 12 * q + 1 := by omega
      rw [hj9, aFun_mod_1 q (by omega)]
      have hj10 : n - 10 = 12 * q + 0 := by omega
      rw [hj10, aFun_mod_0 q (by omega)]
      omega
    | 11 =>
      have hj0 : n - 0 = 12 * q + 11 := by omega
      rw [hj0, aFun_mod_11 q (by omega)]
      have hj1 : n - 1 = 12 * q + 10 := by omega
      rw [hj1, aFun_mod_10 q (by omega)]
      have hj3 : n - 3 = 12 * q + 8 := by omega
      rw [hj3, aFun_mod_8 q (by omega)]
      have hj4 : n - 4 = 12 * q + 7 := by omega
      rw [hj4, aFun_mod_7 q (by omega)]
      have hj6 : n - 6 = 12 * q + 5 := by omega
      rw [hj6, aFun_mod_5 q (by omega)]
      have hj7 : n - 7 = 12 * q + 4 := by omega
      rw [hj7, aFun_mod_4 q (by omega)]
      have hj9 : n - 9 = 12 * q + 2 := by omega
      rw [hj9, aFun_mod_2 q (by omega)]
      have hj10 : n - 10 = 12 * q + 1 := by omega
      rw [hj10, aFun_mod_1 q (by omega)]
      omega
    | r + 12 => omega

private lemma aFun_rec_main (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4) - a (n - 6) + a (n - 7) + a (n - 9) - a (n - 10) := by
  simp only [a_eq_aFun]
  have h := aFun_rec n hn
  simp only [Nat.sub_zero] at h
  omega

private lemma coeff_mul_D (f : PowerSeries ℚ) (k : ℕ) :
    coeff k (f * (X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1)) =
      (if 0 ≤ k then (1 : ℚ) * coeff (k - 0) f else 0) + (if 1 ≤ k then ((-1) : ℚ) * coeff (k - 1) f else 0) + (if 3 ≤ k then ((-1) : ℚ) * coeff (k - 3) f else 0) + (if 4 ≤ k then (1 : ℚ) * coeff (k - 4) f else 0) + (if 6 ≤ k then (1 : ℚ) * coeff (k - 6) f else 0) + (if 7 ≤ k then ((-1) : ℚ) * coeff (k - 7) f else 0) + (if 9 ≤ k then ((-1) : ℚ) * coeff (k - 9) f else 0) + (if 10 ≤ k then (1 : ℚ) * coeff (k - 10) f else 0) := by
  have hD : (X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1 : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C ((-1) : ℚ) * X ^ 1 + C ((-1) : ℚ) * X ^ 3 + C (1 : ℚ) * X ^ 4 + C (1 : ℚ) * X ^ 6 + C ((-1) : ℚ) * X ^ 7 + C ((-1) : ℚ) * X ^ 9 + C (1 : ℚ) * X ^ 10 := by
    simp only [map_neg, map_ofNat, map_one]
    ring
  rw [hD]
  simp only [mul_add, map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow',
    ← mul_assoc]
  ring_nf

lemma main_proof :
    PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1) =
      X ^ 10 + 5 * X ^ 9 + 5 * X ^ 8 + 5 * X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + 5 * X ^ 3 + 5 * X ^ 2 + 5 * X + 1 ∧
    ∀ n : ℕ, 10 < n → (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4) - a (n - 6) + a (n - 7) + a (n - 9) - a (n - 10) := by
  refine ⟨?_, aFun_rec_main⟩
  have hN : (X ^ 10 + 5 * X ^ 9 + 5 * X ^ 8 + 5 * X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + 5 * X ^ 3 + 5 * X ^ 2 + 5 * X + 1 : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C (5 : ℚ) * X ^ 1 + C (5 : ℚ) * X ^ 2 + C (5 : ℚ) * X ^ 3 + C (1 : ℚ) * X ^ 4 + C (1 : ℚ) * X ^ 5 + C (1 : ℚ) * X ^ 6 + C (5 : ℚ) * X ^ 7 + C (5 : ℚ) * X ^ 8 + C (5 : ℚ) * X ^ 9 + C (1 : ℚ) * X ^ 10 := by
    simp only [map_neg, map_ofNat, map_one]
    ring
  ext k
  rw [coeff_mul_D, hN]
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero,
    PowerSeries.coeff_mk, a_eq_aFun]
  by_cases hk : k ≤ 10
  · have ha0 : aFun 0 = 1 := by rfl
    have ha1 : aFun 1 = 6 := by rw [aFun_pos_eq 1 (by omega)]; decide
    have ha2 : aFun 2 = 11 := by rw [aFun_pos_eq 2 (by omega)]; decide
    have ha3 : aFun 3 = 17 := by rw [aFun_pos_eq 3 (by omega)]; decide
    have ha4 : aFun 4 = 23 := by rw [aFun_pos_eq 4 (by omega)]; decide
    have ha5 : aFun 5 = 29 := by rw [aFun_pos_eq 5 (by omega)]; decide
    have ha6 : aFun 6 = 35 := by rw [aFun_pos_eq 6 (by omega)]; decide
    have ha7 : aFun 7 = 41 := by rw [aFun_pos_eq 7 (by omega)]; decide
    have ha8 : aFun 8 = 47 := by rw [aFun_pos_eq 8 (by omega)]; decide
    have ha9 : aFun 9 = 53 := by rw [aFun_pos_eq 9 (by omega)]; decide
    have ha10 : aFun 10 = 59 := by rw [aFun_pos_eq 10 (by omega)]; decide
    interval_cases k <;> simp only [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10] <;> norm_num
  · have hgt : 10 < k := by omega
    have hrec := aFun_rec k hgt
    have hrecQ : (1 : ℚ) * (aFun (k - 0) : ℚ) + ((-1) : ℚ) * (aFun (k - 1) : ℚ) + ((-1) : ℚ) * (aFun (k - 3) : ℚ) + (1 : ℚ) * (aFun (k - 4) : ℚ) + (1 : ℚ) * (aFun (k - 6) : ℚ) + ((-1) : ℚ) * (aFun (k - 7) : ℚ) + ((-1) : ℚ) * (aFun (k - 9) : ℚ) + (1 : ℚ) * (aFun (k - 10) : ℚ) = 0 := by exact_mod_cast hrec
    have hzero_rhs : (if k = 0 then (1 : ℚ) else 0) + (if k = 1 then (5 : ℚ) else 0) + (if k = 2 then (5 : ℚ) else 0) + (if k = 3 then (5 : ℚ) else 0) + (if k = 4 then (1 : ℚ) else 0) + (if k = 5 then (1 : ℚ) else 0) + (if k = 6 then (1 : ℚ) else 0) + (if k = 7 then (5 : ℚ) else 0) + (if k = 8 then (5 : ℚ) else 0) + (if k = 9 then (5 : ℚ) else 0) + (if k = 10 then (1 : ℚ) else 0) = 0 := by
      simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega, show k ≠ 6 by omega, show k ≠ 7 by omega, show k ≠ 8 by omega, show k ≠ 9 by omega, show k ≠ 10 by omega, ↓reduceIte, add_zero]
    simp only [show 0 ≤ k by omega, show 1 ≤ k by omega, show 3 ≤ k by omega, show 4 ≤ k by omega, show 6 ≤ k by omega, show 7 ≤ k by omega, show 9 ≤ k by omega, show 10 ≤ k by omega, ↓reduceIte]
    linarith

end OMA.S_oeis_a315549

theorem OMA.solution : type_of% @OMA.S_oeis_a315549.main :=
  OMA.S_oeis_a315549.main_proof
