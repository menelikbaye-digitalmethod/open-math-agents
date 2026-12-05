import OMAStatements.S_oeis_a314167

namespace OMA.S_oeis_a314167

open PowerSeries

def L : Fin 12 → ℤ
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 4
  | ⟨7, _⟩ => 1
  | ⟨8, _⟩ => 3
  | ⟨9, _⟩ => 2
  | ⟨10, _⟩ => 3
  | ⟨11, _⟩ => 2
def M : Fin 12 → ℤ
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 4
  | ⟨7, _⟩ => 2
  | ⟨8, _⟩ => 4
  | ⟨9, _⟩ => 2
  | ⟨10, _⟩ => 3
  | ⟨11, _⟩ => 3
def N : Fin 12 → ℤ
  | ⟨0, _⟩ => (-6)
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => (-6)
  | ⟨3, _⟩ => (-1)
  | ⟨4, _⟩ => (-5)
  | ⟨5, _⟩ => (-1)
  | ⟨6, _⟩ => (-4)
  | ⟨7, _⟩ => (-2)
  | ⟨8, _⟩ => (-4)
  | ⟨9, _⟩ => (-2)
  | ⟨10, _⟩ => (-3)
  | ⟨11, _⟩ => (-3)
def O : Fin 12 → ℤ
  | ⟨0, _⟩ => (-6)
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => (-5)
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => (-4)
  | ⟨5, _⟩ => (-1)
  | ⟨6, _⟩ => (-4)
  | ⟨7, _⟩ => (-1)
  | ⟨8, _⟩ => (-3)
  | ⟨9, _⟩ => (-2)
  | ⟨10, _⟩ => (-3)
  | ⟨11, _⟩ => (-2)
def P : Fin 12 → ℤ
  | ⟨0, _⟩ => 11
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 9
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 8
  | ⟨7, _⟩ => 3
  | ⟨8, _⟩ => 7
  | ⟨9, _⟩ => 4
  | ⟨10, _⟩ => 6
  | ⟨11, _⟩ => 5
def Q : Fin 12 → ℤ
  | ⟨0, _⟩ => (-11)
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => (-10)
  | ⟨3, _⟩ => (-1)
  | ⟨4, _⟩ => (-9)
  | ⟨5, _⟩ => (-2)
  | ⟨6, _⟩ => (-8)
  | ⟨7, _⟩ => (-3)
  | ⟨8, _⟩ => (-7)
  | ⟨9, _⟩ => (-4)
  | ⟨10, _⟩ => (-6)
  | ⟨11, _⟩ => (-5)

def B (x y : ℤ) (s : Fin 12) : ℤ := -x - 7 * y + L s
def D (x y : ℤ) (s : Fin 12) : ℤ := x - 7 * y + M s
def H (x y : ℤ) (s : Fin 12) : ℤ := -x + 7 * y + N s
def I (x y : ℤ) (s : Fin 12) : ℤ := x + 7 * y + O s
def J (_x y : ℤ) (s : Fin 12) : ℤ := -12 * y + P s
def K (_x y : ℤ) (s : Fin 12) : ℤ := 12 * y + Q s

def A (x y : ℤ) (s : Fin 12) : ℤ :=
  max (max (B x y s) (D x y s))
    (max (max (H x y s) (I x y s)) (max (J x y s) (K x y s)))

lemma dZ_v0 : A 0 0 1 = 0 := by decide

lemma dZ_pos (x y : ℤ) (s : Fin 12) (hne : (x, y, s) ≠ v0) : 1 ≤ A x y s := by
  have hxy : s = 1 → x ≠ 0 ∨ y ≠ 0 := by
    intro hs
    by_contra h
    push Not at h
    apply hne
    rcases h with ⟨rfl, rfl⟩
    subst hs; rfl
  fin_cases s <;>
    (simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; (try have := hxy rfl); omega)

lemma dZ_nonneg (x y : ℤ) (s : Fin 12) : 0 ≤ A x y s := by
  by_cases h : (x, y, s) = v0
  · dsimp [v0] at h
    rcases Prod.mk.inj h with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact le_of_eq dZ_v0.symm
  · linarith [dZ_pos x y s h]

lemma max6_cases (a b c d e f : ℤ) :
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

lemma dZ_cases (x y : ℤ) (s : Fin 12) :
    (A x y s = B x y s ∧ D x y s ≤ B x y s ∧ H x y s ≤ B x y s ∧ I x y s ≤ B x y s ∧ J x y s ≤ B x y s ∧ K x y s ≤ B x y s) ∨
    (A x y s = D x y s ∧ B x y s ≤ D x y s ∧ H x y s ≤ D x y s ∧ I x y s ≤ D x y s ∧ J x y s ≤ D x y s ∧ K x y s ≤ D x y s) ∨
    (A x y s = H x y s ∧ B x y s ≤ H x y s ∧ D x y s ≤ H x y s ∧ I x y s ≤ H x y s ∧ J x y s ≤ H x y s ∧ K x y s ≤ H x y s) ∨
    (A x y s = I x y s ∧ B x y s ≤ I x y s ∧ D x y s ≤ I x y s ∧ H x y s ≤ I x y s ∧ J x y s ≤ I x y s ∧ K x y s ≤ I x y s) ∨
    (A x y s = J x y s ∧ B x y s ≤ J x y s ∧ D x y s ≤ J x y s ∧ H x y s ≤ J x y s ∧ I x y s ≤ J x y s ∧ K x y s ≤ J x y s) ∨
    (A x y s = K x y s ∧ B x y s ≤ K x y s ∧ D x y s ≤ K x y s ∧ H x y s ≤ K x y s ∧ I x y s ≤ K x y s ∧ J x y s ≤ K x y s) :=
  max6_cases _ _ _ _ _ _

lemma edge_lip : ∀ e ∈ E,
    (-e.2.2.1 - 7 * e.2.2.2 + L e.2.1 ≤ L e.1 + 1 ∧
     e.2.2.1 - 7 * e.2.2.2 + M e.2.1 ≤ M e.1 + 1 ∧
     -e.2.2.1 + 7 * e.2.2.2 + N e.2.1 ≤ N e.1 + 1 ∧
     e.2.2.1 + 7 * e.2.2.2 + O e.2.1 ≤ O e.1 + 1 ∧
     -12 * e.2.2.2 + P e.2.1 ≤ P e.1 + 1 ∧
     12 * e.2.2.2 + Q e.2.1 ≤ Q e.1 + 1 ∧
     e.2.2.1 + 7 * e.2.2.2 + L e.1 ≤ L e.2.1 + 1 ∧
     -e.2.2.1 + 7 * e.2.2.2 + M e.1 ≤ M e.2.1 + 1 ∧
     e.2.2.1 - 7 * e.2.2.2 + N e.1 ≤ N e.2.1 + 1 ∧
     -e.2.2.1 - 7 * e.2.2.2 + O e.1 ≤ O e.2.1 + 1 ∧
     12 * e.2.2.2 + P e.1 ≤ P e.2.1 + 1 ∧
     -12 * e.2.2.2 + Q e.1 ≤ Q e.2.1 + 1) := by decide

lemma max_le_add_one {a1 b1 a2 b2 : ℤ} (h1 : a1 ≤ a2 + 1) (h2 : b1 ≤ b2 + 1) :
    max a1 b1 ≤ max a2 b2 + 1 := by omega

lemma dZ_adj_le {u v : ℤ × ℤ × Fin 12} (h : G.Adj u v) :
    A v.1 v.2.1 v.2.2 ≤ A u.1 u.2.1 u.2.2 + 1 := by
  simp only [G, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨e, he, h1, h2, h3, h4⟩ | ⟨e, he, h1, h2, h3, h4⟩
  · have hlip := edge_lip e he
    dsimp [A]
    refine max_le_add_one (max_le_add_one ?_ ?_) (max_le_add_one (max_le_add_one ?_ ?_) (max_le_add_one ?_ ?_)) <;>
      · simp only [B, D, H, I, J, K, h1, h2, h3, h4]; omega
  · have hlip := edge_lip e he
    dsimp [A]
    refine max_le_add_one (max_le_add_one ?_ ?_) (max_le_add_one (max_le_add_one ?_ ?_) (max_le_add_one ?_ ?_)) <;>
      · simp only [B, D, H, I, J, K, h1, h2, h3, h4]; omega

lemma adj_edge (x y : ℤ) (s s' : Fin 12) (dx dy : ℤ)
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

lemma exists_pred_0 (x y : ℤ) (hne : (x, y, 0) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, 0) ∧ A u.1 u.2.1 u.2.2 + 1 ≤ A x y 0 := by
  rcases dZ_cases x y 0 with h | h | h | h | h | h
  ·
    by_cases he0 : D (x + 1) (y + 0) 0 + 1 ≤ B x y 0 ∧ I (x + 1) (y + 0) 0 + 1 ≤ B x y 0 ∧ J (x + 1) (y + 0) 0 + 1 ≤ B x y 0 ∧ K (x + 1) (y + 0) 0 + 1 ≤ B x y 0
    · refine ⟨(x + 1, y + 0, 0), adj_edge x y 0 0 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 2), adj_edge x y 0 2 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 0 + 1 ≤ D x y 0 ∧ H (x + (-1)) (y + 0) 0 + 1 ≤ D x y 0 ∧ J (x + (-1)) (y + 0) 0 + 1 ≤ D x y 0 ∧ K (x + (-1)) (y + 0) 0 + 1 ≤ D x y 0
    · refine ⟨(x + (-1), y + 0, 0), adj_edge x y 0 0 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 2), adj_edge x y 0 2 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : D (x + 1) (y + 0) 0 + 1 ≤ H x y 0 ∧ I (x + 1) (y + 0) 0 + 1 ≤ H x y 0 ∧ J (x + 1) (y + 0) 0 + 1 ≤ H x y 0 ∧ K (x + 1) (y + 0) 0 + 1 ≤ H x y 0
    · refine ⟨(x + 1, y + 0, 0), adj_edge x y 0 0 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + (-1), 1), adj_edge x y 0 1 0 (-1) (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 0 + 1 ≤ I x y 0 ∧ H (x + (-1)) (y + 0) 0 + 1 ≤ I x y 0 ∧ J (x + (-1)) (y + 0) 0 + 1 ≤ I x y 0 ∧ K (x + (-1)) (y + 0) 0 + 1 ≤ I x y 0
    · refine ⟨(x + (-1), y + 0, 0), adj_edge x y 0 0 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + (-1), 1), adj_edge x y 0 1 0 (-1) (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 2 + 1 ≤ J x y 0 ∧ H (x + (-1)) (y + 0) 2 + 1 ≤ J x y 0 ∧ I (x + (-1)) (y + 0) 2 + 1 ≤ J x y 0 ∧ K (x + (-1)) (y + 0) 2 + 1 ≤ J x y 0
    · refine ⟨(x + (-1), y + 0, 2), adj_edge x y 0 2 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 2), adj_edge x y 0 2 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  · refine ⟨(x + 0, y + (-1), 1), adj_edge x y 0 1 0 (-1) (by decide) (by decide), ?_⟩
    simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
lemma exists_pred_1 (x y : ℤ) (hne : (x, y, 1) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, 1) ∧ A u.1 u.2.1 u.2.2 + 1 ≤ A x y 1 := by
  have hxy0 : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h; push Not at h; apply hne; rcases h with ⟨rfl, rfl⟩; rfl
  rcases dZ_cases x y 1 with h | h | h | h | h | h
  ·
    by_cases he0 : H (x + 0) (y + 1) 0 + 1 ≤ B x y 1 ∧ I (x + 0) (y + 1) 0 + 1 ≤ B x y 1 ∧ K (x + 0) (y + 1) 0 + 1 ≤ B x y 1
    · refine ⟨(x + 0, y + 1, 0), adj_edge x y 1 0 0 1 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 1), adj_edge x y 1 1 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : H (x + 0) (y + 1) 0 + 1 ≤ D x y 1 ∧ I (x + 0) (y + 1) 0 + 1 ≤ D x y 1 ∧ K (x + 0) (y + 1) 0 + 1 ≤ D x y 1
    · refine ⟨(x + 0, y + 1, 0), adj_edge x y 1 0 0 1 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 1), adj_edge x y 1 1 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : D (x + 1) (y + 0) 1 + 1 ≤ H x y 1 ∧ I (x + 1) (y + 0) 1 + 1 ≤ H x y 1 ∧ J (x + 1) (y + 0) 1 + 1 ≤ H x y 1 ∧ K (x + 1) (y + 0) 1 + 1 ≤ H x y 1
    · refine ⟨(x + 1, y + 0, 1), adj_edge x y 1 1 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 3), adj_edge x y 1 3 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 1 + 1 ≤ I x y 1 ∧ H (x + (-1)) (y + 0) 1 + 1 ≤ I x y 1 ∧ J (x + (-1)) (y + 0) 1 + 1 ≤ I x y 1 ∧ K (x + (-1)) (y + 0) 1 + 1 ≤ I x y 1
    · refine ⟨(x + (-1), y + 0, 1), adj_edge x y 1 1 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 3), adj_edge x y 1 3 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  · refine ⟨(x + 0, y + 1, 0), adj_edge x y 1 0 0 1 (by decide) (by decide), ?_⟩
    simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 3 + 1 ≤ K x y 1 ∧ D (x + (-1)) (y + 0) 3 + 1 ≤ K x y 1 ∧ H (x + (-1)) (y + 0) 3 + 1 ≤ K x y 1 ∧ J (x + (-1)) (y + 0) 3 + 1 ≤ K x y 1
    · refine ⟨(x + (-1), y + 0, 3), adj_edge x y 1 3 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 3), adj_edge x y 1 3 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
lemma exists_pred_2 (x y : ℤ) (hne : (x, y, 2) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, 2) ∧ A u.1 u.2.1 u.2.2 + 1 ≤ A x y 2 := by
  rcases dZ_cases x y 2 with h | h | h | h | h | h
  ·
    by_cases he0 : D (x + 1) (y + 0) 2 + 1 ≤ B x y 2 ∧ I (x + 1) (y + 0) 2 + 1 ≤ B x y 2 ∧ J (x + 1) (y + 0) 2 + 1 ≤ B x y 2 ∧ K (x + 1) (y + 0) 2 + 1 ≤ B x y 2
    · refine ⟨(x + 1, y + 0, 2), adj_edge x y 2 2 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 4), adj_edge x y 2 4 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 2 + 1 ≤ D x y 2 ∧ H (x + (-1)) (y + 0) 2 + 1 ≤ D x y 2 ∧ J (x + (-1)) (y + 0) 2 + 1 ≤ D x y 2 ∧ K (x + (-1)) (y + 0) 2 + 1 ≤ D x y 2
    · refine ⟨(x + (-1), y + 0, 2), adj_edge x y 2 2 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 4), adj_edge x y 2 4 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 1) (y + 0) 0 + 1 ≤ H x y 2 ∧ D (x + 1) (y + 0) 0 + 1 ≤ H x y 2 ∧ I (x + 1) (y + 0) 0 + 1 ≤ H x y 2 ∧ J (x + 1) (y + 0) 0 + 1 ≤ H x y 2
    · refine ⟨(x + 1, y + 0, 0), adj_edge x y 2 0 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 2), adj_edge x y 2 2 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 0 + 1 ≤ I x y 2 ∧ D (x + 0) (y + 0) 0 + 1 ≤ I x y 2 ∧ H (x + 0) (y + 0) 0 + 1 ≤ I x y 2 ∧ J (x + 0) (y + 0) 0 + 1 ≤ I x y 2
    · refine ⟨(x + 0, y + 0, 0), adj_edge x y 2 0 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 2), adj_edge x y 2 2 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  · refine ⟨(x + 0, y + 0, 4), adj_edge x y 2 4 0 0 (by decide) (by decide), ?_⟩
    simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 0 + 1 ≤ K x y 2 ∧ D (x + 0) (y + 0) 0 + 1 ≤ K x y 2 ∧ H (x + 0) (y + 0) 0 + 1 ≤ K x y 2 ∧ J (x + 0) (y + 0) 0 + 1 ≤ K x y 2
    · refine ⟨(x + 0, y + 0, 0), adj_edge x y 2 0 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 0), adj_edge x y 2 0 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
lemma exists_pred_3 (x y : ℤ) (hne : (x, y, 3) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, 3) ∧ A u.1 u.2.1 u.2.2 + 1 ≤ A x y 3 := by
  rcases dZ_cases x y 3 with h | h | h | h | h | h
  ·
    by_cases he0 : D (x + 1) (y + 0) 1 + 1 ≤ B x y 3 ∧ H (x + 1) (y + 0) 1 + 1 ≤ B x y 3 ∧ I (x + 1) (y + 0) 1 + 1 ≤ B x y 3 ∧ K (x + 1) (y + 0) 1 + 1 ≤ B x y 3
    · refine ⟨(x + 1, y + 0, 1), adj_edge x y 3 1 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 3), adj_edge x y 3 3 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 1 + 1 ≤ D x y 3 ∧ H (x + 0) (y + 0) 1 + 1 ≤ D x y 3 ∧ I (x + 0) (y + 0) 1 + 1 ≤ D x y 3 ∧ K (x + 0) (y + 0) 1 + 1 ≤ D x y 3
    · refine ⟨(x + 0, y + 0, 1), adj_edge x y 3 1 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 3), adj_edge x y 3 3 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : D (x + 1) (y + 0) 3 + 1 ≤ H x y 3 ∧ I (x + 1) (y + 0) 3 + 1 ≤ H x y 3 ∧ J (x + 1) (y + 0) 3 + 1 ≤ H x y 3 ∧ K (x + 1) (y + 0) 3 + 1 ≤ H x y 3
    · refine ⟨(x + 1, y + 0, 3), adj_edge x y 3 3 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 5), adj_edge x y 3 5 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 3 + 1 ≤ I x y 3 ∧ H (x + (-1)) (y + 0) 3 + 1 ≤ I x y 3 ∧ J (x + (-1)) (y + 0) 3 + 1 ≤ I x y 3 ∧ K (x + (-1)) (y + 0) 3 + 1 ≤ I x y 3
    · refine ⟨(x + (-1), y + 0, 3), adj_edge x y 3 3 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 5), adj_edge x y 3 5 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 1 + 1 ≤ J x y 3 ∧ H (x + 0) (y + 0) 1 + 1 ≤ J x y 3 ∧ I (x + 0) (y + 0) 1 + 1 ≤ J x y 3 ∧ K (x + 0) (y + 0) 1 + 1 ≤ J x y 3
    · refine ⟨(x + 0, y + 0, 1), adj_edge x y 3 1 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 1), adj_edge x y 3 1 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 5 + 1 ≤ K x y 3 ∧ D (x + 0) (y + 0) 5 + 1 ≤ K x y 3 ∧ H (x + 0) (y + 0) 5 + 1 ≤ K x y 3 ∧ J (x + 0) (y + 0) 5 + 1 ≤ K x y 3
    · refine ⟨(x + 0, y + 0, 5), adj_edge x y 3 5 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 5), adj_edge x y 3 5 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
lemma exists_pred_4 (x y : ℤ) (hne : (x, y, 4) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, 4) ∧ A u.1 u.2.1 u.2.2 + 1 ≤ A x y 4 := by
  rcases dZ_cases x y 4 with h | h | h | h | h | h
  ·
    by_cases he0 : D (x + 1) (y + 0) 4 + 1 ≤ B x y 4 ∧ I (x + 1) (y + 0) 4 + 1 ≤ B x y 4 ∧ J (x + 1) (y + 0) 4 + 1 ≤ B x y 4 ∧ K (x + 1) (y + 0) 4 + 1 ≤ B x y 4
    · refine ⟨(x + 1, y + 0, 4), adj_edge x y 4 4 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 6), adj_edge x y 4 6 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 4 + 1 ≤ D x y 4 ∧ H (x + (-1)) (y + 0) 4 + 1 ≤ D x y 4 ∧ J (x + (-1)) (y + 0) 4 + 1 ≤ D x y 4 ∧ K (x + (-1)) (y + 0) 4 + 1 ≤ D x y 4
    · refine ⟨(x + (-1), y + 0, 4), adj_edge x y 4 4 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 6), adj_edge x y 4 6 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 2 + 1 ≤ H x y 4 ∧ D (x + 0) (y + 0) 2 + 1 ≤ H x y 4 ∧ J (x + 0) (y + 0) 2 + 1 ≤ H x y 4
    · refine ⟨(x + 0, y + 0, 2), adj_edge x y 4 2 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 4), adj_edge x y 4 4 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 2 + 1 ≤ I x y 4 ∧ D (x + 0) (y + 0) 2 + 1 ≤ I x y 4 ∧ J (x + 0) (y + 0) 2 + 1 ≤ I x y 4
    · refine ⟨(x + 0, y + 0, 2), adj_edge x y 4 2 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 4), adj_edge x y 4 4 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 6 + 1 ≤ J x y 4 ∧ H (x + 0) (y + 0) 6 + 1 ≤ J x y 4 ∧ I (x + 0) (y + 0) 6 + 1 ≤ J x y 4 ∧ K (x + 0) (y + 0) 6 + 1 ≤ J x y 4
    · refine ⟨(x + 0, y + 0, 6), adj_edge x y 4 6 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 6), adj_edge x y 4 6 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  · refine ⟨(x + 0, y + 0, 2), adj_edge x y 4 2 0 0 (by decide) (by decide), ?_⟩
    simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
lemma exists_pred_5 (x y : ℤ) (hne : (x, y, 5) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, 5) ∧ A u.1 u.2.1 u.2.2 + 1 ≤ A x y 5 := by
  rcases dZ_cases x y 5 with h | h | h | h | h | h
  ·
    by_cases he0 : D (x + 0) (y + 0) 3 + 1 ≤ B x y 5 ∧ H (x + 0) (y + 0) 3 + 1 ≤ B x y 5 ∧ I (x + 0) (y + 0) 3 + 1 ≤ B x y 5 ∧ K (x + 0) (y + 0) 3 + 1 ≤ B x y 5
    · refine ⟨(x + 0, y + 0, 3), adj_edge x y 5 3 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 5), adj_edge x y 5 5 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 3 + 1 ≤ D x y 5 ∧ H (x + (-1)) (y + 0) 3 + 1 ≤ D x y 5 ∧ I (x + (-1)) (y + 0) 3 + 1 ≤ D x y 5 ∧ K (x + (-1)) (y + 0) 3 + 1 ≤ D x y 5
    · refine ⟨(x + (-1), y + 0, 3), adj_edge x y 5 3 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 5), adj_edge x y 5 5 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : D (x + 1) (y + 0) 5 + 1 ≤ H x y 5 ∧ I (x + 1) (y + 0) 5 + 1 ≤ H x y 5 ∧ J (x + 1) (y + 0) 5 + 1 ≤ H x y 5 ∧ K (x + 1) (y + 0) 5 + 1 ≤ H x y 5
    · refine ⟨(x + 1, y + 0, 5), adj_edge x y 5 5 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 7), adj_edge x y 5 7 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 5 + 1 ≤ I x y 5 ∧ H (x + (-1)) (y + 0) 5 + 1 ≤ I x y 5 ∧ J (x + (-1)) (y + 0) 5 + 1 ≤ I x y 5 ∧ K (x + (-1)) (y + 0) 5 + 1 ≤ I x y 5
    · refine ⟨(x + (-1), y + 0, 5), adj_edge x y 5 5 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 7), adj_edge x y 5 7 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 3 + 1 ≤ J x y 5 ∧ H (x + (-1)) (y + 0) 3 + 1 ≤ J x y 5 ∧ I (x + (-1)) (y + 0) 3 + 1 ≤ J x y 5 ∧ K (x + (-1)) (y + 0) 3 + 1 ≤ J x y 5
    · refine ⟨(x + (-1), y + 0, 3), adj_edge x y 5 3 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 3), adj_edge x y 5 3 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 7 + 1 ≤ K x y 5 ∧ D (x + (-1)) (y + 0) 7 + 1 ≤ K x y 5 ∧ H (x + (-1)) (y + 0) 7 + 1 ≤ K x y 5 ∧ J (x + (-1)) (y + 0) 7 + 1 ≤ K x y 5
    · refine ⟨(x + (-1), y + 0, 7), adj_edge x y 5 7 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 7), adj_edge x y 5 7 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
lemma exists_pred_6 (x y : ℤ) (hne : (x, y, 6) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, 6) ∧ A u.1 u.2.1 u.2.2 + 1 ≤ A x y 6 := by
  rcases dZ_cases x y 6 with h | h | h | h | h | h
  ·
    by_cases he0 : D (x + 1) (y + 0) 6 + 1 ≤ B x y 6 ∧ I (x + 1) (y + 0) 6 + 1 ≤ B x y 6 ∧ J (x + 1) (y + 0) 6 + 1 ≤ B x y 6 ∧ K (x + 1) (y + 0) 6 + 1 ≤ B x y 6
    · refine ⟨(x + 1, y + 0, 6), adj_edge x y 6 6 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 8), adj_edge x y 6 8 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 6 + 1 ≤ D x y 6 ∧ H (x + (-1)) (y + 0) 6 + 1 ≤ D x y 6 ∧ J (x + (-1)) (y + 0) 6 + 1 ≤ D x y 6 ∧ K (x + (-1)) (y + 0) 6 + 1 ≤ D x y 6
    · refine ⟨(x + (-1), y + 0, 6), adj_edge x y 6 6 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 8), adj_edge x y 6 8 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 4 + 1 ≤ H x y 6 ∧ D (x + 0) (y + 0) 4 + 1 ≤ H x y 6 ∧ I (x + 0) (y + 0) 4 + 1 ≤ H x y 6 ∧ J (x + 0) (y + 0) 4 + 1 ≤ H x y 6
    · refine ⟨(x + 0, y + 0, 4), adj_edge x y 6 4 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 6), adj_edge x y 6 6 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 4 + 1 ≤ I x y 6 ∧ D (x + (-1)) (y + 0) 4 + 1 ≤ I x y 6 ∧ H (x + (-1)) (y + 0) 4 + 1 ≤ I x y 6 ∧ J (x + (-1)) (y + 0) 4 + 1 ≤ I x y 6
    · refine ⟨(x + (-1), y + 0, 4), adj_edge x y 6 4 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 6), adj_edge x y 6 6 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 8 + 1 ≤ J x y 6 ∧ H (x + (-1)) (y + 0) 8 + 1 ≤ J x y 6 ∧ I (x + (-1)) (y + 0) 8 + 1 ≤ J x y 6 ∧ K (x + (-1)) (y + 0) 8 + 1 ≤ J x y 6
    · refine ⟨(x + (-1), y + 0, 8), adj_edge x y 6 8 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 8), adj_edge x y 6 8 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 4 + 1 ≤ K x y 6 ∧ D (x + (-1)) (y + 0) 4 + 1 ≤ K x y 6 ∧ H (x + (-1)) (y + 0) 4 + 1 ≤ K x y 6 ∧ J (x + (-1)) (y + 0) 4 + 1 ≤ K x y 6
    · refine ⟨(x + (-1), y + 0, 4), adj_edge x y 6 4 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 4), adj_edge x y 6 4 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
lemma exists_pred_7 (x y : ℤ) (hne : (x, y, 7) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, 7) ∧ A u.1 u.2.1 u.2.2 + 1 ≤ A x y 7 := by
  rcases dZ_cases x y 7 with h | h | h | h | h | h
  ·
    by_cases he0 : D (x + 1) (y + 0) 5 + 1 ≤ B x y 7 ∧ H (x + 1) (y + 0) 5 + 1 ≤ B x y 7 ∧ I (x + 1) (y + 0) 5 + 1 ≤ B x y 7 ∧ K (x + 1) (y + 0) 5 + 1 ≤ B x y 7
    · refine ⟨(x + 1, y + 0, 5), adj_edge x y 7 5 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 7), adj_edge x y 7 7 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 5 + 1 ≤ D x y 7 ∧ H (x + 0) (y + 0) 5 + 1 ≤ D x y 7 ∧ I (x + 0) (y + 0) 5 + 1 ≤ D x y 7 ∧ K (x + 0) (y + 0) 5 + 1 ≤ D x y 7
    · refine ⟨(x + 0, y + 0, 5), adj_edge x y 7 5 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 7), adj_edge x y 7 7 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : D (x + 1) (y + 0) 7 + 1 ≤ H x y 7 ∧ I (x + 1) (y + 0) 7 + 1 ≤ H x y 7 ∧ J (x + 1) (y + 0) 7 + 1 ≤ H x y 7 ∧ K (x + 1) (y + 0) 7 + 1 ≤ H x y 7
    · refine ⟨(x + 1, y + 0, 7), adj_edge x y 7 7 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 9), adj_edge x y 7 9 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 7 + 1 ≤ I x y 7 ∧ H (x + (-1)) (y + 0) 7 + 1 ≤ I x y 7 ∧ J (x + (-1)) (y + 0) 7 + 1 ≤ I x y 7 ∧ K (x + (-1)) (y + 0) 7 + 1 ≤ I x y 7
    · refine ⟨(x + (-1), y + 0, 7), adj_edge x y 7 7 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 9), adj_edge x y 7 9 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 5 + 1 ≤ J x y 7 ∧ H (x + 0) (y + 0) 5 + 1 ≤ J x y 7 ∧ I (x + 0) (y + 0) 5 + 1 ≤ J x y 7 ∧ K (x + 0) (y + 0) 5 + 1 ≤ J x y 7
    · refine ⟨(x + 0, y + 0, 5), adj_edge x y 7 5 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 5), adj_edge x y 7 5 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 9 + 1 ≤ K x y 7 ∧ D (x + 0) (y + 0) 9 + 1 ≤ K x y 7 ∧ H (x + 0) (y + 0) 9 + 1 ≤ K x y 7 ∧ J (x + 0) (y + 0) 9 + 1 ≤ K x y 7
    · refine ⟨(x + 0, y + 0, 9), adj_edge x y 7 9 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 9), adj_edge x y 7 9 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
lemma exists_pred_8 (x y : ℤ) (hne : (x, y, 8) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, 8) ∧ A u.1 u.2.1 u.2.2 + 1 ≤ A x y 8 := by
  rcases dZ_cases x y 8 with h | h | h | h | h | h
  ·
    by_cases he0 : D (x + 1) (y + 0) 8 + 1 ≤ B x y 8 ∧ I (x + 1) (y + 0) 8 + 1 ≤ B x y 8 ∧ J (x + 1) (y + 0) 8 + 1 ≤ B x y 8 ∧ K (x + 1) (y + 0) 8 + 1 ≤ B x y 8
    · refine ⟨(x + 1, y + 0, 8), adj_edge x y 8 8 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 10), adj_edge x y 8 10 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 8 + 1 ≤ D x y 8 ∧ H (x + (-1)) (y + 0) 8 + 1 ≤ D x y 8 ∧ J (x + (-1)) (y + 0) 8 + 1 ≤ D x y 8 ∧ K (x + (-1)) (y + 0) 8 + 1 ≤ D x y 8
    · refine ⟨(x + (-1), y + 0, 8), adj_edge x y 8 8 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 10), adj_edge x y 8 10 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 1) (y + 0) 6 + 1 ≤ H x y 8 ∧ D (x + 1) (y + 0) 6 + 1 ≤ H x y 8 ∧ I (x + 1) (y + 0) 6 + 1 ≤ H x y 8 ∧ J (x + 1) (y + 0) 6 + 1 ≤ H x y 8
    · refine ⟨(x + 1, y + 0, 6), adj_edge x y 8 6 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 8), adj_edge x y 8 8 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 6 + 1 ≤ I x y 8 ∧ D (x + 0) (y + 0) 6 + 1 ≤ I x y 8 ∧ H (x + 0) (y + 0) 6 + 1 ≤ I x y 8 ∧ J (x + 0) (y + 0) 6 + 1 ≤ I x y 8
    · refine ⟨(x + 0, y + 0, 6), adj_edge x y 8 6 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 8), adj_edge x y 8 8 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 10 + 1 ≤ J x y 8 ∧ H (x + 0) (y + 0) 10 + 1 ≤ J x y 8 ∧ I (x + 0) (y + 0) 10 + 1 ≤ J x y 8 ∧ K (x + 0) (y + 0) 10 + 1 ≤ J x y 8
    · refine ⟨(x + 0, y + 0, 10), adj_edge x y 8 10 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 10), adj_edge x y 8 10 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 6 + 1 ≤ K x y 8 ∧ D (x + 0) (y + 0) 6 + 1 ≤ K x y 8 ∧ H (x + 0) (y + 0) 6 + 1 ≤ K x y 8 ∧ J (x + 0) (y + 0) 6 + 1 ≤ K x y 8
    · refine ⟨(x + 0, y + 0, 6), adj_edge x y 8 6 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 6), adj_edge x y 8 6 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
lemma exists_pred_9 (x y : ℤ) (hne : (x, y, 9) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, 9) ∧ A u.1 u.2.1 u.2.2 + 1 ≤ A x y 9 := by
  rcases dZ_cases x y 9 with h | h | h | h | h | h
  ·
    by_cases he0 : D (x + 0) (y + 0) 7 + 1 ≤ B x y 9 ∧ H (x + 0) (y + 0) 7 + 1 ≤ B x y 9 ∧ I (x + 0) (y + 0) 7 + 1 ≤ B x y 9 ∧ K (x + 0) (y + 0) 7 + 1 ≤ B x y 9
    · refine ⟨(x + 0, y + 0, 7), adj_edge x y 9 7 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 9), adj_edge x y 9 9 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 7 + 1 ≤ D x y 9 ∧ H (x + (-1)) (y + 0) 7 + 1 ≤ D x y 9 ∧ I (x + (-1)) (y + 0) 7 + 1 ≤ D x y 9 ∧ K (x + (-1)) (y + 0) 7 + 1 ≤ D x y 9
    · refine ⟨(x + (-1), y + 0, 7), adj_edge x y 9 7 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 9), adj_edge x y 9 9 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : D (x + 1) (y + 0) 9 + 1 ≤ H x y 9 ∧ I (x + 1) (y + 0) 9 + 1 ≤ H x y 9 ∧ J (x + 1) (y + 0) 9 + 1 ≤ H x y 9 ∧ K (x + 1) (y + 0) 9 + 1 ≤ H x y 9
    · refine ⟨(x + 1, y + 0, 9), adj_edge x y 9 9 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 11), adj_edge x y 9 11 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 9 + 1 ≤ I x y 9 ∧ H (x + (-1)) (y + 0) 9 + 1 ≤ I x y 9 ∧ J (x + (-1)) (y + 0) 9 + 1 ≤ I x y 9 ∧ K (x + (-1)) (y + 0) 9 + 1 ≤ I x y 9
    · refine ⟨(x + (-1), y + 0, 9), adj_edge x y 9 9 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 11), adj_edge x y 9 11 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 7 + 1 ≤ J x y 9 ∧ H (x + (-1)) (y + 0) 7 + 1 ≤ J x y 9 ∧ I (x + (-1)) (y + 0) 7 + 1 ≤ J x y 9 ∧ K (x + (-1)) (y + 0) 7 + 1 ≤ J x y 9
    · refine ⟨(x + (-1), y + 0, 7), adj_edge x y 9 7 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 7), adj_edge x y 9 7 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 11 + 1 ≤ K x y 9 ∧ D (x + (-1)) (y + 0) 11 + 1 ≤ K x y 9 ∧ H (x + (-1)) (y + 0) 11 + 1 ≤ K x y 9 ∧ J (x + (-1)) (y + 0) 11 + 1 ≤ K x y 9
    · refine ⟨(x + (-1), y + 0, 11), adj_edge x y 9 11 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 11), adj_edge x y 9 11 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
lemma exists_pred_10 (x y : ℤ) (hne : (x, y, 10) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, 10) ∧ A u.1 u.2.1 u.2.2 + 1 ≤ A x y 10 := by
  rcases dZ_cases x y 10 with h | h | h | h | h | h
  ·
    by_cases he0 : D (x + 1) (y + 0) 10 + 1 ≤ B x y 10 ∧ I (x + 1) (y + 0) 10 + 1 ≤ B x y 10 ∧ J (x + 1) (y + 0) 10 + 1 ≤ B x y 10 ∧ K (x + 1) (y + 0) 10 + 1 ≤ B x y 10
    · refine ⟨(x + 1, y + 0, 10), adj_edge x y 10 10 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 11), adj_edge x y 10 11 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 10 + 1 ≤ D x y 10 ∧ H (x + (-1)) (y + 0) 10 + 1 ≤ D x y 10 ∧ J (x + (-1)) (y + 0) 10 + 1 ≤ D x y 10 ∧ K (x + (-1)) (y + 0) 10 + 1 ≤ D x y 10
    · refine ⟨(x + (-1), y + 0, 10), adj_edge x y 10 10 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 11), adj_edge x y 10 11 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 8 + 1 ≤ H x y 10 ∧ D (x + 0) (y + 0) 8 + 1 ≤ H x y 10 ∧ I (x + 0) (y + 0) 8 + 1 ≤ H x y 10 ∧ J (x + 0) (y + 0) 8 + 1 ≤ H x y 10
    · refine ⟨(x + 0, y + 0, 8), adj_edge x y 10 8 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 10), adj_edge x y 10 10 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 8 + 1 ≤ I x y 10 ∧ D (x + (-1)) (y + 0) 8 + 1 ≤ I x y 10 ∧ H (x + (-1)) (y + 0) 8 + 1 ≤ I x y 10 ∧ J (x + (-1)) (y + 0) 8 + 1 ≤ I x y 10
    · refine ⟨(x + (-1), y + 0, 8), adj_edge x y 10 8 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 10), adj_edge x y 10 10 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 11 + 1 ≤ J x y 10 ∧ H (x + (-1)) (y + 0) 11 + 1 ≤ J x y 10 ∧ I (x + (-1)) (y + 0) 11 + 1 ≤ J x y 10 ∧ K (x + (-1)) (y + 0) 11 + 1 ≤ J x y 10
    · refine ⟨(x + (-1), y + 0, 11), adj_edge x y 10 11 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 11), adj_edge x y 10 11 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + (-1)) (y + 0) 8 + 1 ≤ K x y 10 ∧ D (x + (-1)) (y + 0) 8 + 1 ≤ K x y 10 ∧ H (x + (-1)) (y + 0) 8 + 1 ≤ K x y 10 ∧ J (x + (-1)) (y + 0) 8 + 1 ≤ K x y 10
    · refine ⟨(x + (-1), y + 0, 8), adj_edge x y 10 8 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 0, y + 0, 8), adj_edge x y 10 8 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
lemma exists_pred_11 (x y : ℤ) (hne : (x, y, 11) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, 11) ∧ A u.1 u.2.1 u.2.2 + 1 ≤ A x y 11 := by
  rcases dZ_cases x y 11 with h | h | h | h | h | h
  ·
    by_cases he0 : D (x + 1) (y + 0) 9 + 1 ≤ B x y 11 ∧ H (x + 1) (y + 0) 9 + 1 ≤ B x y 11 ∧ I (x + 1) (y + 0) 9 + 1 ≤ B x y 11 ∧ K (x + 1) (y + 0) 9 + 1 ≤ B x y 11
    · refine ⟨(x + 1, y + 0, 9), adj_edge x y 11 9 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 11), adj_edge x y 11 11 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 9 + 1 ≤ D x y 11 ∧ H (x + 0) (y + 0) 9 + 1 ≤ D x y 11 ∧ I (x + 0) (y + 0) 9 + 1 ≤ D x y 11 ∧ K (x + 0) (y + 0) 9 + 1 ≤ D x y 11
    · refine ⟨(x + 0, y + 0, 9), adj_edge x y 11 9 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 11), adj_edge x y 11 11 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 1) (y + 0) 10 + 1 ≤ H x y 11 ∧ D (x + 1) (y + 0) 10 + 1 ≤ H x y 11 ∧ I (x + 1) (y + 0) 10 + 1 ≤ H x y 11 ∧ J (x + 1) (y + 0) 10 + 1 ≤ H x y 11
    · refine ⟨(x + 1, y + 0, 10), adj_edge x y 11 10 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 11), adj_edge x y 11 11 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 10 + 1 ≤ I x y 11 ∧ D (x + 0) (y + 0) 10 + 1 ≤ I x y 11 ∧ H (x + 0) (y + 0) 10 + 1 ≤ I x y 11 ∧ J (x + 0) (y + 0) 10 + 1 ≤ I x y 11
    · refine ⟨(x + 0, y + 0, 10), adj_edge x y 11 10 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + (-1), y + 0, 11), adj_edge x y 11 11 (-1) 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 9 + 1 ≤ J x y 11 ∧ H (x + 0) (y + 0) 9 + 1 ≤ J x y 11 ∧ I (x + 0) (y + 0) 9 + 1 ≤ J x y 11 ∧ K (x + 0) (y + 0) 9 + 1 ≤ J x y 11
    · refine ⟨(x + 0, y + 0, 9), adj_edge x y 11 9 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 9), adj_edge x y 11 9 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
  ·
    by_cases he0 : B (x + 0) (y + 0) 10 + 1 ≤ K x y 11 ∧ D (x + 0) (y + 0) 10 + 1 ≤ K x y 11 ∧ H (x + 0) (y + 0) 10 + 1 ≤ K x y 11 ∧ J (x + 0) (y + 0) 10 + 1 ≤ K x y 11
    · refine ⟨(x + 0, y + 0, 10), adj_edge x y 11 10 0 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega
    ·
      refine ⟨(x + 1, y + 0, 10), adj_edge x y 11 10 1 0 (by decide) (by decide), ?_⟩
      simp only [A, B, D, H, I, J, K, L, M, N, O, P, Q] at *; omega

lemma exists_pred (x y : ℤ) (s : Fin 12) (hne : (x, y, s) ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u (x, y, s) ∧ A u.1 u.2.1 u.2.2 + 1 ≤ A x y s := by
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

lemma dZ_le_walk_length {u v : ℤ × ℤ × Fin 12} (p : G.Walk u v) :
    A v.1 v.2.1 v.2.2 ≤ A u.1 u.2.1 u.2.2 + (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have h1 := dZ_adj_le hab
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

lemma reachable_and_dist_le (n : ℕ) :
    ∀ v : ℤ × ℤ × Fin 12, A v.1 v.2.1 v.2.2 = (n : ℤ) → G.Reachable v0 v ∧ G.dist v0 v ≤ n := by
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
    have hup : A v.1 v.2.1 v.2.2 ≤ A u.1 u.2.1 u.2.2 + 1 := dZ_adj_le hadj
    have hu_eq : A u.1 u.2.1 u.2.2 = (k : ℤ) := by omega
    obtain ⟨hreach, hdle⟩ := ih u hu_eq
    have hreach' : G.Reachable v0 v := hreach.trans hadj.reachable
    refine ⟨hreach', ?_⟩
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    let hwalk : G.Walk v0 v := p.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    have hle := SimpleGraph.dist_le hwalk
    simp only [hwalk, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil] at hle
    omega

lemma G_dist_eq (v : ℤ × ℤ × Fin 12) :
    G.dist v0 v = (A v.1 v.2.1 v.2.2).toNat := by
  have hnn := dZ_nonneg v.1 v.2.1 v.2.2
  have hcast : ((A v.1 v.2.1 v.2.2).toNat : ℤ) = A v.1 v.2.1 v.2.2 := Int.toNat_of_nonneg hnn
  obtain ⟨hreach, hle⟩ := reachable_and_dist_le (A v.1 v.2.1 v.2.2).toNat v hcast.symm
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hge := dZ_le_walk_length p
  have hv0 := dZ_v0
  dsimp [v0] at hge
  rw [hv0, zero_add] at hge
  have hge' : (A v.1 v.2.1 v.2.2).toNat ≤ p.length := by
    have : ((A v.1 v.2.1 v.2.2).toNat : ℤ) ≤ (p.length : ℤ) := by rw [hcast]; exact hge
    exact_mod_cast this
  omega

def yLo (n : ℕ) (s : Fin 12) : ℤ := -(((n : ℤ) - P s) / 12)
def yHi (n : ℕ) (s : Fin 12) : ℤ := ((n : ℤ) - Q s) / 12
def xLo (n : ℕ) (y : ℤ) (s : Fin 12) : ℤ := max (-7 * y + L s - (n : ℤ)) (7 * y + N s - (n : ℤ))
def xHi (n : ℕ) (y : ℤ) (s : Fin 12) : ℤ := min ((n : ℤ) + 7 * y - M s) ((n : ℤ) - 7 * y - O s)

def yIntLo (n : ℕ) (s : Fin 12) : ℤ :=
  if -12 * yLo n s + P s = (n : ℤ) then yLo n s + 1 else yLo n s
def yIntHi (n : ℕ) (s : Fin 12) : ℤ :=
  if 12 * yHi n s + Q s = (n : ℤ) then yHi n s - 1 else yHi n s
def botCard (n : ℕ) (s : Fin 12) : ℕ :=
  if -12 * yLo n s + P s = (n : ℤ) then (xHi n (yLo n s) s + 1 - xLo n (yLo n s) s).toNat else 0
def topCard (n : ℕ) (s : Fin 12) : ℕ :=
  if 12 * yHi n s + Q s = (n : ℤ) then (xHi n (yHi n s) s + 1 - xLo n (yHi n s) s).toNat else 0
def intCard (n : ℕ) (s : Fin 12) : ℕ :=
  2 * (yIntHi n s + 1 - yIntLo n s).toNat
def sliceCard (n : ℕ) (s : Fin 12) : ℕ :=
  botCard n s + intCard n s + topCard n s
def aFun (n : ℕ) : ℕ :=
  if n = 0 then 1 else ∑ s : Fin 12, sliceCard n s

lemma dZ_le_iff (n : ℕ) (x y : ℤ) (s : Fin 12) :
    A x y s ≤ (n : ℤ) ↔ yLo n s ≤ y ∧ y ≤ yHi n s ∧ xLo n y s ≤ x ∧ x ≤ xHi n y s := by
  dsimp [A, B, D, H, I, J, K, yLo, yHi, xLo, xHi]
  omega

lemma interior_xLo_lt_xHi (n : ℕ) (hn : 1 ≤ n) (s : Fin 12) (y : ℤ)
    (h1 : -12 * y + P s < (n : ℤ)) (h2 : 12 * y + Q s < (n : ℤ)) :
    xLo n y s < xHi n y s := by
  fin_cases s <;> simp only [xLo, xHi, L, M, N, O, P, Q] at h1 h2 ⊢ <;> omega

lemma c5_add_c6_le (s : Fin 12) : P s + Q s ≤ 0 := by
  fin_cases s <;> decide

noncomputable def rowFinset (n : ℕ) (s : Fin 12) (y : ℤ) : Finset ℤ :=
  if -12 * y + P s = (n : ℤ) ∨ 12 * y + Q s = (n : ℤ) then
    Finset.Icc (xLo n y s) (xHi n y s)
  else
    {xLo n y s, xHi n y s}

lemma mem_rowFinset_iff (n : ℕ) (hn : 1 ≤ n) (s : Fin 12) (y : ℤ)
    (hy1 : yLo n s ≤ y) (hy2 : y ≤ yHi n s) (x : ℤ) :
    x ∈ rowFinset n s y ↔ A x y s = (n : ℤ) := by
  have hy_bot : -12 * y + P s ≤ (n : ℤ) := by dsimp [yLo] at hy1; omega
  have hy_top : 12 * y + Q s ≤ (n : ℤ) := by dsimp [yHi] at hy2; omega
  unfold rowFinset
  split_ifs with hbd
  · simp only [Finset.mem_Icc]
    have hle := dZ_le_iff n x y s
    dsimp [A, B, D, H, I, J, K, xLo, xHi] at hle ⊢
    omega
  · push Not at hbd
    have hlt := interior_xLo_lt_xHi n hn s y (by omega) (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hle := dZ_le_iff n x y s
    dsimp [A, B, D, H, I, J, K, xLo, xHi] at hle hlt ⊢
    omega

lemma card_rowFinset (n : ℕ) (hn : 1 ≤ n) (s : Fin 12) (y : ℤ)
    (hy1 : yLo n s ≤ y) (hy2 : y ≤ yHi n s) :
    (rowFinset n s y).card =
      if -12 * y + P s = (n : ℤ) ∨ 12 * y + Q s = (n : ℤ) then
        (xHi n y s + 1 - xLo n y s).toNat
      else 2 := by
  have hy_bot : -12 * y + P s ≤ (n : ℤ) := by dsimp [yLo] at hy1; omega
  have hy_top : 12 * y + Q s ≤ (n : ℤ) := by dsimp [yHi] at hy2; omega
  unfold rowFinset
  split_ifs with hbd
  · exact Int.card_Icc _ _
  · push Not at hbd
    have hlt := interior_xLo_lt_xHi n hn s y (by omega) (by omega)
    exact Finset.card_pair (ne_of_lt hlt)

lemma sum_rowFinset_eq_sliceCard (n : ℕ) (hn : 1 ≤ n) (s : Fin 12) :
    ∑ y ∈ Finset.Icc (yLo n s) (yHi n s), (rowFinset n s y).card = sliceCard n s := by
  have hc56 := c5_add_c6_le s
  have hbot_le : -12 * yLo n s + P s = (n : ℤ) → yLo n s ≤ yHi n s := by
    intro h1; dsimp [yLo, yHi] at h1 ⊢; omega
  have htop_le : 12 * yHi n s + Q s = (n : ℤ) → yLo n s ≤ yHi n s := by
    intro h1; dsimp [yLo, yHi] at h1 ⊢; omega
  have hne_ends : (-12 * yLo n s + P s = (n : ℤ) ∧ 12 * yHi n s + Q s = (n : ℤ)) → yLo n s < yHi n s := by
    intro ⟨h1, h2⟩; omega
  have hcongr : ∑ y ∈ Finset.Icc (yLo n s) (yHi n s), (rowFinset n s y).card =
      ∑ y ∈ Finset.Icc (yLo n s) (yHi n s),
        (if -12 * y + P s = (n : ℤ) ∨ 12 * y + Q s = (n : ℤ) then
          (xHi n y s + 1 - xLo n y s).toNat else 2) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [Finset.mem_Icc] at hy
    exact card_rowFinset n hn s y hy.1 hy.2
  rw [hcongr]
  have h_inner_eq : ∀ y ∈ Finset.Icc (yIntLo n s) (yIntHi n s),
      (if -12 * y + P s = (n : ℤ) ∨ 12 * y + Q s = (n : ℤ) then
        (xHi n y s + 1 - xLo n y s).toNat else 2) = 2 := by
    intro y hy
    simp only [Finset.mem_Icc, yIntLo, yIntHi] at hy
    rw [if_neg]
    dsimp [yLo, yHi] at hy
    split_ifs at hy <;> omega
  have hsum_int : ∑ y ∈ Finset.Icc (yIntLo n s) (yIntHi n s),
      (if -12 * y + P s = (n : ℤ) ∨ 12 * y + Q s = (n : ℤ) then
        (xHi n y s + 1 - xLo n y s).toNat else 2) = intCard n s := by
    rw [Finset.sum_congr rfl h_inner_eq, Finset.sum_const, smul_eq_mul, mul_comm, Int.card_Icc]
    rfl
  unfold sliceCard botCard topCard
  by_cases hbot : -12 * yLo n s + P s = (n : ℤ) <;>
    by_cases htop : 12 * yHi n s + Q s = (n : ℤ)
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

lemma a_eq_aFun (n : ℕ) : a n = aFun n := by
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
        have hd : A x y s = (n : ℤ) := by omega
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

lemma aFun_pos_eq (n : ℕ) (hn : 1 ≤ n) :
    aFun n = sliceCard n 0 + sliceCard n 1 + sliceCard n 2 + sliceCard n 3 + sliceCard n 4 + sliceCard n 5 + sliceCard n 6 + sliceCard n 7 + sliceCard n 8 + sliceCard n 9 + sliceCard n 10 + sliceCard n 11 := by
  have hn0 : n ≠ 0 := by omega
  unfold aFun
  rw [if_neg hn0]
  have huniv : (Finset.univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  omega

set_option maxHeartbeats 0 in
lemma slice_shift (n : ℕ) (hn : 1 ≤ n) (s : Fin 12) :
    sliceCard (n + 12) s = sliceCard n s + 4 + (if -12 * yLo n s + P s = n then 10 else 0) +
      if 12 * yHi n s + Q s = n then 10 else 0 := by
  simp only [sliceCard, botCard, topCard, intCard, yIntLo, yIntHi]
  split_ifs <;> fin_cases s <;> simp only [yLo, yHi, xLo, xHi, L, M, N, O, P, Q] at * <;>
    push_cast at * <;> first | (exfalso; omega) | omega

set_option maxHeartbeats 0 in
lemma aFun_shift (n : ℕ) (hn : 1 ≤ n) : (aFun (n + 12) : ℤ) = aFun n + 68 := by
  rw [aFun_pos_eq _ (by omega), aFun_pos_eq n hn]
  simp only [slice_shift n hn]
  have := Nat.mod_lt n (show 12 > 0 by omega)
  interval_cases h : n % 12 <;>
    simp (disch := (simp only [yLo, yHi, P, Q]; omega)) only [if_pos, if_neg] <;> push_cast <;> omega

lemma aFun_rec (n : ℕ) (hn : 8 < n) :
    (1 : ℤ) * (aFun (n - 0) : ℤ) + ((-1) : ℤ) * (aFun (n - 1) : ℤ) + ((-1) : ℤ) * (aFun (n - 2) : ℤ) + (2 : ℤ) * (aFun (n - 4) : ℤ) + ((-1) : ℤ) * (aFun (n - 6) : ℤ) + ((-1) : ℤ) * (aFun (n - 7) : ℤ) + (1 : ℤ) * (aFun (n - 8) : ℤ) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hsm : n ≤ 23
  · have ha1 : aFun 1 = 5 := by rw [aFun_pos_eq 1 (by omega)]; decide
    have ha2 : aFun 2 = 11 := by rw [aFun_pos_eq 2 (by omega)]; decide
    have ha3 : aFun 3 = 16 := by rw [aFun_pos_eq 3 (by omega)]; decide
    have ha4 : aFun 4 = 22 := by rw [aFun_pos_eq 4 (by omega)]; decide
    have ha5 : aFun 5 = 28 := by rw [aFun_pos_eq 5 (by omega)]; decide
    have ha6 : aFun 6 = 34 := by rw [aFun_pos_eq 6 (by omega)]; decide
    have ha7 : aFun 7 = 40 := by rw [aFun_pos_eq 7 (by omega)]; decide
    have ha8 : aFun 8 = 46 := by rw [aFun_pos_eq 8 (by omega)]; decide
    have ha9 : aFun 9 = 52 := by rw [aFun_pos_eq 9 (by omega)]; decide
    have ha10 : aFun 10 = 57 := by rw [aFun_pos_eq 10 (by omega)]; decide
    have ha11 : aFun 11 = 63 := by rw [aFun_pos_eq 11 (by omega)]; decide
    have ha12 : aFun 12 = 68 := by rw [aFun_pos_eq 12 (by omega)]; decide
    have ha13 : aFun 13 = 73 := by rw [aFun_pos_eq 13 (by omega)]; decide
    have ha14 : aFun 14 = 79 := by rw [aFun_pos_eq 14 (by omega)]; decide
    have ha15 : aFun 15 = 84 := by rw [aFun_pos_eq 15 (by omega)]; decide
    have ha16 : aFun 16 = 90 := by rw [aFun_pos_eq 16 (by omega)]; decide
    have ha17 : aFun 17 = 96 := by rw [aFun_pos_eq 17 (by omega)]; decide
    have ha18 : aFun 18 = 102 := by rw [aFun_pos_eq 18 (by omega)]; decide
    have ha19 : aFun 19 = 108 := by rw [aFun_pos_eq 19 (by omega)]; decide
    have ha20 : aFun 20 = 114 := by rw [aFun_pos_eq 20 (by omega)]; decide
    have ha21 : aFun 21 = 120 := by rw [aFun_pos_eq 21 (by omega)]; decide
    have ha22 : aFun 22 = 125 := by rw [aFun_pos_eq 22 (by omega)]; decide
    have ha23 : aFun 23 = 131 := by rw [aFun_pos_eq 23 (by omega)]; decide
    interval_cases n <;> simp only [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23] <;> norm_num
  · have h := ih (n - 12) (by omega) (by omega)
    have e : ∀ j ≤ 8, (aFun (n - j) : ℤ) = aFun (n - 12 - j) + 68 := fun j hj => by
      rw [← aFun_shift (n - 12 - j) (by omega), show n - 12 - j + 12 = n - j by omega]
    rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 4 (by omega), e 6 (by omega),
      e 7 (by omega), e 8 (by omega)]
    linarith

lemma aFun_rec_main (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 4) + a (n - 6) + a (n - 7) - a (n - 8) := by
  simp only [a_eq_aFun]
  have h := aFun_rec n hn
  simp only [Nat.sub_zero] at h
  omega

lemma coeff_mul_D (f : PowerSeries ℚ) (k : ℕ) :
    coeff k (f * ((X - 1) ^ 2 * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 2 + 1))) =
      (if 0 ≤ k then (1 : ℚ) * coeff (k - 0) f else 0) + (if 1 ≤ k then ((-1) : ℚ) * coeff (k - 1) f else 0) + (if 2 ≤ k then ((-1) : ℚ) * coeff (k - 2) f else 0) + (if 4 ≤ k then (2 : ℚ) * coeff (k - 4) f else 0) + (if 6 ≤ k then ((-1) : ℚ) * coeff (k - 6) f else 0) + (if 7 ≤ k then ((-1) : ℚ) * coeff (k - 7) f else 0) + (if 8 ≤ k then (1 : ℚ) * coeff (k - 8) f else 0) := by
  have hD : ((X - 1) ^ 2 * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 2 + 1) : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C ((-1) : ℚ) * X ^ 1 + C ((-1) : ℚ) * X ^ 2 + C (2 : ℚ) * X ^ 4 + C ((-1) : ℚ) * X ^ 6 + C ((-1) : ℚ) * X ^ 7 + C (1 : ℚ) * X ^ 8 := by
    simp only [map_neg, map_ofNat, map_one]
    ring
  rw [hD]
  simp only [mul_add, map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow',
    ← mul_assoc]
  ring_nf

lemma main_proof :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 2 + 1)) =
      X ^ 8 + 4 * X ^ 7 + 5 * X ^ 6 - 3 * X ^ 4 + 5 * X ^ 2 + 4 * X + 1 ∧
    ∀ n : ℕ, 8 < n → (a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 4) + a (n - 6) + a (n - 7) - a (n - 8) := by
  refine ⟨?_, aFun_rec_main⟩
  have hN : (X ^ 8 + 4 * X ^ 7 + 5 * X ^ 6 - 3 * X ^ 4 + 5 * X ^ 2 + 4 * X + 1 : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C (4 : ℚ) * X ^ 1 + C (5 : ℚ) * X ^ 2 + C ((-3) : ℚ) * X ^ 4 + C (5 : ℚ) * X ^ 6 + C (4 : ℚ) * X ^ 7 + C (1 : ℚ) * X ^ 8 := by
    simp only [map_neg, map_ofNat, map_one]
    ring
  ext k
  rw [coeff_mul_D, hN]
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero,
    PowerSeries.coeff_mk, a_eq_aFun]
  by_cases hk : k ≤ 8
  · have ha0 : aFun 0 = 1 := by rfl
    have ha1 : aFun 1 = 5 := by rw [aFun_pos_eq 1 (by omega)]; decide
    have ha2 : aFun 2 = 11 := by rw [aFun_pos_eq 2 (by omega)]; decide
    have ha3 : aFun 3 = 16 := by rw [aFun_pos_eq 3 (by omega)]; decide
    have ha4 : aFun 4 = 22 := by rw [aFun_pos_eq 4 (by omega)]; decide
    have ha5 : aFun 5 = 28 := by rw [aFun_pos_eq 5 (by omega)]; decide
    have ha6 : aFun 6 = 34 := by rw [aFun_pos_eq 6 (by omega)]; decide
    have ha7 : aFun 7 = 40 := by rw [aFun_pos_eq 7 (by omega)]; decide
    have ha8 : aFun 8 = 46 := by rw [aFun_pos_eq 8 (by omega)]; decide
    interval_cases k <;> simp only [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8] <;> norm_num
  · have hgt : 8 < k := by omega
    have hrec := aFun_rec k hgt
    have hrecQ : (1 : ℚ) * (aFun (k - 0) : ℚ) + ((-1) : ℚ) * (aFun (k - 1) : ℚ) + ((-1) : ℚ) * (aFun (k - 2) : ℚ) + (2 : ℚ) * (aFun (k - 4) : ℚ) + ((-1) : ℚ) * (aFun (k - 6) : ℚ) + ((-1) : ℚ) * (aFun (k - 7) : ℚ) + (1 : ℚ) * (aFun (k - 8) : ℚ) = 0 := by exact_mod_cast hrec
    have hzero_rhs : (if k = 0 then (1 : ℚ) else 0) + (if k = 1 then (4 : ℚ) else 0) + (if k = 2 then (5 : ℚ) else 0) + (if k = 4 then ((-3) : ℚ) else 0) + (if k = 6 then (5 : ℚ) else 0) + (if k = 7 then (4 : ℚ) else 0) + (if k = 8 then (1 : ℚ) else 0) = 0 := by
      simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 4 by omega, show k ≠ 6 by omega, show k ≠ 7 by omega, show k ≠ 8 by omega, ↓reduceIte, add_zero]
    simp only [show 0 ≤ k by omega, show 1 ≤ k by omega, show 2 ≤ k by omega, show 4 ≤ k by omega, show 6 ≤ k by omega, show 7 ≤ k by omega, show 8 ≤ k by omega, ↓reduceIte]
    linarith

end OMA.S_oeis_a314167

theorem OMA.solution : type_of% @OMA.S_oeis_a314167.main :=
  OMA.S_oeis_a314167.main_proof
