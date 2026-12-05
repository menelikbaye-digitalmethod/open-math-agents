import OMAStatements.S_mo_487408

namespace OMA.S_mo_487408

/-- Scalar Hlawka inequality. Each signed sum of the three pair sums is twice one of
the singleton terms or twice the total, with a possible overall minus sign. -/
private theorem scalarHlawka (a b c : ℝ) :
    |a + b| + |b + c| + |c + a| ≤ |a| + |b| + |c| + |a + b + c| := by
  have triangle (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le x y) le_rfl)
  have ht := triangle a b c
  have ha := triangle (a + b + c) (-b) (-c)
  have hb := triangle (a + b + c) (-a) (-c)
  have hc := triangle (a + b + c) (-a) (-b)
  rw [show a + b + c + -b + -c = a by ring, abs_neg, abs_neg] at ha
  rw [show a + b + c + -a + -c = b by ring, abs_neg, abs_neg] at hb
  rw [show a + b + c + -a + -b = c by ring, abs_neg, abs_neg] at hc
  rcases abs_choice (a + b) with h₁ | h₁ <;>
    rcases abs_choice (b + c) with h₂ | h₂ <;>
    rcases abs_choice (c + a) with h₃ | h₃ <;>
    rw [h₁, h₂, h₃] <;>
    linarith only [ht, ha, hb, hc, le_abs_self a, neg_le_abs a,
      le_abs_self b, neg_le_abs b, le_abs_self c, neg_le_abs c,
      le_abs_self (a + b + c), neg_le_abs (a + b + c)]

private def square : Set (Fin 2 → ℝ) :=
  Set.univ.pi fun _ => Set.Icc (-1) 1

private def squarePoint (x y : ℝ) (hx : x ∈ Set.Icc (-1) 1) (hy : y ∈ Set.Icc (-1) 1) :
    square :=
  ⟨![x, y], by
    intro i _
    fin_cases i
    · exact hx
    · exact hy⟩

private def u : square := squarePoint (-1) 0 (by norm_num) (by norm_num)
private def v : square := squarePoint 0 (-1) (by norm_num) (by norm_num)
private def w : square := squarePoint 1 1 (by norm_num) (by norm_num)
private def center : square := squarePoint 0 0 (by norm_num) (by norm_num)
private noncomputable def midUV : square :=
  squarePoint (-(1 / 2)) (-(1 / 2)) (by norm_num) (by norm_num)
private noncomputable def midVW : square :=
  squarePoint (1 / 2) 0 (by norm_num) (by norm_num)
private noncomputable def midWU : square :=
  squarePoint 0 (1 / 2) (by norm_num) (by norm_num)

/-- The seven-point test obtained from the vertices, barycenter and edge midpoints. -/
private noncomputable def separator (f : square → ℝ) : ℝ :=
  f u + f v + f w + 3 * f center - 2 * f midUV - 2 * f midVW - 2 * f midWU

private theorem affineAverages {L : square → ℝ} (hL : L ∈ affine square) :
    L center = (L u + L v + L w) / 3 ∧
    L midUV = (L u + L v) / 2 ∧
    L midVW = (L v + L w) / 2 ∧
    L midWU = (L w + L u) / 2 := by
  obtain ⟨p, b, hp⟩ := hL
  simp only [hp, dotProduct, Fin.sum_univ_two, u, v, w, center, midUV, midVW, midWU,
    squarePoint, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem separator_affine {L : square → ℝ} (hL : L ∈ affine square) :
    separator L = 0 := by
  obtain ⟨hCenter, hUV, hVW, hWU⟩ := affineAverages hL
  rw [separator, hCenter, hUV, hVW, hWU]
  ring

private theorem separator_abs_affine {L : square → ℝ} (hL : L ∈ affine square) :
    0 ≤ separator (fun x => |L x|) := by
  obtain ⟨hCenter, hUV, hVW, hWU⟩ := affineAverages hL
  simp only [separator, hCenter, hUV, hVW, hWU, abs_div]
  norm_num
  linarith only [scalarHlawka (L u) (L v) (L w)]

private theorem separator_sum {m : ℕ} (L : Fin m → square → ℝ) :
    separator (fun x => ∑ k, |L k x|) = ∑ k, separator (fun x => |L k x|) := by
  simp only [separator, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem separator_sub (g h : square → ℝ) :
    separator (fun x => g x - h x) = separator g - separator h := by
  simp only [separator]
  ring

private theorem separator_nonneg {g : square → ℝ} (hg : g ∈ absAffineSums square) :
    0 ≤ separator g := by
  obtain ⟨m, _, L, hL, hAffineDifference⟩ := hg
  have hDifference := separator_affine hAffineDifference
  rw [separator_sub, separator_sum] at hDifference
  have hSum : 0 ≤ ∑ k, separator (fun x => |L k x|) :=
    Finset.sum_nonneg fun k _ => separator_abs_affine (hL k)
  linarith only [hDifference, hSum]

private noncomputable def witness (x : square) : ℝ :=
  max 0 (max (x.val 0) (x.val 1))

private def witnessPieces : Fin 3 → square → ℝ :=
  ![fun _ => 0, fun x => x.val 0, fun x => x.val 1]

private theorem witness_mem : witness ∈ maxAffine square 3 (by decide) := by
  refine ⟨witnessPieces, ?_, ?_⟩
  · intro k
    fin_cases k
    · refine ⟨![0, 0], 0, fun x => ?_⟩
      simp [witnessPieces, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1, 0], 0, fun x => ?_⟩
      simp [witnessPieces, dotProduct, Fin.sum_univ_two]
    · refine ⟨![0, 1], 0, fun x => ?_⟩
      simp [witnessPieces, dotProduct, Fin.sum_univ_two]
  · intro x
    apply le_antisymm
    · have h (k : Fin 3) := Finset.le_sup' (fun i => witnessPieces i x) (Finset.mem_univ k)
      exact max_le (h 0) (max_le (h 1) (h 2))
    · apply Finset.sup'_le
      intro k _
      fin_cases k
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)

private theorem separator_witness : separator witness = -1 := by
  norm_num [separator, witness, u, v, w, center, midUV, midVW, midWU, squarePoint,
    Matrix.cons_val_zero, Matrix.cons_val_one, max_def]

private theorem witness_not_in_closure : witness ∉ uniformClosure (absAffineSums square) := by
  intro h
  obtain ⟨g, hg, hClose⟩ := h (1 / 12) (by norm_num)
  have hNonneg := separator_nonneg hg
  have hGap := separator_witness
  unfold separator at hNonneg hGap
  linarith only [hNonneg, hGap, (abs_lt.mp (hClose u)).1, (abs_lt.mp (hClose v)).1,
    (abs_lt.mp (hClose w)).1, (abs_lt.mp (hClose center)).1,
    (abs_lt.mp (hClose midUV)).2, (abs_lt.mp (hClose midVW)).2, (abs_lt.mp (hClose midWU)).2]

end OMA.S_mo_487408

open OMA.S_mo_487408 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487408.main) := by
  intro h
  have hClosed : IsClosed square := isClosed_set_pi fun _ _ => isClosed_Icc
  exact witness_not_in_closure (h 2 square hClosed 3 (by decide) witness_mem)
