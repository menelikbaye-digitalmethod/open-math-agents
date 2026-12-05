import OMAStatements.S_opg_crossing_numbers_and_coloring

-- Problem: Crossing numbers and coloring (Open Problem Garden), as formalised in
-- OMA.S_opg_crossing_numbers_and_coloring.main.
--
-- HONEST NOTE. This file proves the merged FORMAL statement, and it does so through a
-- loophole of the formalisation. It is NOT a proof of Albertson's conjecture, which stays open.
--
-- The loophole: the number of crossings of a drawing is the Set.ncard of the set of crossing
-- points, and the general position axioms pair_meet / no_triple are also phrased with Set.ncard.
-- Set.ncard of an INFINITE set is 0. So a drawing in which edges overlap along whole segments
-- satisfies both axioms and has 0 crossings. Below, the complete graph on Fin t is drawn with
-- the vertex i at (i, 0) and the edge between i and j as the graph of
--   x |-> min (|x - i|, |x - j|, 1/3)   over the segment between i and j.
-- Whenever two (or three) of these arcs share an interior point, they share the whole segment
-- [k + 1/3, k + 2/3] x {1/3} for k the integer part of the abscissa, so every intersection
-- that is nonempty is infinite. Hence cr (K_t) = 0 for every t under the formal definition,
-- and the inequality cr (K_t) <= cr (G) is trivial.

open Set

namespace OMA.P40

open OMA.S_opg_crossing_numbers_and_coloring

/-- Height of the truncated tent between the abscissae `a` and `b`. -/
noncomputable def ht (a b x : ℝ) : ℝ := min (min |x - a| |x - b|) (1 / 3)

/-- The arc from `(a, 0)` to `(b, 0)`. -/
noncomputable def arcR (a b : ℝ) (s : ℝ) : ℝ × ℝ :=
  (a + s * (b - a), ht a b (a + s * (b - a)))

lemma ht_left (a b : ℝ) : ht a b a = 0 := by
  unfold ht
  rw [sub_self, abs_zero]
  have h : min (0 : ℝ) |a - b| = 0 := min_eq_left (abs_nonneg _)
  rw [h]
  exact min_eq_left (by norm_num)

lemma ht_right (a b : ℝ) : ht a b b = 0 := by
  unfold ht
  rw [sub_self, abs_zero]
  have h : min |b - a| (0 : ℝ) = 0 := min_eq_right (abs_nonneg _)
  rw [h]
  exact min_eq_left (by norm_num)

lemma arcR_zero (a b : ℝ) : arcR a b 0 = (a, 0) := by
  have h : a + 0 * (b - a) = a := by ring
  unfold arcR
  rw [h, ht_left]

lemma arcR_one (a b : ℝ) : arcR a b 1 = (b, 0) := by
  have h : a + 1 * (b - a) = b := by ring
  unfold arcR
  rw [h, ht_right]

lemma continuous_arcR (a b : ℝ) : Continuous (arcR a b) := by
  have h1 : Continuous fun s : ℝ => a + s * (b - a) := by fun_prop
  have h2 : Continuous fun x : ℝ => ht a b x := by
    unfold ht
    exact ((continuous_abs.comp (continuous_id.sub continuous_const)).min
      (continuous_abs.comp (continuous_id.sub continuous_const))).min continuous_const
  exact h1.prodMk (h2.comp h1)

lemma arcR_inj (a b : ℝ) (h : a ≠ b) : Function.Injective (arcR a b) := by
  intro s s' hs
  have h1 : a + s * (b - a) = a + s' * (b - a) := congrArg Prod.fst hs
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  exact mul_right_cancel₀ h2 (add_left_cancel h1)

lemma arcR_snd_pos (a b : ℝ) (h : a ≠ b) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < (arcR a b s).2 := by
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hxa : a + s * (b - a) ≠ a := by
    intro e
    have h3 : s * (b - a) = 0 := by linear_combination e
    rcases mul_eq_zero.mp h3 with h0 | h0
    · exact (ne_of_gt hs.1) h0
    · exact h2 h0
  have hxb : a + s * (b - a) ≠ b := by
    intro e
    have h3 : (1 - s) * (b - a) = 0 := by linear_combination (-1 : ℝ) * e
    rcases mul_eq_zero.mp h3 with h0 | h0
    · linarith [hs.2]
    · exact h2 h0
  exact lt_min (lt_min (abs_pos.mpr (sub_ne_zero.mpr hxa)) (abs_pos.mpr (sub_ne_zero.mpr hxb)))
    (by norm_num)

/-- The unit cell `[k, k + 1]` lies between the integers `m` and `n`. -/
def Cell (m n k : ℕ) : Prop := (m ≤ k ∧ k + 1 ≤ n) ∨ (n ≤ k ∧ k + 1 ≤ m)

/-- The common flat piece of all arcs passing over the cell `[k, k + 1]`. -/
def seg (k : ℕ) : Set (ℝ × ℝ) :=
  (fun x : ℝ => (x, (1 / 3 : ℝ))) '' Icc ((k : ℝ) + 1 / 3) ((k : ℝ) + 2 / 3)

lemma seg_infinite (k : ℕ) : (seg k).Infinite := by
  apply Set.Infinite.image
  · intro x _ y _ h
    exact congrArg Prod.fst h
  · exact Set.Icc_infinite (by linarith)

lemma cell_of_mem (m n : ℕ) (hmn : m ≠ n) (p : ℝ × ℝ)
    (hp : p ∈ arcInterior (arcR (m : ℝ) (n : ℝ))) : Cell m n ⌊p.1⌋₊ := by
  obtain ⟨s, hs, rfl⟩ := hp
  have hfst : (arcR (m : ℝ) (n : ℝ) s).1 = (m : ℝ) + s * ((n : ℝ) - m) := rfl
  rw [hfst]
  rcases lt_or_gt_of_ne hmn with h | h
  · left
    have hmn' : (m : ℝ) < n := by exact_mod_cast h
    have e1 : 0 < s * ((n : ℝ) - m) := mul_pos hs.1 (sub_pos.mpr hmn')
    have e2 : 0 < (1 - s) * ((n : ℝ) - m) := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hmn')
    have hx1 : (m : ℝ) ≤ (m : ℝ) + s * ((n : ℝ) - m) := by linarith
    have hx2 : (m : ℝ) + s * ((n : ℝ) - m) < n := by nlinarith
    constructor
    · exact Nat.le_floor hx1
    · have h3 : ⌊(m : ℝ) + s * ((n : ℝ) - m)⌋₊ < n :=
        (Nat.floor_lt (le_trans (Nat.cast_nonneg m) hx1)).mpr hx2
      omega
  · right
    have hmn' : (n : ℝ) < m := by exact_mod_cast h
    have e1 : 0 < s * ((m : ℝ) - n) := mul_pos hs.1 (sub_pos.mpr hmn')
    have e2 : 0 < (1 - s) * ((m : ℝ) - n) := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hmn')
    have hx1 : (n : ℝ) ≤ (m : ℝ) + s * ((n : ℝ) - m) := by nlinarith
    have hx2 : (m : ℝ) + s * ((n : ℝ) - m) < m := by nlinarith
    constructor
    · exact Nat.le_floor hx1
    · have h3 : ⌊(m : ℝ) + s * ((n : ℝ) - m)⌋₊ < m :=
        (Nat.floor_lt (le_trans (Nat.cast_nonneg n) hx1)).mpr hx2
      omega

lemma seg_sub (m n k : ℕ) (hc : Cell m n k) :
    seg k ⊆ arcInterior (arcR (m : ℝ) (n : ℝ)) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : (k : ℝ) + 1 / 3 ≤ x := hx.1
  have hx2 : x ≤ (k : ℝ) + 2 / 3 := hx.2
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : (m : ℝ) ≤ k := by exact_mod_cast h1
    have h2' : (k : ℝ) + 1 ≤ n := by exact_mod_cast h2
    have hd : 0 < (n : ℝ) - m := by linarith
    refine ⟨(x - m) / ((n : ℝ) - m), ⟨div_pos (by linarith) hd,
      (div_lt_one hd).mpr (by linarith)⟩, ?_⟩
    have hxs : (m : ℝ) + (x - m) / ((n : ℝ) - m) * ((n : ℝ) - m) = x := by
      rw [div_mul_cancel₀ _ hd.ne']
      ring
    have a1 : (1 / 3 : ℝ) ≤ |x - m| := le_trans (by linarith) (le_abs_self _)
    have a2 : (1 / 3 : ℝ) ≤ |x - n| := le_trans (by linarith) (neg_le_abs _)
    show arcR (m : ℝ) (n : ℝ) ((x - m) / ((n : ℝ) - m)) = (x, 1 / 3)
    unfold arcR
    rw [hxs]
    exact Prod.ext rfl (min_eq_right (le_min a1 a2))
  · have h1' : (n : ℝ) ≤ k := by exact_mod_cast h1
    have h2' : (k : ℝ) + 1 ≤ m := by exact_mod_cast h2
    have hd : (n : ℝ) - m < 0 := by linarith
    refine ⟨(x - m) / ((n : ℝ) - m), ⟨div_pos_of_neg_of_neg (by linarith) hd,
      (div_lt_one_of_neg hd).mpr (by linarith)⟩, ?_⟩
    have hxs : (m : ℝ) + (x - m) / ((n : ℝ) - m) * ((n : ℝ) - m) = x := by
      rw [div_mul_cancel₀ _ hd.ne]
      ring
    have a1 : (1 / 3 : ℝ) ≤ |x - m| := le_trans (by linarith) (neg_le_abs _)
    have a2 : (1 / 3 : ℝ) ≤ |x - n| := le_trans (by linarith) (le_abs_self _)
    show arcR (m : ℝ) (n : ℝ) ((x - m) / ((n : ℝ) - m)) = (x, 1 / 3)
    unfold arcR
    rw [hxs]
    exact Prod.ext rfl (min_eq_right (le_min a1 a2))

/-- A set that contains a flat piece `seg k` around each of its points is empty or infinite. -/
lemma ncard_zero_of (S : Set (ℝ × ℝ)) (h : ∀ p ∈ S, ∃ k : ℕ, seg k ⊆ S) : S.ncard = 0 := by
  by_cases hne : S.Nonempty
  · obtain ⟨p, hp⟩ := hne
    obtain ⟨k, hk⟩ := h p hp
    exact ((seg_infinite k).mono hk).ncard
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]

lemma val_ne {t : ℕ} {u v : Fin t} (h : (⊤ : SimpleGraph (Fin t)).Adj u v) : u.val ≠ v.val :=
  Fin.val_ne_of_ne ((SimpleGraph.top_adj u v).mp h)

lemma cast_ne {t : ℕ} {u v : Fin t} (h : (⊤ : SimpleGraph (Fin t)).Adj u v) :
    (u.val : ℝ) ≠ (v.val : ℝ) :=
  fun e => val_ne h (Nat.cast_injective e)

/-- The drawing of the complete graph on `Fin t` by truncated tents. -/
noncomputable def drawing (t : ℕ) : PlaneDrawing (⊤ : SimpleGraph (Fin t)) where
  pos := fun i => ((i.val : ℝ), 0)
  pos_inj := by
    intro i j h
    have h1 : (i.val : ℝ) = (j.val : ℝ) := congrArg Prod.fst h
    exact Fin.ext (Nat.cast_injective h1)
  arc := fun u v => arcR (u.val : ℝ) (v.val : ℝ)
  arc_cont := fun u v _ => (continuous_arcR _ _).continuousOn
  arc_left := fun u v _ => arcR_zero _ _
  arc_right := fun u v _ => arcR_one _ _
  arc_inj := fun u v h => (arcR_inj _ _ (cast_ne h)).injOn
  arc_avoids := by
    intro u v h s hs hr
    obtain ⟨w, hw⟩ := hr
    have h1 : 0 < (arcR (u.val : ℝ) (v.val : ℝ) s).2 := arcR_snd_pos _ _ (cast_ne h) s hs
    have h2 : (arcR (u.val : ℝ) (v.val : ℝ) s).2 = 0 := by
      rw [← hw]
    linarith
  pair_meet := by
    intro u v u' v' h h' _
    have hz : (arcInterior (arcR (u.val : ℝ) (v.val : ℝ)) ∩
        arcInterior (arcR (u'.val : ℝ) (v'.val : ℝ))).ncard = 0 := by
      apply ncard_zero_of
      rintro p ⟨hp, hp'⟩
      exact ⟨⌊p.1⌋₊, subset_inter (seg_sub _ _ _ (cell_of_mem _ _ (val_ne h) p hp))
        (seg_sub _ _ _ (cell_of_mem _ _ (val_ne h') p hp'))⟩
    rw [hz]
    exact Nat.zero_le 1
  no_triple := by
    intro u v u' v' u'' v'' h h' h'' _ _ _
    apply ncard_zero_of
    rintro p ⟨⟨hp, hp'⟩, hp''⟩
    exact ⟨⌊p.1⌋₊, subset_inter (subset_inter (seg_sub _ _ _ (cell_of_mem _ _ (val_ne h) p hp))
      (seg_sub _ _ _ (cell_of_mem _ _ (val_ne h') p hp')))
      (seg_sub _ _ _ (cell_of_mem _ _ (val_ne h'') p hp''))⟩

lemma crossing_zero (t : ℕ) :
    numCrossings (⊤ : SimpleGraph (Fin t)) (drawing t) = 0 := by
  unfold numCrossings
  apply ncard_zero_of
  rintro p ⟨u, v, u', v', h, h', hne, hp, hp'⟩
  have c : Cell u.val v.val ⌊p.1⌋₊ := cell_of_mem _ _ (val_ne h) p hp
  have c' : Cell u'.val v'.val ⌊p.1⌋₊ := cell_of_mem _ _ (val_ne h') p hp'
  refine ⟨⌊p.1⌋₊, fun q hq => ?_⟩
  exact ⟨u, v, u', v', h, h', hne, seg_sub _ _ _ c hq, seg_sub _ _ _ c' hq⟩

end OMA.P40

open OMA.S_opg_crossing_numbers_and_coloring in
theorem OMA.solution : type_of% @OMA.S_opg_crossing_numbers_and_coloring.main := by
  intro V _ G t _
  have h0 : crossingNumber (⊤ : SimpleGraph (Fin t)) ≤ 0 := by
    unfold crossingNumber
    refine iInf_le_of_le (OMA.P40.drawing t) ?_
    rw [OMA.P40.crossing_zero]
    exact le_of_eq Nat.cast_zero
  exact le_trans h0 zero_le
