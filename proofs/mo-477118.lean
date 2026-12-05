import OMAStatements.S_mo_477118

namespace OMA.P_mo_477118

open OMA.S_mo_477118

/-- The twisting cocycle: nonzero only at (2, -1). -/
def c (a b : ℤ) : ZMod 2 := if a = 2 ∧ b = -1 then 1 else 0

structure W where
  a : ℤ
  s : ZMod 2

lemma wext {x y : W} (h1 : x.a = y.a) (h2 : x.s = y.s) : x = y := by
  cases x; cases y; simp_all

instance : Mul W := ⟨fun x y => ⟨x.a + y.a, x.s + y.s + c x.a y.a⟩⟩
instance : One W := ⟨⟨0, 0⟩⟩

@[simp] lemma mul_a (x y : W) : (x * y).a = x.a + y.a := rfl
@[simp] lemma mul_s (x y : W) : (x * y).s = x.s + y.s + c x.a y.a := rfl
@[simp] lemma one_a : (1 : W).a = 0 := rfl
@[simp] lemma one_s : (1 : W).s = 0 := rfl

lemma c_zero_left (b : ℤ) : c 0 b = 0 := by simp [c]
lemma c_zero_right (a : ℤ) : c a 0 = 0 := by simp [c]
lemma c_neg (a : ℤ) : c a (-a) = 0 := by
  unfold c; split_ifs with h
  · omega
  · rfl

lemma two_self : ∀ t : ZMod 2, t + t = 0 := by decide

lemma isLoop : IsLoop W := by
  refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_, fun x y => ?_⟩
  · apply wext <;> simp [c_zero_left]
  · apply wext <;> simp [c_zero_right]
  · refine ⟨⟨y.a - x.a, y.s - x.s - c x.a (y.a - x.a)⟩, ?_, ?_⟩
    · apply wext <;> simp
      · ring
    · intro z hz
      have h1 := congrArg W.a hz
      have h2 := congrArg W.s hz
      simp at h1 h2
      have ha : z.a = y.a - x.a := by omega
      apply wext
      · exact ha
      · rw [← ha, ← h2]; ring
  · refine ⟨⟨y.a - x.a, y.s - x.s - c (y.a - x.a) x.a⟩, ?_, ?_⟩
    · apply wext <;> simp
      · ring
    · intro z hz
      have h1 := congrArg W.a hz
      have h2 := congrArg W.s hz
      simp at h1 h2
      have ha : z.a = y.a - x.a := by omega
      apply wext
      · exact ha
      · rw [← ha, ← h2]; ring

lemma inv : HasTwoSidedInverses W := by
  intro x
  refine ⟨⟨-x.a, -x.s⟩, ⟨?_, ?_⟩, ?_⟩
  · apply wext <;> simp [c_neg, two_self]
  · apply wext
    · simp
    · have := c_neg (-x.a)
      simp only [neg_neg] at this
      simp [this, two_self]
  · rintro z ⟨hz, -⟩
    have h1 := congrArg W.a hz
    have h2 := congrArg W.s hz
    simp at h1 h2
    have ha : z.a = -x.a := by omega
    rw [ha, c_neg] at h2
    apply wext
    · exact ha
    · simp only
      linear_combination h2

lemma c_pos (a : ℤ) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    c ((m : ℤ) * a) ((n : ℤ) * a) = 0 := by
  unfold c; split_ifs with h
  · exfalso
    obtain ⟨h1, h2⟩ := h
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    rcases le_or_gt 0 a with ha | ha
    · have := mul_nonneg hn'.le ha; omega
    · have := mul_neg_of_pos_of_neg hm' ha; omega
  · rfl

lemma magma : MagmaPowAssoc W := by
  intro x
  refine ⟨fun n => ⟨(n : ℤ) * x.a, (n : ZMod 2) * x.s⟩, ?_, ?_⟩
  · apply wext <;> simp
  · intro m n hm hn
    apply wext
    · simp; ring
    · simp only [mul_s, c_pos x.a m n hm hn]
      push_cast; ring

lemma not_loop : ¬ LoopPowAssoc W := by
  intro h
  obtain ⟨p, h1, hp⟩ := h ⟨1, 0⟩
  have e0 := hp 0 1
  have e1 := hp (-1) 1
  have e2 := hp 1 1
  have e3 := hp 2 (-1)
  norm_num at e0 e1 e2 e3
  rw [h1] at e0 e1 e2 e3
  have a0 := congrArg W.a e0
  have s0 := congrArg W.s e0
  simp at a0 s0
  have a0' : (p 0).a = 0 := by omega
  rw [a0', c_zero_left] at s0
  have s0' : (p 0).s = 0 := by simpa using s0
  have a1 := congrArg W.a e1
  have s1 := congrArg W.s e1
  simp at a1 s1
  have a1' : (p (-1)).a = -1 := by omega
  rw [a1', s0'] at s1
  have hc : c (-1) 1 = 0 := by simp [c]
  rw [hc] at s1
  have s1' : (p (-1)).s = 0 := by simpa using s1
  rw [← e2] at e3
  have s3 := congrArg W.s e3
  simp [a1', s1'] at s3
  revert s3
  simp [c]

end OMA.P_mo_477118

theorem OMA.solution : type_of% @OMA.S_mo_477118.main := by
  intro h
  exact OMA.P_mo_477118.not_loop
    (h OMA.P_mo_477118.W OMA.P_mo_477118.isLoop OMA.P_mo_477118.inv OMA.P_mo_477118.magma)
