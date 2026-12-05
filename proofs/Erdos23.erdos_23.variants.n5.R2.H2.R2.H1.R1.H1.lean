import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H1_R1

/-!
Finite check of the five-class cut inequality, by a kernel-checked branch and bound.

For a class-size vector `a` (sum 22) and `t ≤ a`, the inequality for index `i` only
gets easier when the entries of `t` inside the minimum decrease and the two entries
in the product `t i * t (i+1)` increase. So a partial assignment `lo ≤ t ≤ hi`
(unassigned entries: `lo = 0`, `hi = a`) settles index `i` as soon as
`a i * a (i+1) + min (hi i + hi (i+1) + hi (i+3)) (hi (i+2) + hi (i+4)) ≤ 20 + lo i * lo (i+1)`.
The search assigns `t 0, …, t 4` in order and stops at the first settled node;
over all 14950 vectors `a` it visits about 31000 nodes.
-/

namespace OMA.Erdos23N5Cut

/-- The test for one index, with the roles rotated so the index comes first. -/
def c1 (ai aj li lj hi hj hk hl hm : ℕ) : Bool :=
  decide (ai * aj + min (hi + hj + hl) (hk + hm) ≤ 20 + li * lj)

/-- Some index is settled by the bounds `lo ≤ t ≤ hi`. -/
def P (a0 a1 a2 a3 a4 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : ℕ) : Bool :=
  c1 a0 a1 l0 l1 h0 h1 h2 h3 h4 || c1 a1 a2 l1 l2 h1 h2 h3 h4 h0 ||
  c1 a2 a3 l2 l3 h2 h3 h4 h0 h1 || c1 a3 a4 l3 l4 h3 h4 h0 h1 h2 ||
  c1 a4 a0 l4 l0 h4 h0 h1 h2 h3

def L4 (a0 a1 a2 a3 a4 t0 t1 t2 t3 : ℕ) : Bool :=
  P a0 a1 a2 a3 a4 t0 t1 t2 t3 0 t0 t1 t2 t3 a4 ||
  (List.range (a4 + 1)).all fun t4 => P a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 t0 t1 t2 t3 t4

def L3 (a0 a1 a2 a3 a4 t0 t1 t2 : ℕ) : Bool :=
  P a0 a1 a2 a3 a4 t0 t1 t2 0 0 t0 t1 t2 a3 a4 ||
  (List.range (a3 + 1)).all fun t3 => L4 a0 a1 a2 a3 a4 t0 t1 t2 t3

def L2 (a0 a1 a2 a3 a4 t0 t1 : ℕ) : Bool :=
  P a0 a1 a2 a3 a4 t0 t1 0 0 0 t0 t1 a2 a3 a4 ||
  (List.range (a2 + 1)).all fun t2 => L3 a0 a1 a2 a3 a4 t0 t1 t2

def L1 (a0 a1 a2 a3 a4 t0 : ℕ) : Bool :=
  P a0 a1 a2 a3 a4 t0 0 0 0 0 t0 a1 a2 a3 a4 ||
  (List.range (a1 + 1)).all fun t1 => L2 a0 a1 a2 a3 a4 t0 t1

def L0 (a0 a1 a2 a3 a4 : ℕ) : Bool :=
  P a0 a1 a2 a3 a4 0 0 0 0 0 a0 a1 a2 a3 a4 ||
  (List.range (a0 + 1)).all fun t0 => L1 a0 a1 a2 a3 a4 t0

/-- All class-size vectors with sum 22. -/
def allA : Bool :=
  (List.range 23).all fun a0 => (List.range (23 - a0)).all fun a1 =>
    (List.range (23 - a0 - a1)).all fun a2 => (List.range (23 - a0 - a1 - a2)).all fun a3 =>
      L0 a0 a1 a2 a3 (22 - a0 - a1 - a2 - a3)

theorem allA_true : allA = true := by decide +kernel

lemma c1_mono {ai aj li lj hi hj hk hl hm ti tj tk tl tm : ℕ}
    (h : c1 ai aj li lj hi hj hk hl hm = true)
    (hi' : ti ≤ hi) (hj' : tj ≤ hj) (hk' : tk ≤ hk) (hl' : tl ≤ hl) (hm' : tm ≤ hm)
    (li' : li ≤ ti) (lj' : lj ≤ tj) :
    c1 ai aj ti tj ti tj tk tl tm = true := by
  unfold c1 at *
  rw [decide_eq_true_iff] at *
  have e1 : min (ti + tj + tl) (tk + tm) ≤ min (hi + hj + hl) (hk + hm) :=
    min_le_min (by omega) (by omega)
  have e2 : li * lj ≤ ti * tj := Nat.mul_le_mul li' lj'
  omega

lemma P_mono {a0 a1 a2 a3 a4 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 t0 t1 t2 t3 t4 : ℕ}
    (h : P a0 a1 a2 a3 a4 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 = true)
    (u0 : t0 ≤ h0) (u1 : t1 ≤ h1) (u2 : t2 ≤ h2) (u3 : t3 ≤ h3) (u4 : t4 ≤ h4)
    (v0 : l0 ≤ t0) (v1 : l1 ≤ t1) (v2 : l2 ≤ t2) (v3 : l3 ≤ t3) (v4 : l4 ≤ t4) :
    P a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 t0 t1 t2 t3 t4 = true := by
  unfold P at *
  simp only [Bool.or_eq_true] at *
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (c1_mono h u0 u1 u2 u3 u4 v0 v1))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (c1_mono h u1 u2 u3 u4 u0 v1 v2))))
  · exact Or.inl (Or.inl (Or.inr (c1_mono h u2 u3 u4 u0 u1 v2 v3)))
  · exact Or.inl (Or.inr (c1_mono h u3 u4 u0 u1 u2 v3 v4))
  · exact Or.inr (c1_mono h u4 u0 u1 u2 u3 v4 v0)

lemma L4_sound {a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 : ℕ} (h : L4 a0 a1 a2 a3 a4 t0 t1 t2 t3 = true)
    (b4 : t4 ≤ a4) : P a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 t0 t1 t2 t3 t4 = true := by
  unfold L4 at h
  simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range] at h
  rcases h with h | h
  · exact P_mono h le_rfl le_rfl le_rfl le_rfl b4 le_rfl le_rfl le_rfl le_rfl (Nat.zero_le _)
  · exact h t4 (by omega)

lemma L3_sound {a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 : ℕ} (h : L3 a0 a1 a2 a3 a4 t0 t1 t2 = true)
    (b3 : t3 ≤ a3) (b4 : t4 ≤ a4) :
    P a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 t0 t1 t2 t3 t4 = true := by
  unfold L3 at h
  simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range] at h
  rcases h with h | h
  · exact P_mono h le_rfl le_rfl le_rfl b3 b4 le_rfl le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le _)
  · exact L4_sound (h t3 (by omega)) b4

lemma L2_sound {a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 : ℕ} (h : L2 a0 a1 a2 a3 a4 t0 t1 = true)
    (b2 : t2 ≤ a2) (b3 : t3 ≤ a3) (b4 : t4 ≤ a4) :
    P a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 t0 t1 t2 t3 t4 = true := by
  unfold L2 at h
  simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range] at h
  rcases h with h | h
  · exact P_mono h le_rfl le_rfl b2 b3 b4 le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _)
  · exact L3_sound (h t2 (by omega)) b3 b4

lemma L1_sound {a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 : ℕ} (h : L1 a0 a1 a2 a3 a4 t0 = true)
    (b1 : t1 ≤ a1) (b2 : t2 ≤ a2) (b3 : t3 ≤ a3) (b4 : t4 ≤ a4) :
    P a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 t0 t1 t2 t3 t4 = true := by
  unfold L1 at h
  simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range] at h
  rcases h with h | h
  · exact P_mono h le_rfl b1 b2 b3 b4 le_rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _)
  · exact L2_sound (h t1 (by omega)) b2 b3 b4

lemma L0_sound {a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 : ℕ} (h : L0 a0 a1 a2 a3 a4 = true)
    (b0 : t0 ≤ a0) (b1 : t1 ≤ a1) (b2 : t2 ≤ a2) (b3 : t3 ≤ a3) (b4 : t4 ≤ a4) :
    P a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 t0 t1 t2 t3 t4 = true := by
  unfold L0 at h
  simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range] at h
  rcases h with h | h
  · exact P_mono h b0 b1 b2 b3 b4 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _)
  · exact L1_sound (h t0 (by omega)) b1 b2 b3 b4

lemma L0_of_sum {a0 a1 a2 a3 a4 : ℕ} (hs : a0 + a1 + a2 + a3 + a4 = 22) :
    L0 a0 a1 a2 a3 a4 = true := by
  have h := allA_true
  unfold allA at h
  simp only [List.all_eq_true, List.mem_range] at h
  have e : a4 = 22 - a0 - a1 - a2 - a3 := by omega
  subst e
  exact h a0 (by omega) a1 (by omega) a2 (by omega) a3 (by omega)

end OMA.Erdos23N5Cut

open OMA.Erdos23N5Cut in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H1_R1.H1 := by
  intro a t hs hle
  rw [Fin.sum_univ_five] at hs
  have hP := L0_sound (L0_of_sum hs) (hle 0) (hle 1) (hle 2) (hle 3) (hle 4)
  unfold P c1 at hP
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hP
  rcases hP with (((h | h) | h) | h) | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩
