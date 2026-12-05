import OMAStatements.S_mo_139042

noncomputable section

open scoped Manifold Filter Topology ContDiff
open Set Finset Geometry

local instance : DecidableEq ℝ := Classical.decEq ℝ

instance : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩

namespace Kink

def v0 : ℝ := -1
def v1 : ℝ := -(1 / 2)
def v2 : ℝ := 0
def v3 : ℝ := 1

def e01 : Finset ℝ := {v0, v1}
def e12 : Finset ℝ := {v1, v2}
def e23 : Finset ℝ := {v2, v3}

def faceSetK : Set (Finset ℝ) :=
  {s | s = {v0} ∨ s = {v1} ∨ s = {v2} ∨ s = {v3} ∨ s = e01 ∨ s = e12 ∨ s = e23}

def faceSetL : Set (Finset ℝ) :=
  {s | s = {v0} ∨ s = {v1} ∨ s = e01}

lemma le01 : v0 ≤ v1 := by unfold v0 v1; norm_num
lemma le12 : v1 ≤ v2 := by unfold v1 v2; norm_num
lemma le23 : v2 ≤ v3 := by unfold v2 v3; norm_num
lemma lt01 : v0 < v1 := by unfold v0 v1; norm_num
lemma lt12 : v1 < v2 := by unfold v1 v2; norm_num
lemma lt23 : v2 < v3 := by unfold v2 v3; norm_num
lemma lt02 : v0 < v2 := lt_trans lt01 lt12
lemma lt13 : v1 < v3 := lt_trans lt12 lt23
lemma v0_ne_v1 : v0 ≠ v1 := lt01.ne
lemma v1_ne_v2 : v1 ≠ v2 := lt12.ne
lemma v2_ne_v3 : v2 ≠ v3 := lt23.ne
lemma v1_nonpos : v1 ≤ 0 := by unfold v1; norm_num
lemma v0_nonpos : v0 ≤ 0 := by unfold v0; norm_num
lemma v3_nonneg : 0 ≤ v3 := by unfold v3; norm_num

lemma not_mem_left {a b c : ℝ} (h : a < b) : a ∉ Icc b c := by
  intro hmem
  exact not_le_of_gt h hmem.1

lemma not_mem_right {a b c : ℝ} (h : c < a) : a ∉ Icc b c := by
  intro hmem
  exact not_le_of_gt h hmem.2

lemma faceSetL_subset : faceSetL ⊆ faceSetK := by
  intro s hs
  rcases hs with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

lemma eq_of_subset_singleton {a : ℝ} {t : Finset ℝ}
    (ht : t ⊆ {a}) (hn : t.Nonempty) : t = {a} := by
  apply Finset.Subset.antisymm
  · intro x hx
    simpa using ht hx
  · intro x hx
    have hxa : x = a := by simpa using hx
    obtain ⟨y, hy⟩ := hn
    have hya : y = a := by simpa using ht hy
    rw [hxa, ← hya]
    exact hy

lemma pair_trichotomy {a b : ℝ} (hab : a ≠ b) {t : Finset ℝ}
    (ht : t ⊆ {a, b}) (hn : t.Nonempty) :
    t = {a} ∨ t = {b} ∨ t = {a, b} := by
  by_cases ha : a ∈ t <;> by_cases hb : b ∈ t
  · right; right
    apply Finset.Subset.antisymm ht
    intro x hx
    have hx' : x = a ∨ x = b := by simpa using hx
    rcases hx' with hxa | hxb
    · rw [hxa]; exact ha
    · rw [hxb]; exact hb
  · left
    apply Finset.Subset.antisymm
    · intro x hx
      have hx' : x = a ∨ x = b := by simpa using ht hx
      rcases hx' with hxa | hxb
      · rw [hxa]; exact Finset.mem_singleton_self a
      · exact (hb (hxb ▸ hx)).elim
    · intro x hx
      have hxa : x = a := by simpa using hx
      rw [hxa]
      exact ha
  · right; left
    apply Finset.Subset.antisymm
    · intro x hx
      have hx' : x = a ∨ x = b := by simpa using ht hx
      rcases hx' with hxa | hxb
      · exact (ha (hxa ▸ hx)).elim
      · rw [hxb]; exact Finset.mem_singleton_self b
    · intro x hx
      have hxb : x = b := by simpa using hx
      rw [hxb]
      exact hb
  · obtain ⟨y, hy⟩ := hn
    have hy' : y = a ∨ y = b := by simpa using ht hy
    rcases hy' with hya | hyb
    · exact (ha (hya ▸ hy)).elim
    · exact (hb (hyb ▸ hy)).elim

lemma isRelLower_K : IsRelLowerSet faceSetK Finset.Nonempty := by
  intro s hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by simp, ?_⟩
    intro t ht htn
    exact Or.inl (eq_of_subset_singleton (by simpa using ht) htn)
  · refine ⟨by simp, ?_⟩
    intro t ht htn
    exact Or.inr (Or.inl (eq_of_subset_singleton (by simpa using ht) htn))
  · refine ⟨by simp, ?_⟩
    intro t ht htn
    exact Or.inr (Or.inr (Or.inl (eq_of_subset_singleton (by simpa using ht) htn)))
  · refine ⟨by simp, ?_⟩
    intro t ht htn
    exact Or.inr (Or.inr (Or.inr (Or.inl (eq_of_subset_singleton (by simpa using ht) htn))))
  · refine ⟨by simp [e01], ?_⟩
    intro t ht htn
    have ht' : t ⊆ {v0, v1} := by simpa [e01] using ht
    rcases pair_trichotomy v0_ne_v1 ht' htn with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [e01, h])))))
  · refine ⟨by simp [e12], ?_⟩
    intro t ht htn
    have ht' : t ⊆ {v1, v2} := by simpa [e12] using ht
    rcases pair_trichotomy v1_ne_v2 ht' htn with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [e12, h]))))))
  · refine ⟨by simp [e23], ?_⟩
    intro t ht htn
    have ht' : t ⊆ {v2, v3} := by simpa [e23] using ht
    rcases pair_trichotomy v2_ne_v3 ht' htn with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

lemma isRelLower_L : IsRelLowerSet faceSetL Finset.Nonempty := by
  intro s hs
  rcases hs with rfl | rfl | rfl
  · refine ⟨by simp, ?_⟩
    intro t ht htn
    exact Or.inl (eq_of_subset_singleton (by simpa using ht) htn)
  · refine ⟨by simp, ?_⟩
    intro t ht htn
    exact Or.inr (Or.inl (eq_of_subset_singleton (by simpa using ht) htn))
  · refine ⟨by simp [e01], ?_⟩
    intro t ht htn
    have ht' : t ⊆ {v0, v1} := by simpa [e01] using ht
    rcases pair_trichotomy v0_ne_v1 ht' htn with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by simp [e01, h]))

lemma inter_ss {a b : ℝ} :
    convexHull ℝ ({a} : Set ℝ) ∩ convexHull ℝ ({b} : Set ℝ) ⊆
      convexHull ℝ (({a} ∩ {b} : Finset ℝ) : Set ℝ) := by
  simp only [convexHull_singleton]
  by_cases h : a = b
  · subst h
    simp
  · have hinter : ({a} ∩ {b} : Finset ℝ) = ∅ := by
      ext x
      simp
      rintro rfl rfl
      exact h rfl
    rw [hinter, coe_empty, convexHull_empty]
    intro x hx
    simp at hx
    exact h (hx.1.symm.trans hx.2)

lemma inter_left_finset {b c : ℝ} : ({b} ∩ {b, c} : Finset ℝ) = {b} := by
  apply Finset.Subset.antisymm
  · intro x hx
    exact (Finset.mem_inter.mp hx).1
  · intro x hx
    exact Finset.mem_inter.mpr
      ⟨hx, Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hx))⟩

lemma inter_right_finset {b c : ℝ} : ({c} ∩ {b, c} : Finset ℝ) = {c} := by
  apply Finset.Subset.antisymm
  · intro x hx
    exact (Finset.mem_inter.mp hx).1
  · intro x hx
    exact Finset.mem_inter.mpr ⟨hx,
      Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Finset.mem_singleton.mp hx)))⟩

lemma inter_out_finset {a b c : ℝ} (hbc : b ≤ c) (ha : a ∉ Icc b c) :
    ({a} ∩ {b, c} : Finset ℝ) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨hxa, hxbc⟩
  have hxa' : x = a := Finset.mem_singleton.mp hxa
  rcases Finset.mem_insert.mp hxbc with hxb | hxc
  · apply ha
    rw [← hxa', hxb]
    exact left_mem_Icc.mpr hbc
  · apply ha
    rw [← hxa', Finset.mem_singleton.mp hxc]
    exact right_mem_Icc.mpr hbc

lemma inter_se_left {b c : ℝ} (hbc : b ≤ c) :
    convexHull ℝ ({b} : Set ℝ) ∩ convexHull ℝ (({b, c} : Finset ℝ) : Set ℝ) ⊆
      convexHull ℝ (({b} ∩ {b, c} : Finset ℝ) : Set ℝ) := by
  rw [convexHull_singleton, coe_pair, convexHull_pair, segment_eq_Icc hbc,
    inter_left_finset, coe_singleton, convexHull_singleton]
  intro x hx
  simpa using hx.1

lemma inter_se_right {b c : ℝ} (hbc : b ≤ c) :
    convexHull ℝ ({c} : Set ℝ) ∩ convexHull ℝ (({b, c} : Finset ℝ) : Set ℝ) ⊆
      convexHull ℝ (({c} ∩ {b, c} : Finset ℝ) : Set ℝ) := by
  rw [convexHull_singleton, coe_pair, convexHull_pair, segment_eq_Icc hbc,
    inter_right_finset, coe_singleton, convexHull_singleton]
  intro x hx
  simpa using hx.1

lemma inter_se_out {a b c : ℝ} (hbc : b ≤ c) (ha : a ∉ Icc b c) :
    convexHull ℝ ({a} : Set ℝ) ∩ convexHull ℝ (({b, c} : Finset ℝ) : Set ℝ) ⊆
      convexHull ℝ (({a} ∩ {b, c} : Finset ℝ) : Set ℝ) := by
  rw [convexHull_singleton, coe_pair, convexHull_pair, segment_eq_Icc hbc,
    inter_out_finset hbc ha, coe_empty, convexHull_empty]
  intro x hx
  have hxa : x = a := by simpa using hx.1
  exact (ha (by simpa [hxa] using hx.2)).elim

lemma inter_es_left {b c : ℝ} (hbc : b ≤ c) :
    convexHull ℝ (({b, c} : Finset ℝ) : Set ℝ) ∩ convexHull ℝ ({b} : Set ℝ) ⊆
      convexHull ℝ (({b, c} ∩ {b} : Finset ℝ) : Set ℝ) := by
  rw [Set.inter_comm, Finset.inter_comm]
  simpa [coe_singleton, e01, e12, e23] using inter_se_left hbc

lemma inter_es_right {b c : ℝ} (hbc : b ≤ c) :
    convexHull ℝ (({b, c} : Finset ℝ) : Set ℝ) ∩ convexHull ℝ ({c} : Set ℝ) ⊆
      convexHull ℝ (({b, c} ∩ {c} : Finset ℝ) : Set ℝ) := by
  rw [Set.inter_comm, Finset.inter_comm]
  simpa [coe_singleton, e01, e12, e23] using inter_se_right hbc

lemma inter_es_out {a b c : ℝ} (hbc : b ≤ c) (ha : a ∉ Icc b c) :
    convexHull ℝ (({b, c} : Finset ℝ) : Set ℝ) ∩ convexHull ℝ ({a} : Set ℝ) ⊆
      convexHull ℝ (({b, c} ∩ {a} : Finset ℝ) : Set ℝ) := by
  rw [Set.inter_comm, Finset.inter_comm]
  simpa [coe_singleton, e01, e12, e23] using inter_se_out hbc ha

lemma inter_ee {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hsub : Icc a b ∩ Icc c d ⊆ convexHull ℝ (({a, b} ∩ {c, d} : Finset ℝ) : Set ℝ)) :
    convexHull ℝ (({a, b} : Finset ℝ) : Set ℝ) ∩ convexHull ℝ (({c, d} : Finset ℝ) : Set ℝ) ⊆
      convexHull ℝ (({a, b} ∩ {c, d} : Finset ℝ) : Set ℝ) := by
  rw [coe_pair, coe_pair, convexHull_pair, convexHull_pair, segment_eq_Icc hab, segment_eq_Icc hcd]
  exact hsub

lemma sub_same {a b : ℝ} (hab : a ≤ b) :
    Icc a b ∩ Icc a b ⊆ convexHull ℝ (({a, b} ∩ {a, b} : Finset ℝ) : Set ℝ) := by
  intro x hx
  rw [Set.inter_self] at hx
  rwa [Finset.inter_self, coe_pair, convexHull_pair, segment_eq_Icc hab]

lemma sub_adj {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Icc a b ∩ Icc b c ⊆ convexHull ℝ (({a, b} ∩ {b, c} : Finset ℝ) : Set ℝ) := by
  intro x hx
  have hI : x ∈ ({b} : Set ℝ) := by
    have hinter := Icc_inter_Icc_eq_singleton hab hbc
    have : x ∈ Icc a b ∩ Icc b c := hx
    simpa [hinter] using this
  have hfin : ({a, b} ∩ {b, c} : Finset ℝ) = {b} := by
    apply Finset.Subset.antisymm
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hy1, hy2⟩
      rcases Finset.mem_insert.mp hy1 with hya | hyb
      · rcases Finset.mem_insert.mp hy2 with hyb' | hyc
        · exact Finset.mem_singleton.mpr hyb'
        · have hac : a = c := hya.symm.trans (Finset.mem_singleton.mp hyc)
          have hab' : a = b := le_antisymm hab (hbc.trans_eq hac.symm)
          exact Finset.mem_singleton.mpr (hya.trans hab')
      · exact hyb
    · intro y hy
      have hyb : y = b := Finset.mem_singleton.mp hy
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hyb))
      · exact Finset.mem_insert.mpr (Or.inl hyb)
  rw [hfin, coe_singleton, convexHull_singleton]
  simpa using hI

lemma sub_adj_swap {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Icc b c ∩ Icc a b ⊆ convexHull ℝ (({b, c} ∩ {a, b} : Finset ℝ) : Set ℝ) := by
  rw [Set.inter_comm, Finset.inter_comm]
  exact sub_adj hab hbc

lemma sub_gap {a b c d : ℝ} (hbc : b < c) :
    Icc a b ∩ Icc c d ⊆ convexHull ℝ (({a, b} ∩ {c, d} : Finset ℝ) : Set ℝ) := by
  intro x hx
  exact (not_le_of_gt hbc (hx.2.1.trans hx.1.2)).elim

lemma sub_gap_swap {a b c d : ℝ} (hbc : b < c) :
    Icc c d ∩ Icc a b ⊆ convexHull ℝ (({c, d} ∩ {a, b} : Finset ℝ) : Set ℝ) := by
  intro x hx
  exact (not_le_of_gt hbc (hx.1.1.trans hx.2.2)).elim

lemma inter_subset_faces {s t : Finset ℝ} (hs : s ∈ faceSetK) (ht : t ∈ faceSetK) :
    convexHull ℝ (s : Set ℝ) ∩ convexHull ℝ (t : Set ℝ) ⊆
      convexHull ℝ ((s ∩ t : Finset ℝ) : Set ℝ) := by
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [coe_singleton] using inter_ss (a := v0) (b := v0)
    · simpa [coe_singleton] using inter_ss (a := v0) (b := v1)
    · simpa [coe_singleton] using inter_ss (a := v0) (b := v2)
    · simpa [coe_singleton] using inter_ss (a := v0) (b := v3)
    · simpa [coe_singleton, e01, e12, e23] using inter_se_left le01
    · simpa [coe_singleton, e01, e12, e23] using inter_se_out le12 (not_mem_left (a := v0) (b := v1) (c := v2) lt01)
    · simpa [coe_singleton, e01, e12, e23] using inter_se_out le23 (not_mem_left (a := v0) (b := v2) (c := v3) lt02)
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [coe_singleton] using inter_ss (a := v1) (b := v0)
    · simpa [coe_singleton] using inter_ss (a := v1) (b := v1)
    · simpa [coe_singleton] using inter_ss (a := v1) (b := v2)
    · simpa [coe_singleton] using inter_ss (a := v1) (b := v3)
    · simpa [coe_singleton, e01, e12, e23] using inter_se_right le01
    · simpa [coe_singleton, e01, e12, e23] using inter_se_left le12
    · simpa [coe_singleton, e01, e12, e23] using inter_se_out le23 (not_mem_left (a := v1) (b := v2) (c := v3) lt12)
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [coe_singleton] using inter_ss (a := v2) (b := v0)
    · simpa [coe_singleton] using inter_ss (a := v2) (b := v1)
    · simpa [coe_singleton] using inter_ss (a := v2) (b := v2)
    · simpa [coe_singleton] using inter_ss (a := v2) (b := v3)
    · simpa [coe_singleton, e01, e12, e23] using inter_se_out le01 (not_mem_right (a := v2) (b := v0) (c := v1) lt12)
    · simpa [coe_singleton, e01, e12, e23] using inter_se_right le12
    · simpa [coe_singleton, e01, e12, e23] using inter_se_left le23
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [coe_singleton] using inter_ss (a := v3) (b := v0)
    · simpa [coe_singleton] using inter_ss (a := v3) (b := v1)
    · simpa [coe_singleton] using inter_ss (a := v3) (b := v2)
    · simpa [coe_singleton] using inter_ss (a := v3) (b := v3)
    · simpa [coe_singleton, e01, e12, e23] using inter_se_out le01 (not_mem_right (a := v3) (b := v0) (c := v1) lt13)
    · simpa [coe_singleton, e01, e12, e23] using inter_se_out le12 (not_mem_right (a := v3) (b := v1) (c := v2) lt23)
    · simpa [coe_singleton, e01, e12, e23] using inter_se_right le23
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [coe_singleton, e01, e12, e23] using inter_es_left le01
    · simpa [coe_singleton, e01, e12, e23] using inter_es_right le01
    · simpa [coe_singleton, e01, e12, e23] using inter_es_out le01 (not_mem_right (a := v2) (b := v0) (c := v1) lt12)
    · simpa [coe_singleton, e01, e12, e23] using inter_es_out le01 (not_mem_right (a := v3) (b := v0) (c := v1) lt13)
    · simpa [e01, e12, e23] using inter_ee le01 le01 (sub_same le01)
    · simpa [e01, e12, e23] using inter_ee le01 le12 (sub_adj le01 le12)
    · simpa [e01, e12, e23] using inter_ee le01 le23 (sub_gap (a := v0) (b := v1) (c := v2) (d := v3) lt12)
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [coe_singleton, e01, e12, e23] using inter_es_out le12 (not_mem_left (a := v0) (b := v1) (c := v2) lt01)
    · simpa [coe_singleton, e01, e12, e23] using inter_es_left le12
    · simpa [coe_singleton, e01, e12, e23] using inter_es_right le12
    · simpa [coe_singleton, e01, e12, e23] using inter_es_out le12 (not_mem_right (a := v3) (b := v1) (c := v2) lt23)
    · simpa [e01, e12, e23] using inter_ee le12 le01 (sub_adj_swap le01 le12)
    · simpa [e01, e12, e23] using inter_ee le12 le12 (sub_same le12)
    · simpa [e01, e12, e23] using inter_ee le12 le23 (sub_adj le12 le23)
  · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [coe_singleton, e01, e12, e23] using inter_es_out le23 (not_mem_left (a := v0) (b := v2) (c := v3) lt02)
    · simpa [coe_singleton, e01, e12, e23] using inter_es_out le23 (not_mem_left (a := v1) (b := v2) (c := v3) lt12)
    · simpa [coe_singleton, e01, e12, e23] using inter_es_left le23
    · simpa [coe_singleton, e01, e12, e23] using inter_es_right le23
    · simpa [e01, e12, e23] using inter_ee le23 le01 (sub_gap_swap (a := v0) (b := v1) (c := v2) (d := v3) lt12)
    · simpa [e01, e12, e23] using inter_ee le23 le12 (sub_adj_swap le12 le23)
    · simpa [e01, e12, e23] using inter_ee le23 le23 (sub_same le23)

lemma affineIndependent_singleton (a : ℝ) :
    AffineIndependent ℝ ((↑) : ({a} : Finset ℝ) → ℝ) := by
  haveI : Subsingleton (↥({a} : Finset ℝ)) :=
    ⟨fun x y => Subtype.ext (by
      have hx : (x : ℝ) = a := Finset.mem_singleton.mp x.2
      have hy : (y : ℝ) = a := Finset.mem_singleton.mp y.2
      rw [hx, hy])⟩
  exact affineIndependent_of_subsingleton ℝ _

lemma affineIndependent_pair {a b : ℝ} (h : a ≠ b) :
    AffineIndependent ℝ ((↑) : ({a, b} : Finset ℝ) → ℝ) := by
  let e : Fin 2 ≃ ({a, b} : Finset ℝ) :=
    { toFun := fun i => if i = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
      invFun := fun x => if (x : ℝ) = a then 0 else 1
      left_inv := by
        intro i
        fin_cases i
        · simp
        · simp [h.symm]
      right_inv := by
        intro x
        apply Subtype.ext
        rcases Finset.mem_insert.mp x.2 with hx | hx
        · simp [hx]
        · have hxb : (x : ℝ) = b := Finset.mem_singleton.mp hx
          simp [hxb, h.symm] }
  have hpair : AffineIndependent ℝ ![a, b] := affineIndependent_of_ne (k := ℝ) h
  have hcomp : (Subtype.val ∘ e) = ![a, b] := by
    ext i
    fin_cases i <;> simp [e]
  have : AffineIndependent ℝ (Subtype.val ∘ e) := by
    rw [hcomp]
    exact hpair
  exact (affineIndependent_equiv (k := ℝ) e).mp this

def K : SimplicialComplex ℝ ℝ where
  faces := faceSetK
  indep := by
    intro s hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact affineIndependent_singleton v0
    · exact affineIndependent_singleton v1
    · exact affineIndependent_singleton v2
    · exact affineIndependent_singleton v3
    · simpa [e01] using affineIndependent_pair v0_ne_v1
    · simpa [e12] using affineIndependent_pair v1_ne_v2
    · simpa [e23] using affineIndependent_pair v2_ne_v3
  isRelLowerSet_faces := isRelLower_K
  inter_subset_convexHull := by
    intro s t hs ht
    simpa using inter_subset_faces hs ht

def L : SimplicialComplex ℝ ℝ where
  faces := faceSetL
  indep := by
    intro s hs
    exact K.indep (faceSetL_subset hs)
  isRelLowerSet_faces := isRelLower_L
  inter_subset_convexHull := by
    intro s t hs ht
    simpa [Finset.coe_inter] using
      inter_subset_faces (faceSetL_subset hs) (faceSetL_subset ht)

lemma L_le_K : L ≤ K := faceSetL_subset

lemma K_faces_finite : K.faces.Finite := by
  let S : Finset (Finset ℝ) := {{v0}, {v1}, {v2}, {v3}, e01, e12, e23}
  have hsub : faceSetK ⊆ (S : Set (Finset ℝ)) := by
    intro s hs
    rw [Finset.mem_coe]
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
  exact (Finset.finite_toSet S).subset hsub

lemma hull_e01 : convexHull ℝ (e01 : Set ℝ) = Icc v0 v1 := by
  simp only [e01, coe_pair, convexHull_pair, segment_eq_Icc le01]

lemma hull_e12 : convexHull ℝ (e12 : Set ℝ) = Icc v1 v2 := by
  simp only [e12, coe_pair, convexHull_pair, segment_eq_Icc le12]

lemma hull_e23 : convexHull ℝ (e23 : Set ℝ) = Icc v2 v3 := by
  simp only [e23, coe_pair, convexHull_pair, segment_eq_Icc le23]

lemma hull_subset_Icc {s : Finset ℝ} (hs : s ∈ K.faces) :
    convexHull ℝ (s : Set ℝ) ⊆ Icc (-1) 1 := by
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [coe_singleton, convexHull_singleton]
    intro x hx
    have : x = v0 := by simpa using hx
    rw [this]
    unfold v0
    norm_num
  · rw [coe_singleton, convexHull_singleton]
    intro x hx
    have : x = v1 := by simpa using hx
    rw [this]
    unfold v1
    norm_num
  · rw [coe_singleton, convexHull_singleton]
    intro x hx
    have : x = v2 := by simpa using hx
    rw [this]
    unfold v2
    norm_num
  · rw [coe_singleton, convexHull_singleton]
    intro x hx
    have : x = v3 := by simpa using hx
    rw [this]
    unfold v3
    norm_num
  · rw [hull_e01]
    intro x hx
    constructor
    · simpa [v0] using hx.1
    · have h2 : x ≤ v3 := le_trans hx.2 (le_trans le12 le23)
      simpa [v3] using h2
  · rw [hull_e12]
    intro x hx
    constructor
    · have h1 : v0 ≤ x := le_trans le01 hx.1
      simpa [v0] using h1
    · have h2 : x ≤ v3 := le_trans hx.2 le23
      simpa [v3] using h2
  · rw [hull_e23]
    intro x hx
    constructor
    · have h1 : v0 ≤ x := le_trans (le_trans le01 le12) hx.1
      simpa [v0] using h1
    · simpa [v3] using hx.2

lemma K_space_eq : K.space = Set.Icc (-1) 1 := by
  ext x
  constructor
  · intro hx
    rw [SimplicialComplex.mem_space_iff] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    exact hull_subset_Icc hs hxs
  · intro hx
    rw [SimplicialComplex.mem_space_iff]
    by_cases h1 : x ≤ v1
    · refine ⟨e01, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
      rw [hull_e01]
      exact ⟨by simpa [v0] using hx.1, h1⟩
    · by_cases h2 : x ≤ v2
      · refine ⟨e12, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ?_⟩
        rw [hull_e12]
        exact ⟨le_of_not_ge h1, h2⟩
      · refine ⟨e23, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), ?_⟩
        rw [hull_e23]
        exact ⟨le_of_not_ge h2, by simpa [v3] using hx.2⟩

lemma L_space_eq : L.space = Set.Icc (-1) (-(1 / 2)) := by
  ext x
  constructor
  · intro hx
    rw [SimplicialComplex.mem_space_iff] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    rcases hs with rfl | rfl | rfl
    · rw [coe_singleton, convexHull_singleton] at hxs
      have : x = v0 := by simpa using hxs
      rw [this]
      norm_num [v0]
    · rw [coe_singleton, convexHull_singleton] at hxs
      have : x = v1 := by simpa using hxs
      rw [this]
      norm_num [v1]
    · rw [hull_e01] at hxs
      constructor
      · simpa [v0] using hxs.1
      · simpa [v1] using hxs.2
  · intro hx
    rw [SimplicialComplex.mem_space_iff]
    refine ⟨e01, Or.inr (Or.inr rfl), ?_⟩
    rw [hull_e01]
    exact ⟨by simpa [v0] using hx.1, by simpa [v1] using hx.2⟩

def τ : ↥K.space ≃ₜ ↥(Set.Icc (-1 : ℝ) 1) := Homeomorph.setCongr K_space_eq

lemma coe_tau (x : ↥K.space) : ((τ x : Icc (-1 : ℝ) 1) : ℝ) = x := by
  cases x
  rfl

lemma proj_le : (-1 : ℝ) ≤ 1 := (Fact.out : (-1 : ℝ) < 1).le

abbrev Euc1 := EuclideanSpace ℝ (Fin 1)

def fAbs (z : Icc (-1 : ℝ) 1) : Euc1 :=
  EuclideanSpace.single (0 : Fin 1) |(z : ℝ)|

lemma contDiff_coord (ℓ : ℝ → ℝ) (hℓ : ContDiff ℝ ∞ ℓ) :
    ContDiff ℝ ∞ (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) (ℓ t)) :=
  (PiLp.contDiff_toLp (𝕜 := ℝ) (p := (2 : ENNReal))
      (E := fun _ : Fin 1 => ℝ) (n := ∞)).comp
    ((contDiff_single (F' := fun _ : Fin 1 => ℝ) ∞ (0 : Fin 1)).comp hℓ)

lemma smoothAlong_abs (ℓ : ℝ → ℝ) (hℓ : ContDiff ℝ ∞ ℓ) (s : Set ℝ)
    (heq : ∀ x ∈ s, |x| = ℓ x) :
    OMA.S_mo_139042.SmoothAlong (𝓘(ℝ, Euc1)) (K := K)
      (fun x => fAbs (τ x)) s := by
  refine ⟨fun t => EuclideanSpace.single (0 : Fin 1) (ℓ t), ?_, ?_⟩
  · rw [contMDiffOn_iff_contDiffOn]
    exact (contDiff_coord ℓ hℓ).contDiffOn
  · intro x hx hxK
    have hcoe : ((τ ⟨x, hxK⟩ : Icc (-1 : ℝ) 1) : ℝ) = x := coe_tau ⟨x, hxK⟩
    simp [fAbs, hcoe, heq x hx]

lemma smoothAlong_tau (s : Set ℝ) (hs : s ⊆ Icc (-1) 1) :
    OMA.S_mo_139042.SmoothAlong (𝓡∂ 1) (K := K) τ s := by
  refine ⟨Set.projIcc (-1) 1 proj_le, ?_, ?_⟩
  · exact (contMDiffOn_projIcc (n := ∞)).mono hs
  · intro x hx hxK
    have hproj := projIcc_of_mem (h := proj_le) (hs hx)
    rw [hproj]
    apply Subtype.ext
    exact (coe_tau ⟨x, hxK⟩).symm

lemma τ_smooth : OMA.S_mo_139042.SimplexwiseSmooth (𝓡∂ 1) K τ := by
  intro s hs
  exact smoothAlong_tau _ (hull_subset_Icc hs)

lemma f_piecewise :
    OMA.S_mo_139042.SimplexwiseSmooth (𝓘(ℝ, Euc1)) K (fun x => fAbs (τ x)) := by
  intro s hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine smoothAlong_abs (fun t => -t) contDiff_neg _ ?_
    intro x hx
    rw [coe_singleton, convexHull_singleton] at hx
    have hx' : x = v0 := by simpa using hx
    rw [hx']
    exact abs_of_nonpos v0_nonpos
  · refine smoothAlong_abs (fun t => -t) contDiff_neg _ ?_
    intro x hx
    rw [coe_singleton, convexHull_singleton] at hx
    have hx' : x = v1 := by simpa using hx
    rw [hx']
    exact abs_of_nonpos v1_nonpos
  · refine smoothAlong_abs (fun t => -t) contDiff_neg _ ?_
    intro x hx
    rw [coe_singleton, convexHull_singleton] at hx
    have hx' : x = v2 := by simpa using hx
    rw [hx']
    simp [v2]
  · refine smoothAlong_abs id contDiff_id _ ?_
    intro x hx
    rw [coe_singleton, convexHull_singleton] at hx
    have hx' : x = v3 := by simpa using hx
    rw [hx']
    exact abs_of_nonneg v3_nonneg
  · refine smoothAlong_abs (fun t => -t) contDiff_neg _ ?_
    intro x hx
    rw [hull_e01] at hx
    exact abs_of_nonpos (hx.2.trans v1_nonpos)
  · refine smoothAlong_abs (fun t => -t) contDiff_neg _ ?_
    intro x hx
    rw [hull_e12] at hx
    exact abs_of_nonpos (by simpa [v2] using hx.2)
  · refine smoothAlong_abs id contDiff_id _ ?_
    intro x hx
    rw [hull_e23] at hx
    exact abs_of_nonneg (by simpa [v2] using hx.1)

lemma contMDiff_neg_coord :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, Euc1) ∞
      (fun z : Icc (-1 : ℝ) 1 => EuclideanSpace.single (0 : Fin 1) (-(z : ℝ))) := by
  have hsub : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun z : Icc (-1 : ℝ) 1 => (z : ℝ)) :=
    contMDiff_subtypeVal_Icc (n := ∞)
  have hneg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => -t) :=
    (contMDiff_iff_contDiff).mpr contDiff_neg
  have hsingle : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Euc1) ∞
      (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t) :=
    (contMDiff_iff_contDiff).mpr (contDiff_coord id contDiff_id)
  exact hsingle.comp (hneg.comp hsub)

lemma f_smooth_on_L :
    ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, Euc1) ∞ fAbs
      (τ '' {x : ↥K.space | (x : ℝ) ∈ L.space}) := by
  have hagree :
      EqOn (fun z : Icc (-1 : ℝ) 1 => EuclideanSpace.single (0 : Fin 1) (-(z : ℝ))) fAbs
        (τ '' {x : ↥K.space | (x : ℝ) ∈ L.space}) := by
    intro z hz
    rcases hz with ⟨x, hx, rfl⟩
    have hxI : (x : ℝ) ∈ Set.Icc (-1) (-(1 / 2)) := by
      rw [← L_space_eq]
      exact hx
    have hx0 : (x : ℝ) ≤ 0 := hxI.2.trans (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    simp [fAbs, coe_tau x, abs_of_nonpos hx0]
  exact (contMDiff_neg_coord.contMDiffOn).congr (fun z hz => (hagree hz).symm)

def uPlus : Euc1 := EuclideanSpace.single (0 : Fin 1) 1
def uMinus : Euc1 := EuclideanSpace.single (0 : Fin 1) (-1)

lemma smul_single (c a : ℝ) :
    c • EuclideanSpace.single (0 : Fin 1) a = EuclideanSpace.single (0 : Fin 1) (c * a) := by
  ext i
  fin_cases i
  simp [EuclideanSpace.single, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul]

lemma norm_unit_gap : ‖uPlus - uMinus‖ = 2 := by
  have hsub : uPlus - uMinus = EuclideanSpace.single (0 : Fin 1) (2 : ℝ) := by
    ext i
    fin_cases i
    simp [uPlus, uMinus, EuclideanSpace.single, PiLp.single_eq_same]
    norm_num
  rw [hsub]
  have hn : ‖EuclideanSpace.single (0 : Fin 1) (2 : ℝ)‖ = ‖(2 : ℝ)‖ := by
    simp
  rw [hn]
  norm_num

def φ (g : Icc (-1 : ℝ) 1 → Euc1) : ℝ → Euc1 :=
  g ∘ Set.projIcc (-1) 1 proj_le

lemma φ_mem (g : Icc (-1 : ℝ) 1 → Euc1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    φ g t = g ⟨t, ht⟩ := by
  simp [φ, projIcc_of_mem (h := proj_le) ht]

lemma fAbs_val {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    fAbs ⟨t, ht⟩ = EuclideanSpace.single (0 : Fin 1) |t| := rfl

lemma no_lip (g : Icc (-1 : ℝ) 1 → Euc1)
    (hg : ContMDiff (𝓡∂ 1) 𝓘(ℝ, Euc1) ∞ g)
    (hlip : LipschitzWith (Real.toNNReal (1 / 2)) (fun z => g z - fAbs z)) : False := by
  have hOn : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, Euc1) ∞ (φ g) (Icc (-1) 1) := by
    simpa [φ, proj_le] using
      (contMDiffOn_comp_projIcc_iff (f := g) (x := -1) (y := 1) (n := ∞)).mpr hg
  have hCd : ContDiffOn ℝ ∞ (φ g) (Icc (-1) 1) :=
    (contMDiffOn_iff_contDiffOn).mp hOn
  have hnhds : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := by
    rw [← mem_interior_iff_mem_nhds, interior_Icc]
    norm_num
  have hAt : ContDiffAt ℝ ∞ (φ g) 0 := hCd.contDiffAt hnhds
  have hdiff : DifferentiableAt ℝ (φ g) 0 :=
    hAt.differentiableAt (WithTop.coe_injective.ne ENat.top_ne_zero)
  have hderiv : HasDerivAt (φ g) (deriv (φ g) 0) 0 := hdiff.hasDerivAt
  rcases hasDerivAt_iff_tendsto_slope_left_right.mp hderiv with ⟨hleft, hright⟩
  have hK : (Real.toNNReal (1 / 2 : ℝ) : ℝ) = 1 / 2 :=
    Real.coe_toNNReal (1 / 2) (by norm_num)
  have hzero : (0 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hf0 : fAbs ⟨0, hzero⟩ = 0 := by
    simp [fAbs]
  have hclose_right : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖slope (φ g) 0 t - uPlus‖ ≤ 1 / 2 := by
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 :=
      (mem_nhdsGT_iff_exists_Ioo_subset' (by norm_num : (0 : ℝ) < 1)).2
        ⟨1, by norm_num, subset_rfl⟩
    filter_upwards [hmem] with t ht
    have htI : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdist : dist (⟨t, htI⟩ : Set.Icc (-1 : ℝ) 1) ⟨0, hzero⟩ = t := by
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    have hineq := hlip.dist_le_mul ⟨t, htI⟩ ⟨0, hzero⟩
    rw [hdist, hK] at hineq
    have hnorm :
        ‖(g ⟨t, htI⟩ - fAbs ⟨t, htI⟩) - (g ⟨0, hzero⟩ - fAbs ⟨0, hzero⟩)‖ ≤ (1 / 2) * t := by
      simpa [dist_eq_norm] using hineq
    rw [← φ_mem g htI, ← φ_mem g hzero, fAbs_val htI, hf0, sub_zero] at hnorm
    have harr :
        (φ g t - EuclideanSpace.single (0 : Fin 1) |t|) - φ g 0 =
          (φ g t - φ g 0) - EuclideanSpace.single (0 : Fin 1) |t| := by
      abel
    rw [harr] at hnorm
    have htpos : 0 < t := ht.1
    have hsmul :
        ‖t⁻¹ • ((φ g t - φ g 0) - EuclideanSpace.single (0 : Fin 1) |t|)‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hmul := mul_le_mul_of_nonneg_left hnorm (abs_nonneg t⁻¹)
      calc
        |t⁻¹| * ‖(φ g t - φ g 0) - EuclideanSpace.single (0 : Fin 1) |t|‖
            ≤ |t⁻¹| * ((1 / 2) * t) := hmul
        _ = (1 / 2) * (|t|⁻¹ * t) := by rw [abs_inv]; ring
        _ = 1 / 2 := by
          rw [abs_of_pos htpos, inv_mul_cancel₀ htpos.ne']
          ring
    have hslope : slope (φ g) 0 t = t⁻¹ • (φ g t - φ g 0) := by
      simp [slope_def_module]
    have htarget : t⁻¹ • EuclideanSpace.single (0 : Fin 1) |t| = uPlus := by
      rw [abs_of_pos htpos, smul_single, inv_mul_cancel₀ htpos.ne']
      rfl
    rw [hslope, ← htarget, ← smul_sub]
    exact hsmul
  have hclose_left : ∀ᶠ t in 𝓝[<] (0 : ℝ), ‖slope (φ g) 0 t - uMinus‖ ≤ 1 / 2 := by
    have hmem : Ioo (-1 : ℝ) 0 ∈ 𝓝[<] 0 :=
      (mem_nhdsLT_iff_exists_Ioo_subset' (by norm_num : (-1 : ℝ) < 0)).2
        ⟨-1, by norm_num, subset_rfl⟩
    filter_upwards [hmem] with t ht
    have htI : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdist : dist (⟨t, htI⟩ : Set.Icc (-1 : ℝ) 1) ⟨0, hzero⟩ = -t := by
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_neg ht.2]
    have hineq := hlip.dist_le_mul ⟨t, htI⟩ ⟨0, hzero⟩
    rw [hdist, hK] at hineq
    have hnorm :
        ‖(g ⟨t, htI⟩ - fAbs ⟨t, htI⟩) - (g ⟨0, hzero⟩ - fAbs ⟨0, hzero⟩)‖ ≤ (1 / 2) * (-t) := by
      simpa [dist_eq_norm] using hineq
    rw [← φ_mem g htI, ← φ_mem g hzero, fAbs_val htI, hf0, sub_zero] at hnorm
    have harr :
        (φ g t - EuclideanSpace.single (0 : Fin 1) |t|) - φ g 0 =
          (φ g t - φ g 0) - EuclideanSpace.single (0 : Fin 1) |t| := by
      abel
    rw [harr] at hnorm
    have htneg : t < 0 := ht.2
    have hsmul :
        ‖t⁻¹ • ((φ g t - φ g 0) - EuclideanSpace.single (0 : Fin 1) |t|)‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hmul := mul_le_mul_of_nonneg_left hnorm (abs_nonneg t⁻¹)
      calc
        |t⁻¹| * ‖(φ g t - φ g 0) - EuclideanSpace.single (0 : Fin 1) |t|‖
            ≤ |t⁻¹| * ((1 / 2) * (-t)) := hmul
        _ = (1 / 2) * (|t|⁻¹ * (-t)) := by rw [abs_inv]; ring
        _ = 1 / 2 := by
          rw [abs_of_neg htneg]
          have : (-t) ≠ 0 := by linarith
          rw [inv_mul_cancel₀ this]
          ring
    have hslope : slope (φ g) 0 t = t⁻¹ • (φ g t - φ g 0) := by
      simp [slope_def_module]
    have htarget : t⁻¹ • EuclideanSpace.single (0 : Fin 1) |t| = uMinus := by
      rw [abs_of_neg htneg, smul_single]
      have hmul : t⁻¹ * (-t) = -1 := by
        rw [mul_neg, inv_mul_cancel₀ htneg.ne]
      rw [hmul, uMinus]
    rw [hslope, ← htarget, ← smul_sub]
    exact hsmul
  have hleR : ‖deriv (φ g) 0 - uPlus‖ ≤ 1 / 2 :=
    le_of_tendsto
      ((continuous_norm.tendsto (deriv (φ g) 0 - uPlus)).comp
        (hright.sub tendsto_const_nhds)) hclose_right
  have hleL : ‖deriv (φ g) 0 - uMinus‖ ≤ 1 / 2 :=
    le_of_tendsto
      ((continuous_norm.tendsto (deriv (φ g) 0 - uMinus)).comp
        (hleft.sub tendsto_const_nhds)) hclose_left
  have hsum : ‖uPlus - uMinus‖ ≤ ‖uPlus - deriv (φ g) 0‖ + ‖deriv (φ g) 0 - uMinus‖ := by
    have htel : uPlus - uMinus = (uPlus - deriv (φ g) 0) + (deriv (φ g) 0 - uMinus) := by
      abel
    rw [htel]
    exact norm_add_le _ _
  have hgap : (2 : ℝ) ≤ 1 := by
    calc
      (2 : ℝ) = ‖uPlus - uMinus‖ := norm_unit_gap.symm
      _ ≤ ‖uPlus - deriv (φ g) 0‖ + ‖deriv (φ g) 0 - uMinus‖ := hsum
      _ = ‖deriv (φ g) 0 - uPlus‖ + ‖deriv (φ g) 0 - uMinus‖ := by
        rw [norm_sub_rev (uPlus) (deriv (φ g) 0)]
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hleR hleL
      _ = 1 := by norm_num
  linarith

end Kink

open OMA.S_mo_139042

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139042.main) := by
  intro claim
  obtain ⟨g, hg, -, hclose⟩ :=
    claim (n := 1) (E := ℝ) (K := Kink.K) (L := Kink.L) (hLK := Kink.L_le_K)
      (hKfin := Kink.K_faces_finite)
      (EM := EuclideanSpace ℝ (Fin 1)) (H := EuclideanHalfSpace 1) (I := 𝓡∂ 1)
      (M := ↥(Set.Icc (-1 : ℝ) 1)) (τ := Kink.τ) (hτ := Kink.τ_smooth) (f := Kink.fAbs)
      (hfPiece := Kink.f_piecewise) (hfSub := Kink.f_smooth_on_L) (ε := 1 / 2)
      (hε := by norm_num)
  have hlip : LipschitzWith (Real.toNNReal (1 / 2)) (fun z => g z - Kink.fAbs z) := by
    have hpre := hclose.1
    rw [lipschitzWith_iff_dist_le_mul] at hpre ⊢
    intro z₁ z₂
    let x₁ : ↥Kink.K.space := ⟨(z₁ : ℝ), by rw [Kink.K_space_eq]; exact z₁.2⟩
    let x₂ : ↥Kink.K.space := ⟨(z₂ : ℝ), by rw [Kink.K_space_eq]; exact z₂.2⟩
    have hz₁ : Kink.τ x₁ = z₁ := by
      apply Subtype.ext
      exact Kink.coe_tau x₁
    have hz₂ : Kink.τ x₂ = z₂ := by
      apply Subtype.ext
      exact Kink.coe_tau x₂
    have hdist : dist x₁ x₂ = dist z₁ z₂ := by
      rw [Subtype.dist_eq, Subtype.dist_eq]
    have := hpre x₁ x₂
    simpa [hz₁, hz₂, hdist] using this
  exact Kink.no_lip g hg hlip

end
