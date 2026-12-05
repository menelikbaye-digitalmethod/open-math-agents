import OMAStatements.S_arxiv_2010_11112

-- Reduction arxiv-2010.11112.R1 of Unique maximum independent sets in graphs on monomials of a fixed degree
-- Credit: @shunendo181-boop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Proved here: for one variable (`n = 1`) and for degree `d = 0` the graph `G_n(d)` has a single
vertex, so both the domination number and the independent domination number are `1` (a dominating
set must contain the vertex, and a singleton is independent since `adj v v` would need
`deg v = d + 1`). `H1` is the case `n = 2` and `H2` the case `n ≥ 3`, `d ≥ 1`.
-/

namespace OMA.R_arxiv_2010_11112_R1

open OMA.S_arxiv_2010_11112

/-- `n = 2`: `G₂(d)` is the path `(0, d) — (1, d - 1) — ⋯ — (d, 0)` (two exponent vectors are
adjacent iff their first coordinates differ by one), whose domination and independent domination
numbers are both `⌈(d + 1) / 3⌉`. -/
def H1 : Prop := ∀ d : ℕ, indDom 2 d = gamma 2 d

/-- The remaining case: `n ≥ 3` variables and degree `d ≥ 1`. -/
def H2 : Prop := ∀ n d : ℕ, 3 ≤ n → 1 ≤ d → indDom n d = gamma n d

/-- When the graph has a single vertex, both numbers are `1`. -/
lemma single {n d : ℕ} {v : Fin n → ℕ} (hv : verts n d = {v}) : indDom n d = 1 ∧ gamma n d = 1 := by
  classical
  have hdom : ∀ D : Finset (Fin n → ℕ), IsDominating n d D → D = {v} := by
    intro D hD
    have hsub := hD.1
    rw [hv] at hsub
    rcases (hD.2 v (by rw [hv]; exact Finset.mem_singleton_self v)) with h | ⟨u, hu, _⟩
    · exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h)
    · exact Finset.Subset.antisymm hsub (by
        rw [Finset.mem_singleton.mp (hsub hu)] at hu
        exact Finset.singleton_subset_iff.mpr hu)
  have hv1 : IsDominating n d {v} := ⟨by rw [hv], fun w hw => by
    rw [hv] at hw; exact Or.inl hw⟩
  have hvd : ∑ i, v i = d := by
    have : v ∈ verts n d := by rw [hv]; exact Finset.mem_singleton_self v
    exact (Finset.mem_filter.mp this).2
  have hind : IsIndep n d {v} := by
    intro u hu w hw
    rw [Finset.mem_singleton] at hu hw
    subst hu; subst hw
    unfold adj
    simp only [max_self, hvd]
    omega
  constructor
  · have : {k | ∃ D : Finset (Fin n → ℕ), IsDominating n d D ∧ IsIndep n d D ∧ D.card = k} = {1} := by
      ext k
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨D, hD, -, rfl⟩
        rw [hdom D hD, Finset.card_singleton]
      · rintro rfl
        exact ⟨{v}, hv1, hind, Finset.card_singleton v⟩
    unfold indDom
    rw [this, csInf_singleton]
  · have : {k | ∃ D : Finset (Fin n → ℕ), IsDominating n d D ∧ D.card = k} = {1} := by
      ext k
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨D, hD, rfl⟩
        rw [hdom D hD, Finset.card_singleton]
      · rintro rfl
        exact ⟨{v}, hv1, Finset.card_singleton v⟩
    unfold gamma
    rw [this, csInf_singleton]

lemma verts_one (d : ℕ) : verts 1 d = {fun _ => d} := by
  ext e
  simp only [verts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Fin.sum_univ_one, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    funext i
    rw [Subsingleton.elim i 0, h]
  · rintro rfl
    exact ⟨fun _ => Nat.lt_succ_self d, rfl⟩

lemma verts_zero (n : ℕ) : verts n 0 = {fun _ => 0} := by
  ext e
  simp only [verts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    funext i
    have := h i
    omega
  · rintro rfl
    exact ⟨fun _ => Nat.zero_lt_one, by simp⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2010_11112.main := by
  intro h1 h2 n d hn
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    obtain ⟨a, b⟩ := single (verts_one d)
    rw [a, b]
  rcases Nat.lt_or_ge d 1 with hd | hd
  · obtain rfl : d = 0 := by omega
    obtain ⟨a, b⟩ := single (verts_zero n)
    rw [a, b]
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · obtain rfl : n = 2 := by omega
    exact h1 d
  · exact h2 n d h3 hd

end OMA.R_arxiv_2010_11112_R1
