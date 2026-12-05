import OMAStatements.S_mo_480950
import Mathlib

/-- Block of point `i = 3x + y` of the affine plane AG(2,3) in parallel class `k`. -/
def OMA.blk480950 (k : Fin 4) (i : Fin (8 + 1)) : ℕ :=
  if k.val = 0 then i.val % 3
  else if k.val = 1 then i.val / 3
  else if k.val = 2 then (i.val % 3 + 2 * (i.val / 3)) % 3
  else (i.val % 3 + i.val / 3) % 3

theorem OMA.cover480950 : ∀ i j : Fin (8 + 1), i ≠ j → ∃ k : Fin 4,
    OMA.blk480950 k i = OMA.blk480950 k j := by
  decide

theorem OMA.uniq480950 : ∀ i j : Fin (8 + 1), i ≠ j → ∀ k l : Fin 4,
    OMA.blk480950 k i = OMA.blk480950 k j → OMA.blk480950 l i = OMA.blk480950 l j → k = l := by
  decide

theorem OMA.ne480950 : ∀ k : Fin 4, ∃ i j : Fin (8 + 1), i ≠ j ∧
    OMA.blk480950 k i = OMA.blk480950 k j := by
  decide

/-- The part of the decomposition coming from parallel class `k`. -/
def OMA.part480950 (k : Fin 4) : Set (Fin (8 + 1) → ℝ) :=
  {v | ∃ i j : Fin (8 + 1), i ≠ j ∧ OMA.blk480950 k i = OMA.blk480950 k j ∧
    v = OMA.S_mo_480950.rootVector i j}

theorem OMA.sumroot480950 (k : Fin 4) (c : ℕ) (i j : Fin (8 + 1)) :
    ∑ a ∈ Finset.univ.filter (fun a => OMA.blk480950 k a = c),
        OMA.S_mo_480950.rootVector i j a
      = (if OMA.blk480950 k i = c then (1 : ℝ) else 0)
        - (if OMA.blk480950 k j = c then (1 : ℝ) else 0) := by
  simp only [OMA.S_mo_480950.rootVector, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem OMA.span480950 (k : Fin 4) (c : ℕ) (w : Fin (8 + 1) → ℝ)
    (hw : w ∈ Submodule.span ℝ (OMA.part480950 k)) :
    ∑ a ∈ Finset.univ.filter (fun a => OMA.blk480950 k a = c), w a = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, _, hb, rfl⟩ := hx
    rw [OMA.sumroot480950, hb, sub_self]
  | zero => simp
  | add x y _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]
  | smul r x _ hx => simp [← Finset.mul_sum, hx]

theorem OMA.inj480950 (i j i' j' : Fin (8 + 1)) (hij : i ≠ j)
    (h : OMA.S_mo_480950.rootVector i j = OMA.S_mo_480950.rootVector i' j') :
    i = i' ∧ j = j' := by
  have h1 := congrFun h i
  have h2 := congrFun h j
  simp only [OMA.S_mo_480950.rootVector, Pi.sub_apply, Pi.single_apply] at h1 h2
  constructor
  · by_contra hne
    simp only [if_pos rfl, if_neg hij, if_neg hne] at h1
    split_ifs at h1 <;> norm_num at h1
  · by_contra hne
    simp only [if_pos rfl, if_neg (Ne.symm hij), if_neg hne] at h2
    split_ifs at h2 <;> norm_num at h2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480950.main) := by
  intro h
  have h8 := (h 8 (by norm_num)).2
  have hmem : (4 : ℕ) ∈ OMA.S_mo_480950.admissibleSizes 8 := by
    refine ⟨by norm_num, OMA.part480950, ?_, ?_, ?_, ?_⟩
    · intro k
      obtain ⟨i, j, hij, hb⟩ := OMA.ne480950 k
      exact ⟨_, i, j, hij, hb, rfl⟩
    · intro k l hkl
      rw [Set.disjoint_left]
      rintro v ⟨i, j, hij, hk, rfl⟩ ⟨i', j', _, hl, heq⟩
      obtain ⟨rfl, rfl⟩ := OMA.inj480950 i j i' j' hij heq
      exact hkl (OMA.uniq480950 i j hij k l hk hl)
    · ext v
      constructor
      · intro hv
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hv
        obtain ⟨i, j, hij, _, rfl⟩ := hk
        exact ⟨i, j, hij, rfl⟩
      · rintro ⟨i, j, hij, rfl⟩
        obtain ⟨k, hk⟩ := OMA.cover480950 i j hij
        exact Set.mem_iUnion.2 ⟨k, i, j, hij, hk, rfl⟩
    · intro k
      ext v
      constructor
      · intro hv
        refine ⟨?_, Submodule.subset_span hv⟩
        obtain ⟨i, j, hij, _, rfl⟩ := hv
        exact ⟨i, j, hij, rfl⟩
      · rintro ⟨⟨i, j, hij, rfl⟩, hspan⟩
        by_cases hb : OMA.blk480950 k i = OMA.blk480950 k j
        · exact ⟨i, j, hij, hb, rfl⟩
        · exfalso
          have hs := OMA.span480950 k (OMA.blk480950 k i) _ hspan
          rw [OMA.sumroot480950, if_pos rfl, if_neg (Ne.symm hb)] at hs
          norm_num at hs
  have := h8 hmem
  norm_num at this
