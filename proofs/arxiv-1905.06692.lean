import OMAStatements.S_arxiv_1905_06692

-- Problem: Ding-Dong Conjecture C disproof: ordinal sum of antichains 1,1,1,4,1,1,1 gives 1+10x+6x^2+4x^3+x^4
-- Upstream: formal-conjectures :0 (declaration OMA.S_arxiv_1905_06692.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_1905_06692

namespace ARXIV190506692

structure Point where
  idx : Fin 10
  deriving DecidableEq, Fintype

def rank (x : Point) : ℕ :=
  if x.idx.val < 3 then x.idx.val + 1 else if x.idx.val < 7 then 4 else x.idx.val - 2

instance : PartialOrder Point where
  le x y := x = y ∨ rank x < rank y
  le_refl _ := Or.inl rfl
  le_trans x y z h₁ h₂ := by
    rcases h₁ with rfl | h₁
    · exact h₂
    rcases h₂ with rfl | h₂
    · exact Or.inr h₁
    exact Or.inr (Nat.lt_trans h₁ h₂)
  le_antisymm x y h₁ h₂ := by
    rcases h₁ with h | h₁
    · exact h
    rcases h₂ with h | h₂
    · exact h.symm
    exact False.elim (Nat.lt_asymm h₁ h₂)

instance : DecidableLE Point := fun x y =>
  inferInstanceAs (Decidable (x = y ∨ rank x < rank y))

end ARXIV190506692

namespace ARXIV190506692

theorem connected : IsConnectedPoset Point := by
  let bottom : Point := ⟨0⟩
  have hb : ∀ x : Point, bottom ≤ x := by decide
  refine ⟨⟨bottom⟩, fun x y => ?_⟩
  exact (Relation.ReflTransGen.single (b := bottom) (Or.inr (hb x))).tail (Or.inl (hb y))

theorem rank_injective_on_chain {c : Set Point} (hc : IsChain (· ≤ ·) c) :
    Set.InjOn rank c := by
  intro x hx y hy he
  by_contra hn
  rcases hc hx hy hn with h | h
  · change x = y ∨ rank x < rank y at h
    rcases h with h | h
    · exact hn h
    · omega
  · change y = x ∨ rank y < rank x at h
    rcases h with h | h
    · exact hn h.symm
    · omega

theorem maximal_image {c : Set Point} (hc : IsMaxChain (· ≤ ·) c) :
    rank '' c = Set.range rank := by
  apply Set.Subset.antisymm
  · rintro i ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · rintro i ⟨x, rfl⟩
    by_contra hmiss
    have hchain : IsChain (· ≤ ·) (insert x c) := by
      apply hc.1.insert
      intro y hy _
      have hne : rank y ≠ rank x := fun he => hmiss ⟨y, hy, he⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr h)
    have he := hc.2 hchain (Set.subset_insert x c)
    exact hmiss ⟨x, he.symm ▸ Set.mem_insert x c, rfl⟩

theorem graded : IsGraded Point := by
  intro c d hc hd
  calc
    c.ncard = (rank '' c).ncard := (rank_injective_on_chain hc.1).ncard_image.symm
    _ = (rank '' d).ncard := by rw [maximal_image hc, maximal_image hd]
    _ = d.ncard := (rank_injective_on_chain hd.1).ncard_image

instance : DecidableLT Point := fun x y =>
  inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ranked : IsRankFunction rank := by
  unfold IsRankFunction IsMin CovBy
  decide

theorem height : topRank rank = 7 := by decide

theorem symmetric : RankSymmetric rank := by
  intro i hi h
  rw [height] at h ⊢
  have : i ≤ 3 := by omega
  interval_cases i <;> decide

theorem unimodal : RankUnimodal rank := by
  refine ⟨4, by decide, by rw [height]; decide, ?_, ?_⟩
  · intro i h₁ h₂
    interval_cases i <;> decide
  · intro i h₁ h₂
    rw [height] at h₂
    interval_cases i <;> decide

theorem antichain_level {a : Finset Point} (ha : IsAntichain (· ≤ ·) (a : Set Point)) :
    ∃ i : ℕ, ∀ x ∈ a, rank x = i := by
  by_cases h : a.Nonempty
  · obtain ⟨y, hy⟩ := h
    refine ⟨rank y, fun x hx => ?_⟩
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact hn (congrArg rank (ha.eq hx hy (Or.inr hl)))
    · exact hn (congrArg rank (ha.eq' hx hy (Or.inr hl)))
  · exact ⟨1, fun x hx => (h ⟨x, hx⟩).elim⟩

theorem sperner : StronglySperner rank := by
  classical
  let _ : DecidableEq Point := fun a b => Classical.propDecidable (a = b)
  intro k _ A hA
  choose r hr using fun j => antichain_level (hA j)
  let S := Finset.univ.image r
  let layer := fun i => Finset.univ.filter (fun x : Point => rank x = i)
  refine ⟨S, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · have hsub : Finset.univ.biUnion A ⊆ S.biUnion layer := by
      intro x hx
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨r j, Finset.mem_image_of_mem r (Finset.mem_univ j),
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hr j x hj⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

theorem peck : IsPeck Point := ⟨rank, ranked, symmetric, unimodal, sperner⟩

end ARXIV190506692

namespace ARXIV190506692

open OMA.S_arxiv_1905_06692 Polynomial

def enumerableAntichain (s : Finset Point) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ x ≤ y

instance (s : Finset Point) : Decidable (enumerableAntichain s) := by
  unfold enumerableAntichain
  infer_instance

def antiSets : Finset (Finset Point) :=
  Finset.univ.filter enumerableAntichain

def sizeList : List ℕ :=
  [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem antiSizes : antiSets.val.map Finset.card = (sizeList : Multiset ℕ) := by
  decide

theorem antichainPolynomial :
    antichainPoly Point = 1 + C 10 * X + C 6 * X ^ 2 + C 4 * X ^ 3 + X ^ 4 := by
  classical
  have he : (Finset.univ.filter fun s : Finset Point => IsAntichain (· ≤ ·) (s : Set Point))
      = antiSets := by
    ext s
    simp only [antiSets, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h x hx y hy hxy
      exact h hx hy hxy
    · intro h x hx y hy hxy
      exact h x hx y hy hxy
  rw [antichainPoly, he, Finset.sum_eq_multiset_sum]
  change ((antiSets.val.map ((fun n : ℕ => (X : Polynomial ℕ) ^ n) ∘ Finset.card)).sum) = _
  rw [← Multiset.map_map, antiSizes]
  simp [sizeList, Multiset.map_coe, Multiset.sum_coe]
  ring

theorem antichainDegree : (antichainPoly Point).natDegree = 4 := by
  rw [antichainPolynomial]
  compute_degree!

theorem fails : ¬ LogConcave (antichainPoly Point) := by
  intro h
  have hf := h 2 (by decide) (by rw [antichainDegree]; decide)
  rw [antichainPolynomial] at hf
  norm_num [coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_X_pow, coeff_X, coeff_one] at hf

end ARXIV190506692

open ARXIV190506692 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1905_06692.main) := by
  intro h
  exact fails (h Point connected graded peck)
