import OMAStatements.S_mo_450007
import Mathlib

namespace TwoArms

def point : Set ℕ := {k | k = 0}
def leftArm : Set ℕ := {k | k ≤ 1}
def tail (n : ℕ) : Set ℕ := {k | k = 0 ∨ k = 2 ∨ n + 3 ≤ k}
def special : Set ℕ := {k | k ≤ 2}

inductive Basic : Set ℕ → Prop
  | empty : Basic ∅
  | full : Basic Set.univ
  | pt : Basic point
  | left : Basic leftArm
  | arm (n : ℕ) : Basic (tail n)

abbrev primitive (X : Set ℕ) := Basic X ∨ X = special
abbrev hull (X : Set ℕ) := ⋂₀ {T : Set ℕ | primitive T ∧ X ⊆ T}

lemma member {z : ℕ} {X : Set ℕ} : z ∈ hull X ↔ ∀ T, primitive T → X ⊆ T → z ∈ T := by
  simp [hull]

abbrev c : ClosureOperator (Set ℕ) := ClosureOperator.mk₂ hull
  (fun X z hz => member.mpr (fun T _ h => h hz))
  (by
    intro X Y h z hz
    apply member.mpr
    intro T hp hy
    apply member.mp hz T hp
    intro k hk
    exact member.mp (h hk) T hp hy)

lemma closed {X} (h : primitive X) : c.IsClosed X :=
  c.isClosed_iff_closure_le.mpr (fun _ hz => member.mp hz X h Set.Subset.rfl)

lemma full_of_two {X} (h : Basic X) (h1 : 1 ∈ X) (h2 : 2 ∈ X) : X = Set.univ := by
  cases h <;> simp_all [point,leftArm,tail]

lemma trich {X Y : Set ℕ} (hx : Basic X) (hy : Basic Y) :
    X ⊆ Y ∨ Y ⊆ X ∨ (∃ n, X = leftArm ∧ Y = tail n) ∨ (∃ n, Y = leftArm ∧ X = tail n) := by
  cases hx <;> cases hy <;> first
    | exact Or.inl (Set.empty_subset _)
    | exact Or.inr (Or.inl (Set.empty_subset _))
    | exact Or.inl (Set.subset_univ _)
    | exact Or.inr (Or.inl (Set.subset_univ _))
    | exact Or.inl Set.Subset.rfl
    | exact Or.inr (Or.inr (Or.inl ⟨_,rfl,rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨_,rfl,rfl⟩))
    | solve | left; intro k hk; simp_all [point, leftArm, tail]
    | solve | right; left; intro k hk; simp_all [point, leftArm, tail]
    | skip
  case arm.arm n m =>
    rcases le_total n m with h | h
    · right; left; intro k hk; simp_all [tail]; omega
    · left; intro k hk; simp_all [tail]; omega

lemma both (n : ℕ) : leftArm ∩ tail n = point ∧ c (leftArm ∪ tail n) = Set.univ := by
  constructor
  · ext k; simp [leftArm,tail,point]; omega
  · apply Set.eq_univ_of_forall
    intro x
    change x ∈ hull (leftArm ∪ tail n)
    apply Set.mem_sInter.mpr
    rintro T ⟨ht, hu⟩
    have h1 := hu (show 1 ∈ leftArm ∪ tail n from Or.inl (by decide : 1 ≤ 1))
    have h2 := hu (show 2 ∈ leftArm ∪ tail n from Or.inr (Or.inr (Or.inl rfl)))
    have hh := hu (show n+3 ∈ leftArm ∪ tail n from Or.inr (Or.inr (Or.inr le_rfl)))
    rcases ht with hb | rfl
    · rw [full_of_two hb h1 h2]; trivial
    · simp [special] at hh

lemma operations {X Y : Set ℕ} (hx : Basic X) (hy : Basic Y) :
    Basic (X ∩ Y) ∧ Basic (c (X ∪ Y)) := by
  rcases trich hx hy with h | h | ⟨n,rfl,rfl⟩ | ⟨n,rfl,rfl⟩
  · rw [Set.inter_eq_left.mpr h, Set.union_eq_right.mpr h, (closed (.inl hy)).closure_eq]
    exact ⟨hx,hy⟩
  · rw [Set.inter_eq_right.mpr h, Set.union_eq_left.mpr h, (closed (.inl hx)).closure_eq]
    exact ⟨hy,hx⟩
  · rw [(both n).1, (both n).2]
    exact ⟨.pt,.full⟩
  · rw [Set.inter_comm, Set.union_comm, (both n).1, (both n).2]
    exact ⟨.pt,.full⟩

end TwoArms

open TwoArms OMA.S_mo_450007 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450007.main) := by
  intro h
  let S : Set (Set ℕ) := {X | Basic X}
  let _ : TopologicalSpace ℕ := topFrom S
  have basicClosed (X : Set ℕ) (hx : Basic X) : IsClosed X := by
    apply isOpen_compl_iff.mp
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    change Basic Xᶜᶜ
    simpa
  have decomp : special = leftArm ∪ ⋂ n, tail n := by
    ext k
    simp only [special,leftArm,tail,Set.mem_union,Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · intro hk
      rcases le_or_gt k 1 with hl | hl
      · exact Or.inl hl
      · exact Or.inr (fun _ => Or.inr (Or.inl (by omega)))
    · rintro (hl | hr)
      · omega
      · have := hr k; omega
  have specialClosed : IsClosed special := decomp ▸
    (basicClosed _ .left).union (isClosed_iInter (fun n => basicClosed _ (.arm n)))
  have allClosed (X : Set ℕ) (hx : c.IsClosed X) : IsClosed X := by
    rw [← hx.closure_eq]
    change IsClosed (hull X)
    apply isClosed_sInter
    rintro T ⟨hb, _⟩
    exact hb.elim (basicClosed T) (fun he => he ▸ specialClosed)
  have compact : CompactSpace ℕ := by
    apply compactSpace_generateFrom (S := {U : Set ℕ | Uᶜ ∈ S}) rfl
    intro P hp hc
    obtain ⟨U,hU,h0⟩ := Set.mem_sUnion.mp (show 0 ∈ ⋃₀ P by rw [hc]; trivial)
    have hb : Basic Uᶜ := hp hU
    have hc0 : 0 ∉ Uᶜ := fun h => h h0
    have contains {X : Set ℕ} (hX : Basic X) : X = ∅ ∨ 0 ∈ X := by
      cases hX <;> simp [point,leftArm,tail]
    have hu : U = Set.univ := by
      simpa using congrArg (fun z : Set ℕ => zᶜ) ((contains hb).resolve_right hc0)
    exact ⟨{U}, Set.singleton_subset_iff.mpr hU, Set.finite_singleton _, by simpa using hu⟩
  have he : c ∅ = ∅ := (closed (.inl .empty)).closure_eq
  obtain ⟨T, hT, hEq⟩ := h ℕ c S (fun _ hx => closed (.inl hx)) (by change Basic (c ∅); rw [he]; exact Basic.empty)
    Basic.full (fun _ hx _ hy => operations hx hy) allClosed compact special (closed (.inr rfl))
  have h3 : 3 ∈ ⋂₀ T := by
    apply Set.mem_sInter.mpr
    intro U hU
    have hsub : special ⊆ U := hEq ▸ Set.sInter_subset_of_mem hU
    have h1 := hsub (show 1 ∈ special from (by decide : (1 : ℕ) ≤ 2))
    have h2 := hsub (show 2 ∈ special from (le_rfl : (2 : ℕ) ≤ 2))
    have hb : Basic U := hT hU
    rw [full_of_two hb h1 h2]; trivial
  rw [hEq] at h3
  exact (by decide : ¬ 3 ≤ 2) h3
