import OMAStatements.S_mo_361215
import Mathlib

namespace OMA.P_mo_361215

open Classical

/-- a bound for all elements used so far -/
def bound (F : Finset (Finset ℕ)) (A : Finset ℕ) : ℕ := (A ∪ F.sup id).sup id

lemma le_bound_left (F : Finset (Finset ℕ)) (A : Finset ℕ) {x : ℕ} (hx : x ∈ A) :
    x ≤ bound F A :=
  Finset.le_sup (f := id) (Finset.mem_union_left _ hx)

lemma le_bound_right (F : Finset (Finset ℕ)) (A : Finset ℕ) {Y : Finset ℕ} (hY : Y ∈ F) {x : ℕ}
    (hx : x ∈ Y) : x ≤ bound F A := by
  apply Finset.le_sup (f := id)
  apply Finset.mem_union_right
  rw [Finset.mem_sup]
  exact ⟨Y, hY, hx⟩

/-- the new block -/
def blk (a b : ℕ) (F : Finset (Finset ℕ)) (A : Finset ℕ) : Finset ℕ :=
  A ∪ Finset.Ioc (bound F A) (bound F A + (b - a))

noncomputable def step (a b : ℕ) (F : Finset (Finset ℕ)) (A : Finset ℕ) : Finset (Finset ℕ) :=
  if A.card = a ∧ ∀ Y ∈ F, ¬ A ⊆ Y then insert (blk a b F A) F else F

noncomputable def fam (a b : ℕ) : ℕ → Finset (Finset ℕ)
  | 0 => ∅
  | k + 1 => step a b (fam a b k) (Denumerable.ofNat (Finset ℕ) k)

def Inv (a b : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ Y ∈ F, Y.card = b) ∧
    ∀ A : Finset ℕ, A.card = a → ∀ Y ∈ F, ∀ Y' ∈ F, A ⊆ Y → A ⊆ Y' → Y = Y'

lemma step_mono (a b : ℕ) (F : Finset (Finset ℕ)) (A : Finset ℕ) : F ⊆ step a b F A := by
  unfold step
  split_ifs
  · exact Finset.subset_insert _ _
  · exact subset_rfl

lemma step_cover (a b : ℕ) (F : Finset (Finset ℕ)) (A : Finset ℕ) (hA : A.card = a) :
    ∃ Y ∈ step a b F A, A ⊆ Y := by
  unfold step
  split_ifs with h
  · exact ⟨_, Finset.mem_insert_self _ _, Finset.subset_union_left⟩
  · have h2 : ¬ ∀ Y ∈ F, ¬ A ⊆ Y := fun h' => h ⟨hA, h'⟩
    push_neg at h2
    exact h2

lemma clash (a b : ℕ) (F : Finset (Finset ℕ)) (A0 : Finset ℕ) (hc : A0.card = a)
    (hunc : ∀ Y ∈ F, ¬ A0 ⊆ Y) (A : Finset ℕ) (hA : A.card = a) (Y' : Finset ℕ) (hY' : Y' ∈ F)
    (h1 : A ⊆ blk a b F A0) (h2 : A ⊆ Y') : False := by
  have hsub : A ⊆ A0 := by
    intro x hx
    have hx1 := h1 hx
    unfold blk at hx1
    rcases Finset.mem_union.mp hx1 with h | h
    · exact h
    · exfalso
      have h3 := le_bound_right F A0 hY' (h2 hx)
      have h4 := (Finset.mem_Ioc.mp h).1
      omega
  have heq : A = A0 := Finset.eq_of_subset_of_card_le hsub (by rw [hc, hA])
  rw [heq] at h2
  exact hunc Y' hY' h2

lemma step_inv (a b : ℕ) (hab : a ≤ b) (F : Finset (Finset ℕ)) (A0 : Finset ℕ) (hF : Inv a b F) :
    Inv a b (step a b F A0) := by
  unfold step
  split_ifs with h
  · obtain ⟨hc, hunc⟩ := h
    constructor
    · intro Y hY
      rcases Finset.mem_insert.mp hY with rfl | hY
      · unfold blk
        rw [Finset.card_union_of_disjoint, hc, Nat.card_Ioc]
        · omega
        · rw [Finset.disjoint_left]
          intro x hx hx2
          have h3 := le_bound_left F A0 hx
          have h4 := (Finset.mem_Ioc.mp hx2).1
          omega
      · exact hF.1 Y hY
    · intro A hA Y hY Y' hY' hAY hAY'
      rcases Finset.mem_insert.mp hY with rfl | hY
      · rcases Finset.mem_insert.mp hY' with rfl | hY'
        · rfl
        · exact absurd (clash a b F A0 hc hunc A hA Y' hY' hAY hAY') id
      · rcases Finset.mem_insert.mp hY' with rfl | hY'
        · exact absurd (clash a b F A0 hc hunc A hA Y hY hAY' hAY) id
        · exact hF.2 A hA Y hY Y' hY' hAY hAY'
  · exact hF

lemma fam_inv (a b : ℕ) (hab : a ≤ b) : ∀ k, Inv a b (fam a b k) := by
  intro k
  induction k with
  | zero => exact ⟨fun Y hY => absurd hY (Finset.notMem_empty _),
      fun A _ Y hY => absurd hY (Finset.notMem_empty _)⟩
  | succ k ih => exact step_inv a b hab _ _ ih

lemma fam_mono (a b : ℕ) : Monotone (fam a b) :=
  monotone_nat_of_le_succ fun k => step_mono a b _ _

end OMA.P_mo_361215

theorem OMA.solution : type_of% @OMA.S_mo_361215.main := by
  intro a b _ hab
  refine ⟨{Y | ∃ k, Y ∈ OMA.P_mo_361215.fam a b k}, ?_, ?_⟩
  · rintro Y ⟨k, hk⟩
    exact (OMA.P_mo_361215.fam_inv a b hab.le k).1 Y hk
  · intro A hA
    obtain ⟨k, hk⟩ : ∃ k, Denumerable.ofNat (Finset ℕ) k = A := ⟨_, Denumerable.ofNat_encode A⟩
    obtain ⟨Y, hY, hAY⟩ := OMA.P_mo_361215.step_cover a b (OMA.P_mo_361215.fam a b k) A hA
    have hY' : Y ∈ OMA.P_mo_361215.fam a b (k + 1) := by
      show Y ∈ OMA.P_mo_361215.step a b _ (Denumerable.ofNat (Finset ℕ) k)
      rw [hk]
      exact hY
    refine ⟨Y, ⟨⟨_, hY'⟩, hAY⟩, ?_⟩
    rintro Z ⟨⟨j, hj⟩, hAZ⟩
    have m1 := OMA.P_mo_361215.fam_mono a b (le_max_left (k + 1) j) hY'
    have m2 := OMA.P_mo_361215.fam_mono a b (le_max_right (k + 1) j) hj
    exact (OMA.P_mo_361215.fam_inv a b hab.le _).2 A hA Z m2 Y m1 hAZ hAY
