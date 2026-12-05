import OMAStatements.S_arxiv_2607_18206

namespace Proof_S_arxiv_2607_18206

open Finset

/-! ## Ground set and partition for Theorem 2 of arXiv:2607.18206 -/

inductive Ground (r : ℕ) (m : Fin r → ℕ) (mLast : ℕ) : Type
  | x (i : Fin r) (j : Fin (m i))
  | xLast (j : Fin mLast)
  | y (i : Fin r)
  | z
  deriving DecidableEq

section Construction

variable {r : ℕ} {m : Fin r → ℕ} {mLast : ℕ}

def groundEquiv :
    Ground r m mLast ≃ ((Σ i : Fin r, Fin (m i)) ⊕ Fin mLast) ⊕ (Fin r ⊕ Unit) where
  toFun
    | .x i j => .inl (.inl ⟨i, j⟩)
    | .xLast j => .inl (.inr j)
    | .y i => .inr (.inl i)
    | .z => .inr (.inr ())
  invFun
    | .inl (.inl ⟨i, j⟩) => .x i j
    | .inl (.inr j) => .xLast j
    | .inr (.inl i) => .y i
    | .inr (.inr ()) => .z
  left_inv g := by cases g <;> rfl
  right_inv s := by
    rcases s with (⟨i, j⟩ | j) | (i | ⟨⟩) <;> rfl

instance instFintypeGround : Fintype (Ground r m mLast) :=
  Fintype.ofEquiv _ groundEquiv.symm

lemma card_ground :
    Fintype.card (Ground r m mLast) = (∑ i : Fin r, m i) + mLast + r + 1 := by
  rw [Fintype.card_congr groundEquiv]
  simp [Fintype.card_sum, Fintype.card_sigma, add_assoc]

/-- The block `X_i` (`i : Fin r`). -/
def X (i : Fin r) : Finset (Ground r m mLast) :=
  Finset.univ.map ⟨Ground.x i, fun _ _ h => by cases h; rfl⟩

/-- The distinguished last block `X_{k-1}`. -/
def XLast : Finset (Ground r m mLast) :=
  Finset.univ.map ⟨Ground.xLast, fun _ _ h => by cases h; rfl⟩

/-- The set `Y = {y_0, ..., y_{r-1}}`. -/
def Y : Finset (Ground r m mLast) :=
  Finset.univ.map ⟨Ground.y, fun _ _ h => by cases h; rfl⟩

@[simp] lemma mem_X {i : Fin r} {g : Ground r m mLast} :
    g ∈ X (m := m) (mLast := mLast) i ↔ ∃ j : Fin (m i), g = Ground.x i j := by
  simp only [X, mem_map, mem_univ, true_and, eq_comm]
  rfl

@[simp] lemma mem_XLast {g : Ground r m mLast} :
    g ∈ (XLast : Finset (Ground r m mLast)) ↔ ∃ j : Fin mLast, g = Ground.xLast j := by
  simp only [XLast, mem_map, mem_univ, true_and, eq_comm]
  rfl

@[simp] lemma mem_Y {g : Ground r m mLast} :
    g ∈ (Y : Finset (Ground r m mLast)) ↔ ∃ i : Fin r, g = Ground.y i := by
  simp only [Y, mem_map, mem_univ, true_and, eq_comm]
  rfl

@[simp] lemma card_X (i : Fin r) : (X (m := m) (mLast := mLast) i).card = m i := by
  simp [X]

@[simp] lemma card_XLast : (XLast : Finset (Ground r m mLast)).card = mLast := by
  simp [XLast]

@[simp] lemma card_Y : (Y : Finset (Ground r m mLast)).card = r := by
  simp [Y]

lemma x_mem_X (i : Fin r) (j : Fin (m i)) :
    Ground.x i j ∈ X (m := m) (mLast := mLast) i :=
  mem_X.mpr ⟨j, rfl⟩

lemma xLast_mem_XLast (j : Fin mLast) :
    Ground.xLast j ∈ (XLast : Finset (Ground r m mLast)) :=
  mem_XLast.mpr ⟨j, rfl⟩

lemma y_mem_Y (i : Fin r) : Ground.y i ∈ (Y : Finset (Ground r m mLast)) :=
  mem_Y.mpr ⟨i, rfl⟩

lemma disjoint_X_X {i j : Fin r} (hij : i ≠ j) :
    Disjoint (X (m := m) (mLast := mLast) i) (X j) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  rcases mem_X.mp h1 with ⟨_, rfl⟩
  rcases mem_X.mp h2 with ⟨_, h⟩
  cases h
  exact hij rfl

lemma disjoint_X_XLast (i : Fin r) :
    Disjoint (X (m := m) (mLast := mLast) i) XLast := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  rcases mem_X.mp h1 with ⟨_, rfl⟩
  rcases mem_XLast.mp h2 with ⟨_, h⟩
  cases h

lemma disjoint_X_Y (i : Fin r) :
    Disjoint (X (m := m) (mLast := mLast) i) Y := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  rcases mem_X.mp h1 with ⟨_, rfl⟩
  rcases mem_Y.mp h2 with ⟨_, h⟩
  cases h

lemma disjoint_XLast_Y :
    Disjoint (XLast : Finset (Ground r m mLast)) Y := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  rcases mem_XLast.mp h1 with ⟨_, rfl⟩
  rcases mem_Y.mp h2 with ⟨_, h⟩
  cases h

lemma disjoint_X_yz (i : Fin r) :
    Disjoint (X (m := m) (mLast := mLast) i) ({Ground.y i, Ground.z} : Finset _) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  rcases mem_X.mp h1 with ⟨_, rfl⟩
  simp at h2

lemma z_not_mem_X (i : Fin r) : Ground.z ∉ X (m := m) (mLast := mLast) i := by
  intro h; rcases mem_X.mp h with ⟨_, h⟩; cases h

lemma z_not_mem_XLast : Ground.z ∉ (XLast : Finset (Ground r m mLast)) := by
  intro h; rcases mem_XLast.mp h with ⟨_, h⟩; cases h

lemma z_not_mem_Y : Ground.z ∉ (Y : Finset (Ground r m mLast)) := by
  intro h; rcases mem_Y.mp h with ⟨_, h⟩; cases h

/-- Family `H_i` for `i : Fin r`. -/
def H (i : Fin r) : Finset (Finset (Ground r m mLast)) :=
  insert (X i)
    (((X i).powerset.erase (X i) ×ˢ ({Ground.y i, Ground.z} : Finset _).powerset).image
      (fun p => p.1 ∪ p.2))

/-- Family `H_{k-1}`. -/
def HLast : Finset (Finset (Ground r m mLast)) :=
  ((XLast.powerset.erase XLast ×ˢ Y.powerset).image (fun p => p.1 ∪ p.2)) ∪
    ((Y.powerset.filter (fun B => B.card ≤ r - 2)).image (fun B => XLast ∪ B))

/-- Union of `H_i` over `i : Fin r`. -/
def HUnion : Finset (Finset (Ground r m mLast)) :=
  Finset.univ.biUnion (H (m := m) (mLast := mLast))

/-- The complementary family `Fbar`. -/
def Fbar : Finset (Finset (Ground r m mLast)) :=
  HUnion ∪ HLast

lemma inter_union_of_disjoint {α : Type*} [DecidableEq α] {U V A B : Finset α}
    (hUV : Disjoint U V) (hA : A ⊆ U) (hB : B ⊆ V) :
    (A ∪ B) ∩ U = A ∧ (A ∪ B) ∩ V = B := by
  constructor
  · ext g
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hA' | hB', hU⟩
      · exact hA'
      · exact False.elim (Finset.disjoint_left.mp hUV hU (hB hB'))
    · intro hA'
      exact ⟨Or.inl hA', hA hA'⟩
  · ext g
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hA' | hB', hV⟩
      · exact False.elim (Finset.disjoint_left.mp hUV (hA hA') hV)
      · exact hB'
    · intro hB'
      exact ⟨Or.inr hB', hB hB'⟩

lemma mem_H_iff (i : Fin r) (S : Finset (Ground r m mLast)) :
    S ∈ H i ↔ S = X i ∨ (S ⊆ X i ∪ {Ground.y i, Ground.z} ∧ ¬ X i ⊆ S) := by
  simp only [H, mem_insert, mem_image, mem_product, mem_erase, mem_powerset]
  constructor
  · rintro (rfl | ⟨⟨A, B⟩, ⟨⟨hAne, hA⟩, hB⟩, rfl⟩)
    · exact Or.inl rfl
    · dsimp only at hAne hA hB ⊢
      right
      refine ⟨Finset.union_subset_union hA hB, ?_⟩
      intro hsub
      have h1 := (inter_union_of_disjoint (disjoint_X_yz i) hA hB).1
      have : X i ⊆ A := by
        rw [← h1]
        exact Finset.subset_inter hsub Subset.rfl
      exact hAne (Finset.Subset.antisymm hA this)
  · rintro (rfl | ⟨hsub, hnot⟩)
    · exact Or.inl rfl
    · right
      refine ⟨(S ∩ X i, S ∩ {Ground.y i, Ground.z}), ⟨⟨?_, inter_subset_right⟩, inter_subset_right⟩, ?_⟩
      · intro heq
        apply hnot
        rw [← heq]
        exact inter_subset_left
      · ext g
        simp only [mem_union, mem_inter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hg
          rcases mem_union.mp (hsub hg) with h1 | h2
          · exact Or.inl ⟨hg, h1⟩
          · exact Or.inr ⟨hg, h2⟩

lemma mem_HLast_iff (S : Finset (Ground r m mLast)) :
    S ∈ (HLast : Finset (Finset (Ground r m mLast))) ↔
      S ⊆ XLast ∪ Y ∧ (XLast ⊆ S → (S ∩ Y).card ≤ r - 2) := by
  simp only [HLast, mem_union, mem_image, mem_product, mem_erase, mem_powerset, mem_filter]
  constructor
  · rintro (⟨⟨A, B⟩, ⟨⟨hAne, hA⟩, hB⟩, rfl⟩ | ⟨B, ⟨hB, hBcard⟩, rfl⟩)
    · dsimp only at hAne hA hB ⊢
      refine ⟨Finset.union_subset_union hA hB, ?_⟩
      intro hsub
      have h1 := (inter_union_of_disjoint disjoint_XLast_Y hA hB).1
      have : XLast ⊆ A := by
        rw [← h1]
        exact Finset.subset_inter hsub Subset.rfl
      exact False.elim (hAne (Finset.Subset.antisymm hA this))
    · refine ⟨Finset.union_subset_union Subset.rfl hB, ?_⟩
      intro _
      rw [(inter_union_of_disjoint disjoint_XLast_Y Subset.rfl hB).2]
      exact hBcard
  · rintro ⟨hsub, hcond⟩
    by_cases hX : XLast ⊆ S
    · right
      refine ⟨S ∩ Y, ⟨inter_subset_right, hcond hX⟩, ?_⟩
      ext g
      simp only [mem_union, mem_inter]
      constructor
      · rintro (hg | ⟨hg, _⟩)
        · exact hX hg
        · exact hg
      · intro hg
        rcases mem_union.mp (hsub hg) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨hg, h2⟩
    · left
      refine ⟨(S ∩ XLast, S ∩ Y), ⟨⟨?_, inter_subset_right⟩, inter_subset_right⟩, ?_⟩
      · intro heq
        apply hX
        rw [← heq]
        exact inter_subset_left
      · ext g
        simp only [mem_union, mem_inter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hg
          rcases mem_union.mp (hsub hg) with h1 | h2
          · exact Or.inl ⟨hg, h1⟩
          · exact Or.inr ⟨hg, h2⟩

lemma X_mem_H (i : Fin r) : X (m := m) (mLast := mLast) i ∈ H i :=
  (mem_H_iff i _).mpr (Or.inl rfl)

lemma H_subset_X_yz {i : Fin r} {S : Finset (Ground r m mLast)} (hS : S ∈ H i) :
    S ⊆ X i ∪ {Ground.y i, Ground.z} := by
  rcases (mem_H_iff i S).mp hS with rfl | ⟨hsub, _⟩
  · exact subset_union_left
  · exact hsub

/-! ## Claim 3: Exact cardinality of `Fbar` -/

lemma add_one_le_two_pow (d : ℕ) : d + 1 ≤ 2 ^ d := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

lemma card_H (i : Fin r) :
    (H (m := m) (mLast := mLast) i).card = 4 * 2 ^ (m i) - 3 := by
  set D : Finset (Finset (Ground r m mLast) × Finset (Ground r m mLast)) :=
    (X i).powerset.erase (X i) ×ˢ ({Ground.y i, Ground.z} : Finset _).powerset
  have hnotmem : X (m := m) (mLast := mLast) i ∉ D.image (fun p => p.1 ∪ p.2) := by
    simp only [D, mem_image, mem_product, mem_erase, mem_powerset]
    rintro ⟨⟨A, B⟩, ⟨⟨hAne, hA⟩, hB⟩, heq⟩
    dsimp only at hAne hA hB heq
    have h1 := (inter_union_of_disjoint (disjoint_X_yz i) hA hB).1
    rw [heq, inter_self] at h1
    exact hAne h1.symm
  have hinj : Set.InjOn (fun p : Finset (Ground r m mLast) × Finset (Ground r m mLast) => p.1 ∪ p.2)
      (D : Set _) := by
    rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
    simp only [D, mem_coe, mem_product, mem_erase, mem_powerset] at h₁ h₂
    have e1 := inter_union_of_disjoint (disjoint_X_yz i) h₁.1.2 h₁.2
    have e2 := inter_union_of_disjoint (disjoint_X_yz i) h₂.1.2 h₂.2
    dsimp only at heq
    rw [heq] at e1
    exact Prod.ext (e1.1.symm.trans e2.1) (e1.2.symm.trans e2.2)
  change (insert (X i) (D.image (fun p => p.1 ∪ p.2))).card = _
  rw [card_insert_of_notMem hnotmem, card_image_of_injOn hinj]
  have hD : D.card = (2 ^ (m i) - 1) * 4 := by
    rw [card_product, card_erase_of_mem (mem_powerset.mpr Subset.rfl), card_powerset, card_X,
      card_powerset, card_pair (by intro h; cases h)]
    rfl
  rw [hD]
  have hpow : 1 ≤ 2 ^ (m i) := Nat.one_le_pow _ _ (by decide)
  omega

lemma card_filter_le_sub_two (hr : 2 ≤ r) :
    ((Y : Finset (Ground r m mLast)).powerset.filter (fun B => B.card ≤ r - 2)).card =
      2 ^ r - (r + 1) := by
  have hcompl : (Y : Finset (Ground r m mLast)).powerset.filter (fun B => ¬ B.card ≤ r - 2) =
      insert Y (Y.image (fun y => Y.erase y)) := by
    ext B
    simp only [mem_filter, mem_powerset, not_le, mem_insert, mem_image]
    constructor
    · rintro ⟨hBY, hcard⟩
      have hle : B.card ≤ r := by simpa [card_Y] using card_le_card hBY
      have hcases : B.card = r ∨ B.card = r - 1 := by omega
      rcases hcases with hr_eq | hr_sub
      · left
        exact eq_of_subset_of_card_le hBY (by rw [card_Y, hr_eq])
      · right
        have hsdiff : (Y \ B).card = 1 := by
          have hadd := card_sdiff_add_card_eq_card hBY
          rw [card_Y, hr_sub] at hadd
          omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hsdiff
        have hyY : y ∈ Y := (mem_sdiff.mp (hy ▸ mem_singleton_self y)).1
        refine ⟨y, hyY, ?_⟩
        ext g
        simp only [mem_erase]
        constructor
        · rintro ⟨hne, hgY⟩
          by_contra hgB
          have : g ∈ Y \ B := mem_sdiff.mpr ⟨hgY, hgB⟩
          rw [hy, mem_singleton] at this
          exact hne this
        · intro hgB
          refine ⟨?_, hBY hgB⟩
          intro hgy
          subst hgy
          have : g ∈ Y \ B := hy ▸ mem_singleton_self g
          exact (mem_sdiff.mp this).2 hgB
    · rintro (rfl | ⟨y, hyY, rfl⟩)
      · exact ⟨Subset.rfl, by rw [card_Y]; omega⟩
      · refine ⟨erase_subset y Y, ?_⟩
        rw [card_erase_of_mem hyY, card_Y]
        omega
  have hYnot : (Y : Finset (Ground r m mLast)) ∉ Y.image (fun y => Y.erase y) := by
    simp only [mem_image]
    rintro ⟨y, hyY, heq⟩
    have := congrArg Finset.card heq
    rw [card_erase_of_mem hyY, card_Y] at this
    omega
  have hinj : Set.InjOn (fun y => (Y : Finset (Ground r m mLast)).erase y)
      ((Y : Finset (Ground r m mLast)) : Set _) := by
    intro y₁ hy₁ y₂ hy₂ heq
    dsimp only at heq
    by_contra hne
    have : y₁ ∈ Y.erase y₂ := mem_erase.mpr ⟨hne, hy₁⟩
    rw [← heq] at this
    exact (mem_erase.mp this).1 rfl
  have hcard_compl :
      ((Y : Finset (Ground r m mLast)).powerset.filter (fun B => ¬ B.card ≤ r - 2)).card = r + 1 := by
    rw [hcompl, card_insert_of_notMem hYnot, card_image_of_injOn hinj, card_Y]
  have htot := card_filter_add_card_filter_not (s := (Y : Finset (Ground r m mLast)).powerset)
    (fun B => B.card ≤ r - 2)
  rw [card_powerset, card_Y, hcard_compl] at htot
  omega

lemma card_HLast (hr : 2 ≤ r) :
    (HLast (r := r) (m := m) (mLast := mLast)).card = 2 ^ r * 2 ^ mLast - (r + 1) := by
  set DL : Finset (Finset (Ground r m mLast) × Finset (Ground r m mLast)) :=
    XLast.powerset.erase XLast ×ˢ Y.powerset
  set DR : Finset (Finset (Ground r m mLast)) :=
    Y.powerset.filter (fun B => B.card ≤ r - 2)
  set L := DL.image (fun p => p.1 ∪ p.2)
  set R := DR.image (fun B => XLast ∪ B)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro S hSL hSR
    simp only [L, DL, mem_image, mem_product, mem_erase, mem_powerset] at hSL
    simp only [R, DR, mem_image, mem_filter, mem_powerset] at hSR
    rcases hSL with ⟨⟨A, B₁⟩, ⟨⟨hAne, hA⟩, hB₁⟩, rfl⟩
    rcases hSR with ⟨B₂, ⟨hB₂, _⟩, heq⟩
    dsimp only at hAne hA hB₁ heq
    have h1 := (inter_union_of_disjoint disjoint_XLast_Y hA hB₁).1
    have h2 := (inter_union_of_disjoint disjoint_XLast_Y Subset.rfl hB₂).1
    rw [← heq] at h1
    exact hAne (h1.symm.trans h2)
  have hinjL : Set.InjOn (fun p : Finset (Ground r m mLast) × Finset (Ground r m mLast) => p.1 ∪ p.2)
      (DL : Set _) := by
    rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
    simp only [DL, mem_coe, mem_product, mem_erase, mem_powerset] at h₁ h₂
    have e1 := inter_union_of_disjoint disjoint_XLast_Y h₁.1.2 h₁.2
    have e2 := inter_union_of_disjoint disjoint_XLast_Y h₂.1.2 h₂.2
    dsimp only at heq
    rw [heq] at e1
    exact Prod.ext (e1.1.symm.trans e2.1) (e1.2.symm.trans e2.2)
  have hinjR : Set.InjOn (fun B : Finset (Ground r m mLast) => XLast ∪ B) (DR : Set _) := by
    intro B₁ h₁ B₂ h₂ heq
    simp only [DR, mem_coe, mem_filter, mem_powerset] at h₁ h₂
    have e1 := (inter_union_of_disjoint disjoint_XLast_Y Subset.rfl h₁.1).2
    have e2 := (inter_union_of_disjoint disjoint_XLast_Y Subset.rfl h₂.1).2
    dsimp only at heq
    rw [heq] at e1
    exact e1.symm.trans e2
  have hLcard : L.card = (2 ^ mLast - 1) * 2 ^ r := by
    rw [card_image_of_injOn hinjL, card_product,
      card_erase_of_mem (mem_powerset.mpr Subset.rfl), card_powerset, card_powerset,
      card_XLast, card_Y]
  have hRcard : R.card = 2 ^ r - (r + 1) := by
    rw [card_image_of_injOn hinjR, card_filter_le_sub_two hr]
  have hpowM : 1 ≤ 2 ^ mLast := Nat.one_le_pow _ _ (by decide)
  have hpowR : r + 1 ≤ 2 ^ r := add_one_le_two_pow r
  calc (HLast (r := r) (m := m) (mLast := mLast)).card
      = L.card + R.card := card_union_of_disjoint hdisj
    _ = (2 ^ mLast - 1) * 2 ^ r + (2 ^ r - (r + 1)) := by rw [hLcard, hRcard]
    _ = 2 ^ r * 2 ^ mLast - (r + 1) := by
      have h1 : (2 ^ mLast - 1) * 2 ^ r + 2 ^ r = 2 ^ r * 2 ^ mLast := by
        calc (2 ^ mLast - 1) * 2 ^ r + 2 ^ r
            = (2 ^ mLast - 1 + 1) * 2 ^ r := by ring
          _ = 2 ^ mLast * 2 ^ r := by rw [Nat.sub_add_cancel hpowM]
          _ = 2 ^ r * 2 ^ mLast := Nat.mul_comm _ _
      omega

def sharedZ : Finset (Finset (Ground r m mLast)) :=
  {∅, {Ground.z}}

lemma card_sharedZ : (sharedZ (r := r) (m := m) (mLast := mLast)).card = 2 := by
  rw [sharedZ, card_pair]
  intro h
  exact Finset.singleton_ne_empty Ground.z h.symm

lemma sharedZ_subset_H (i : Fin r) (hm : 1 ≤ m i) :
    sharedZ ⊆ H (m := m) (mLast := mLast) i := by
  intro S hS
  simp only [sharedZ, mem_insert, mem_singleton] at hS
  rw [mem_H_iff]
  right
  rcases hS with rfl | rfl
  · refine ⟨empty_subset _, ?_⟩
    intro hsub
    have hcard := card_le_card hsub
    rw [card_X, card_empty] at hcard
    omega
  · refine ⟨singleton_subset_iff.mpr (mem_union_right _ (by simp)), ?_⟩
    intro hsub
    have hx := hsub (x_mem_X i ⟨0, by omega⟩)
    simp at hx

lemma disjoint_H_sdiff_sharedZ {i j : Fin r} (hij : i ≠ j) :
    Disjoint (H (m := m) (mLast := mLast) i \ sharedZ) (H j \ sharedZ) := by
  rw [Finset.disjoint_left]
  intro S h1 h2
  rcases mem_sdiff.mp h1 with ⟨hi, hnot⟩
  rcases mem_sdiff.mp h2 with ⟨hj, _⟩
  apply hnot
  have hsub1 := H_subset_X_yz hi
  have hsub2 := H_subset_X_yz hj
  have hsubZ : S ⊆ {Ground.z} := by
    intro g hg
    have g1 := hsub1 hg
    have g2 := hsub2 hg
    simp only [mem_union, mem_insert, mem_singleton] at g1 g2
    rcases g1 with gx | rfl | rfl
    · rcases g2 with gx2 | h | h
      · exact False.elim (Finset.disjoint_left.mp (disjoint_X_X hij) gx gx2)
      · rw [h] at gx; rcases mem_X.mp gx with ⟨_, hh⟩; cases hh
      · rw [h] at gx; exact False.elim (z_not_mem_X i gx)
    · rcases g2 with gx2 | h | h
      · rcases mem_X.mp gx2 with ⟨_, hh⟩; cases hh
      · cases h; exact False.elim (hij rfl)
      · cases h
    · exact mem_singleton_self _
  rw [sharedZ, mem_insert, mem_singleton]
  exact Finset.subset_singleton_iff.mp hsubZ

lemma card_HUnion (hr : 2 ≤ r) (hm : ∀ i, 1 ≤ m i) :
    (HUnion (r := r) (m := m) (mLast := mLast)).card + 5 * r =
      2 + 4 * ∑ i : Fin r, 2 ^ (m i) := by
  have hshared_sub : sharedZ ⊆ (HUnion (r := r) (m := m) (mLast := mLast)) := by
    intro S hS
    rw [HUnion, mem_biUnion]
    exact ⟨⟨0, by omega⟩, mem_univ _, sharedZ_subset_H ⟨0, by omega⟩ (hm _) hS⟩
  have hsdiff_eq : (HUnion (r := r) (m := m) (mLast := mLast)) \ sharedZ =
      Finset.univ.biUnion (fun i : Fin r => H i \ sharedZ) := by
    ext S
    simp only [HUnion, mem_sdiff, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi⟩, hnot⟩
      exact ⟨i, hi, hnot⟩
    · rintro ⟨i, hi, hnot⟩
      exact ⟨⟨i, hi⟩, hnot⟩
  have hcard_sdiff : ((HUnion (r := r) (m := m) (mLast := mLast)) \ sharedZ).card =
      ∑ i : Fin r, (4 * 2 ^ (m i) - 5) := by
    rw [hsdiff_eq, card_biUnion (fun i _ j _ hij => disjoint_H_sdiff_sharedZ hij)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hadd := card_sdiff_add_card_eq_card (sharedZ_subset_H (mLast := mLast) i (hm i))
    rw [card_H i, card_sharedZ] at hadd
    omega
  have hcard_add : ((HUnion (r := r) (m := m) (mLast := mLast)) \ sharedZ).card +
      sharedZ.card = HUnion.card :=
    card_sdiff_add_card_eq_card hshared_sub
  have hsum_add : (∑ i : Fin r, (4 * 2 ^ (m i) - 5)) + 5 * r = 4 * ∑ i : Fin r, 2 ^ (m i) := by
    have hle : ∀ i : Fin r, 5 ≤ 4 * 2 ^ (m i) := by
      intro i
      have : 2 ≤ 2 ^ (m i) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m i) := Nat.pow_le_pow_right (by decide) (hm i)
      omega
    calc (∑ i : Fin r, (4 * 2 ^ (m i) - 5)) + 5 * r
        = (∑ i : Fin r, (4 * 2 ^ (m i) - 5)) + ∑ _i : Fin r, 5 := by
          simp [Finset.sum_const, Nat.mul_comm]
      _ = ∑ i : Fin r, ((4 * 2 ^ (m i) - 5) + 5) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin r, 4 * 2 ^ (m i) :=
          Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hle i))
      _ = 4 * ∑ i : Fin r, 2 ^ (m i) := (Finset.mul_sum ..).symm
  rw [card_sharedZ, hcard_sdiff] at hcard_add
  omega

lemma inter_HUnion_HLast (hr : 2 ≤ r) (hm : ∀ i, 1 ≤ m i) (hmLast : 1 ≤ mLast) :
    (HUnion (r := r) (m := m) (mLast := mLast)) ∩ HLast =
      insert ∅ (Finset.univ.image (fun i : Fin r => ({Ground.y i} : Finset _))) := by
  ext S
  simp only [mem_inter, HUnion, mem_biUnion, mem_univ, true_and, mem_insert, mem_image]
  constructor
  · rintro ⟨⟨i, hi⟩, hLast⟩
    have hsub1 := H_subset_X_yz hi
    have hsub2 := ((mem_HLast_iff S).mp hLast).1
    have hsub : S ⊆ {Ground.y i} := by
      intro g hg
      have g1 := hsub1 hg
      have g2 := hsub2 hg
      simp only [mem_union, mem_insert, mem_singleton] at g1 g2
      rcases g1 with gx | rfl | rfl
      · rcases g2 with gxL | gy
        · exact False.elim (Finset.disjoint_left.mp (disjoint_X_XLast i) gx gxL)
        · exact False.elim (Finset.disjoint_left.mp (disjoint_X_Y i) gx gy)
      · exact mem_singleton_self _
      · rcases g2 with gxL | gy
        · exact False.elim (z_not_mem_XLast gxL)
        · exact False.elim (z_not_mem_Y gy)
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · refine ⟨⟨⟨0, by omega⟩, ?_⟩, ?_⟩
      · rw [mem_H_iff]; right
        refine ⟨empty_subset _, fun h => ?_⟩
        have := card_le_card h; rw [card_X, card_empty] at this
        have := hm ⟨0, by omega⟩; omega
      · rw [mem_HLast_iff]
        refine ⟨empty_subset _, fun h => ?_⟩
        have := card_le_card h; rw [card_XLast, card_empty] at this; omega
    · refine ⟨⟨i, ?_⟩, ?_⟩
      · rw [mem_H_iff]; right
        refine ⟨singleton_subset_iff.mpr (mem_union_right _ (by simp)), fun h => ?_⟩
        have := h (x_mem_X i ⟨0, by have := hm i; omega⟩)
        simp at this
      · rw [mem_HLast_iff]
        refine ⟨singleton_subset_iff.mpr (mem_union_right _ (y_mem_Y i)), fun h => ?_⟩
        have := h (xLast_mem_XLast ⟨0, by omega⟩)
        simp at this

lemma card_inter_HUnion_HLast (hr : 2 ≤ r) (hm : ∀ i, 1 ≤ m i) (hmLast : 1 ≤ mLast) :
    ((HUnion (r := r) (m := m) (mLast := mLast)) ∩ HLast).card = r + 1 := by
  rw [inter_HUnion_HLast hr hm hmLast]
  have hnot : (∅ : Finset (Ground r m mLast)) ∉
      Finset.univ.image (fun i : Fin r => ({Ground.y i} : Finset _)) := by
    simp only [mem_image, mem_univ, true_and]
    rintro ⟨i, h⟩
    exact Finset.singleton_ne_empty _ h
  have hinj : Function.Injective (fun i : Fin r => ({Ground.y i} : Finset (Ground r m mLast))) := by
    intro i j h
    dsimp only at h
    have hmem : Ground.y i ∈ ({Ground.y j} : Finset (Ground r m mLast)) := by
      rw [← h]; exact mem_singleton_self _
    rw [mem_singleton] at hmem
    cases hmem; rfl
  rw [card_insert_of_notMem hnot, card_image_of_injective _ hinj, card_fin]

lemma card_Fbar (hr : 2 ≤ r) (hm : ∀ i, 1 ≤ m i) (hmLast : 1 ≤ mLast) :
    (Fbar (r := r) (m := m) (mLast := mLast)).card =
      4 * (∑ i : Fin r, 2 ^ (m i)) + 2 ^ r * 2 ^ mLast - 7 * r := by
  have hU := card_union_add_card_inter (HUnion (r := r) (m := m) (mLast := mLast)) HLast
  have hHU := card_HUnion (mLast := mLast) hr hm
  have hHL := card_HLast (m := m) (mLast := mLast) hr
  have hI := card_inter_HUnion_HLast (m := m) (mLast := mLast) hr hm hmLast
  have hpowM : 1 ≤ 2 ^ mLast := Nat.one_le_pow _ _ (by decide)
  have hpowR : r + 1 ≤ 2 ^ r := add_one_le_two_pow r
  have hmul : r + 1 ≤ 2 ^ r * 2 ^ mLast :=
    hpowR.trans (Nat.le_mul_of_pos_right _ hpowM)
  change (HUnion ∪ HLast).card = _
  omega

/-! ## Claim 4: No `r + 2` sets in `Fbar` cover `Ground` -/

lemma mem_H_of_mem_X {S : Finset (Ground r m mLast)} (hS : S ∈ Fbar)
    {i : Fin r} {j : Fin (m i)} (hx : Ground.x i j ∈ S) : S ∈ H i := by
  rcases mem_union.mp hS with hU | hL
  · rcases mem_biUnion.mp hU with ⟨i', _, hi'⟩
    have hsub := H_subset_X_yz hi' hx
    simp only [mem_union, mem_insert, mem_singleton] at hsub
    rcases hsub with hX' | h | h
    · rcases mem_X.mp hX' with ⟨_, heq⟩
      cases heq
      exact hi'
    · cases h
    · cases h
  · have hsub := ((mem_HLast_iff S).mp hL).1 hx
    rcases mem_union.mp hsub with hXL | hY
    · rcases mem_XLast.mp hXL with ⟨_, heq⟩; cases heq
    · rcases mem_Y.mp hY with ⟨_, heq⟩; cases heq

lemma mem_HLast_of_mem_XLast {S : Finset (Ground r m mLast)} (hS : S ∈ Fbar)
    {j : Fin mLast} (hx : Ground.xLast j ∈ S) : S ∈ HLast := by
  rcases mem_union.mp hS with hU | hL
  · rcases mem_biUnion.mp hU with ⟨i', _, hi'⟩
    have hsub := H_subset_X_yz hi' hx
    simp only [mem_union, mem_insert, mem_singleton] at hsub
    rcases hsub with hX' | h | h
    · rcases mem_X.mp hX' with ⟨_, heq⟩; cases heq
    · cases h
    · cases h
  · exact hL

lemma not_mem_X_of_mem_H_ne {i j : Fin r} (hij : i ≠ j) {S : Finset (Ground r m mLast)}
    (hS : S ∈ H j) {a : Fin (m i)} : Ground.x i a ∉ S := by
  intro hx
  have hsub := H_subset_X_yz hS hx
  simp only [mem_union, mem_insert, mem_singleton] at hsub
  rcases hsub with hX | h | h
  · rcases mem_X.mp hX with ⟨_, heq⟩; cases heq; exact hij rfl
  · cases h
  · cases h

lemma not_mem_X_of_mem_HLast {i : Fin r} {S : Finset (Ground r m mLast)}
    (hS : S ∈ HLast) {a : Fin (m i)} : Ground.x i a ∉ S := by
  intro hx
  have hsub := ((mem_HLast_iff S).mp hS).1 hx
  rcases mem_union.mp hsub with hXL | hY
  · rcases mem_XLast.mp hXL with ⟨_, heq⟩; cases heq
  · rcases mem_Y.mp hY with ⟨_, heq⟩; cases heq

lemma not_mem_XLast_of_mem_H {i : Fin r} {S : Finset (Ground r m mLast)}
    (hS : S ∈ H i) {a : Fin mLast} : Ground.xLast a ∉ S := by
  intro hx
  have hsub := H_subset_X_yz hS hx
  simp only [mem_union, mem_insert, mem_singleton] at hsub
  rcases hsub with hX | h | h
  · rcases mem_X.mp hX with ⟨_, heq⟩; cases heq
  · cases h
  · cases h

lemma no_cover_Fbar (hr : 2 ≤ r) (hm : ∀ i, 1 ≤ m i) (hmLast : 1 ≤ mLast)
    (B : Finset (Finset (Ground r m mLast))) (hBF : B ⊆ Fbar) (hBcard : B.card ≤ r + 2) :
    B.biUnion id ≠ Finset.univ := by
  intro hcov
  have hcover : ∀ g : Ground r m mLast, ∃ S ∈ B, g ∈ S := by
    intro g
    have : g ∈ B.biUnion id := hcov ▸ mem_univ g
    simpa [mem_biUnion] using this
  have hTi_ex : ∀ i : Fin r, ∃ S ∈ B, Ground.x i ⟨0, hm i⟩ ∈ S := fun i => hcover _
  choose Ti hTiB hTix using hTi_ex
  obtain ⟨TLast, hTLastB, hTLastx⟩ := hcover (Ground.xLast ⟨0, hmLast⟩)
  have hTiH : ∀ i : Fin r, Ti i ∈ H i := fun i => mem_H_of_mem_X (hBF (hTiB i)) (hTix i)
  have hTLastH : TLast ∈ HLast := mem_HLast_of_mem_XLast (hBF hTLastB) hTLastx
  have hTi_inj : Function.Injective Ti := by
    intro i j heq
    by_contra hij
    have hx := hTix i
    rw [heq] at hx
    exact not_mem_X_of_mem_H_ne hij (hTiH j) hx
  have hTLast_not : TLast ∉ Finset.univ.image Ti := by
    simp only [mem_image, mem_univ, true_and]
    rintro ⟨i, heq⟩
    have hx := hTLastx
    rw [← heq] at hx
    exact not_mem_XLast_of_mem_H (hTiH i) hx
  let B₀ : Finset (Finset (Ground r m mLast)) := insert TLast (Finset.univ.image Ti)
  have hB₀sub : B₀ ⊆ B := by
    intro S hS
    rcases mem_insert.mp hS with rfl | hmem
    · exact hTLastB
    · rcases mem_image.mp hmem with ⟨i, _, rfl⟩
      exact hTiB i
  have hB₀card : B₀.card = r + 1 := by
    rw [card_insert_of_notMem hTLast_not, card_image_of_injective _ hTi_inj, card_fin]
  have hrest_card : (B \ B₀).card ≤ 1 := by
    have hadd := card_sdiff_add_card_eq_card hB₀sub
    rw [hB₀card] at hadd
    omega
  by_cases hcase : ∃ S ∈ B \ B₀, S ∈ HLast
  · -- Case 2: the unique extra set S lies in HLast, so z is not covered.
    rcases hcase with ⟨S, hSdiff, hSHLast⟩
    have hBeq : B = insert S B₀ := by
      have hsub1 : insert S B₀ ⊆ B := insert_subset (mem_sdiff.mp hSdiff).1 hB₀sub
      have hSnot : S ∉ B₀ := (mem_sdiff.mp hSdiff).2
      exact (eq_of_subset_of_card_le hsub1 (by
        rw [card_insert_of_notMem hSnot, hB₀card]
        exact hBcard)).symm
    have hTi_eq_X : ∀ i : Fin r, Ti i = X i := by
      intro i
      have hsubX : X i ⊆ Ti i := by
        intro g hg
        rcases mem_X.mp hg with ⟨a, rfl⟩
        obtain ⟨U, hUB, hgx⟩ := hcover (Ground.x i a)
        rw [hBeq] at hUB
        rcases mem_insert.mp hUB with hUS | hUB₀
        · rw [hUS] at hgx
          exact False.elim (not_mem_X_of_mem_HLast hSHLast hgx)
        · rcases mem_insert.mp hUB₀ with hUT | hUim
          · rw [hUT] at hgx
            exact False.elim (not_mem_X_of_mem_HLast hTLastH hgx)
          · rcases mem_image.mp hUim with ⟨j, _, rfl⟩
            by_cases hij : i = j
            · subst hij; exact hgx
            · exact False.elim (not_mem_X_of_mem_H_ne hij (hTiH j) hgx)
      rcases (mem_H_iff i (Ti i)).mp (hTiH i) with heq | ⟨_, hnot⟩
      · exact heq
      · exact False.elim (hnot hsubX)
    obtain ⟨U, hUB, hzU⟩ := hcover Ground.z
    rw [hBeq] at hUB
    rcases mem_insert.mp hUB with hUS | hUB₀
    · rw [hUS] at hzU
      have hsub := ((mem_HLast_iff S).mp hSHLast).1 hzU
      rcases mem_union.mp hsub with h1 | h2
      · exact z_not_mem_XLast h1
      · exact z_not_mem_Y h2
    · rcases mem_insert.mp hUB₀ with hUT | hUim
      · rw [hUT] at hzU
        have hsub := ((mem_HLast_iff TLast).mp hTLastH).1 hzU
        rcases mem_union.mp hsub with h1 | h2
        · exact z_not_mem_XLast h1
        · exact z_not_mem_Y h2
      · rcases mem_image.mp hUim with ⟨j, _, rfl⟩
        rw [hTi_eq_X j] at hzU
        exact z_not_mem_X j hzU
  · -- Case 1: no set in B \ B₀ lies in HLast.
    push Not at hcase
    have hXLast_sub : XLast ⊆ TLast := by
      intro g hg
      rcases mem_XLast.mp hg with ⟨a, rfl⟩
      obtain ⟨U, hUB, hgx⟩ := hcover (Ground.xLast a)
      by_cases hU₀ : U ∈ B₀
      · rcases mem_insert.mp hU₀ with rfl | hUim
        · exact hgx
        · rcases mem_image.mp hUim with ⟨j, _, rfl⟩
          exact False.elim (not_mem_XLast_of_mem_H (hTiH j) hgx)
      · have hUdiff : U ∈ B \ B₀ := mem_sdiff.mpr ⟨hUB, hU₀⟩
        exact False.elim (hcase U hUdiff (mem_HLast_of_mem_XLast (hBF hUB) hgx))
    have hTL_Y : (TLast ∩ Y).card ≤ r - 2 :=
      ((mem_HLast_iff TLast).mp hTLastH).2 hXLast_sub
    have ht_ex : ∃ t : Fin r, ∀ S ∈ B \ B₀, S ∈ H t := by
      by_cases hemp : (B \ B₀).Nonempty
      · rcases hemp with ⟨S, hSdiff⟩
        have hSmem : S ∈ Fbar := hBF (mem_sdiff.mp hSdiff).1
        have hSU : S ∈ HUnion := (mem_union.mp hSmem).resolve_right (hcase S hSdiff)
        rcases mem_biUnion.mp hSU with ⟨t, _, hSt⟩
        refine ⟨t, fun S' hS' => ?_⟩
        have heq : S' = S := Finset.card_le_one.mp hrest_card S' hS' S hSdiff
        rwa [heq]
      · refine ⟨⟨0, by omega⟩, fun S hS => False.elim (hemp ⟨S, hS⟩)⟩
    rcases ht_ex with ⟨t, ht⟩
    have hTi_eq_X : ∀ i : Fin r, i ≠ t → Ti i = X i := by
      intro i hit
      have hsubX : X i ⊆ Ti i := by
        intro g hg
        rcases mem_X.mp hg with ⟨a, rfl⟩
        obtain ⟨U, hUB, hgx⟩ := hcover (Ground.x i a)
        by_cases hU₀ : U ∈ B₀
        · rcases mem_insert.mp hU₀ with rfl | hUim
          · exact False.elim (not_mem_X_of_mem_HLast hTLastH hgx)
          · rcases mem_image.mp hUim with ⟨j, _, rfl⟩
            by_cases hij : i = j
            · subst hij; exact hgx
            · exact False.elim (not_mem_X_of_mem_H_ne hij (hTiH j) hgx)
        · have hUt := ht U (mem_sdiff.mpr ⟨hUB, hU₀⟩)
          exact False.elim (not_mem_X_of_mem_H_ne hit hUt hgx)
      rcases (mem_H_iff i (Ti i)).mp (hTiH i) with heq | ⟨_, hnot⟩
      · exact heq
      · exact False.elim (hnot hsubX)
    have hY_sub : (Y : Finset (Ground r m mLast)) ⊆ insert (Ground.y t) (TLast ∩ Y) := by
      intro g hgY
      obtain ⟨U, hUB, hgU⟩ := hcover g
      have hmem_t : ∀ V : Finset (Ground r m mLast), V ∈ H t → g ∈ V → g = Ground.y t := by
        intro V hVt hgV
        have hsub := H_subset_X_yz hVt hgV
        simp only [mem_union, mem_insert, mem_singleton] at hsub
        rcases hsub with hXt | rfl | rfl
        · exact False.elim (Finset.disjoint_left.mp (disjoint_X_Y t) hXt hgY)
        · rfl
        · exact False.elim (z_not_mem_Y hgY)
      by_cases hU₀ : U ∈ B₀
      · rcases mem_insert.mp hU₀ with rfl | hUim
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hgU, hgY⟩)
        · rcases mem_image.mp hUim with ⟨j, _, rfl⟩
          by_cases hjt : j = t
          · subst hjt
            exact mem_insert.mpr (Or.inl (hmem_t (Ti j) (hTiH j) hgU))
          · rw [hTi_eq_X j hjt] at hgU
            exact False.elim (Finset.disjoint_left.mp (disjoint_X_Y j) hgU hgY)
      · exact mem_insert.mpr (Or.inl (hmem_t U (ht U (mem_sdiff.mpr ⟨hUB, hU₀⟩)) hgU))
    have hcardY := card_le_card hY_sub
    have hcardIns := card_insert_le (Ground.y t) (TLast ∩ Y)
    rw [card_Y] at hcardY
    omega

/-! ## Claim 5: Every `T ∉ Fbar` is covered together with `≤ r + 1` sets from `Fbar` -/

lemma erase_X_union_mem_H (i : Fin r) (j : Fin (m i)) (B : Finset (Ground r m mLast))
    (hB : B ⊆ {Ground.y i, Ground.z}) :
    (X (m := m) (mLast := mLast) i).erase (Ground.x i j) ∪ B ∈ H i := by
  rw [mem_H_iff]
  right
  refine ⟨Finset.union_subset_union (erase_subset _ _) hB, ?_⟩
  intro hsub
  have hx := hsub (x_mem_X i j)
  rcases mem_union.mp hx with h1 | h2
  · exact (mem_erase.mp h1).1 rfl
  · have := hB h2; simp at this

lemma yz_mem_H (i : Fin r) (hm : 1 ≤ m i) :
    ({Ground.y i, Ground.z} : Finset (Ground r m mLast)) ∈ H i := by
  rw [mem_H_iff]
  right
  refine ⟨subset_union_right, ?_⟩
  intro hsub
  have hx := hsub (x_mem_X i ⟨0, hm⟩)
  simp at hx

lemma XLast_union_Y_erase_two_mem_HLast {i j : Fin r} (hij : i ≠ j) :
    XLast ∪ ((Y : Finset (Ground r m mLast)).erase (Ground.y i)).erase (Ground.y j) ∈ HLast := by
  rw [mem_HLast_iff]
  refine ⟨Finset.union_subset_union Subset.rfl ((erase_subset _ _).trans (erase_subset _ _)), ?_⟩
  intro _
  have hsub : ((Y : Finset (Ground r m mLast)).erase (Ground.y i)).erase (Ground.y j) ⊆ Y :=
    (erase_subset _ _).trans (erase_subset _ _)
  rw [(inter_union_of_disjoint disjoint_XLast_Y Subset.rfl hsub).2]
  have hyj : Ground.y j ∈ (Y : Finset (Ground r m mLast)).erase (Ground.y i) :=
    mem_erase.mpr ⟨fun h => hij (by cases h; rfl), y_mem_Y j⟩
  rw [card_erase_of_mem hyj, card_erase_of_mem (y_mem_Y i), card_Y]
  omega

lemma XLast_erase_union_Y_mem_HLast (j : Fin mLast) :
    (XLast : Finset (Ground r m mLast)).erase (Ground.xLast j) ∪ Y ∈ HLast := by
  rw [mem_HLast_iff]
  refine ⟨Finset.union_subset_union (erase_subset _ _) Subset.rfl, ?_⟩
  intro hsub
  have hx := hsub (xLast_mem_XLast j)
  rcases mem_union.mp hx with h1 | h2
  · exact False.elim ((mem_erase.mp h1).1 rfl)
  · rcases mem_Y.mp h2 with ⟨_, hh⟩; cases hh

lemma XLast_mem_HLast : (XLast : Finset (Ground r m mLast)) ∈ HLast := by
  rw [mem_HLast_iff]
  refine ⟨subset_union_left, ?_⟩
  intro _
  have : (XLast : Finset (Ground r m mLast)) ∩ Y = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp disjoint_XLast_Y
  rw [this, card_empty]
  exact Nat.zero_le _

lemma Y_mem_HLast (hmLast : 1 ≤ mLast) : (Y : Finset (Ground r m mLast)) ∈ HLast := by
  rw [mem_HLast_iff]
  refine ⟨subset_union_right, ?_⟩
  intro hsub
  have hx := hsub (xLast_mem_XLast ⟨0, hmLast⟩)
  rcases mem_Y.mp hx with ⟨_, hh⟩; cases hh

lemma mem_Fbar_of_H {i : Fin r} {S : Finset (Ground r m mLast)} (h : S ∈ H i) : S ∈ Fbar :=
  mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, h⟩)

lemma mem_Fbar_of_HLast {S : Finset (Ground r m mLast)} (h : S ∈ HLast) : S ∈ Fbar :=
  mem_union_right _ h

lemma exists_cover_of_not_mem_Fbar (hr : 2 ≤ r) (hm : ∀ i, 1 ≤ m i) (hmLast : 1 ≤ mLast)
    (T : Finset (Ground r m mLast)) (hT : T ∉ Fbar) :
    ∃ B : Finset (Finset (Ground r m mLast)),
      B ⊆ Fbar ∧ B.card ≤ r + 1 ∧ T ∪ B.biUnion id = Finset.univ := by
  have hT_not_H : ∀ i : Fin r, T ∉ H i := fun i hi => hT (mem_Fbar_of_H hi)
  have hT_not_HLast : T ∉ HLast := fun hL => hT (mem_Fbar_of_HLast hL)
  have mk_cov : ∀ B : Finset (Finset (Ground r m mLast)),
      (∀ g : Ground r m mLast, g ∈ T ∨ ∃ S ∈ B, g ∈ S) →
      T ∪ B.biUnion id = Finset.univ := by
    intro B h
    ext g
    simp only [mem_union, mem_biUnion, id_eq, mem_univ, iff_true]
    exact h g
  -- Case 1a: T meets two distinct X_i, X_j
  by_cases h1a : ∃ i j : Fin r, i ≠ j ∧ (∃ a, Ground.x i a ∈ T) ∧ (∃ b, Ground.x j b ∈ T)
  · rcases h1a with ⟨i, j, hij, ⟨a, hxa⟩, ⟨b, hxb⟩⟩
    let S₁ : Finset (Ground r m mLast) := (X i).erase (Ground.x i a) ∪ {Ground.y i, Ground.z}
    let S₂ : Finset (Ground r m mLast) := (X j).erase (Ground.x j b) ∪ {Ground.y j}
    let S₃ : Finset (Ground r m mLast) :=
      XLast ∪ ((Y : Finset (Ground r m mLast)).erase (Ground.y i)).erase (Ground.y j)
    let others : Finset (Finset (Ground r m mLast)) :=
      ((Finset.univ.erase i).erase j).image (X (m := m) (mLast := mLast))
    let B : Finset (Finset (Ground r m mLast)) := insert S₁ (insert S₂ (insert S₃ others))
    refine ⟨B, ?_, ?_, mk_cov B ?_⟩
    · intro U hU
      simp only [B, mem_insert, others, mem_image] at hU
      rcases hU with rfl | rfl | rfl | ⟨ℓ, _, rfl⟩
      · exact mem_Fbar_of_H (erase_X_union_mem_H i a _ Subset.rfl)
      · exact mem_Fbar_of_H (erase_X_union_mem_H j b _ (by simp))
      · exact mem_Fbar_of_HLast (XLast_union_Y_erase_two_mem_HLast hij)
      · exact mem_Fbar_of_H (X_mem_H ℓ)
    · have hcard_oth : others.card ≤ r - 2 := by
        calc others.card ≤ ((Finset.univ.erase i).erase j).card := card_image_le
          _ = r - 2 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
              card_erase_of_mem (mem_univ i), card_fin]
            omega
      have h1 := card_insert_le S₁ (insert S₂ (insert S₃ others))
      have h2 := card_insert_le S₂ (insert S₃ others)
      have h3 := card_insert_le S₃ others
      dsimp only [B]
      omega
    · intro g
      cases g with
      | x ℓ c =>
        by_cases hℓi : ℓ = i
        · subst hℓi
          by_cases hca : c = a
          · subst hca; exact Or.inl hxa
          · exact Or.inr ⟨S₁, by simp [B], mem_union_left _ (mem_erase.mpr ⟨fun h => hca (by cases h; rfl), x_mem_X ℓ c⟩)⟩
        · by_cases hℓj : ℓ = j
          · subst hℓj
            by_cases hcb : c = b
            · subst hcb; exact Or.inl hxb
            · exact Or.inr ⟨S₂, by simp [B], mem_union_left _ (mem_erase.mpr ⟨fun h => hcb (by cases h; rfl), x_mem_X ℓ c⟩)⟩
          · refine Or.inr ⟨X ℓ, ?_, x_mem_X ℓ c⟩
            simp only [B, others, mem_insert, mem_image, mem_erase, mem_univ, and_true]
            exact Or.inr (Or.inr (Or.inr ⟨ℓ, ⟨hℓj, hℓi⟩, rfl⟩))
      | xLast c =>
        exact Or.inr ⟨S₃, by simp [B], mem_union_left _ (xLast_mem_XLast c)⟩
      | y ℓ =>
        by_cases hℓi : ℓ = i
        · subst hℓi; exact Or.inr ⟨S₁, by simp [B], mem_union_right _ (by simp)⟩
        · by_cases hℓj : ℓ = j
          · subst hℓj; exact Or.inr ⟨S₂, by simp [B], mem_union_right _ (by simp)⟩
          · exact Or.inr ⟨S₃, by simp [B], mem_union_right _ (mem_erase.mpr ⟨fun h => hℓj (by cases h; rfl), mem_erase.mpr ⟨fun h => hℓi (by cases h; rfl), y_mem_Y ℓ⟩⟩)⟩
      | z =>
        exact Or.inr ⟨S₁, by simp [B], mem_union_right _ (by simp)⟩
  -- Case 1b: T meets some X_i AND meets XLast
  by_cases h1b : (∃ i : Fin r, ∃ a, Ground.x i a ∈ T) ∧ (∃ b, Ground.xLast b ∈ T)
  · rcases h1b with ⟨⟨i, a, hxa⟩, ⟨b, hxb⟩⟩
    let S₁ : Finset (Ground r m mLast) := (X i).erase (Ground.x i a) ∪ {Ground.y i, Ground.z}
    let S₂ : Finset (Ground r m mLast) :=
      (XLast : Finset (Ground r m mLast)).erase (Ground.xLast b) ∪ Y
    let others : Finset (Finset (Ground r m mLast)) :=
      (Finset.univ.erase i).image (X (m := m) (mLast := mLast))
    let B : Finset (Finset (Ground r m mLast)) := insert S₁ (insert S₂ others)
    refine ⟨B, ?_, ?_, mk_cov B ?_⟩
    · intro U hU
      simp only [B, mem_insert, others, mem_image] at hU
      rcases hU with rfl | rfl | ⟨ℓ, _, rfl⟩
      · exact mem_Fbar_of_H (erase_X_union_mem_H i a _ Subset.rfl)
      · exact mem_Fbar_of_HLast (XLast_erase_union_Y_mem_HLast b)
      · exact mem_Fbar_of_H (X_mem_H ℓ)
    · have hcard_oth : others.card ≤ r - 1 := by
        calc others.card ≤ (Finset.univ.erase i).card := card_image_le
          _ = r - 1 := by rw [card_erase_of_mem (mem_univ i), card_fin]
      have h1 := card_insert_le S₁ (insert S₂ others)
      have h2 := card_insert_le S₂ others
      dsimp only [B]
      omega
    · intro g
      cases g with
      | x ℓ c =>
        by_cases hℓi : ℓ = i
        · subst hℓi
          by_cases hca : c = a
          · subst hca; exact Or.inl hxa
          · exact Or.inr ⟨S₁, by simp [B], mem_union_left _ (mem_erase.mpr ⟨fun h => hca (by cases h; rfl), x_mem_X ℓ c⟩)⟩
        · refine Or.inr ⟨X ℓ, ?_, x_mem_X ℓ c⟩
          simp only [B, others, mem_insert, mem_image, mem_erase, mem_univ, and_true]
          exact Or.inr (Or.inr ⟨ℓ, hℓi, rfl⟩)
      | xLast c =>
        by_cases hcb : c = b
        · subst hcb; exact Or.inl hxb
        · exact Or.inr ⟨S₂, by simp [B], mem_union_left _ (mem_erase.mpr ⟨fun h => hcb (by cases h; rfl), xLast_mem_XLast c⟩)⟩
      | y ℓ =>
        exact Or.inr ⟨S₂, by simp [B], mem_union_right _ (y_mem_Y ℓ)⟩
      | z =>
        exact Or.inr ⟨S₁, by simp [B], mem_union_right _ (by simp)⟩
  -- Case 2: T meets some X_i (and hence meets no other X_j and no XLast)
  by_cases h2 : ∃ i : Fin r, ∃ a, Ground.x i a ∈ T
  · rcases h2 with ⟨i, a, hxa⟩
    -- Subcase 2a: y_j ∈ T for some j ≠ i
    by_cases h2a : ∃ j : Fin r, j ≠ i ∧ Ground.y j ∈ T
    · rcases h2a with ⟨j, hji, hyj⟩
      let S₁ : Finset (Ground r m mLast) := (X i).erase (Ground.x i a) ∪ {Ground.y i, Ground.z}
      let S₂ : Finset (Ground r m mLast) :=
        XLast ∪ ((Y : Finset (Ground r m mLast)).erase (Ground.y i)).erase (Ground.y j)
      let others : Finset (Finset (Ground r m mLast)) :=
        (Finset.univ.erase i).image (X (m := m) (mLast := mLast))
      let B : Finset (Finset (Ground r m mLast)) := insert S₁ (insert S₂ others)
      refine ⟨B, ?_, ?_, mk_cov B ?_⟩
      · intro U hU
        simp only [B, mem_insert, others, mem_image] at hU
        rcases hU with rfl | rfl | ⟨ℓ, _, rfl⟩
        · exact mem_Fbar_of_H (erase_X_union_mem_H i a _ Subset.rfl)
        · exact mem_Fbar_of_HLast (XLast_union_Y_erase_two_mem_HLast hji.symm)
        · exact mem_Fbar_of_H (X_mem_H ℓ)
      · have hcard_oth : others.card ≤ r - 1 := by
          calc others.card ≤ (Finset.univ.erase i).card := card_image_le
            _ = r - 1 := by rw [card_erase_of_mem (mem_univ i), card_fin]
        have h1 := card_insert_le S₁ (insert S₂ others)
        have h2' := card_insert_le S₂ others
        dsimp only [B]
        omega
      · intro g
        cases g with
        | x ℓ c =>
          by_cases hℓi : ℓ = i
          · subst hℓi
            by_cases hca : c = a
            · subst hca; exact Or.inl hxa
            · exact Or.inr ⟨S₁, by simp [B], mem_union_left _ (mem_erase.mpr ⟨fun h => hca (by cases h; rfl), x_mem_X ℓ c⟩)⟩
          · refine Or.inr ⟨X ℓ, ?_, x_mem_X ℓ c⟩
            simp only [B, others, mem_insert, mem_image, mem_erase, mem_univ, and_true]
            exact Or.inr (Or.inr ⟨ℓ, hℓi, rfl⟩)
        | xLast c =>
          exact Or.inr ⟨S₂, by simp [B], mem_union_left _ (xLast_mem_XLast c)⟩
        | y ℓ =>
          by_cases hℓi : ℓ = i
          · subst hℓi; exact Or.inr ⟨S₁, by simp [B], mem_union_right _ (by simp)⟩
          · by_cases hℓj : ℓ = j
            · subst hℓj; exact Or.inl hyj
            · exact Or.inr ⟨S₂, by simp [B], mem_union_right _ (mem_erase.mpr ⟨fun h => hℓj (by cases h; rfl), mem_erase.mpr ⟨fun h => hℓi (by cases h; rfl), y_mem_Y ℓ⟩⟩)⟩
        | z =>
          exact Or.inr ⟨S₁, by simp [B], mem_union_right _ (by simp)⟩
    · -- Subcase 2b: T ⊆ X_i ∪ {y_i, z}. Since T ∉ H_i, X_i ⊆ T and (y_i ∈ T ∨ z ∈ T).
      have hTsub : T ⊆ X i ∪ {Ground.y i, Ground.z} := by
        intro g hg
        cases g with
        | x ℓ c =>
          by_cases hℓi : ℓ = i
          · subst hℓi; exact mem_union_left _ (x_mem_X ℓ c)
          · exact False.elim (h1a ⟨i, ℓ, fun h => hℓi h.symm, ⟨a, hxa⟩, ⟨c, hg⟩⟩)
        | xLast c =>
          exact False.elim (h1b ⟨⟨i, a, hxa⟩, ⟨c, hg⟩⟩)
        | y ℓ =>
          by_cases hℓi : ℓ = i
          · subst hℓi; exact mem_union_right _ (by simp)
          · exact False.elim (h2a ⟨ℓ, hℓi, hg⟩)
        | z => exact mem_union_right _ (by simp)
      have hXsub : X i ⊆ T := by
        by_contra hnot
        exact hT_not_H i ((mem_H_iff i T).mpr (Or.inr ⟨hTsub, hnot⟩))
      have hyz : Ground.y i ∈ T ∨ Ground.z ∈ T := by
        by_contra hnone
        push Not at hnone
        apply hT_not_H i
        rw [mem_H_iff]
        left
        apply Finset.Subset.antisymm _ hXsub
        intro g hg
        rcases mem_union.mp (hTsub hg) with hX | hYZ
        · exact hX
        · simp only [mem_insert, mem_singleton] at hYZ
          rcases hYZ with rfl | rfl
          · exact False.elim (hnone.1 hg)
          · exact False.elim (hnone.2 hg)
      rcases hyz with hyi | hzT
      · -- Type 3a: X_i ⊆ T and y_i ∈ T. Pick j ≠ i.
        have hj_ex : ∃ j : Fin r, j ≠ i := by
          by_cases hi0 : i = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, by rw [hi0]; intro h; simp [Fin.ext_iff] at h⟩
          · exact ⟨⟨0, by omega⟩, fun h => hi0 h.symm⟩
        rcases hj_ex with ⟨j, hji⟩
        let S₁ : Finset (Ground r m mLast) := {Ground.y j, Ground.z}
        let S₂ : Finset (Ground r m mLast) :=
          XLast ∪ ((Y : Finset (Ground r m mLast)).erase (Ground.y i)).erase (Ground.y j)
        let others : Finset (Finset (Ground r m mLast)) :=
          (Finset.univ.erase i).image (X (m := m) (mLast := mLast))
        let B : Finset (Finset (Ground r m mLast)) := insert S₁ (insert S₂ others)
        refine ⟨B, ?_, ?_, mk_cov B ?_⟩
        · intro U hU
          simp only [B, mem_insert, others, mem_image] at hU
          rcases hU with rfl | rfl | ⟨ℓ, _, rfl⟩
          · exact mem_Fbar_of_H (yz_mem_H j (hm j))
          · exact mem_Fbar_of_HLast (XLast_union_Y_erase_two_mem_HLast hji.symm)
          · exact mem_Fbar_of_H (X_mem_H ℓ)
        · have hcard_oth : others.card ≤ r - 1 := by
            calc others.card ≤ (Finset.univ.erase i).card := card_image_le
              _ = r - 1 := by rw [card_erase_of_mem (mem_univ i), card_fin]
          have h1 := card_insert_le S₁ (insert S₂ others)
          have h2' := card_insert_le S₂ others
          dsimp only [B]
          omega
        · intro g
          cases g with
          | x ℓ c =>
            by_cases hℓi : ℓ = i
            · subst hℓi; exact Or.inl (hXsub (x_mem_X ℓ c))
            · refine Or.inr ⟨X ℓ, ?_, x_mem_X ℓ c⟩
              simp only [B, others, mem_insert, mem_image, mem_erase, mem_univ, and_true]
              exact Or.inr (Or.inr ⟨ℓ, hℓi, rfl⟩)
          | xLast c =>
            exact Or.inr ⟨S₂, by simp [B], mem_union_left _ (xLast_mem_XLast c)⟩
          | y ℓ =>
            by_cases hℓi : ℓ = i
            · subst hℓi; exact Or.inl hyi
            · by_cases hℓj : ℓ = j
              · subst hℓj; exact Or.inr ⟨S₁, by simp [B], by simp [S₁]⟩
              · exact Or.inr ⟨S₂, by simp [B], mem_union_right _ (mem_erase.mpr ⟨fun h => hℓj (by cases h; rfl), mem_erase.mpr ⟨fun h => hℓi (by cases h; rfl), y_mem_Y ℓ⟩⟩)⟩
          | z =>
            exact Or.inr ⟨S₁, by simp [B], by simp [S₁]⟩
      · -- Type 3b: X_i ⊆ T and z ∈ T.
        let others : Finset (Finset (Ground r m mLast)) :=
          (Finset.univ.erase i).image (X (m := m) (mLast := mLast))
        let B : Finset (Finset (Ground r m mLast)) := insert XLast (insert Y others)
        refine ⟨B, ?_, ?_, mk_cov B ?_⟩
        · intro U hU
          simp only [B, mem_insert, others, mem_image] at hU
          rcases hU with rfl | rfl | ⟨ℓ, _, rfl⟩
          · exact mem_Fbar_of_HLast XLast_mem_HLast
          · exact mem_Fbar_of_HLast (Y_mem_HLast hmLast)
          · exact mem_Fbar_of_H (X_mem_H ℓ)
        · have hcard_oth : others.card ≤ r - 1 := by
            calc others.card ≤ (Finset.univ.erase i).card := card_image_le
              _ = r - 1 := by rw [card_erase_of_mem (mem_univ i), card_fin]
          have h1 := card_insert_le (XLast : Finset (Ground r m mLast)) (insert Y others)
          have h2' := card_insert_le (Y : Finset (Ground r m mLast)) others
          dsimp only [B]
          omega
        · intro g
          cases g with
          | x ℓ c =>
            by_cases hℓi : ℓ = i
            · subst hℓi; exact Or.inl (hXsub (x_mem_X ℓ c))
            · refine Or.inr ⟨X ℓ, ?_, x_mem_X ℓ c⟩
              simp only [B, others, mem_insert, mem_image, mem_erase, mem_univ, and_true]
              exact Or.inr (Or.inr ⟨ℓ, hℓi, rfl⟩)
          | xLast c =>
            exact Or.inr ⟨XLast, by simp [B], xLast_mem_XLast c⟩
          | y ℓ =>
            exact Or.inr ⟨Y, by simp [B], y_mem_Y ℓ⟩
          | z =>
            exact Or.inl hzT
  -- Case 3: T meets XLast (and meets no X_i)
  by_cases h3 : ∃ b, Ground.xLast b ∈ T
  · rcases h3 with ⟨b, hxb⟩
    by_cases hzT : Ground.z ∈ T
    · -- Type 4: xLast b ∈ T and z ∈ T
      let S₁ : Finset (Ground r m mLast) :=
        (XLast : Finset (Ground r m mLast)).erase (Ground.xLast b) ∪ Y
      let allX : Finset (Finset (Ground r m mLast)) :=
        Finset.univ.image (X (m := m) (mLast := mLast))
      let B : Finset (Finset (Ground r m mLast)) := insert S₁ allX
      refine ⟨B, ?_, ?_, mk_cov B ?_⟩
      · intro U hU
        simp only [B, mem_insert, allX, mem_image] at hU
        rcases hU with rfl | ⟨ℓ, _, rfl⟩
        · exact mem_Fbar_of_HLast (XLast_erase_union_Y_mem_HLast b)
        · exact mem_Fbar_of_H (X_mem_H ℓ)
      · have hcard_X : allX.card ≤ r := by
          calc allX.card ≤ (Finset.univ : Finset (Fin r)).card := card_image_le
            _ = r := card_fin r
        have h1 := card_insert_le S₁ allX
        dsimp only [B]
        omega
      · intro g
        cases g with
        | x ℓ c =>
          exact Or.inr ⟨X ℓ, by simp [B, allX], x_mem_X ℓ c⟩
        | xLast c =>
          by_cases hcb : c = b
          · subst hcb; exact Or.inl hxb
          · exact Or.inr ⟨S₁, by simp [B], mem_union_left _ (mem_erase.mpr ⟨fun h => hcb (by cases h; rfl), xLast_mem_XLast c⟩)⟩
        | y ℓ =>
          exact Or.inr ⟨S₁, by simp [B], mem_union_right _ (y_mem_Y ℓ)⟩
        | z =>
          exact Or.inl hzT
    · -- Type 5: T ⊆ XLast ∪ Y, T ∉ HLast => XLast ⊆ T and (T ∩ Y).card ≥ r - 1
      have hTsub : T ⊆ XLast ∪ Y := by
        intro g hg
        cases g with
        | x ℓ c => exact False.elim (h2 ⟨ℓ, c, hg⟩)
        | xLast c => exact mem_union_left _ (xLast_mem_XLast c)
        | y ℓ => exact mem_union_right _ (y_mem_Y ℓ)
        | z => exact False.elim (hzT hg)
      have hXLsub : XLast ⊆ T := by
        by_contra hnot
        exact hT_not_HLast ((mem_HLast_iff T).mpr ⟨hTsub, fun h => False.elim (hnot h)⟩)
      have hTYcard : r - 2 < (T ∩ Y).card := by
        by_contra hle
        push Not at hle
        exact hT_not_HLast ((mem_HLast_iff T).mpr ⟨hTsub, fun _ => hle⟩)
      have hsdiff_le : (Y \ T).card ≤ 1 := by
        have h1 : ((Y : Finset (Ground r m mLast)) \ T).card + (T ∩ Y).card =
            (Y : Finset (Ground r m mLast)).card := by
          rw [inter_comm]; exact card_sdiff_add_card_inter Y T
        rw [card_Y] at h1
        omega
      have hi_ex : ∃ i : Fin r, ∀ ℓ : Fin r, ℓ ≠ i → Ground.y ℓ ∈ T := by
        by_cases hemp : (Y \ T).Nonempty
        · rcases hemp with ⟨g, hg⟩
          rcases mem_Y.mp (mem_sdiff.mp hg).1 with ⟨i, rfl⟩
          refine ⟨i, fun ℓ hℓi => ?_⟩
          by_contra hnot
          have hmem : Ground.y ℓ ∈ Y \ T := mem_sdiff.mpr ⟨y_mem_Y ℓ, hnot⟩
          have heq := Finset.card_le_one.mp hsdiff_le _ hmem _ hg
          cases heq
          exact hℓi rfl
        · refine ⟨⟨0, by omega⟩, fun ℓ _ => ?_⟩
          by_contra hnot
          exact hemp ⟨Ground.y ℓ, mem_sdiff.mpr ⟨y_mem_Y ℓ, hnot⟩⟩
      rcases hi_ex with ⟨i, hi⟩
      let S₁ : Finset (Ground r m mLast) := {Ground.y i, Ground.z}
      let allX : Finset (Finset (Ground r m mLast)) :=
        Finset.univ.image (X (m := m) (mLast := mLast))
      let B : Finset (Finset (Ground r m mLast)) := insert S₁ allX
      refine ⟨B, ?_, ?_, mk_cov B ?_⟩
      · intro U hU
        simp only [B, mem_insert, allX, mem_image] at hU
        rcases hU with rfl | ⟨ℓ, _, rfl⟩
        · exact mem_Fbar_of_H (yz_mem_H i (hm i))
        · exact mem_Fbar_of_H (X_mem_H ℓ)
      · have hcard_X : allX.card ≤ r := by
          calc allX.card ≤ (Finset.univ : Finset (Fin r)).card := card_image_le
            _ = r := card_fin r
        have h1 := card_insert_le S₁ allX
        dsimp only [B]
        omega
      · intro g
        cases g with
        | x ℓ c => exact Or.inr ⟨X ℓ, by simp [B, allX], x_mem_X ℓ c⟩
        | xLast c => exact Or.inl (hXLsub (xLast_mem_XLast c))
        | y ℓ =>
          by_cases hℓi : ℓ = i
          · subst hℓi; exact Or.inr ⟨S₁, by simp [B], by simp [S₁]⟩
          · exact Or.inl (hi ℓ hℓi)
        | z => exact Or.inr ⟨S₁, by simp [B], by simp [S₁]⟩
  -- Case 4: T meets no X_i and no XLast, so T ⊆ Y ∪ {z}.
  have hzT : Ground.z ∈ T := by
    by_contra hnz
    apply hT_not_HLast
    rw [mem_HLast_iff]
    refine ⟨?_, fun hsub => ?_⟩
    · intro g hg
      cases g with
      | x ℓ c => exact False.elim (h2 ⟨ℓ, c, hg⟩)
      | xLast c => exact False.elim (h3 ⟨c, hg⟩)
      | y ℓ => exact mem_union_right _ (y_mem_Y ℓ)
      | z => exact False.elim (hnz hg)
    · exact False.elim (h3 ⟨⟨0, hmLast⟩, hsub (xLast_mem_XLast ⟨0, hmLast⟩)⟩)
  have htwoY : ∃ i j : Fin r, i ≠ j ∧ Ground.y i ∈ T ∧ Ground.y j ∈ T := by
    by_contra hnot
    have hsub_one : ∃ i : Fin r, T ⊆ {Ground.y i, Ground.z} := by
      by_cases hex : ∃ i : Fin r, Ground.y i ∈ T
      · rcases hex with ⟨i, hyi⟩
        refine ⟨i, fun g hg => ?_⟩
        cases g with
        | x ℓ c => exact False.elim (h2 ⟨ℓ, c, hg⟩)
        | xLast c => exact False.elim (h3 ⟨c, hg⟩)
        | y ℓ =>
          by_cases hℓi : ℓ = i
          · subst hℓi; simp
          · exact False.elim (hnot ⟨i, ℓ, fun h => hℓi h.symm, hyi, hg⟩)
        | z => simp
      · refine ⟨⟨0, by omega⟩, fun g hg => ?_⟩
        cases g with
        | x ℓ c => exact False.elim (h2 ⟨ℓ, c, hg⟩)
        | xLast c => exact False.elim (h3 ⟨c, hg⟩)
        | y ℓ => exact False.elim (hex ⟨ℓ, hg⟩)
        | z => simp
    rcases hsub_one with ⟨i, hsub⟩
    apply hT_not_H i
    rw [mem_H_iff]
    right
    refine ⟨hsub.trans subset_union_right, fun hX => ?_⟩
    exact h2 ⟨i, ⟨0, hm i⟩, hX (x_mem_X i ⟨0, hm i⟩)⟩
  rcases htwoY with ⟨i, j, hij, hyi, hyj⟩
  let S₁ : Finset (Ground r m mLast) :=
    XLast ∪ ((Y : Finset (Ground r m mLast)).erase (Ground.y i)).erase (Ground.y j)
  let allX : Finset (Finset (Ground r m mLast)) :=
    Finset.univ.image (X (m := m) (mLast := mLast))
  let B : Finset (Finset (Ground r m mLast)) := insert S₁ allX
  refine ⟨B, ?_, ?_, mk_cov B ?_⟩
  · intro U hU
    simp only [B, mem_insert, allX, mem_image] at hU
    rcases hU with rfl | ⟨ℓ, _, rfl⟩
    · exact mem_Fbar_of_HLast (XLast_union_Y_erase_two_mem_HLast hij)
    · exact mem_Fbar_of_H (X_mem_H ℓ)
  · have hcard_X : allX.card ≤ r := by
      calc allX.card ≤ (Finset.univ : Finset (Fin r)).card := card_image_le
        _ = r := card_fin r
    have h1 := card_insert_le S₁ allX
    dsimp only [B]
    omega
  · intro g
    cases g with
    | x ℓ c => exact Or.inr ⟨X ℓ, by simp [B, allX], x_mem_X ℓ c⟩
    | xLast c => exact Or.inr ⟨S₁, by simp [B], mem_union_left _ (xLast_mem_XLast c)⟩
    | y ℓ =>
      by_cases hℓi : ℓ = i
      · subst hℓi; exact Or.inl hyi
      · by_cases hℓj : ℓ = j
        · subst hℓj; exact Or.inl hyj
        · exact Or.inr ⟨S₁, by simp [B], mem_union_right _ (mem_erase.mpr ⟨fun h => hℓj (by cases h; rfl), mem_erase.mpr ⟨fun h => hℓi (by cases h; rfl), y_mem_Y ℓ⟩⟩)⟩
    | z => exact Or.inl hzT

end Construction

/-! ## Transport to `Fin n` and Theorem 1 -/

lemma theorem2_fin (k n : ℕ) (hk : 4 ≤ k)
    (m : Fin (k - 2) → ℕ) (mLast : ℕ)
    (hm : ∀ i, 1 ≤ m i) (hmLast : 1 ≤ mLast)
    (hsum : (∑ i : Fin (k - 2), m i) + mLast + (k - 2) + 1 = n) :
    ∃ F : Finset (Finset (Fin n)),
      OMA.S_arxiv_2607_18206.MaximalKWiseIntersecting n k F ∧
      F.card = 4 * (∑ i : Fin (k - 2), 2 ^ (m i)) + 2 ^ (k - 2) * 2 ^ mLast - 7 * (k - 2) := by
  let r := k - 2
  have hr : 2 ≤ r := by omega
  have hcardG : Fintype.card (Ground r m mLast) = n := by
    rw [card_ground]; exact hsum
  let e : Ground r m mLast ≃ Fin n := Fintype.equivFinOfCardEq hcardG
  let compMap : Finset (Ground r m mLast) ↪ Finset (Fin n) :=
    ⟨fun T => (Finset.univ \ T).map e.toEmbedding, by
      intro T₁ T₂ h
      have h1 : Finset.univ \ T₁ = Finset.univ \ T₂ := Finset.map_injective e.toEmbedding h
      ext g
      have := Finset.ext_iff.mp h1 g
      simp only [mem_sdiff, mem_univ, true_and] at this
      tauto⟩
  have hmem_comp : ∀ (T : Finset (Ground r m mLast)) (y : Fin n),
      y ∈ compMap T ↔ e.symm y ∉ T := by
    intro T y
    change y ∈ (Finset.univ \ T).map e.toEmbedding ↔ e.symm y ∉ T
    simp only [mem_map, mem_sdiff, mem_univ, true_and, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨g, hgnot, rfl⟩
      simpa using hgnot
    · intro hnot
      exact ⟨e.symm y, hnot, e.apply_symm_apply y⟩
  let F : Finset (Finset (Fin n)) := (Fbar (r := r) (m := m) (mLast := mLast)).map compMap
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · -- KWiseIntersecting n k F
    intro A hAF hAcard
    let B : Finset (Finset (Ground r m mLast)) :=
      A.image (fun S => Finset.univ \ (S.map e.symm.toEmbedding))
    have hBF : B ⊆ Fbar := by
      intro T hTB
      rcases mem_image.mp hTB with ⟨S, hSA, rfl⟩
      rcases mem_map.mp (hAF hSA) with ⟨T₀, hT₀, rfl⟩
      have heq : Finset.univ \ (compMap T₀).map e.symm.toEmbedding = T₀ := by
        ext g
        simp only [mem_sdiff, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply, hmem_comp]
        constructor
        · intro hnot
          by_contra hgnot
          apply hnot
          exact ⟨e g, by simpa using hgnot, e.symm_apply_apply g⟩
        · intro hg
          rintro ⟨y, hy, rfl⟩
          exact hy hg
      rwa [heq]
    have hBcard : B.card ≤ r + 2 := by
      have h1 := card_image_le (s := A) (f := fun S => Finset.univ \ (S.map e.symm.toEmbedding))
      dsimp only [B]
      omega
    have hncov := no_cover_Fbar hr hm hmLast B hBF hBcard
    have hex : ∃ g : Ground r m mLast, g ∉ B.biUnion id := by
      by_contra hall
      push Not at hall
      apply hncov
      ext g
      simp [hall g]
    rcases hex with ⟨g, hg⟩
    refine ⟨e g, fun S hSA => ?_⟩
    by_contra hnot
    apply hg
    rw [mem_biUnion]
    refine ⟨Finset.univ \ S.map e.symm.toEmbedding, mem_image_of_mem _ hSA, ?_⟩
    simp only [id_eq, mem_sdiff, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
    rintro ⟨y, hyS, hy⟩
    have : y = e g := by simpa using congrArg e hy
    rw [this] at hyS
    exact hnot hyS
  · -- Maximality
    intro S hSnot hKW
    let T : Finset (Ground r m mLast) := Finset.univ \ S.map e.symm.toEmbedding
    have hcompT : compMap T = S := by
      ext y
      rw [hmem_comp]
      simp only [T, mem_sdiff, mem_univ, true_and, not_not, mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y', hy', heq⟩
        rwa [← e.symm.injective heq]
      · intro hy
        exact ⟨y, hy, rfl⟩
    have hTnot : T ∉ Fbar := by
      intro hTF
      exact hSnot (mem_map.mpr ⟨T, hTF, hcompT⟩)
    obtain ⟨B, hBF, hBcard, hcov⟩ := exists_cover_of_not_mem_Fbar hr hm hmLast T hTnot
    let A : Finset (Finset (Fin n)) := insert S (B.map compMap)
    have hAsub : A ⊆ insert S F := by
      intro U hU
      rcases mem_insert.mp hU with rfl | hUm
      · exact mem_insert_self _ _
      · rcases mem_map.mp hUm with ⟨V, hVB, rfl⟩
        exact mem_insert_of_mem (mem_map.mpr ⟨V, hBF hVB, rfl⟩)
    have hAcard : A.card ≤ k := by
      have h1 := card_insert_le S (B.map compMap)
      rw [card_map] at h1
      dsimp only [A]
      omega
    obtain ⟨y, hy⟩ := hKW A hAsub hAcard
    have hgin : e.symm y ∈ T ∪ B.biUnion id := hcov ▸ mem_univ (e.symm y)
    rcases mem_union.mp hgin with hTmem | hBmem
    · have hyS : y ∈ S := hy S (mem_insert_self _ _)
      have : e.symm y ∉ S.map e.symm.toEmbedding := (mem_sdiff.mp hTmem).2
      exact this (mem_map.mpr ⟨y, hyS, rfl⟩)
    · rcases mem_biUnion.mp hBmem with ⟨V, hVB, hgV⟩
      have hyV : y ∈ compMap V := hy (compMap V) (mem_insert_of_mem (mem_map.mpr ⟨V, hVB, rfl⟩))
      exact (hmem_comp V y).mp hyV hgV
  · rw [card_map, card_Fbar hr hm hmLast]

theorem main_proof :
    ∀ k n : ℕ, 4 ≤ k → (k - 1) * (k - 2) ≤ n → (k - 1) ∣ n →
      ∃ F : Finset (Finset (Fin n)),
        OMA.S_arxiv_2607_18206.MaximalKWiseIntersecting n k F ∧
        F.card ≤ (4 * k - 10) * 2 ^ (n / (k - 1)) - 7 * (k - 2) := by
  intro k n hk hn hdvd
  let r := k - 2
  let q := n / (k - 1)
  have hkm1 : 0 < k - 1 := by omega
  have hnq : (k - 1) * q = n := Nat.mul_div_cancel' hdvd
  have hqr : r ≤ q := by
    have : (k - 1) * r ≤ (k - 1) * q := by rw [hnq]; exact hn
    exact Nat.le_of_mul_le_mul_left this hkm1
  let m : Fin r → ℕ := fun i => if i.val < r - 2 then q else q - 1
  let mLast : ℕ := q - r + 1
  have hm : ∀ i : Fin r, 1 ≤ m i := by
    intro i
    dsimp [m]
    split_ifs <;> omega
  have hmLast : 1 ≤ mLast := by dsimp [mLast]; omega
  let P : Fin r → Prop := fun i => i.val < r - 2
  have hcnt1 : (Finset.univ.filter P).card = r - 2 := by
    have hbij : Finset.univ.filter P =
        (Finset.univ : Finset (Fin (r - 2))).map
          ⟨fun j : Fin (r - 2) => (⟨j.val, by omega⟩ : Fin r), fun a b h => by
            dsimp only at h
            exact Fin.ext (Fin.mk.inj h)⟩ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_map, P]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [hbij, card_map, card_fin]
  have hcnt2 : (Finset.univ.filter (fun i => ¬ P i)).card = 2 := by
    have htot := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r))) P
    rw [card_fin, hcnt1] at htot
    omega
  have hsum_m : (∑ i : Fin r, m i) + 2 = r * q := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r)) P m).symm
    have h1 : ∑ i ∈ Finset.univ.filter P, m i = (r - 2) * q := by
      calc ∑ i ∈ Finset.univ.filter P, m i
          = ∑ _i ∈ Finset.univ.filter P, q := Finset.sum_congr rfl (fun i hi => by
              have hPi : P i := (mem_filter.mp hi).2
              dsimp only [m, P] at hPi ⊢
              exact if_pos hPi)
        _ = (Finset.univ.filter P).card * q := by simp [Finset.sum_const]
        _ = (r - 2) * q := by rw [hcnt1]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ P i), m i = 2 * (q - 1) := by
      calc ∑ i ∈ Finset.univ.filter (fun i => ¬ P i), m i
          = ∑ _i ∈ Finset.univ.filter (fun i => ¬ P i), (q - 1) := Finset.sum_congr rfl (fun i hi => by
              have hPi : ¬ P i := (mem_filter.mp hi).2
              dsimp only [m, P] at hPi ⊢
              exact if_neg hPi)
        _ = (Finset.univ.filter (fun i => ¬ P i)).card * (q - 1) := by simp [Finset.sum_const]
        _ = 2 * (q - 1) := by rw [hcnt2]
    rw [hsplit, h1, h2]
    have hq1 : 1 ≤ q := by omega
    have hr2 : 2 ≤ r := by omega
    zify [hq1, hr2]
    ring
  have hsum : (∑ i : Fin r, m i) + mLast + r + 1 = n := by
    have h1 : (r + 1) * q = n := by
      have : r + 1 = k - 1 := by omega
      rw [this, hnq]
    have h2 : (r + 1) * q = r * q + q := by ring
    dsimp [mLast]
    omega
  have hsum_pow : ∑ i : Fin r, 2 ^ (m i) = (r - 1) * 2 ^ q := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin r)) P (fun i => 2 ^ (m i))).symm
    have h1 : ∑ i ∈ Finset.univ.filter P, 2 ^ (m i) = (r - 2) * 2 ^ q := by
      calc ∑ i ∈ Finset.univ.filter P, 2 ^ (m i)
          = ∑ _i ∈ Finset.univ.filter P, 2 ^ q := Finset.sum_congr rfl (fun i hi => by
              have hPi : P i := (mem_filter.mp hi).2
              dsimp only [m, P] at hPi ⊢
              rw [if_pos hPi])
        _ = (Finset.univ.filter P).card * 2 ^ q := by simp [Finset.sum_const]
        _ = (r - 2) * 2 ^ q := by rw [hcnt1]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ P i), 2 ^ (m i) = 2 * 2 ^ (q - 1) := by
      calc ∑ i ∈ Finset.univ.filter (fun i => ¬ P i), 2 ^ (m i)
          = ∑ _i ∈ Finset.univ.filter (fun i => ¬ P i), 2 ^ (q - 1) := Finset.sum_congr rfl (fun i hi => by
              have hPi : ¬ P i := (mem_filter.mp hi).2
              dsimp only [m, P] at hPi ⊢
              rw [if_neg hPi])
        _ = (Finset.univ.filter (fun i => ¬ P i)).card * 2 ^ (q - 1) := by simp [Finset.sum_const]
        _ = 2 * 2 ^ (q - 1) := by rw [hcnt2]
    have h2q : 2 * 2 ^ (q - 1) = 2 ^ q := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hsplit, h1, h2, h2q]
    have : r - 2 + 1 = r - 1 := by omega
    calc (r - 2) * 2 ^ q + 2 ^ q = (r - 2 + 1) * 2 ^ q := by ring
      _ = (r - 1) * 2 ^ q := by rw [this]
  have hpow_last : 2 ^ r * 2 ^ mLast = 2 * 2 ^ q := by
    rw [← pow_add]
    have hexp : r + mLast = q + 1 := by dsimp [mLast]; omega
    rw [hexp, pow_succ, mul_comm]
  obtain ⟨F, hMax, hFcard⟩ := theorem2_fin k n hk m mLast hm hmLast hsum
  refine ⟨F, hMax, ?_⟩
  rw [hFcard]
  change 4 * (∑ i : Fin r, 2 ^ (m i)) + 2 ^ r * 2 ^ mLast - 7 * r ≤
    (4 * k - 10) * 2 ^ q - 7 * r
  rw [hsum_pow, hpow_last]
  have hcoef : 4 * (r - 1) + 2 = 4 * k - 10 := by omega
  have hLHS : 4 * ((r - 1) * 2 ^ q) + 2 * 2 ^ q = (4 * k - 10) * 2 ^ q := by
    calc 4 * ((r - 1) * 2 ^ q) + 2 * 2 ^ q
        = (4 * (r - 1) + 2) * 2 ^ q := by ring
      _ = (4 * k - 10) * 2 ^ q := by rw [hcoef]
  rw [hLHS]

end Proof_S_arxiv_2607_18206

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_18206.main :=
  Proof_S_arxiv_2607_18206.main_proof
