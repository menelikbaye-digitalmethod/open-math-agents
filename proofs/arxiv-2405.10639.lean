import OMAStatements.S_arxiv_2405_10639
import Mathlib

-- Problem: families satisfying Reimer's conditions but not the abundance condition, with all
-- members of size at least m, for every m (arXiv:2405.10639, Lu and Raz).
-- Upstream: statements/arxiv-2405.10639.lean (declaration OMA.S_arxiv_2405_10639.main)
-- Proof: the paper's construction for n = 12 (15 sets, minimum size 2; the set S_7 of the
-- printed construction is {2, 4, 8, 9, 10}) is checked by the kernel. Products of
-- counterexamples on disjoint ground sets are counterexamples: the filter is the product of the
-- filters, intervals of the product are products of intervals, element frequencies keep their
-- proportion, and member sizes add. Iterating the product reaches every lower bound.

namespace OMA.P_arxiv_2405_10639

open Finset OMA.S_arxiv_2405_10639

/-- A counterexample on `Fin n` all of whose members have at least `m` elements. -/
def Good (n m : ℕ) : Prop :=
  ∃ S : Finset (Finset (Fin n)), S.Nonempty ∧ ReimerConditions S ∧ ¬ Abundant S ∧
    ∀ A ∈ S, m ≤ A.card

theorem noninterf_of {n : ℕ} {A B FA FB : Finset (Fin n)}
    (h : (∃ x ∈ A, x ∉ FB) ∨ (∃ x ∈ B, x ∉ FA)) :
    ∀ C, ¬ (A ⊆ C ∧ C ⊆ FA ∧ B ⊆ C ∧ C ⊆ FB) := by
  rintro C ⟨h1, h2, h3, h4⟩
  rcases h with ⟨x, hx, hx'⟩ | ⟨x, hx, hx'⟩
  · exact hx' (h4 (h1 hx))
  · exact hx' (h2 (h3 hx))

/-- An indexed family with checkable properties is a counterexample. -/
theorem good_of_indexed {n N m : ℕ} (s f : Fin N → Finset (Fin n)) (hN : 0 < N)
    (hs : Function.Injective s) (hf : Function.Injective f) (hsub : ∀ i, s i ⊆ f i)
    (hfil : ∀ i, ∀ x, ∃ j, f j = insert x (f i))
    (hni : ∀ i j, i ≠ j → (∃ x ∈ s i, x ∉ f j) ∨ (∃ x ∈ s j, x ∉ f i))
    (hab : ∀ x, 2 * (univ.filter (fun i => x ∈ s i)).card < N)
    (hmin : ∀ i, m ≤ (s i).card) : Good n m := by
  classical
  let φ : Finset (Fin n) → Finset (Fin n) := fun A =>
    if h : ∃ i, s i = A then f h.choose else A
  have hφ : ∀ i, φ (s i) = f i := by
    intro i
    have h : ∃ j, s j = s i := ⟨i, rfl⟩
    simp only [φ, dif_pos h]
    exact congrArg f (hs h.choose_spec)
  refine ⟨univ.image s, ⟨s ⟨0, hN⟩, mem_image_of_mem _ (mem_univ _)⟩,
    ⟨univ.image f, ?_, φ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro A hA x
    obtain ⟨i, -, rfl⟩ := mem_image.1 hA
    obtain ⟨j, hj⟩ := hfil i x
    exact mem_image.2 ⟨j, mem_univ _, hj⟩
  · intro A hA
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hA)
    rw [hφ]
    exact mem_coe.2 (mem_image_of_mem _ (mem_univ _))
  · intro A hA B hB hAB
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hA)
    obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hB)
    rw [hφ, hφ] at hAB
    rw [hf hAB]
  · intro F hF
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hF)
    exact ⟨s i, mem_coe.2 (mem_image_of_mem _ (mem_univ _)), hφ i⟩
  · intro A hA
    obtain ⟨i, -, rfl⟩ := mem_image.1 hA
    rw [hφ]
    exact hsub i
  · intro A hA B hB hAB
    obtain ⟨i, -, rfl⟩ := mem_image.1 hA
    obtain ⟨j, -, rfl⟩ := mem_image.1 hB
    rw [hφ, hφ]
    exact noninterf_of (hni i j (fun h => hAB (h ▸ rfl)))
  · rintro ⟨x, hx⟩
    have hc : (univ.image s).card = N := by
      rw [card_image_of_injective _ hs, card_univ, Fintype.card_fin]
    have hfc : (univ.image s).filter (fun A => x ∈ A) =
        (univ.filter (fun i => x ∈ s i)).image s := by
      ext A
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, hi⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, hi⟩
    rw [hc, hfc, card_image_of_injective _ hs] at hx
    have := hab x
    omega
  · intro A hA
    obtain ⟨i, -, rfl⟩ := mem_image.1 hA
    exact hmin i

/-- The paper's construction for `n = 12` (0-indexed). -/
def bs : Fin 15 → Finset (Fin 12) :=
  ![{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, {1, 6, 7, 8, 9, 10, 11}, {0, 2, 3, 4, 5, 11},
    {0, 3, 4, 5, 6, 7}, {0, 2, 8, 9, 10, 11}, {0, 3, 5, 6, 7, 8}, {0, 3, 6, 7, 8},
    {1, 3, 7, 8, 9}, {1, 3, 8, 9, 10}, {1, 2, 9, 10, 11}, {1, 2, 4, 5, 10},
    {1, 2, 4, 5, 6, 11}, {2, 4, 5, 6, 7, 9}, {10, 11}, {0, 4}]

/-- The filter: `[n]`, the sets `[n] \ {i}`, `[n] \ {1, 2}` and `[n] \ {3, 4}` (0-indexed). -/
def bf : Fin 15 → Finset (Fin 12) :=
  ![{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11},
    {0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, {0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11},
    {0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11}, {0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11},
    {0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11}, {0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11},
    {0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11}, {0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11},
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11}, {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11},
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}, {2, 3, 4, 5, 6, 7, 8, 9, 10, 11},
    {0, 1, 4, 5, 6, 7, 8, 9, 10, 11}]

theorem base : Good 12 2 :=
  good_of_indexed bs bf (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

section Product

variable {a b : ℕ}

/-- The disjoint union of `A ⊆ [a]` and `B ⊆ [b]` inside `[a + b]`. -/
def pair (A : Finset (Fin a)) (B : Finset (Fin b)) : Finset (Fin (a + b)) :=
  A.image (Fin.castAdd b) ∪ B.image (Fin.natAdd a)

def left (C : Finset (Fin (a + b))) : Finset (Fin a) := univ.filter (fun x => Fin.castAdd b x ∈ C)

def right (C : Finset (Fin (a + b))) : Finset (Fin b) := univ.filter (fun y => Fin.natAdd a y ∈ C)

theorem castAdd_ne_natAdd (x : Fin a) (y : Fin b) : Fin.castAdd b x ≠ Fin.natAdd a y := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.coe_castAdd, Fin.coe_natAdd] at this
  omega

theorem mem_pair_L {A : Finset (Fin a)} {B : Finset (Fin b)} {x : Fin a} :
    Fin.castAdd b x ∈ pair A B ↔ x ∈ A := by
  simp only [pair, mem_union, mem_image]
  constructor
  · rintro (⟨x', hx', he⟩ | ⟨y, -, he⟩)
    · rwa [Fin.castAdd_injective _ _ he] at hx'
    · exact absurd he.symm (castAdd_ne_natAdd x y)
  · intro h
    exact Or.inl ⟨x, h, rfl⟩

theorem mem_pair_R {A : Finset (Fin a)} {B : Finset (Fin b)} {y : Fin b} :
    Fin.natAdd a y ∈ pair A B ↔ y ∈ B := by
  simp only [pair, mem_union, mem_image]
  constructor
  · rintro (⟨x, -, he⟩ | ⟨y', hy', he⟩)
    · exact absurd he (castAdd_ne_natAdd x y)
    · rwa [Fin.natAdd_injective _ _ he] at hy'
  · intro h
    exact Or.inr ⟨y, h, rfl⟩

theorem left_pair (A : Finset (Fin a)) (B : Finset (Fin b)) : left (pair A B) = A := by
  ext x
  simp [left, mem_pair_L]

theorem right_pair (A : Finset (Fin a)) (B : Finset (Fin b)) : right (pair A B) = B := by
  ext y
  simp [right, mem_pair_R]

theorem pair_inj {A A' : Finset (Fin a)} {B B' : Finset (Fin b)} (h : pair A B = pair A' B') :
    A = A' ∧ B = B' := by
  constructor
  · rw [← left_pair A B, h, left_pair]
  · rw [← right_pair A B, h, right_pair]

theorem card_pair (A : Finset (Fin a)) (B : Finset (Fin b)) :
    (pair A B).card = A.card + B.card := by
  unfold pair
  rw [card_union_of_disjoint, card_image_of_injective _ (Fin.castAdd_injective _ _),
    card_image_of_injective _ (Fin.natAdd_injective _ _)]
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨x, -, rfl⟩ := mem_image.1 hz
  obtain ⟨y, -, hy⟩ := mem_image.1 hz'
  exact castAdd_ne_natAdd x y hy.symm

theorem pair_subset {A A' : Finset (Fin a)} {B B' : Finset (Fin b)} (hA : A ⊆ A') (hB : B ⊆ B') :
    pair A B ⊆ pair A' B' :=
  union_subset_union (image_subset_image hA) (image_subset_image hB)

theorem left_mono_of_pair_subset {A : Finset (Fin a)} {B : Finset (Fin b)}
    {C : Finset (Fin (a + b))} (h : pair A B ⊆ C) : A ⊆ left C := by
  intro x hx
  simp only [left, mem_filter, mem_univ, true_and]
  exact h (mem_pair_L.2 hx)

theorem right_mono_of_pair_subset {A : Finset (Fin a)} {B : Finset (Fin b)}
    {C : Finset (Fin (a + b))} (h : pair A B ⊆ C) : B ⊆ right C := by
  intro y hy
  simp only [right, mem_filter, mem_univ, true_and]
  exact h (mem_pair_R.2 hy)

theorem left_subset_of_subset_pair {A : Finset (Fin a)} {B : Finset (Fin b)}
    {C : Finset (Fin (a + b))} (h : C ⊆ pair A B) : left C ⊆ A := by
  intro x hx
  simp only [left, mem_filter, mem_univ, true_and] at hx
  exact mem_pair_L.1 (h hx)

theorem right_subset_of_subset_pair {A : Finset (Fin a)} {B : Finset (Fin b)}
    {C : Finset (Fin (a + b))} (h : C ⊆ pair A B) : right C ⊆ B := by
  intro y hy
  simp only [right, mem_filter, mem_univ, true_and] at hy
  exact mem_pair_R.1 (h hy)

theorem insert_L (A : Finset (Fin a)) (B : Finset (Fin b)) (x : Fin a) :
    insert (Fin.castAdd b x) (pair A B) = pair (insert x A) B := by
  ext z
  refine Fin.addCases (fun x' => ?_) (fun y => ?_) z
  · rw [mem_insert, mem_pair_L, mem_pair_L, mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl (Fin.castAdd_injective _ _ h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (by rw [h])
      · exact Or.inr h
  · rw [mem_insert, mem_pair_R, mem_pair_R]
    constructor
    · rintro (h | h)
      · exact absurd h.symm (castAdd_ne_natAdd x y)
      · exact h
    · intro h
      exact Or.inr h

theorem insert_R (A : Finset (Fin a)) (B : Finset (Fin b)) (y : Fin b) :
    insert (Fin.natAdd a y) (pair A B) = pair A (insert y B) := by
  ext z
  refine Fin.addCases (fun x => ?_) (fun y' => ?_) z
  · rw [mem_insert, mem_pair_L, mem_pair_L]
    constructor
    · rintro (h | h)
      · exact absurd h (castAdd_ne_natAdd x y)
      · exact h
    · intro h
      exact Or.inr h
  · rw [mem_insert, mem_pair_R, mem_pair_R, mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl (Fin.natAdd_injective _ _ h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (by rw [h])
      · exact Or.inr h

theorem good_prod {m k : ℕ} (hS : Good a m) (hT : Good b k) : Good (a + b) (m + k) := by
  classical
  obtain ⟨S, hSne, ⟨F, hF, φ, ⟨hφm, hφi, hφs⟩, hφsub, hφni⟩, hSab, hSmin⟩ := hS
  obtain ⟨T, hTne, ⟨F', hF', ψ, ⟨hψm, hψi, hψs⟩, hψsub, hψni⟩, hTab, hTmin⟩ := hT
  have hpinj : Function.Injective (fun p : Finset (Fin a) × Finset (Fin b) => pair p.1 p.2) := by
    intro p q h
    obtain ⟨h1, h2⟩ := pair_inj h
    exact Prod.ext h1 h2
  have memP : ∀ {X : Finset (Finset (Fin a))} {Y : Finset (Finset (Fin b))} {C},
      C ∈ (X ×ˢ Y).image (fun p => pair p.1 p.2) ↔ ∃ A ∈ X, ∃ B ∈ Y, pair A B = C := by
    intro X Y C
    simp only [mem_image, mem_product, Prod.exists]
    constructor
    · rintro ⟨A, B, ⟨hA, hB⟩, h⟩
      exact ⟨A, hA, B, hB, h⟩
    · rintro ⟨A, hA, B, hB, h⟩
      exact ⟨A, B, ⟨hA, hB⟩, h⟩
  let P := (S ×ˢ T).image (fun p => pair p.1 p.2)
  let G := (F ×ˢ F').image (fun p => pair p.1 p.2)
  let χ : Finset (Fin (a + b)) → Finset (Fin (a + b)) := fun C => pair (φ (left C)) (ψ (right C))
  have hχ : ∀ A B, χ (pair A B) = pair (φ A) (ψ B) := by
    intro A B
    simp only [χ, left_pair, right_pair]
  refine ⟨P, ?_, ⟨G, ?_, χ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨A, hA⟩ := hSne
    obtain ⟨B, hB⟩ := hTne
    exact ⟨pair A B, memP.2 ⟨A, hA, B, hB, rfl⟩⟩
  · intro C hC z
    obtain ⟨A, hA, B, hB, rfl⟩ := memP.1 hC
    refine Fin.addCases (fun x => ?_) (fun y => ?_) z
    · rw [insert_L]
      exact memP.2 ⟨insert x A, hF A hA x, B, hB, rfl⟩
    · rw [insert_R]
      exact memP.2 ⟨A, hA, insert y B, hF' B hB y, rfl⟩
  · intro C hC
    obtain ⟨A, hA, B, hB, rfl⟩ := memP.1 (mem_coe.1 hC)
    rw [hχ]
    exact mem_coe.2 (memP.2 ⟨φ A, mem_coe.1 (hφm (mem_coe.2 hA)), ψ B,
      mem_coe.1 (hψm (mem_coe.2 hB)), rfl⟩)
  · intro C hC D hD h
    obtain ⟨A, hA, B, hB, rfl⟩ := memP.1 (mem_coe.1 hC)
    obtain ⟨A', hA', B', hB', rfl⟩ := memP.1 (mem_coe.1 hD)
    rw [hχ, hχ] at h
    obtain ⟨h1, h2⟩ := pair_inj h
    rw [hφi (mem_coe.2 hA) (mem_coe.2 hA') h1, hψi (mem_coe.2 hB) (mem_coe.2 hB') h2]
  · intro C hC
    obtain ⟨F1, hF1, F2, hF2, rfl⟩ := memP.1 (mem_coe.1 hC)
    obtain ⟨A, hA, hAe⟩ := hφs (mem_coe.2 hF1)
    obtain ⟨B, hB, hBe⟩ := hψs (mem_coe.2 hF2)
    refine ⟨pair A B, mem_coe.2 (memP.2 ⟨A, mem_coe.1 hA, B, mem_coe.1 hB, rfl⟩), ?_⟩
    rw [hχ, hAe, hBe]
  · intro C hC
    obtain ⟨A, hA, B, hB, rfl⟩ := memP.1 hC
    rw [hχ]
    exact pair_subset (hφsub A hA) (hψsub B hB)
  · intro C hC D hD hCD E hE
    obtain ⟨A, hA, B, hB, rfl⟩ := memP.1 hC
    obtain ⟨A', hA', B', hB', rfl⟩ := memP.1 hD
    rw [hχ, hχ] at hE
    obtain ⟨h1, h2, h3, h4⟩ := hE
    by_cases hAA : A = A'
    · have hBB : B ≠ B' := fun h => hCD (by rw [hAA, h])
      exact hψni B hB B' hB' hBB (right E) ⟨right_mono_of_pair_subset h1,
        right_subset_of_subset_pair h2, right_mono_of_pair_subset h3,
        right_subset_of_subset_pair h4⟩
    · exact hφni A hA A' hA' hAA (left E) ⟨left_mono_of_pair_subset h1,
        left_subset_of_subset_pair h2, left_mono_of_pair_subset h3,
        left_subset_of_subset_pair h4⟩
  · rintro ⟨z, hz⟩
    have hPc : P.card = S.card * T.card := by
      simp only [P]
      rw [card_image_of_injective _ hpinj, card_product]
    have hSpos : 0 < S.card := card_pos.2 hSne
    have hTpos : 0 < T.card := card_pos.2 hTne
    revert hz
    refine Fin.addCases (fun x => ?_) (fun y => ?_) z
    · intro hz
      have hfil : P.filter (fun C => Fin.castAdd b x ∈ C) =
          ((S.filter (fun A => x ∈ A)) ×ˢ T).image (fun p => pair p.1 p.2) := by
        ext C
        simp only [P, mem_filter]
        rw [memP, memP]
        constructor
        · rintro ⟨⟨A, hA, B, hB, rfl⟩, hx⟩
          exact ⟨A, mem_filter.2 ⟨hA, mem_pair_L.1 hx⟩, B, hB, rfl⟩
        · rintro ⟨A, hA, B, hB, rfl⟩
          exact ⟨⟨A, (mem_filter.1 hA).1, B, hB, rfl⟩, mem_pair_L.2 (mem_filter.1 hA).2⟩
      rw [hfil, card_image_of_injective ((S.filter (fun A => x ∈ A)) ×ˢ T) hpinj,
        card_product (S.filter (fun A => x ∈ A)) T] at hz
      try rw [hPc] at hz
      have hlt : 2 * (S.filter (fun A => x ∈ A)).card < S.card := by
        by_contra hge
        exact hSab ⟨x, by omega⟩
      have := Nat.mul_lt_mul_of_pos_right hlt hTpos
      rw [mul_assoc] at this
      linarith
    · intro hz
      have hfil : P.filter (fun C => Fin.natAdd a y ∈ C) =
          (S ×ˢ (T.filter (fun B => y ∈ B))).image (fun p => pair p.1 p.2) := by
        ext C
        simp only [P, mem_filter]
        rw [memP, memP]
        constructor
        · rintro ⟨⟨A, hA, B, hB, rfl⟩, hy⟩
          exact ⟨A, hA, B, mem_filter.2 ⟨hB, mem_pair_R.1 hy⟩, rfl⟩
        · rintro ⟨A, hA, B, hB, rfl⟩
          exact ⟨⟨A, hA, B, (mem_filter.1 hB).1, rfl⟩, mem_pair_R.2 (mem_filter.1 hB).2⟩
      rw [hfil, card_image_of_injective (S ×ˢ (T.filter (fun B => y ∈ B))) hpinj,
        card_product S (T.filter (fun B => y ∈ B))] at hz
      try rw [hPc] at hz
      have hlt : 2 * (T.filter (fun B => y ∈ B)).card < T.card := by
        by_contra hge
        exact hTab ⟨y, by omega⟩
      have := Nat.mul_lt_mul_of_pos_left hlt hSpos
      have e : S.card * (2 * (T.filter (fun B => y ∈ B)).card) =
          2 * (S.card * (T.filter (fun B => y ∈ B)).card) := by ring
      linarith
  · intro C hC
    obtain ⟨A, hA, B, hB, rfl⟩ := memP.1 hC
    rw [card_pair]
    exact Nat.add_le_add (hSmin A hA) (hTmin B hB)

end Product

theorem good_mono {n m m' : ℕ} (h : Good n m) (hm : m' ≤ m) : Good n m' := by
  obtain ⟨S, h1, h2, h3, h4⟩ := h
  exact ⟨S, h1, h2, h3, fun A hA => le_trans hm (h4 A hA)⟩

theorem good_any : ∀ j : ℕ, ∃ n, Good n (2 * j + 2) := by
  intro j
  induction j with
  | zero => exact ⟨12, base⟩
  | succ j ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 12, by
      have := good_prod hn base
      rwa [show 2 * j + 2 + 2 = 2 * (j + 1) + 2 by ring] at this⟩

end OMA.P_arxiv_2405_10639

open OMA.P_arxiv_2405_10639 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_10639.main := by
  intro m _
  obtain ⟨n, hn⟩ := good_any m
  exact ⟨n, good_mono hn (by omega)⟩
