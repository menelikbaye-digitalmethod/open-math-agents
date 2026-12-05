import OMAStatements.S_oeis_a054726

namespace TerraGraph

def reverseOn {α : Type*} [LinearOrder α] (s : Finset α) (x : s) : s :=
  let e := s.orderIsoOfFin rfl
  e (Fin.rev (e.symm x))

theorem reverseOn_reverseOn {α : Type*} [LinearOrder α] (s : Finset α) (x : s) :
    reverseOn s (reverseOn s x) = x := by
  simp [reverseOn]

theorem reverseOn_lt {α : Type*} [LinearOrder α] (s : Finset α) (x y : s) :
    reverseOn s x < reverseOn s y ↔ y < x := by
  simp [reverseOn]


noncomputable def flip {α : Type*} [LinearOrder α] (s : Finset α) (A : Finset s) : Finset s :=
  A.image (reverseOn s)

theorem flip_union {α : Type*} [LinearOrder α] (s : Finset α) (A B : Finset s) :
    flip s (A ∪ B) = flip s A ∪ flip s B := by
  simp [flip, Finset.image_union]

theorem flip_flip {α : Type*} [LinearOrder α] (s : Finset α) (A : Finset s) :
    flip s (flip s A) = A := by
  simp only [flip, Finset.image_image, Function.comp_def, reverseOn_reverseOn,
    Finset.image_id']


def reverseSupport {α : Type*} [LinearOrder α] (s : Finset α) (x : α) : α :=
  if h : x ∈ s then (reverseOn s ⟨x, h⟩).val else x

theorem reverseSupport_mem {α : Type*} [LinearOrder α] (s : Finset α) (x : α) :
    reverseSupport s x ∈ s ↔ x ∈ s := by
  by_cases hx : x ∈ s
  · simp [reverseSupport, hx, (reverseOn s ⟨x, hx⟩).property]
  · simp [reverseSupport, hx]

theorem reverseSupport_involutive {α : Type*} [LinearOrder α] (s : Finset α) :
    Function.Involutive (reverseSupport s) := by
  intro x
  by_cases hx : x ∈ s
  · simp only [reverseSupport, hx, dite_true]
    have hr := (reverseOn s ⟨x, hx⟩).property
    simp only [hr, dite_true]
    exact congrArg Subtype.val (reverseOn_reverseOn s ⟨x, hx⟩)
  · simp [reverseSupport, hx]


noncomputable def shuffle {α : Type*} [LinearOrder α] (s A : Finset α) : Finset α :=
  A.image (reverseSupport s)

theorem shuffle_involutive {α : Type*} [LinearOrder α] (s A : Finset α) :
    shuffle s (shuffle s A) = A := by
  simp only [shuffle, Finset.image_image, Function.comp_def]
  have h : (fun x => reverseSupport s (reverseSupport s x)) = (fun x => x) :=
    funext (reverseSupport_involutive s)
  rw [h]
  exact Finset.image_id'

theorem shuffle_union {α : Type*} [LinearOrder α] (s A B : Finset α) :
    shuffle s (A ∪ B) = shuffle s A ∪ shuffle s B := by
  simp [shuffle, Finset.image_union]

theorem shuffle_fixed {α : Type*} [LinearOrder α] (s C : Finset α) (h : s ⊆ C) :
    shuffle s C = C := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    by_cases ys : y ∈ s
    · exact h ((reverseSupport_mem s y).2 ys)
    · simpa [reverseSupport, ys] using hy
  · intro hx
    apply Finset.mem_image.mpr
    refine ⟨reverseSupport s x, ?_, reverseSupport_involutive s x⟩
    by_cases xs : x ∈ s
    · exact h ((reverseSupport_mem s x).2 xs)
    · simpa [reverseSupport, xs] using hx


theorem shuffle_inter {α : Type*} [LinearOrder α] (s A B : Finset α) :
    shuffle s (A ∩ B) = shuffle s A ∩ shuffle s B := by
  exact Finset.image_inter A B (reverseSupport_involutive s).injective

def rowSupport {α : Type*} [LinearOrder α] (C A B : Finset α) : Finset α :=
  (A ∪ B) ∩ C

theorem rowSupport_swap {α : Type*} [LinearOrder α] (C A B : Finset α) :
    let s := rowSupport C A B
    rowSupport C (shuffle s B) (shuffle s A) = s := by
  dsimp only
  let s := rowSupport C A B
  have hs : s ⊆ C := Finset.inter_subset_right
  change (shuffle s B ∪ shuffle s A) ∩ C = s
  rw [Finset.union_comm, ← shuffle_union, ← shuffle_fixed s C hs, ← shuffle_inter]
  exact shuffle_fixed s s (Finset.Subset.rfl)

theorem rowSwap_involutive {α : Type*} [LinearOrder α] (C A B : Finset α) :
    let s := rowSupport C A B
    let A' := shuffle s B
    let B' := shuffle s A
    let s' := rowSupport C A' B'
    shuffle s' B' = A ∧ shuffle s' A' = B := by
  dsimp only
  rw [rowSupport_swap]
  exact ⟨shuffle_involutive _ _, shuffle_involutive _ _⟩


theorem reverseSupport_lt {α : Type*} [LinearOrder α] (s : Finset α) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) :
    reverseSupport s x < reverseSupport s y ↔ y < x := by
  simp only [reverseSupport, hx, hy, dite_true]
  change reverseOn s ⟨x, hx⟩ < reverseOn s ⟨y, hy⟩ ↔ (⟨y, hy⟩ : s) < ⟨x, hx⟩
  exact reverseOn_lt s ⟨x, hx⟩ ⟨y, hy⟩

theorem mem_shuffle {α : Type*} [LinearOrder α] (s A : Finset α) (x : α) :
    x ∈ shuffle s A ↔ reverseSupport s x ∈ A := by
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
    subst x
    simpa only [reverseSupport_involutive s y] using hy
  · intro hx
    exact Finset.mem_image.mpr ⟨reverseSupport s x, hx, reverseSupport_involutive s x⟩

def NoRise {α : Type*} [LinearOrder α] (A B : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ¬ x < y

theorem noRise_rowSwap {α : Type*} [LinearOrder α] (s A B : Finset α)
    (hA : A ⊆ s) (hB : B ⊆ s) :
    NoRise A B → NoRise (shuffle s B) (shuffle s A) := by
  intro h x hx y hy hxy
  have hx' : reverseSupport s x ∈ B := (mem_shuffle s B x).1 hx
  have hy' : reverseSupport s y ∈ A := (mem_shuffle s A y).1 hy
  have hxs : x ∈ s := (reverseSupport_mem s x).1 (hB hx')
  have hys : y ∈ s := (reverseSupport_mem s y).1 (hA hy')
  exact h _ hy' _ hx' ((reverseSupport_lt s hys hxs).2 hxy)


theorem rowSwap_union {α : Type*} [LinearOrder α] (C A B : Finset α) :
    let s := rowSupport C A B
    shuffle s B ∪ shuffle s A = A ∪ B := by
  dsimp only
  rw [Finset.union_comm, ← shuffle_union]
  exact shuffle_fixed _ _ Finset.inter_subset_left

theorem shuffle_outside {α : Type*} [LinearOrder α] (s A : Finset α) {x : α}
    (hx : x ∉ s) : x ∈ shuffle s A ↔ x ∈ A := by
  rw [mem_shuffle]
  simp [reverseSupport, hx]

theorem reverseSupport_compare_low {α : Type*} [LinearOrder α] (s : Finset α) (x y : α)
    (hx : ∀ z ∈ s, x < z) : x < reverseSupport s y ↔ x < y := by
  by_cases hy : y ∈ s
  · have hr := (reverseSupport_mem s y).2 hy
    exact iff_of_true (hx _ hr) (hx _ hy)
  · simp [reverseSupport, hy]

theorem shuffle_exists_above {α : Type*} [LinearOrder α] (s A : Finset α) (x : α)
    (hx : ∀ z ∈ s, x < z) :
    (∃ y ∈ shuffle s A, x < y) ↔ ∃ y ∈ A, x < y := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨reverseSupport s y, (mem_shuffle s A y).1 hy,
      (reverseSupport_compare_low s x y hx).2 hxy⟩
  · rintro ⟨y, hy, hxy⟩
    refine ⟨reverseSupport s y, (mem_shuffle s A _).2 ?_, ?_⟩
    · simpa only [reverseSupport_involutive s y] using hy
    · exact (reverseSupport_compare_low s x y hx).2 hxy


theorem shuffle_inter_fixed {α : Type*} [LinearOrder α] (s A C : Finset α) (h : s ⊆ C) :
    shuffle s A ∩ C = shuffle s (A ∩ C) := by
  rw [shuffle_inter, shuffle_fixed s C h]

theorem rowSwap_noRise {α : Type*} [LinearOrder α] (C A B : Finset α)
    (h : NoRise (A ∩ C) (B ∩ C)) :
    let s := rowSupport C A B
    NoRise (shuffle s B ∩ C) (shuffle s A ∩ C) := by
  dsimp only
  let s := rowSupport C A B
  have hs : s ⊆ C := Finset.inter_subset_right
  rw [shuffle_inter_fixed s B C hs, shuffle_inter_fixed s A C hs]
  apply noRise_rowSwap s (A ∩ C) (B ∩ C) ?_ ?_ h
  · intro x hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left B (Finset.mem_inter.mp hx).1,
      (Finset.mem_inter.mp hx).2⟩
  · intro x hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right A (Finset.mem_inter.mp hx).1,
      (Finset.mem_inter.mp hx).2⟩


theorem rowSwap_external_right {α : Type*} [LinearOrder α]
    (C A B D U : Finset α) (hA : NoRise (A ∩ D) U) (hB : NoRise (B ∩ D) U) :
    let s := rowSupport C A B
    NoRise (shuffle s B ∩ D) U ∧ NoRise (shuffle s A ∩ D) U := by
  dsimp only
  let s := rowSupport C A B
  have hu : shuffle s B ∪ shuffle s A = A ∪ B := rowSwap_union C A B
  have aux : ∀ R, R ⊆ A ∪ B → NoRise (R ∩ D) U := by
    intro R hR x hx y hy hxy
    have hxR := (Finset.mem_inter.mp hx).1
    have hxD := (Finset.mem_inter.mp hx).2
    rcases Finset.mem_union.mp (hR hxR) with hxA | hxB
    · exact hA x (Finset.mem_inter.mpr ⟨hxA, hxD⟩) y hy hxy
    · exact hB x (Finset.mem_inter.mpr ⟨hxB, hxD⟩) y hy hxy
  exact ⟨aux _ (hu ▸ Finset.subset_union_left),
    aux _ (hu ▸ Finset.subset_union_right)⟩


theorem rowSwap_external_left_one {α : Type*} [LinearOrder α]
    (SA SB A B U : Finset α)
    (hSA : ∀ x y, x ∈ SA → x ≤ y → y ∈ SA)
    (hA : NoRise (U ∩ SA) A) (hB : NoRise (U ∩ SB) B) :
    let C := SA ∩ SB
    let s := rowSupport C A B
    NoRise (U ∩ SB) (shuffle s B) := by
  dsimp only
  let C := SA ∩ SB
  let s := rowSupport C A B
  intro x hx y hy hxy
  have hxU := (Finset.mem_inter.mp hx).1
  have hxSB := (Finset.mem_inter.mp hx).2
  by_cases hxC : x ∈ C
  · have hxSA := (Finset.mem_inter.mp hxC).1
    have hu : shuffle s B ∪ shuffle s A = A ∪ B := rowSwap_union C A B
    have hyAB : y ∈ A ∪ B := hu ▸ Finset.mem_union_left _ hy
    rcases Finset.mem_union.mp hyAB with hyA | hyB
    · exact hA x (Finset.mem_inter.mpr ⟨hxU, hxSA⟩) y hyA hxy
    · exact hB x hx y hyB hxy
  · have hxSA : x ∉ SA := by
      intro hxSA
      exact hxC (Finset.mem_inter.mpr ⟨hxSA, hxSB⟩)
    have hlow : ∀ z ∈ s, x < z := by
      intro z hz
      have hzC : z ∈ C := (Finset.mem_inter.mp hz).2
      have hzSA : z ∈ SA := (Finset.mem_inter.mp hzC).1
      exact lt_of_not_ge (fun hzx => hxSA (hSA z x hzSA hzx))
    have hex : ∃ y ∈ shuffle s B, x < y := ⟨y, hy, hxy⟩
    obtain ⟨z, hz, hxz⟩ := (shuffle_exists_above s B x hlow).1 hex
    exact hB x hx z hz hxz


structure Row (α : Type*) [LinearOrder α] where
  shape : Finset α
  cells : Finset α

def Row.Well {α : Type*} [LinearOrder α] (r : Row α) : Prop :=
  (∀ x y, x ∈ r.shape → x ≤ y → y ∈ r.shape) ∧ r.cells ⊆ r.shape

def Row.Compat {α : Type*} [LinearOrder α] (r t : Row α) : Prop :=
  NoRise (r.cells ∩ t.shape) t.cells

noncomputable def swapRows {α : Type*} [LinearOrder α] (r t : Row α) : Row α × Row α :=
  let s := rowSupport (r.shape ∩ t.shape) r.cells t.cells
  (⟨t.shape, shuffle s t.cells⟩, ⟨r.shape, shuffle s r.cells⟩)

theorem swapRows_well {α : Type*} [LinearOrder α] {r t : Row α}
    (hr : r.Well) (ht : t.Well) : (swapRows r t).1.Well ∧ (swapRows r t).2.Well := by
  let s := rowSupport (r.shape ∩ t.shape) r.cells t.cells
  have hsr : s ⊆ r.shape := (Finset.inter_subset_right).trans Finset.inter_subset_left
  have hst : s ⊆ t.shape := (Finset.inter_subset_right).trans Finset.inter_subset_right
  constructor
  · refine ⟨ht.1, ?_⟩
    change shuffle s t.cells ⊆ t.shape
    calc
      shuffle s t.cells ⊆ shuffle s t.shape := Finset.image_subset_image ht.2
      _ = t.shape := shuffle_fixed _ _ hst
  · refine ⟨hr.1, ?_⟩
    change shuffle s r.cells ⊆ r.shape
    calc
      shuffle s r.cells ⊆ shuffle s r.shape := Finset.image_subset_image hr.2
      _ = r.shape := shuffle_fixed _ _ hsr

theorem swapRows_compat {α : Type*} [LinearOrder α] {r t : Row α}
    (hr : r.Well) (ht : t.Well) (hc : r.Compat t) :
    (swapRows r t).1.Compat (swapRows r t).2 := by
  let C := r.shape ∩ t.shape
  let s := rowSupport C r.cells t.cells
  have hc' : NoRise (r.cells ∩ C) (t.cells ∩ C) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_inter.mp hx
    have hxC := Finset.mem_inter.mp hx'.2
    exact hc x (Finset.mem_inter.mpr ⟨hx'.1, hxC.2⟩) y (Finset.mem_inter.mp hy).1 hxy
  have hnew := rowSwap_noRise C r.cells t.cells hc'
  have hw := swapRows_well hr ht
  change NoRise (shuffle s t.cells ∩ r.shape) (shuffle s r.cells)
  intro x hx y hy hxy
  have hxB := (Finset.mem_inter.mp hx).1
  have hxr := (Finset.mem_inter.mp hx).2
  have hxt : x ∈ t.shape := hw.1.2 hxB
  have hyr : y ∈ r.shape := hw.2.2 hy
  have hyt : y ∈ t.shape := ht.1 x y hxt (le_of_lt hxy)
  exact hnew x (Finset.mem_inter.mpr ⟨hxB, Finset.mem_inter.mpr ⟨hxr, hxt⟩⟩)
    y (Finset.mem_inter.mpr ⟨hy, Finset.mem_inter.mpr ⟨hyr, hyt⟩⟩) hxy


theorem swapRows_left {α : Type*} [LinearOrder α] {r t u : Row α}
    (hr : r.Well) (ht : t.Well) (h1 : u.Compat r) (h2 : u.Compat t) :
    u.Compat (swapRows r t).1 ∧ u.Compat (swapRows r t).2 := by
  constructor
  · exact rowSwap_external_left_one r.shape t.shape r.cells t.cells u.cells hr.1 h1 h2
  · have h := rowSwap_external_left_one t.shape r.shape t.cells r.cells u.cells ht.1 h2 h1
    change NoRise (u.cells ∩ r.shape) (shuffle (rowSupport (r.shape ∩ t.shape) r.cells t.cells) r.cells)
    simpa only [rowSupport, Finset.inter_comm r.shape t.shape,
      Finset.union_comm r.cells t.cells] using h

theorem swapRows_right {α : Type*} [LinearOrder α] {r t u : Row α}
    (h1 : r.Compat u) (h2 : t.Compat u) :
    (swapRows r t).1.Compat u ∧ (swapRows r t).2.Compat u := by
  exact rowSwap_external_right (r.shape ∩ t.shape) r.cells t.cells u.shape u.cells h1 h2

theorem swapRows_swap {α : Type*} [LinearOrder α] (r t : Row α) :
    swapRows (swapRows r t).1 (swapRows r t).2 = (r, t) := by
  have h := rowSwap_involutive (r.shape ∩ t.shape) r.cells t.cells
  simp only [swapRows]
  simp only [Finset.inter_comm t.shape r.shape]
  cases r
  cases t
  simp_all only


noncomputable def swapAt {α : Type*} [LinearOrder α] : ℕ → List (Row α) → List (Row α)
  | 0, r :: t :: xs => (swapRows r t).1 :: (swapRows r t).2 :: xs
  | k + 1, r :: xs => r :: swapAt k xs
  | _, xs => xs

def swapShapeAt {α : Type*} : ℕ → List α → List α
  | 0, r :: t :: xs => t :: r :: xs
  | k + 1, r :: xs => r :: swapShapeAt k xs
  | _, xs => xs

theorem swapAt_shapes {α : Type*} [LinearOrder α] (k : ℕ) (xs : List (Row α)) :
    (swapAt k xs).map Row.shape = swapShapeAt k (xs.map Row.shape) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons r ys =>
      cases ys with
      | nil => rfl
      | cons t zs => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons r ys => simp only [swapAt, swapShapeAt, List.map_cons, ih]

theorem swapAt_involutive {α : Type*} [LinearOrder α] (k : ℕ) :
    Function.Involutive (swapAt (α := α) k) := by
  intro xs
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons r ys =>
      cases ys with
      | nil => rfl
      | cons t zs =>
        simp only [swapAt]
        have h := swapRows_swap r t
        exact congrArg (fun p : Row α × Row α => p.1 :: p.2 :: zs) h
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons r ys => simp only [swapAt, ih]


theorem swapAt_well {α : Type*} [LinearOrder α] (k : ℕ) (xs : List (Row α))
    (h : ∀ r ∈ xs, r.Well) : ∀ r ∈ swapAt k xs, r.Well := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simpa only [swapAt] using h
    | cons r ys =>
      cases ys with
      | nil => simpa only [swapAt] using h
      | cons t zs =>
        have hr : r.Well := h r (by simp)
        have ht : t.Well := h t (by simp)
        have hw := swapRows_well hr ht
        intro z hz
        simp only [swapAt, List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · exact hw.1
        · exact hw.2
        · exact h z (by simp [hz])
  | succ k ih =>
    cases xs with
    | nil => simpa only [swapAt] using h
    | cons r ys =>
      intro z hz
      simp only [swapAt, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h z (by simp)
      · exact ih ys (fun q hq => h q (by simp [hq])) z hz

theorem swapAt_left {α : Type*} [LinearOrder α] (k : ℕ) (xs : List (Row α))
    (u : Row α) (hw : ∀ r ∈ xs, r.Well) (h : ∀ r ∈ xs, u.Compat r) :
    ∀ r ∈ swapAt k xs, u.Compat r := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simpa only [swapAt] using h
    | cons r ys =>
      cases ys with
      | nil => simpa only [swapAt] using h
      | cons t zs =>
        have hswap := swapRows_left (hw r (by simp)) (hw t (by simp))
          (h r (by simp)) (h t (by simp))
        intro z hz
        simp only [swapAt, List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · exact hswap.1
        · exact hswap.2
        · exact h z (by simp [hz])
  | succ k ih =>
    cases xs with
    | nil => simpa only [swapAt] using h
    | cons r ys =>
      intro z hz
      simp only [swapAt, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h z (by simp)
      · exact ih ys (fun q hq => hw q (by simp [hq]))
          (fun q hq => h q (by simp [hq])) z hz

theorem swapAt_pairwise {α : Type*} [LinearOrder α] (k : ℕ) (xs : List (Row α))
    (hw : ∀ r ∈ xs, r.Well) (h : xs.Pairwise Row.Compat) :
    (swapAt k xs).Pairwise Row.Compat := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simpa only [swapAt] using h
    | cons r ys =>
      cases ys with
      | nil => simpa only [swapAt] using h
      | cons t zs =>
        have hrt := List.pairwise_cons.mp h
        have ht := List.pairwise_cons.mp hrt.2
        have hrw := hw r (by simp)
        have htw := hw t (by simp)
        have hcomp := swapRows_compat hrw htw (hrt.1 t (by simp))
        simp only [swapAt, List.pairwise_cons]
        refine ⟨?_, ?_, ht.2⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hcomp
          · exact (swapRows_right (hrt.1 z (by simp [hz])) (ht.1 z hz)).1
        · intro z hz
          exact (swapRows_right (hrt.1 z (by simp [hz])) (ht.1 z hz)).2
  | succ k ih =>
    cases xs with
    | nil => simpa only [swapAt] using h
    | cons r ys =>
      have hp := List.pairwise_cons.mp h
      have hy : ∀ q ∈ ys, q.Well := fun q hq => hw q (by simp [hq])
      simp only [swapAt, List.pairwise_cons]
      exact ⟨swapAt_left k ys r hy hp.1, ih ys hy hp.2⟩


noncomputable def swaps {α : Type*} [LinearOrder α] : List ℕ → List (Row α) → List (Row α)
  | [], xs => xs
  | k :: ks, xs => swaps ks (swapAt k xs)

def shapeSwaps {α : Type*} : List ℕ → List α → List α
  | [], xs => xs
  | k :: ks, xs => shapeSwaps ks (swapShapeAt k xs)

theorem shapeSwaps_cons {α : Type*} (ks : List ℕ) (a : α) (xs : List α) :
    shapeSwaps (ks.map Nat.succ) (a :: xs) = a :: shapeSwaps ks xs := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons, shapeSwaps, swapShapeAt, ih]

theorem shapeSwaps_append {α : Type*} (is js : List ℕ) (xs : List α) :
    shapeSwaps (is ++ js) xs = shapeSwaps js (shapeSwaps is xs) := by
  induction is generalizing xs with
  | nil => rfl
  | cons k ks ih => simp only [List.cons_append, shapeSwaps, ih]

theorem shapePerm_swaps {α : Type*} {xs ys : List α} (h : xs.Perm ys) :
    ∃ ks, shapeSwaps ks xs = ys := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | cons a h ih =>
    obtain ⟨ks, hks⟩ := ih
    exact ⟨ks.map Nat.succ, by simp only [shapeSwaps_cons, hks]⟩
  | swap a b l => exact ⟨[0], rfl⟩
  | trans h1 h2 ih1 ih2 =>
    obtain ⟨ks, hks⟩ := ih1
    obtain ⟨ls, hls⟩ := ih2
    exact ⟨ks ++ ls, by simpa only [shapeSwaps_append, hks] using hls⟩

theorem swaps_shapes {α : Type*} [LinearOrder α] (ks : List ℕ) (xs : List (Row α)) :
    (swaps ks xs).map Row.shape = shapeSwaps ks (xs.map Row.shape) := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih => simp only [swaps, shapeSwaps, ih, swapAt_shapes]

theorem swaps_well {α : Type*} [LinearOrder α] (ks : List ℕ) (xs : List (Row α))
    (hw : ∀ r ∈ xs, r.Well) : ∀ r ∈ swaps ks xs, r.Well := by
  induction ks generalizing xs with
  | nil => exact hw
  | cons k ks ih => exact ih _ (swapAt_well k xs hw)

theorem swaps_pairwise {α : Type*} [LinearOrder α] (ks : List ℕ) (xs : List (Row α))
    (hw : ∀ r ∈ xs, r.Well) (hc : xs.Pairwise Row.Compat) :
    (swaps ks xs).Pairwise Row.Compat := by
  induction ks generalizing xs with
  | nil => exact hc
  | cons k ks ih => exact ih _ (swapAt_well k xs hw) (swapAt_pairwise k xs hw hc)

theorem swaps_append {α : Type*} [LinearOrder α] (is js : List ℕ) (xs : List (Row α)) :
    swaps (is ++ js) xs = swaps js (swaps is xs) := by
  induction is generalizing xs with
  | nil => rfl
  | cons k ks ih => simp only [List.cons_append, swaps, ih]

theorem swaps_reverse {α : Type*} [LinearOrder α] (ks : List ℕ) (xs : List (Row α)) :
    swaps ks.reverse (swaps ks xs) = xs := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.reverse_cons, swaps, swaps_append, ih]
    exact swapAt_involutive k xs


theorem swapShapeAt_involutive {α : Type*} (k : ℕ) :
    Function.Involutive (swapShapeAt (α := α) k) := by
  intro xs
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons r ys => cases ys <;> rfl
  | succ k ih => cases xs <;> simp only [swapShapeAt, ih]

theorem shapeSwaps_reverse {α : Type*} (ks : List ℕ) (xs : List α) :
    shapeSwaps ks.reverse (shapeSwaps ks xs) = xs := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.reverse_cons, shapeSwaps, shapeSwaps_append, ih]
    exact swapShapeAt_involutive k xs

def fillings {α : Type*} [LinearOrder α] (shape : List (Finset α)) : Set (List (Row α)) :=
  {xs | xs.map Row.shape = shape ∧ (∀ r ∈ xs, r.Well) ∧ xs.Pairwise Row.Compat}

theorem fillings_perm {α : Type*} [LinearOrder α] (shape target : List (Finset α))
    (hp : shape.Perm target) : (fillings shape).ncard = (fillings target).ncard := by
  obtain ⟨ks, hks⟩ := shapePerm_swaps hp
  apply Set.BijOn.ncard_eq (f := swaps ks)
  refine ⟨?_, ?_, ?_⟩
  · intro xs hx
    refine ⟨?_, swaps_well ks xs hx.2.1, swaps_pairwise ks xs hx.2.1 hx.2.2⟩
    rw [swaps_shapes, hx.1, hks]
  · intro xs hx ys hy h
    have := congrArg (swaps ks.reverse) h
    simpa only [swaps_reverse] using this
  · intro ys hy
    refine ⟨swaps ks.reverse ys, ?_, ?_⟩
    · refine ⟨?_, swaps_well ks.reverse ys hy.2.1,
        swaps_pairwise ks.reverse ys hy.2.1 hy.2.2⟩
      rw [swaps_shapes, hy.1, ← hks, shapeSwaps_reverse]
    · simpa only [List.reverse_reverse] using swaps_reverse ks.reverse ys


def antifillings {α : Type*} [LinearOrder α] (shape : List (Finset α)) : Set (List (Row α)) :=
  {xs | xs.map Row.shape = shape ∧ (∀ r ∈ xs, r.Well) ∧
    xs.Pairwise (fun r t => t.Compat r)}

theorem reverse_mem_fillings {α : Type*} [LinearOrder α]
    (shape : List (Finset α)) (xs : List (Row α)) :
    xs ∈ antifillings shape ↔ xs.reverse ∈ fillings shape.reverse := by
  simp only [antifillings, fillings, Set.mem_ofPred_eq, List.map_reverse,
    List.reverse_inj, List.mem_reverse, List.pairwise_reverse]

theorem antifillings_ncard {α : Type*} [LinearOrder α] (shape : List (Finset α)) :
    (antifillings shape).ncard = (fillings shape).ncard := by
  calc
    (antifillings shape).ncard = (fillings shape.reverse).ncard := by
      apply Set.BijOn.ncard_eq (f := List.reverse)
      refine ⟨?_, ?_, ?_⟩
      · intro xs hx
        exact (reverse_mem_fillings shape xs).1 hx
      · intro xs hx ys hy hxy
        simpa only [List.reverse_inj] using hxy
      · intro ys hy
        refine ⟨ys.reverse, ?_, List.reverse_reverse ys⟩
        apply (reverse_mem_fillings shape ys.reverse).2
        simpa only [List.reverse_reverse] using hy
    _ = (fillings shape).ncard := fillings_perm shape.reverse shape (List.reverse_perm shape)


noncomputable def upshape {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => i < j)

noncomputable def graphRow {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : Row (Fin n) :=
  by
    classical
    exact ⟨upshape i, (upshape i).filter (G.Adj i)⟩

noncomputable def graphRows {n : ℕ} (G : SimpleGraph (Fin n)) : List (Row (Fin n)) :=
  List.ofFn (graphRow G)

noncomputable def triangle (n : ℕ) : List (Finset (Fin n)) := List.ofFn upshape

@[simp] theorem mem_upshape {n : ℕ} (i j : Fin n) : j ∈ upshape i ↔ i < j := by
  simp [upshape]

@[simp] theorem mem_graphRow {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    j ∈ (graphRow G i).cells ↔ i < j ∧ G.Adj i j := by
  simp [graphRow]

theorem graphRow_well {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    (graphRow G i).Well := by
  constructor
  · intro x y hx hxy
    exact mem_upshape i y |>.2 (lt_of_lt_of_le ((mem_upshape i x).1 hx) hxy)
  · intro x hx
    exact (mem_upshape i x).2 ((mem_graphRow G i x).1 hx).1

theorem graphRows_shape {n : ℕ} (G : SimpleGraph (Fin n)) :
    (graphRows G).map Row.shape = triangle n := by
  simp [graphRows, graphRow, triangle, List.map_ofFn, Function.comp_def]

theorem graphRows_well {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ r ∈ graphRows G, r.Well := by
  simp only [graphRows, List.forall_mem_ofFn_iff]
  exact graphRow_well G

theorem graphRows_cross {n : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.S_oeis_a054726.NonCrossing G ↔ (graphRows G).Pairwise Row.Compat := by
  rw [graphRows, List.pairwise_ofFn]
  constructor
  · intro h i j hij x hx y hy hxy
    have hx1 := Finset.mem_inter.mp hx
    have hix := (mem_graphRow G i x).1 hx1.1
    have hjx := (mem_upshape j x).1 hx1.2
    have hjy := (mem_graphRow G j y).1 hy
    exact h i x j y hix.1 hjy.1 hix.2 hjy.2 (Or.inl ⟨hij, hjx, hxy⟩)
  · intro h a b c d hab hcd habg hcdg hbad
    rcases hbad with ⟨hac, hcb, hbd⟩ | ⟨hca, had, hdb⟩
    · exact h hac b (Finset.mem_inter.mpr ⟨(mem_graphRow G a b).2 ⟨hab, habg⟩,
        (mem_upshape c b).2 hcb⟩) d ((mem_graphRow G c d).2 ⟨hcd, hcdg⟩) hbd
    · exact h hca d (Finset.mem_inter.mpr ⟨(mem_graphRow G c d).2 ⟨hcd, hcdg⟩,
        (mem_upshape a d).2 had⟩) b ((mem_graphRow G a b).2 ⟨hab, habg⟩) hdb

theorem graphRows_nest {n : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.S_oeis_a054726.NonNesting G ↔
      (graphRows G).Pairwise (fun r t => t.Compat r) := by
  rw [graphRows, List.pairwise_ofFn]
  constructor
  · intro h i j hij x hx y hy hxy
    have hx1 := Finset.mem_inter.mp hx
    have hjx := (mem_graphRow G j x).1 hx1.1
    have hiy := (mem_graphRow G i y).1 hy
    exact h i y j x hiy.1 hjx.1 hiy.2 hjx.2 (Or.inl ⟨hij, hxy⟩)
  · intro h a b c d hab hcd habg hcdg hbad
    rcases hbad with ⟨hac, hdb⟩ | ⟨hca, hbd⟩
    · exact h hac d (Finset.mem_inter.mpr ⟨(mem_graphRow G c d).2 ⟨hcd, hcdg⟩,
        (mem_upshape a d).2 (lt_trans hac hcd)⟩)
        b ((mem_graphRow G a b).2 ⟨hab, habg⟩) hdb
    · exact h hca b (Finset.mem_inter.mpr ⟨(mem_graphRow G a b).2 ⟨hab, habg⟩,
        (mem_upshape c b).2 (lt_trans hca hab)⟩)
        d ((mem_graphRow G c d).2 ⟨hcd, hcdg⟩) hbd


noncomputable def rowAt {n : ℕ} (xs : List (Row (Fin n))) (h : xs.length = n)
    (i : Fin n) : Row (Fin n) := xs.get ⟨i.val, by simp [h]⟩

noncomputable def decode {n : ℕ} (xs : List (Row (Fin n))) (h : xs.length = n) :
    SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ j ∈ (rowAt xs h i).cells) ∨ (j < i ∧ i ∈ (rowAt xs h j).cells)
  symm := ⟨by intro i j h; exact h.symm⟩
  loopless := ⟨by intro i h; rcases h with h | h <;> exact (lt_irrefl i) h.1⟩

theorem rowAt_shape {n : ℕ} (xs : List (Row (Fin n))) (h : xs.length = n)
    (hshape : xs.map Row.shape = triangle n) (i : Fin n) :
    (rowAt xs h i).shape = upshape i := by
  have hi : i.val < xs.length := by simp [h]
  have he := congrArg (fun l : List (Finset (Fin n)) => l[i.val]?) hshape
  simpa [triangle, rowAt, hi, i.isLt] using he


theorem row_ext {α : Type*} [LinearOrder α] {r t : Row α}
    (hs : r.shape = t.shape) (hc : r.cells = t.cells) : r = t := by
  cases r
  cases t
  simp_all

theorem graphRow_decode {n : ℕ} (xs : List (Row (Fin n))) (h : xs.length = n)
    (hshape : xs.map Row.shape = triangle n) (hw : ∀ r ∈ xs, r.Well) (i : Fin n) :
    graphRow (decode xs h) i = rowAt xs h i := by
  apply row_ext
  · exact (rowAt_shape xs h hshape i).symm
  · ext j
    rw [mem_graphRow]
    constructor
    · rintro ⟨hij, hadj⟩
      rcases hadj with ⟨_, hj⟩ | ⟨hji, _⟩
      · exact hj
      · exact (lt_asymm hij hji).elim
    · intro hj
      have hi := hw (rowAt xs h i) (List.get_mem xs ⟨i.val, by simp [h]⟩)
      have hij : i < j := (mem_upshape i j).1 (by
        rw [← rowAt_shape xs h hshape i]
        exact hi.2 hj)
      exact ⟨hij, Or.inl ⟨hij, hj⟩⟩

theorem graphRows_decode {n : ℕ} (xs : List (Row (Fin n))) (h : xs.length = n)
    (hshape : xs.map Row.shape = triangle n) (hw : ∀ r ∈ xs, r.Well) :
    graphRows (decode xs h) = xs := by
  apply List.ext_get_iff.mpr
  refine ⟨by simp [graphRows, h], ?_⟩
  intro k hk1 hk2
  let i : Fin n := ⟨k, by simpa [graphRows] using hk1⟩
  simpa [graphRows, rowAt, i] using graphRow_decode xs h hshape hw i


theorem graphRows_injective {n : ℕ} : Function.Injective (graphRows (n := n)) := by
  intro G H h
  have hrow : graphRow G = graphRow H := List.ofFn_injective h
  ext i j
  obtain hij | rfl | hji := lt_trichotomy i j
  · have he := congrArg Row.cells (congrFun hrow i)
    have hm := congrArg (fun s : Finset (Fin n) => j ∈ s) he
    simpa [hij] using hm
  · simp
  · have he := congrArg Row.cells (congrFun hrow j)
    have hm := congrArg (fun s : Finset (Fin n) => i ∈ s) he
    simpa [hji, G.adj_comm, H.adj_comm] using hm

theorem cross_bij {n : ℕ} :
    Set.BijOn (graphRows (n := n)) {G | OMA.S_oeis_a054726.NonCrossing G}
      (fillings (triangle n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G hG
    exact ⟨graphRows_shape G, graphRows_well G, (graphRows_cross G).1 hG⟩
  · exact graphRows_injective.injOn
  · intro xs hxs
    have hl : xs.length = n := by
      have he := congrArg List.length hxs.1
      simpa [triangle] using he
    let G := decode xs hl
    have he := graphRows_decode xs hl hxs.1 hxs.2.1
    refine ⟨G, (graphRows_cross G).2 ?_, he⟩
    rw [show graphRows G = xs from he]
    exact hxs.2.2

theorem nest_bij {n : ℕ} :
    Set.BijOn (graphRows (n := n)) {G | OMA.S_oeis_a054726.NonNesting G}
      (antifillings (triangle n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G hG
    exact ⟨graphRows_shape G, graphRows_well G, (graphRows_nest G).1 hG⟩
  · exact graphRows_injective.injOn
  · intro xs hxs
    have hl : xs.length = n := by
      have he := congrArg List.length hxs.1
      simpa [triangle] using he
    let G := decode xs hl
    have he := graphRows_decode xs hl hxs.1 hxs.2.1
    refine ⟨G, (graphRows_nest G).2 ?_, he⟩
    rw [show graphRows G = xs from he]
    exact hxs.2.2

end TerraGraph

theorem OMA.solution : type_of% @OMA.S_oeis_a054726.main := by
  intro n
  calc
    _ = (TerraGraph.fillings (TerraGraph.triangle n)).ncard := TerraGraph.cross_bij.ncard_eq
    _ = (TerraGraph.antifillings (TerraGraph.triangle n)).ncard :=
      (TerraGraph.antifillings_ncard _).symm
    _ = _ := TerraGraph.nest_bij.ncard_eq.symm

