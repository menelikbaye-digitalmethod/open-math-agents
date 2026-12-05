import OMAStatements.S_arxiv_2304_10077

/-!
Proof of Theorem 1 of arXiv:2304.10077 (Vuong Bui): if `ℓ, m ≥ 1` are not both `1`, then the
number `T n` of fixed polyiamonds satisfies `T ℓ * T m ≤ T (ℓ + m)`.

The argument follows the paper. Order cells lexicographically (column, then position in the
column). By symmetry `m ≥ 2`. For polyiamonds `A` (`ℓ` cells) and `B` (`m` cells) with largest
cell `P` of `A` and smallest cell `Q` of `B`, one of four constructions gives an `(ℓ + m)`-cell
polyiamond `C` containing `A` and a translate of `B`:
* Case 0: the last column of `A` has a left-pointing cell and the first column of `B` a
  right-pointing one; join them across a vertical edge.
* Case 1: `P` points right and `Q` points left; put `Q` just on top of `P`.
* Case 2: both point right; let `P` and `Q` coincide and add a cell below them.
* Case 3: both point left; let `P` and `Q` coincide and add a cell on top of the first column
  of `B`.
The cases are told apart from `C` alone (whether some leftmost columns hold exactly `ℓ` cells,
the direction of the `ℓ`-th cell, and whether the two cells above it are present), and in each
case `A` and the translate of `B` are recovered from `C` and its `ℓ`-th cell (`good_unique`).
All the data are invariant under lattice translations (`good_translate`), so the map
`(A, B) ↦ C` is injective on translation classes. Finiteness of `T n` comes from the bound
`|y - a| < n` on coordinates of cells of a connected `n`-cell set (`box_bound`).
-/
namespace OMA.P_arxiv_2304_10077

open OMA.S_arxiv_2304_10077

/-- Lexicographic order on cells: column first, then position in the column. -/
def L (x y : Cell) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)

instance (x y : Cell) : Decidable (L x y) := by unfold L; infer_instance

/-- The cell points left (it has a neighbour on its right). -/
def R (x : Cell) : Prop := (x.1 + x.2) % 2 = 1

def up (x : Cell) : Cell := (x.1, x.2 + 1)
def dn (x : Cell) : Cell := (x.1, x.2 - 1)

@[simp] lemma up_fst (x : Cell) : (up x).1 = x.1 := rfl
@[simp] lemma up_snd (x : Cell) : (up x).2 = x.2 + 1 := rfl
@[simp] lemma dn_fst (x : Cell) : (dn x).1 = x.1 := rfl
@[simp] lemma dn_snd (x : Cell) : (dn x).2 = x.2 - 1 := rfl

lemma up_dn (x : Cell) : up (dn x) = x := by ext <;> simp

lemma up_add (x s : Cell) : up (x + s) = up x + s := by ext <;> simp; ring
lemma dn_add (x s : Cell) : dn (x + s) = dn x + s := by ext <;> simp; ring

lemma L_refl (x : Cell) : L x x := by unfold L; omega

lemma L_trans {x y z : Cell} (h1 : L x y) (h2 : L y z) : L x z := by unfold L at *; omega

lemma L_antisymm {x y : Cell} (h1 : L x y) (h2 : L y x) : x = y := by
  unfold L at *; ext <;> omega

lemma L_total (x y : Cell) : L x y ∨ L y x := by unfold L; omega

lemma L_add (x y s : Cell) : L (x + s) (y + s) ↔ L x y := by
  unfold L; simp only [Prod.fst_add, Prod.snd_add]; omega

lemma R_add (x s : Cell) (hs : Even (s.1 + s.2)) : R (x + s) ↔ R x := by
  rw [Int.even_iff] at hs; unfold R; simp only [Prod.fst_add, Prod.snd_add]; omega

lemma odd_iff_R (x : Cell) : Odd (x.1 + x.2) ↔ R x := by rw [Int.odd_iff]; rfl

lemma Adj_symm {x y : Cell} (h : Adj x y) : Adj y x := by
  unfold Adj at *; rw [Int.odd_iff, Int.odd_iff] at *; omega

lemma Adj_add {x y s : Cell} (hs : Even (s.1 + s.2)) (h : Adj x y) : Adj (x + s) (y + s) := by
  unfold Adj at *; rw [Int.even_iff] at hs
  simp only [Prod.fst_add, Prod.snd_add, Int.odd_iff] at *; omega

lemma Adj_up (x : Cell) : Adj x (up x) := by unfold Adj; simp

/-! ### Connectivity -/

abbrev Rel (S : Finset Cell) : Cell → Cell → Prop := fun u v => u ∈ S ∧ v ∈ S ∧ Adj u v

lemma rtg_mono {S S' : Finset Cell} (h : S ⊆ S') {x y : Cell}
    (hxy : Relation.ReflTransGen (Rel S) x y) : Relation.ReflTransGen (Rel S') x y :=
  Relation.ReflTransGen.lift (p := Rel S') id
    (fun _ _ (huv : Rel S _ _) => ⟨h huv.1, h huv.2.1, huv.2.2⟩) _ _ hxy

lemma rtg_symm {S : Finset Cell} {x y : Cell}
    (hxy : Relation.ReflTransGen (Rel S) x y) : Relation.ReflTransGen (Rel S) y x := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, Adj_symm hbc.2.2⟩ ih

lemma conn_union {A B : Finset Cell} (hA : IsEdgeConnected A) (hB : IsEdgeConnected B)
    (a b : Cell) (ha : a ∈ A) (hb : b ∈ B) (hab : a = b ∨ Adj a b) :
    IsEdgeConnected (A ∪ B) := by
  have hAB : Relation.ReflTransGen (Rel (A ∪ B)) a b := by
    rcases hab with rfl | hab
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single
        ⟨Finset.mem_union_left _ ha, Finset.mem_union_right _ hb, hab⟩
  have key : ∀ x ∈ A ∪ B, Relation.ReflTransGen (Rel (A ∪ B)) x a := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact rtg_mono Finset.subset_union_left (hA x hx a ha)
    · exact (rtg_mono Finset.subset_union_right (hB x hx b hb)).trans (rtg_symm hAB)
  intro x hx y hy
  exact (key x hx).trans (rtg_symm (key y hy))

lemma conn_insert {S : Finset Cell} (hS : IsEdgeConnected S) (e s : Cell) (hs : s ∈ S)
    (hes : Adj s e) : IsEdgeConnected (insert e S) := by
  have h1 : IsEdgeConnected ({e} : Finset Cell) := by
    intro x hx y hy
    rw [Finset.mem_singleton] at hx hy; subst hx; subst hy; exact Relation.ReflTransGen.refl
  have := conn_union hS h1 s e hs (Finset.mem_singleton_self e) (Or.inr hes)
  rwa [Finset.union_comm, ← Finset.insert_eq] at this

lemma conn_image {S : Finset Cell} (hS : IsEdgeConnected S) (t : Cell) (ht : Even (t.1 + t.2)) :
    IsEdgeConnected (S.image (· + t)) := by
  intro x hx y hy
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 hy
  exact Relation.ReflTransGen.lift (p := Rel (S.image (· + t))) (fun u => u + t)
    (fun u v (huv : Rel S u v) => ⟨Finset.mem_image_of_mem _ huv.1,
      Finset.mem_image_of_mem _ huv.2.1, Adj_add ht huv.2.2⟩) _ _ (hS x0 hx0 y0 hy0)

lemma exists_nbr {S : Finset Cell} (hS : IsEdgeConnected S) (h2 : 2 ≤ S.card) {x : Cell}
    (hx : x ∈ S) : ∃ y ∈ S, Adj x y := by
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ S, y ≠ x := by
    by_contra hcon
    push Not at hcon
    have : S ⊆ {x} := fun y hy => Finset.mem_singleton.2 (hcon y hy)
    have := Finset.card_le_card this
    simp at this; omega
  rcases (hS x hx y hy).cases_head with h | ⟨c, ⟨_, hc, hadj⟩, _⟩
  · exact absurd h.symm hyx
  · exact ⟨c, hc, hadj⟩

/-! ### Extremal cells -/

lemma exists_lmax (S : Finset Cell) (h : S.Nonempty) : ∃ P ∈ S, ∀ a ∈ S, L a P := by
  obtain ⟨c, hc, hcmax⟩ := S.exists_max_image (fun x => x.1) h
  have h' : (S.filter (fun x => x.1 = c.1)).Nonempty := ⟨c, by simp [hc]⟩
  obtain ⟨P, hP, hPmax⟩ := (S.filter (fun x => x.1 = c.1)).exists_max_image (fun x => x.2) h'
  simp only [Finset.mem_filter] at hP
  refine ⟨P, hP.1, fun a ha => ?_⟩
  have h1 := hcmax a ha
  by_cases hac : a.1 = c.1
  · have := hPmax a (by simp [ha, hac]); unfold L; omega
  · unfold L; omega

lemma exists_lmin (S : Finset Cell) (h : S.Nonempty) : ∃ Q ∈ S, ∀ b ∈ S, L Q b := by
  obtain ⟨c, hc, hcmin⟩ := S.exists_min_image (fun x => x.1) h
  have h' : (S.filter (fun x => x.1 = c.1)).Nonempty := ⟨c, by simp [hc]⟩
  obtain ⟨Q, hQ, hQmin⟩ := (S.filter (fun x => x.1 = c.1)).exists_min_image (fun x => x.2) h'
  simp only [Finset.mem_filter] at hQ
  refine ⟨Q, hQ.1, fun a ha => ?_⟩
  have h1 := hcmin a ha
  by_cases hac : a.1 = c.1
  · have := hQmin a (by simp [ha, hac]); unfold L; omega
  · unfold L; omega

/-! ### Finiteness of the number of polyiamonds -/

lemma spread {S : Finset Cell} (hS : IsEdgeConnected S) (f : Cell → ℕ)
    (hf : ∀ u v, Adj u v → f v ≤ f u + 1) {a : Cell} (ha : a ∈ S) (hfa : f a = 0) :
    ∀ y ∈ S, f y < S.card := by
  have claim : ∀ y, Relation.ReflTransGen (Rel S) a y → ∀ w ≤ f y, ∃ z ∈ S, f z = w := by
    intro y hy
    induction hy with
    | refl => intro w hw; exact ⟨a, ha, by omega⟩
    | @tail b c _ hbc ih =>
      intro w hw
      obtain ⟨_, hc, hadj⟩ := hbc
      have := hf b c hadj
      by_cases hwb : w ≤ f b
      · exact ih w hwb
      · exact ⟨c, hc, by omega⟩
  intro y hy
  have hsub : Finset.range (f y + 1) ⊆ S.image f := by
    intro w hw
    rw [Finset.mem_range] at hw
    obtain ⟨z, hz, hzw⟩ := claim y (hS a ha y hy) w (by omega)
    exact Finset.mem_image.2 ⟨z, hz, hzw⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := S) (f := f)
  simp at h1; omega

lemma box_bound {S : Finset Cell} (hS : IsEdgeConnected S) {a : Cell} (ha : a ∈ S)
    {y : Cell} (hy : y ∈ S) : (y.1 - a.1).natAbs < S.card ∧ (y.2 - a.2).natAbs < S.card := by
  constructor
  · refine spread hS (fun z => (z.1 - a.1).natAbs) (fun u v h => ?_) ha (by simp) y hy
    unfold Adj at h; simp only [Int.odd_iff] at h; omega
  · refine spread hS (fun z => (z.2 - a.2).natAbs) (fun u v h => ?_) ha (by simp) y hy
    unfold Adj at h; simp only [Int.odd_iff] at h; omega

lemma image_add_cancel {S S' : Finset Cell} {t1 t2 : Cell}
    (h : S.image (· + t1) = S'.image (· + t2)) : S' = S.image (· + (t1 - t2)) := by
  ext y
  constructor
  · intro hy
    have : y + t2 ∈ S.image (· + t1) := h ▸ Finset.mem_image_of_mem _ hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 this
    exact Finset.mem_image.2 ⟨x, hx, by rw [← sub_eq_iff_eq_add.2 hxy.symm]; abel⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have : x + t1 ∈ S'.image (· + t2) := h ▸ Finset.mem_image_of_mem _ hx
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.1 this
    have : z = x + (t1 - t2) := by rw [eq_sub_iff_add_eq.2 hzx]; abel
    rw [← this]; exact hz

lemma isTranslate_equiv (n : ℕ) : Equivalence (@IsTranslate n) where
  refl A := ⟨0, by simp, by ext; simp⟩
  symm := by
    rintro A B ⟨t, ht, h⟩
    refine ⟨-t, by rw [Int.even_iff] at ht ⊢; simp only [Prod.fst_neg, Prod.snd_neg]; omega, ?_⟩
    rw [h, Finset.image_image]; ext; simp
  trans := by
    rintro A B C ⟨t, ht, h⟩ ⟨u, hu, h'⟩
    refine ⟨t + u, by rw [Int.even_iff] at ht hu ⊢; simp only [Prod.fst_add, Prod.snd_add]; omega,
      ?_⟩
    rw [h', h, Finset.image_image]; ext; simp

lemma finite_quot (n : ℕ) (hn : 1 ≤ n) : Finite (Quot (@IsTranslate n)) := by
  let box : Finset Cell := Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) (n + 1)
  have key : ∀ c : Quot (@IsTranslate n), ∃ t : Cell, Even (t.1 + t.2) ∧
      (c.out).1.image (· + t) ⊆ box := by
    intro c
    obtain ⟨hcard, hconn⟩ := (c.out).2
    obtain ⟨a, ha⟩ : (c.out).1.Nonempty := by
      rw [← Finset.card_pos]; omega
    refine ⟨(-a.1, -a.2 + (a.1 + a.2) % 2), ?_, ?_⟩
    · rw [Int.even_iff]; omega
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      have hb := box_bound hconn ha hy
      rw [hcard] at hb
      simp only [box, Finset.mem_product, Finset.mem_Icc, Prod.fst_add, Prod.snd_add]
      omega
  choose t ht hbox using key
  let g : Quot (@IsTranslate n) → (box.powerset : Finset (Finset Cell)) :=
    fun c => ⟨(c.out).1.image (· + t c), Finset.mem_powerset.2 (hbox c)⟩
  refine Finite.of_injective g ?_
  intro c1 c2 h
  simp only [g, Subtype.mk.injEq] at h
  have h2 := image_add_cancel h
  rw [← Quot.out_eq c1, ← Quot.out_eq c2]
  refine Quot.sound ⟨t c1 - t c2, ?_, h2⟩
  have h1 := ht c1; have h3 := ht c2
  rw [Int.even_iff] at h1 h3 ⊢; simp only [Prod.fst_sub, Prod.snd_sub]; omega

end OMA.P_arxiv_2304_10077
namespace OMA.P_arxiv_2304_10077

open OMA.S_arxiv_2304_10077

/-! ### The four ways of combining two polyiamonds -/

/-- Case 0: `B` lies in columns strictly to the right of `A`. -/
def Good0 (C A B : Finset Cell) : Prop :=
  C = A ∪ B ∧ A.Nonempty ∧ ∀ a ∈ A, ∀ b ∈ B, a.1 < b.1

/-- Case 1: the largest cell `P` of `A` points right and `B` starts just on top of it. -/
def Good1 (C A B : Finset Cell) : Prop :=
  C = A ∪ B ∧ ∃ P ∈ A, (∀ a ∈ A, L a P) ∧ ¬ R P ∧ up P ∈ B ∧ ∀ b ∈ B, L P b ∧ b ≠ P

/-- Case 2: the largest cell of `A` is the smallest of `B`, it points right, and a cell is
added below it. -/
def Good2 (C A B : Finset Cell) : Prop :=
  ∃ P, C = insert (dn P) (A ∪ B) ∧ P ∈ A ∧ P ∈ B ∧ (∀ a ∈ A, L a P) ∧ (∀ b ∈ B, L P b) ∧
    ¬ R P ∧ up P ∈ B ∧ ∀ a ∈ A, a ≠ P → L a (dn P) ∧ a ≠ dn P

def Two (C : Finset Cell) (x : Cell) : Prop := up x ∈ C ∧ up (up x) ∈ C

/-- Case 3: the largest cell of `A` is the smallest of `B`, it points left, and a cell `e` is
added on top of the leftmost column of `B`. -/
def Good3 (C A B : Finset Cell) : Prop :=
  ∃ P e, C = insert e (A ∪ B) ∧ P ∈ A ∧ P ∈ B ∧ (∀ a ∈ A, L a P) ∧ (∀ b ∈ B, L P b) ∧
    R P ∧ e.1 = P.1 ∧ e ∉ B ∧ L P e ∧ e ≠ P ∧ (∀ b ∈ B, b.1 = P.1 → L b e) ∧ ¬ Two C P

def Good (C A B : Finset Cell) : Prop := Good0 C A B ∨ Good1 C A B ∨ Good2 C A B ∨ Good3 C A B

/-! ### Decoding -/

def Prop0 (ℓ : ℕ) (C : Finset Cell) : Prop := ∃ d : ℤ, (C.filter (fun y => y.1 ≤ d)).card = ℓ

def IsNth (ℓ : ℕ) (C : Finset Cell) (x : Cell) : Prop :=
  x ∈ C ∧ (C.filter (fun y => L y x)).card = ℓ

def IsTop (C : Finset Cell) (x e : Cell) : Prop := e ∈ C ∧ e.1 = x.1 ∧ ∀ y ∈ C, y.1 = x.1 → L y e

lemma nth_le {ℓ : ℕ} {C : Finset Cell} {x y : Cell} (hx : IsNth ℓ C x) (hy : IsNth ℓ C y)
    (hxy : L x y) : x = y := by
  by_contra hne
  have hsub : C.filter (fun z => L z x) ⊂ C.filter (fun z => L z y) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨y, Finset.mem_filter.2 ⟨hy.1, L_refl y⟩, fun h => ?_⟩
      exact hne (L_antisymm hxy (Finset.mem_filter.1 h).2)
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, L_trans hz.2 hxy⟩
  have := Finset.card_lt_card hsub
  rw [hx.2, hy.2] at this; omega

lemma nth_unique {ℓ : ℕ} {C : Finset Cell} {x y : Cell} (hx : IsNth ℓ C x) (hy : IsNth ℓ C y) :
    x = y := by
  rcases L_total x y with h | h
  · exact nth_le hx hy h
  · exact (nth_le hy hx h).symm

lemma top_unique {C : Finset Cell} {x e e' : Cell} (h : IsTop C x e) (h' : IsTop C x e') :
    e = e' :=
  L_antisymm (h'.2.2 e h.1 h.2.1) (h.2.2 e' h'.1 h'.2.1)

lemma not_prop0 {A C : Finset Cell} {P e : Cell} (hP : P ∈ A) (hAC : A ⊆ C)
    (hA : ∀ a ∈ A, a.1 ≤ P.1) (he : e ∈ C) (heA : e ∉ A) (he1 : e.1 = P.1)
    (hC : ∀ y ∈ C, y.1 < P.1 → y ∈ A) : ¬ Prop0 A.card C := by
  rintro ⟨d, hd⟩
  by_cases hdP : d < P.1
  · have hsub : C.filter (fun y => y.1 ≤ d) ⊆ A.erase P := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_erase]
      refine ⟨fun h => ?_, hC y hy.1 (by omega)⟩
      subst h; omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hP] at h1
    have : 0 < A.card := Finset.card_pos.2 ⟨P, hP⟩
    omega
  · have hsub : insert e A ⊆ C.filter (fun y => y.1 ≤ d) := by
      intro y hy
      rw [Finset.mem_insert] at hy
      rw [Finset.mem_filter]
      rcases hy with rfl | hy
      · exact ⟨he, by omega⟩
      · exact ⟨hAC hy, by have := hA y hy; omega⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem heA] at h1
    omega

/-- What can be read off from the combined set `C`. -/
def Decoded (C A B : Finset Cell) (x : Cell) : Prop :=
  (Prop0 A.card C ∧ A = C.filter (fun y => L y x) ∧ B = C.filter (fun y => ¬ L y x)) ∨
  (¬ Prop0 A.card C ∧ ¬ R x ∧ A = C.filter (fun y => L y x) ∧
    B = C.filter (fun y => ¬ L y x)) ∨
  (¬ Prop0 A.card C ∧ R x ∧ Two C x ∧
    A = insert (up x) (C.filter (fun y => L y x ∧ y ≠ x)) ∧ B = C.filter (fun y => ¬ L y x)) ∨
  (¬ Prop0 A.card C ∧ R x ∧ ¬ Two C x ∧ A = C.filter (fun y => L y x) ∧
    ∃ e, IsTop C x e ∧ B = insert x ((C.filter (fun y => ¬ L y x)).erase e))

lemma L_col {a b : Cell} (h : L a b) : a.1 ≤ b.1 := by unfold L at h; omega

lemma decode0 {C A B : Finset Cell} (h : Good0 C A B) :
    ∃ x, IsNth A.card C x ∧ Decoded C A B x := by
  obtain ⟨rfl, hAn, hcol⟩ := h
  obtain ⟨P, hP, hPmax⟩ := exists_lmax A hAn
  have hB : ∀ b ∈ B, ¬ L b P := fun b hb hbP => by
    have := hcol P hP b hb; have := L_col hbP; omega
  have hfA : A = (A ∪ B).filter (fun y => L y P) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro hy; exact ⟨Or.inl hy, hPmax y hy⟩
    · rintro ⟨hy | hy, hyP⟩
      · exact hy
      · exact absurd hyP (hB y hy)
  refine ⟨P, ⟨Finset.mem_union_left _ hP, hfA ▸ rfl⟩, Or.inl ⟨⟨P.1, ?_⟩, hfA, ?_⟩⟩
  · congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hy | hy, hyP⟩
      · exact hy
      · have := hcol P hP y hy; omega
    · intro hy; exact ⟨Or.inl hy, L_col (hPmax y hy)⟩
  · ext y
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro hy; exact ⟨Or.inr hy, hB y hy⟩
    · rintro ⟨hy | hy, hyP⟩
      · exact absurd (hPmax y hy) hyP
      · exact hy

lemma decode1 {C A B : Finset Cell} (h : Good1 C A B) :
    ∃ x, IsNth A.card C x ∧ Decoded C A B x := by
  obtain ⟨rfl, P, hP, hPmax, hR, hup, hB⟩ := h
  have hB' : ∀ b ∈ B, ¬ L b P := fun b hb hbP => (hB b hb).2 (L_antisymm hbP (hB b hb).1)
  have hfA : A = (A ∪ B).filter (fun y => L y P) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro hy; exact ⟨Or.inl hy, hPmax y hy⟩
    · rintro ⟨hy | hy, hyP⟩
      · exact hy
      · exact absurd hyP (hB' y hy)
  refine ⟨P, ⟨Finset.mem_union_left _ hP, hfA ▸ rfl⟩, Or.inr (Or.inl ⟨?_, hR, hfA, ?_⟩)⟩
  · refine not_prop0 hP Finset.subset_union_left (fun a ha => L_col (hPmax a ha))
      (Finset.mem_union_right _ hup) (fun h => ?_) rfl ?_
    · have := hPmax _ h; unfold L at this; simp at this
    · intro y hy hyP
      rcases Finset.mem_union.1 hy with hy | hy
      · exact hy
      · have := L_col (hB y hy).1; omega
  · ext y
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro hy; exact ⟨Or.inr hy, hB' y hy⟩
    · rintro ⟨hy | hy, hyP⟩
      · exact absurd (hPmax y hy) hyP
      · exact hy

lemma decode2 {C A B : Finset Cell} (h : Good2 C A B) :
    ∃ x, IsNth A.card C x ∧ Decoded C A B x := by
  obtain ⟨P, rfl, hPA, hPB, hPmax, hPmin, hR, hup, hA⟩ := h
  have hdnA : dn P ∉ A := fun h => (hA _ h (by intro h'; have := congrArg Prod.snd h'; simp at this)).2 rfl
  have hLPdn : ¬ L P (dn P) := by unfold L; simp
  have hf : (insert (dn P) (A ∪ B)).filter (fun y => L y (dn P)) = insert (dn P) (A.erase P) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨hy | hy | hy, hyx⟩
      · exact Or.inl hy
      · by_cases hyP : y = P
        · subst hyP; exact absurd hyx hLPdn
        · exact Or.inr ⟨hyP, hy⟩
      · exact absurd (L_trans (hPmin y hy) hyx) hLPdn
    · rintro (rfl | ⟨hyP, hy⟩)
      · exact ⟨Or.inl rfl, L_refl _⟩
      · exact ⟨Or.inr (Or.inl hy), (hA y hy hyP).1⟩
  have hcard : ((insert (dn P) (A ∪ B)).filter (fun y => L y (dn P))).card = A.card := by
    rw [hf, Finset.card_insert_of_notMem (fun h => hdnA (Finset.mem_erase.1 h).2),
      Finset.card_erase_of_mem hPA]
    have : 0 < A.card := Finset.card_pos.2 ⟨P, hPA⟩
    omega
  refine ⟨dn P, ⟨Finset.mem_insert_self _ _, hcard⟩, Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩))⟩
  · refine not_prop0 hPA (fun y hy => Finset.mem_insert_of_mem (Finset.mem_union_left _ hy))
      (fun a ha => L_col (hPmax a ha)) (Finset.mem_insert_self _ _) hdnA rfl ?_
    intro y hy hyP
    simp only [Finset.mem_insert, Finset.mem_union] at hy
    rcases hy with rfl | hy | hy
    · simp at hyP
    · exact hy
    · have := L_col (hPmin y hy); omega
  · unfold R at hR ⊢; simp; omega
  · refine ⟨?_, ?_⟩
    · rw [up_dn]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hPA)
    · rw [up_dn]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hup)
  · rw [up_dn]
    ext y
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_union]
    constructor
    · intro hy
      by_cases hyP : y = P
      · exact Or.inl hyP
      · exact Or.inr ⟨Or.inr (Or.inl hy), (hA y hy hyP).1, (hA y hy hyP).2⟩
    · rintro (rfl | ⟨hy | hy | hy, hyx, hne⟩)
      · exact hPA
      · exact absurd hy hne
      · exact hy
      · exact absurd (L_trans (hPmin y hy) hyx) hLPdn
  · ext y
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_union]
    constructor
    · intro hy
      refine ⟨Or.inr (Or.inr hy), fun h => hLPdn (L_trans (hPmin y hy) h)⟩
    · rintro ⟨hy | hy | hy, hyx⟩
      · subst hy; exact absurd (L_refl _) hyx
      · by_cases hyP : y = P
        · subst hyP; exact hPB
        · exact absurd (hA y hy hyP).1 hyx
      · exact hy

lemma decode3 {C A B : Finset Cell} (h : Good3 C A B) :
    ∃ x, IsNth A.card C x ∧ Decoded C A B x := by
  obtain ⟨P, e, hC, hPA, hPB, hPmax, hPmin, hR, he1, heB, hPe, heP, hcol, hTwo⟩ := h
  have heA : e ∉ A := fun h => heP (L_antisymm (hPmax e h) hPe)
  have hfA : A = C.filter (fun y => L y P) := by
    rw [hC]
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    · intro hy; exact ⟨Or.inr (Or.inl hy), hPmax y hy⟩
    · rintro ⟨hy | hy | hy, hyP⟩
      · subst hy; exact absurd (L_antisymm hyP hPe) heP
      · exact hy
      · rw [L_antisymm hyP (hPmin y hy)]; exact hPA
  have hPC : P ∈ C := hC ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hPA)
  have heC : e ∈ C := hC ▸ Finset.mem_insert_self _ _
  refine ⟨P, ⟨hPC, hfA ▸ rfl⟩, Or.inr (Or.inr (Or.inr ⟨?_, hR, hTwo, hfA, e, ⟨heC, he1, ?_⟩, ?_⟩))⟩
  · refine not_prop0 hPA (fun y hy => hC ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hy))
      (fun a ha => L_col (hPmax a ha)) heC heA he1 ?_
    intro y hy hyP
    rw [hC] at hy
    simp only [Finset.mem_insert, Finset.mem_union] at hy
    rcases hy with rfl | hy | hy
    · omega
    · exact hy
    · have := L_col (hPmin y hy); omega
  · intro y hy hy1
    rw [hC] at hy
    simp only [Finset.mem_insert, Finset.mem_union] at hy
    rcases hy with rfl | hy | hy
    · exact L_refl _
    · exact L_trans (hPmax y hy) hPe
    · exact hcol y hy hy1
  · rw [hC]
    ext y
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_union]
    constructor
    · intro hy
      by_cases hyP : y = P
      · exact Or.inl hyP
      · refine Or.inr ⟨fun h => heB (h ▸ hy), Or.inr (Or.inr hy), fun h => hyP ?_⟩
        exact L_antisymm h (hPmin y hy)
    · rintro (rfl | ⟨hye, hy | hy | hy, hyP⟩)
      · exact hPB
      · exact absurd hy hye
      · exact absurd (hPmax y hy) hyP
      · exact hy

lemma decode {C A B : Finset Cell} (h : Good C A B) : ∃ x, IsNth A.card C x ∧ Decoded C A B x := by
  rcases h with h | h | h | h
  · exact decode0 h
  · exact decode1 h
  · exact decode2 h
  · exact decode3 h

theorem good_unique {C A1 B1 A2 B2 : Finset Cell} (h1 : Good C A1 B1) (h2 : Good C A2 B2)
    (hc : A1.card = A2.card) : A1 = A2 ∧ B1 = B2 := by
  obtain ⟨x1, hx1, hd1⟩ := decode h1
  obtain ⟨x2, hx2, hd2⟩ := decode h2
  unfold Decoded at hd1 hd2
  rw [hc] at hx1 hd1
  have := nth_unique hx1 hx2
  subst this
  rcases hd1 with ⟨p1, a1, b1⟩ | ⟨p1, r1, a1, b1⟩ | ⟨p1, r1, t1, a1, b1⟩ |
      ⟨p1, r1, t1, a1, e1, he1, b1⟩ <;>
    rcases hd2 with ⟨p2, a2, b2⟩ | ⟨p2, r2, a2, b2⟩ | ⟨p2, r2, t2, a2, b2⟩ |
      ⟨p2, r2, t2, a2, e2, he2, b2⟩ <;>
    first
    | exact ⟨a1.trans a2.symm, b1.trans b2.symm⟩
    | exact absurd p1 p2
    | exact absurd p2 p1
    | exact absurd r1 r2
    | exact absurd r2 r1
    | exact absurd t1 t2
    | exact absurd t2 t1
    | exact ⟨a1.trans a2.symm, by rw [b1, b2, top_unique he1 he2]⟩

/-! ### Translation invariance -/

lemma mem_image_add {S : Finset Cell} {s x : Cell} : x + s ∈ S.image (· + s) ↔ x ∈ S := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h
    rw [add_left_injective s hyx] at hy; exact hy
  · intro h; exact Finset.mem_image_of_mem _ h

lemma two_image {C : Finset Cell} {s x : Cell} : Two (C.image (· + s)) (x + s) ↔ Two C x := by
  unfold Two; rw [up_add, up_add, mem_image_add, mem_image_add]

theorem good_translate {C A B : Finset Cell} (h : Good C A B) (s : Cell) (hs : Even (s.1 + s.2)) :
    Good (C.image (· + s)) (A.image (· + s)) (B.image (· + s)) := by
  rcases h with ⟨hC, hA, hcol⟩ | ⟨hC, P, hP, hPmax, hR, hup, hB⟩ |
      ⟨P, hC, hPA, hPB, hPmax, hPmin, hR, hup, hA⟩ |
      ⟨P, e, hC, hPA, hPB, hPmax, hPmin, hR, he1, heB, hPe, heP, hcol, hTwo⟩
  · refine Or.inl ⟨by rw [hC, Finset.image_union], hA.image _, ?_⟩
    simp only [Finset.forall_mem_image, Prod.fst_add]
    intro a ha b hb; have := hcol a ha b hb; omega
  · refine Or.inr (Or.inl ⟨by rw [hC, Finset.image_union], P + s, Finset.mem_image_of_mem _ hP,
      ?_, by rwa [R_add _ _ hs], by rw [up_add]; exact mem_image_add.2 hup, ?_⟩)
    · simp only [Finset.forall_mem_image, L_add]; exact hPmax
    · simp only [Finset.forall_mem_image, L_add, ne_eq, add_left_inj]; exact hB
  · refine Or.inr (Or.inr (Or.inl ⟨P + s, by rw [hC, Finset.image_insert, Finset.image_union,
      dn_add], Finset.mem_image_of_mem _ hPA, Finset.mem_image_of_mem _ hPB, ?_, ?_,
      by rwa [R_add _ _ hs], by rw [up_add]; exact mem_image_add.2 hup, ?_⟩))
    · simp only [Finset.forall_mem_image, L_add]; exact hPmax
    · simp only [Finset.forall_mem_image, L_add]; exact hPmin
    · simp only [Finset.forall_mem_image, dn_add, L_add, ne_eq, add_left_inj]; exact hA
  · refine Or.inr (Or.inr (Or.inr ⟨P + s, e + s, by rw [hC, Finset.image_insert,
      Finset.image_union], Finset.mem_image_of_mem _ hPA, Finset.mem_image_of_mem _ hPB, ?_, ?_,
      by rwa [R_add _ _ hs], by simp [he1], by rw [mem_image_add]; exact heB, by rwa [L_add],
      by simpa using heP, ?_, ?_⟩))
    · simp only [Finset.forall_mem_image, L_add]; exact hPmax
    · simp only [Finset.forall_mem_image, L_add]; exact hPmin
    · simp only [Finset.forall_mem_image, L_add, Prod.fst_add, add_left_inj]; exact hcol
    · intro h; exact hTwo (two_image.1 h)

end OMA.P_arxiv_2304_10077
namespace OMA.P_arxiv_2304_10077

open OMA.S_arxiv_2304_10077

/-! ### Construction -/

lemma card_union_one {A B : Finset Cell} {P : Cell} (hPA : P ∈ A) (hPB : P ∈ B)
    (hA : ∀ a ∈ A, L a P) (hB : ∀ b ∈ B, L P b) : (A ∪ B).card + 1 = A.card + B.card := by
  have hI : A ∩ B = {P} := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hy1, hy2⟩; exact L_antisymm (hA y hy1) (hB y hy2)
    · rintro rfl; exact ⟨hPA, hPB⟩
  have := Finset.card_union_add_card_inter A B
  rw [hI, Finset.card_singleton] at this
  exact this

lemma card_union_disj {A B : Finset Cell} (h : ∀ a ∈ A, a ∉ B) :
    (A ∪ B).card = A.card + B.card := by
  have hI : A ∩ B = ∅ := Finset.eq_empty_of_forall_notMem (fun y hy =>
    h y (Finset.mem_inter.1 hy).1 (Finset.mem_inter.1 hy).2)
  have := Finset.card_union_add_card_inter A B
  rw [hI, Finset.card_empty] at this
  omega

theorem exists_good (A B : Finset Cell) (hA : IsEdgeConnected A) (hAn : A.Nonempty)
    (hB : IsEdgeConnected B) (hB2 : 2 ≤ B.card) :
    ∃ t : Cell, Even (t.1 + t.2) ∧ ∃ C : Finset Cell, C.card = A.card + B.card ∧
      IsEdgeConnected C ∧ Good C A (B.image (· + t)) := by
  have hBn : B.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨P, hP, hPmax⟩ := exists_lmax A hAn
  obtain ⟨Q, hQ, hQmin⟩ := exists_lmin B hBn
  have hcardB : ∀ t : Cell, (B.image (· + t)).card = B.card := fun t =>
    Finset.card_image_of_injective _ (add_left_injective t)
  by_cases h0 : (∃ p ∈ A, p.1 = P.1 ∧ R p) ∧ (∃ q ∈ B, q.1 = Q.1 ∧ ¬ R q)
  · -- Case 0
    obtain ⟨⟨p, hp, hp1, hpR⟩, ⟨q, hq, hq1, hqR⟩⟩ := h0
    let t : Cell := (p.1 + 1 - q.1, p.2 - q.2)
    have ht : Even (t.1 + t.2) := by
      unfold R at hpR hqR; rw [Int.even_iff]; simp only [t]; omega
    have hcol : ∀ a ∈ A, ∀ b ∈ B.image (· + t), a.1 < b.1 := by
      intro a ha
      simp only [Finset.forall_mem_image, Prod.fst_add]
      intro b hb
      have h1 := L_col (hPmax a ha); have h2 := L_col (hQmin b hb)
      simp only [t]; omega
    refine ⟨t, ht, A ∪ B.image (· + t), ?_, ?_, Or.inl ⟨rfl, hAn, hcol⟩⟩
    · rw [card_union_disj (fun a ha hb => by have := hcol a ha a hb; omega), hcardB]
    · refine conn_union hA (conn_image hB t ht) p (q + t) hp (Finset.mem_image_of_mem _ hq)
        (Or.inr ?_)
      unfold R at hpR
      unfold Adj; simp only [Prod.fst_add, Prod.snd_add, t, Int.odd_iff]; omega
  by_cases h1 : ¬ R P ∧ R Q
  · -- Case 1
    let t : Cell := (P.1 - Q.1, P.2 + 1 - Q.2)
    have ht : Even (t.1 + t.2) := by
      unfold R at h1; rw [Int.even_iff]; simp only [t]; omega
    have hQt : Q + t = up P := by ext <;> simp [t]
    have hB' : ∀ b ∈ B.image (· + t), L P b ∧ b ≠ P := by
      simp only [Finset.forall_mem_image]
      intro b hb
      have := (L_add Q b t).2 (hQmin b hb)
      rw [hQt] at this
      unfold L at this ⊢
      simp only [up_fst, up_snd] at this
      refine ⟨by omega, fun h => ?_⟩
      rw [h] at this; omega
    refine ⟨t, ht, A ∪ B.image (· + t), ?_, ?_, Or.inr (Or.inl ⟨rfl, P, hP, hPmax, h1.1,
      hQt ▸ Finset.mem_image_of_mem _ hQ, hB'⟩)⟩
    · rw [card_union_disj (fun a ha hb => (hB' a hb).2 (L_antisymm (hPmax a ha) (hB' a hb).1)),
        hcardB]
    · exact conn_union hA (conn_image hB t ht) P (up P) hP
        (hQt ▸ Finset.mem_image_of_mem _ hQ) (Or.inr (Adj_up P))
  -- Cases 2 and 3: the largest cell of `A` and the smallest of `B` point the same way.
  have hsame : R P ↔ R Q := by
    constructor
    · intro hRP; by_contra hRQ; exact h0 ⟨⟨P, hP, rfl, hRP⟩, ⟨Q, hQ, rfl, hRQ⟩⟩
    · intro hRQ; by_contra hRP; exact h1 ⟨hRP, hRQ⟩
  let t : Cell := (P.1 - Q.1, P.2 - Q.2)
  have ht : Even (t.1 + t.2) := by
    unfold R at hsame; rw [Int.even_iff]; simp only [t]; omega
  have hQt : Q + t = P := by ext <;> simp [t]
  set B' := B.image (· + t) with hB'def
  have hPB : P ∈ B' := hQt ▸ Finset.mem_image_of_mem _ hQ
  have hPmin : ∀ b ∈ B', L P b := by
    simp only [hB'def, Finset.forall_mem_image]
    intro b hb
    have := (L_add Q b t).2 (hQmin b hb)
    rwa [hQt] at this
  have hB'c : IsEdgeConnected B' := conn_image hB t ht
  have hAB : IsEdgeConnected (A ∪ B') := conn_union hA hB'c P P hP hPB (Or.inl rfl)
  have hcu := card_union_one hP hPB hPmax hPmin
  rw [hcardB] at hcu
  by_cases hRP : R P
  · -- Case 3
    have hRQ := hsame.1 hRP
    have hcolR : ∀ b ∈ B', b.1 = P.1 → R b := by
      simp only [hB'def, Finset.forall_mem_image]
      intro b hb hb1
      rw [R_add _ _ ht]
      by_contra hbR
      refine h0 ⟨⟨P, hP, rfl, hRP⟩, ⟨b, hb, ?_, hbR⟩⟩
      simp only [Prod.fst_add, t] at hb1; omega
    have hKn : (B'.filter (fun y => y.1 = P.1)).Nonempty := ⟨P, by simp [hPB]⟩
    obtain ⟨Q', hQ'K, hQ'max⟩ := exists_lmax _ hKn
    simp only [Finset.mem_filter] at hQ'K
    obtain ⟨hQ'B, hQ'1⟩ := hQ'K
    have hRQ' := hcolR Q' hQ'B hQ'1
    have hPQ' := hPmin Q' hQ'B
    have heB : up Q' ∉ B' := fun h => by
      have := hcolR _ h (by simp [hQ'1]); unfold R at this hRQ'; simp at this; omega
    have hPe : L P (up Q') := by unfold L at hPQ' ⊢; simp; omega
    have heP : up Q' ≠ P := fun h => by
      have h' := congrArg Prod.snd h; unfold L at hPQ'; simp at h'; omega
    have heA : up Q' ∉ A := fun h => heP (L_antisymm (hPmax _ h) hPe)
    have hTwo : ¬ Two (insert (up Q') (A ∪ B')) P := by
      rintro ⟨hu1, hu2⟩
      simp only [Finset.mem_insert, Finset.mem_union] at hu1 hu2
      have hQ'P : Q' = P := by
        rcases hu1 with h | h | h
        · ext
          · rw [hQ'1]
          · have := congrArg Prod.snd h; simp at this; omega
        · have := hPmax _ h; unfold L at this; simp at this
        · have := hcolR _ h (by simp); unfold R at this hRP; simp at this; omega
      rcases hu2 with h | h | h
      · have := congrArg Prod.snd h; rw [hQ'P] at this; simp at this
      · have := hPmax _ h; unfold L at this; simp at this
      · have := hQ'max _ (Finset.mem_filter.2 ⟨h, by simp⟩); rw [hQ'P] at this; unfold L at this; simp at this
    refine ⟨t, ht, insert (up Q') (A ∪ B'), ?_, ?_, Or.inr (Or.inr (Or.inr ⟨P, up Q', rfl, hP,
      hPB, hPmax, hPmin, hRP, by simp [hQ'1], heB, hPe, heP, ?_, hTwo⟩))⟩
    · rw [Finset.card_insert_of_notMem (by simp [heA, heB])]; omega
    · exact conn_insert hAB (up Q') Q' (Finset.mem_union_right _ hQ'B) (Adj_up Q')
    · intro b hb hb1
      have := hQ'max b (Finset.mem_filter.2 ⟨hb, hb1⟩)
      unfold L at this ⊢; simp; omega
  · -- Case 2
    have hRQ : ¬ R Q := fun h => hRP (hsame.2 h)
    obtain ⟨y, hy, hadj⟩ := exists_nbr hB hB2 hQ
    have hyQ : y = up Q := by
      have hL := hQmin y hy
      unfold Adj at hadj; unfold L at hL; unfold R at hRQ
      simp only [Int.odd_iff] at hadj
      ext <;> simp <;> omega
    have hupB : up P ∈ B' := by
      rw [← hQt, up_add, ← hyQ]; exact Finset.mem_image_of_mem _ hy
    have hnotdn : ∀ a ∈ A, ¬ (a.1 = P.1 ∧ a.2 = P.2 - 1) := by
      rintro a ha ⟨h1', h2'⟩
      refine h0 ⟨⟨a, ha, h1', ?_⟩, ⟨Q, hQ, rfl, hRQ⟩⟩
      unfold R at hRP ⊢; omega
    have hA' : ∀ a ∈ A, a ≠ P → L a (dn P) ∧ a ≠ dn P := by
      intro a ha haP
      have hne : a.1 ≠ P.1 ∨ a.2 ≠ P.2 := by
        by_contra hh; push Not at hh; exact haP (Prod.ext hh.1 hh.2)
      have hL := hPmax a ha
      have hnd := hnotdn a ha
      refine ⟨?_, fun h => hnd ⟨by rw [h]; rfl, by rw [h]; rfl⟩⟩
      unfold L at hL ⊢; simp only [dn_fst, dn_snd]; omega
    have hdnA : dn P ∉ A := fun h => hnotdn _ h ⟨rfl, rfl⟩
    have hdnB : dn P ∉ B' := fun h => by have := hPmin _ h; unfold L at this; simp at this
    refine ⟨t, ht, insert (dn P) (A ∪ B'), ?_, ?_, Or.inr (Or.inr (Or.inl ⟨P, rfl, hP, hPB,
      hPmax, hPmin, hRP, hupB, hA'⟩))⟩
    · rw [Finset.card_insert_of_notMem (by simp [hdnA, hdnB])]; omega
    · refine conn_insert hAB (dn P) P (Finset.mem_union_left _ hP) ?_
      have := Adj_up (dn P); rw [up_dn] at this; exact Adj_symm this

/-! ### Counting -/

theorem main_key (ℓ m : ℕ) (hl : 1 ≤ ℓ) (hm : 2 ≤ m) : T ℓ * T m ≤ T (ℓ + m) := by
  have hE : ∀ (A : Animal ℓ) (B : Animal m), ∃ t : Cell, Even (t.1 + t.2) ∧
      ∃ C : Animal (ℓ + m), Good C.1 A.1 (B.1.image (· + t)) := by
    intro A B
    obtain ⟨t, ht, C, hC, hCc, hG⟩ := exists_good A.1 B.1 A.2.2
      (Finset.card_pos.1 (by rw [A.2.1]; omega)) B.2.2 (by rw [B.2.1]; exact hm)
    exact ⟨t, ht, ⟨C, by rw [hC, A.2.1, B.2.1], hCc⟩, hG⟩
  choose t ht C hC using hE
  haveI := finite_quot (ℓ + m) (by omega)
  unfold T
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun p : Quot (@IsTranslate ℓ) × Quot (@IsTranslate m) => Quot.mk _ (C p.1.out p.2.out)) ?_
  rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
  simp only at h
  obtain ⟨s, hs, hCs⟩ := (Equivalence.eqvGen_iff (isTranslate_equiv _)).1 (Quot.eqvGen_exact h)
  have g1 := good_translate (hC a1.out b1.out) s hs
  rw [← hCs] at g1
  have hcard : ((a1.out).1.image (· + s)).card = (a2.out).1.card := by
    rw [Finset.card_image_of_injective _ (add_left_injective s), (a1.out).2.1, (a2.out).2.1]
  obtain ⟨hA, hB⟩ := good_unique g1 (hC a2.out b2.out) hcard
  have hB' : (b1.out).1.image (· + (t a1.out b1.out + s)) =
      (b2.out).1.image (· + t a2.out b2.out) := by
    rw [← hB, Finset.image_image]; congr 1; funext x; simp [Function.comp, add_assoc]
  refine Prod.ext ?_ ?_
  · rw [← Quot.out_eq a1, ← Quot.out_eq a2]
    exact Quot.sound ⟨s, hs, hA.symm⟩
  · rw [← Quot.out_eq b1, ← Quot.out_eq b2]
    refine Quot.sound ⟨t a1.out b1.out + s - t a2.out b2.out, ?_, image_add_cancel hB'⟩
    have e1 := ht a1.out b1.out; have e2 := ht a2.out b2.out
    rw [Int.even_iff] at e1 e2 hs ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; omega

theorem final : ∀ ℓ m : ℕ, 1 ≤ ℓ → 1 ≤ m → ¬ (ℓ = 1 ∧ m = 1) → T ℓ * T m ≤ T (ℓ + m) := by
  intro ℓ m hl hm hne
  by_cases h : 2 ≤ m
  · exact main_key ℓ m hl h
  · have h2 : 2 ≤ ℓ := by omega
    rw [mul_comm, add_comm]; exact main_key m ℓ hm h2

end OMA.P_arxiv_2304_10077

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_10077.main := OMA.P_arxiv_2304_10077.final
