import OMAStatements.S_arxiv_2302_08922

/-!
The branch packing and boundary coloring argument follows Nguyen, Scott, and Seymour
(https://arxiv.org/abs/2302.08922). Compactness handles arbitrary host vertex types.
-/

namespace Proof_S_arxiv_2302_08922

open SimpleGraph

variable {V : Type}

/-- A coloring on a vertex set, using a function with values on all vertices. -/
def Proper {α : Type} (G : SimpleGraph V) (S : Set V) (f : V → α) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj x y → f x ≠ f y

def Paint (G : SimpleGraph V) (S : Set V) (a : ℕ) : Prop :=
  ∃ f : V → Fin a, Proper G S f

lemma paint_mono {G : SimpleGraph V} {S X : Set V} {a : ℕ}
    (h : Paint G S a) (hX : X ⊆ S) : Paint G X a := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun {_ _} hx hy hxy => hf (hX hx) (hX hy) hxy⟩

/-- Each vertex of the piece has at most the given number of neighbors outside it. -/
def Boundary (G : SimpleGraph V) (S X : Set V) (b : ℕ) : Prop :=
  ∀ x ∈ X, ∃ W : Finset V, W.card ≤ b ∧
    ∀ y ∈ S, y ∉ X → G.Adj x y → y ∈ W

/-- Finite vertex sets suffice for coloring, by compactness of the space of color assignments. -/
lemma paint_compact {G : SimpleGraph V} {S : Set V} {q : ℕ}
    (h : ∀ A : Finset V, (↑A : Set V) ⊆ S → Paint G (↑A) q) : Paint G S q := by
  classical
  let : TopologicalSpace (Fin q) := ⊥
  let : DiscreteTopology (Fin q) := ⟨rfl⟩
  let E := {p : V × V // p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2}
  let C (e : E) : Set (V → Fin q) := {f | f e.1.1 ≠ f e.1.2}
  have hc (e : E) : IsClosed (C e) := by
    have ho : IsOpen {p : Fin q × Fin q | p.1 = p.2} := isOpen_discrete _
    have hc : Continuous (fun f : V → Fin q => (f e.1.1, f e.1.2)) :=
      (continuous_apply e.1.1).prodMk (continuous_apply e.1.2)
    exact (ho.preimage hc).isClosed_compl
  obtain ⟨f, _, hf⟩ := isCompact_univ.inter_iInter_nonempty C hc (by
    intro U
    let A := U.image (fun e => e.1.1) ∪ U.image (fun e => e.1.2)
    have hA : (↑A : Set V) ⊆ S := by
      intro x hx
      simp only [A, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨e, _, rfl⟩ | ⟨e, _, rfl⟩
      · exact e.2.1
      · exact e.2.2.1
    obtain ⟨f, hf⟩ := h A hA
    refine ⟨f, Set.mem_univ _, Set.mem_iInter.mpr fun e => Set.mem_iInter.mpr fun he => ?_⟩
    exact hf (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)) e.2.2.2)
  exact ⟨f, fun {x y} hx hy hxy => Set.mem_iInter.mp hf ⟨(x, y), hx, hy, hxy⟩⟩

/-- Use one block of colors for each color of the piece, avoiding the exterior colors. -/
lemma paint_extend {G : SimpleGraph V} {S X Y : Set V} {a b : ℕ}
    (hX : Paint G X a) (hY : Paint G Y (a * (b + 1))) (hYS : Y ⊆ S)
    (hB : Boundary G S X b) : Paint G (X ∪ Y) (a * (b + 1)) := by
  classical
  obtain ⟨f, hf⟩ := hX
  obtain ⟨g, hg⟩ := hY
  let g' (x : V) := finProdFinEquiv.symm (g x)
  have chooseSlot (x : V) (hx : x ∈ X) :
      ∃ j : Fin (b + 1), ∀ y ∈ Y, y ∉ X → G.Adj x y → j ≠ (g' y).2 := by
    obtain ⟨W, hW, hcover⟩ := hB x hx
    let I := W.image (fun y => (g' y).2)
    have hlt : I.card < (Finset.univ : Finset (Fin (b + 1))).card := by
      simpa using Nat.lt_succ_of_le (Finset.card_image_le.trans hW :
        (W.image (fun y => (g' y).2)).card ≤ b)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨j, fun y hy hn hxy he => hj (he ▸ Finset.mem_image_of_mem _ (hcover y (hYS hy) hn hxy))⟩
  let k (x : V) : Fin a × Fin (b + 1) :=
    if hx : x ∈ X then (f x, (chooseSlot x hx).choose) else g' x
  have hcross {x y : V} (hx : x ∈ X) (hy : y ∈ Y) (hyn : y ∉ X) (he : G.Adj x y) :
      k x ≠ k y := by
    intro eq
    have eq' := congrArg Prod.snd eq
    simp only [k, dif_pos hx, dif_neg hyn] at eq'
    exact (chooseSlot x hx).choose_spec y hy hyn he eq'
  refine ⟨fun x => finProdFinEquiv (k x), fun {x y} hx hy he eq => ?_⟩
  have hk := finProdFinEquiv.injective eq
  by_cases hxx : x ∈ X <;> by_cases hyy : y ∈ X
  · exact hf hxx hyy he (by simpa only [k, dif_pos hxx, dif_pos hyy] using congrArg Prod.fst hk)
  · exact hcross hxx (hy.resolve_left hyy) hyy he hk
  · exact hcross hyy (hx.resolve_left hxx) hxx he.symm hk.symm
  · apply hg (hx.resolve_left hxx) (hy.resolve_left hyy) he
    exact finProdFinEquiv.symm.injective (by simpa only [k, dif_neg hxx, dif_neg hyy] using hk)

/-- A union of pieces with bounded boundary and bounded chromatic number admits a uniform coloring. -/
lemma paint_union_pieces {ι : Type} {G : SimpleGraph V} {S : Set V} {a b : ℕ}
    (X : ι → Set V) (ha : 0 < a) (hS : ∀ i, X i ⊆ S)
    (hp : ∀ i, Paint G (X i) a) (hb : ∀ i, Boundary G S (X i) b) :
    Paint G (⋃ i, X i) (a * (b + 1)) := by
  classical
  have hfin (I : Finset ι) : Paint G (⋃ i ∈ I, X i) (a * (b + 1)) := by
    induction I using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => ⟨0, Nat.mul_pos ha (Nat.succ_pos _)⟩, ?_⟩
      simp [Proper]
    | @insert i I _ ih =>
      rw [Finset.set_biUnion_insert]
      exact paint_extend (hp i) ih (by
        intro x hx
        simp only [Set.mem_iUnion, exists_prop] at hx
        obtain ⟨j, _, hj⟩ := hx
        exact hS j hj) (hb i)
  apply paint_compact
  intro A hA
  have hchoose (x : A) : ∃ i, x.1 ∈ X i := Set.mem_iUnion.mp (hA x.2)
  let I := Finset.univ.image (fun x : A => (hchoose x).choose)
  apply paint_mono (hfin I)
  intro x hx
  let z : A := ⟨x, hx⟩
  exact Set.mem_iUnion.mpr ⟨(hchoose z).choose, Set.mem_iUnion.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ z), (hchoose z).choose_spec⟩⟩

lemma paint_add_one {G : SimpleGraph V} {X : Set V} {a : ℕ} (h : Paint G X a) (v : V) :
    Paint G (insert v X) (a + 1) := by
  classical
  obtain ⟨f, hf⟩ := h
  refine ⟨fun x => if x = v then Fin.last a else (f x).castSucc, ?_⟩
  intro x y hx hy he
  by_cases ex : x = v <;> by_cases ey : y = v
  · exact (he.ne (ex.trans ey.symm)).elim
  · simp [ex, ey, ne_comm, Fin.castSucc_ne_last]
  · simp [ex, ey, Fin.castSucc_ne_last]
  · simpa [ex, ey] using hf (hx.resolve_left ex) (hy.resolve_left ey) he

lemma paint_union {G : SimpleGraph V} {X Y : Set V} {a b : ℕ}
    (hX : Paint G X a) (hY : Paint G Y b) : Paint G (X ∪ Y) (a + b) := by
  classical
  obtain ⟨f, hf⟩ := hX
  obtain ⟨g, hg⟩ := hY
  let k (x : V) : Fin a ⊕ Fin b := if x ∈ X then Sum.inl (f x) else Sum.inr (g x)
  refine ⟨fun x => finSumFinEquiv (k x), fun {x y} hx hy he eq => ?_⟩
  have := finSumFinEquiv.injective eq
  by_cases hxx : x ∈ X <;> by_cases hyy : y ∈ X
  · exact hf hxx hyy he (by simpa [k, hxx, hyy] using this)
  · simp [k, hxx, hyy] at this
  · simp [k, hxx, hyy] at this
  · exact hg (hx.resolve_left hxx) (hy.resolve_left hyy) he (by simpa [k, hxx, hyy] using this)

/-- Words index the vertices of a full rooted tree of the given height. -/
def Word (d k : ℕ) := {l : List (Fin d) // l.length ≤ k}

def emptyWord (d k : ℕ) : Word d k := ⟨[], Nat.zero_le _⟩

def wordCons {d k : ℕ} (i : Fin d) (w : Word d k) : Word d (k + 1) :=
  ⟨i :: w.1, Nat.succ_le_succ w.2⟩

lemma word_cases {d k : ℕ} (w : Word d (k + 1)) :
    w = emptyWord d (k + 1) ∨ ∃ i u, w = wordCons i u := by
  obtain ⟨l, hl⟩ := w
  cases l with
  | nil => exact Or.inl rfl
  | cons i l => exact Or.inr ⟨i, ⟨l, Nat.le_of_succ_le_succ hl⟩, rfl⟩

lemma word_zero {d : ℕ} (w : Word d 0) : w = emptyWord d 0 := by
  apply Subtype.ext
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero w.2)

def wordEquiv (d k : ℕ) : Option (Fin d × Word d k) ≃ Word d (k + 1) where
  toFun
    | none => emptyWord d (k + 1)
    | some (i, w) => wordCons i w
  invFun w := match w with
    | ⟨[], _⟩ => none
    | ⟨i :: l, hl⟩ => some (i, ⟨l, Nat.le_of_succ_le_succ hl⟩)
  left_inv o := by cases o with
    | none => rfl
    | some p => obtain ⟨i, w⟩ := p; rfl
  right_inv w := by obtain ⟨l, hl⟩ := w; cases l <;> rfl

instance wordFintype (d : ℕ) : (k : ℕ) → Fintype (Word d k)
  | 0 => by
    letI : Subsingleton (Word d 0) := ⟨fun x y => (word_zero x).trans (word_zero y).symm⟩
    exact Fintype.ofSubsingleton (emptyWord d 0)
  | k + 1 => by
    letI := wordFintype d k
    exact Fintype.ofEquiv _ (wordEquiv d k)

def BoundarySize (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => BoundarySize d k + d * (@Fintype.card _ (wordFintype d k))

def PieceColors (d τ : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => PieceColors d τ k * (BoundarySize d k + 1) + τ + 1

lemma pieceColors_pos (d τ k : ℕ) : 0 < PieceColors d τ k := by
  cases k <;> simp [PieceColors]

/-- Adjacency along a word and its proper initial segments is exactly the tree adjacency. -/
def BranchMap {d k : ℕ} (G : SimpleGraph V) (f : Word d k → V) : Prop :=
  ∀ a b : Word d k, a.1 <+: b.1 → a.1.length < b.1.length →
    (G.Adj (f a) (f b) ↔ b.1.length = a.1.length + 1)

def TreeAt (d k : ℕ) (G : SimpleGraph V) (S : Set V) (v : V) : Prop :=
  ∃ f : Word d k ↪ V, f (emptyWord d k) = v ∧ (∀ w, f w ∈ S) ∧ BranchMap G f

/-- A pack consists of disjoint branch images that can be attached to the given root. -/
def Pack (d k m : ℕ) (G : SimpleGraph V) (S : Set V) (v : V)
    (f : Fin m × Word d k ↪ V) : Prop :=
  (∀ i, BranchMap G (fun w => f (i, w))) ∧
    ∀ i w, f (i, w) ∈ S ∧ f (i, w) ≠ v ∧ (G.Adj v (f (i, w)) ↔ w = emptyWord d k)

lemma assemble {d k : ℕ} {G : SimpleGraph V} {S : Set V} {v : V}
    (hv : v ∈ S) {f : Fin d × Word d k ↪ V} (hf : Pack d k d G S v f) :
    TreeAt d (k + 1) G S v := by
  let g : Option (Fin d × Word d k) → V := fun o => o.elim v f
  have hg : Function.Injective g := by
    intro a b he
    rcases a with _ | ⟨i, w⟩ <;> rcases b with _ | ⟨j, u⟩
    · rfl
    · exact ((hf.2 j u).2.1 he.symm).elim
    · exact ((hf.2 i w).2.1 he).elim
    · exact congrArg some (f.injective he)
  let F : Word d (k + 1) ↪ V := ⟨g ∘ (wordEquiv d k).symm, hg.comp (wordEquiv d k).symm.injective⟩
  have hnil : F (emptyWord d (k + 1)) = v := rfl
  have hcons (i : Fin d) (w : Word d k) : F (wordCons i w) = f (i, w) := rfl
  refine ⟨F, hnil, ?_, ?_⟩
  · intro w
    rcases word_cases w with rfl | ⟨i, u, rfl⟩
    · rwa [hnil]
    · rw [hcons]
      exact (hf.2 i u).1
  · intro a b hab hlt
    rcases word_cases b with rfl | ⟨j, u, rfl⟩
    · exact (Nat.not_lt_zero _ hlt).elim
    rcases word_cases a with rfl | ⟨i, w, rfl⟩
    · rw [hnil, hcons, (hf.2 j u).2.2]
      change u = emptyWord d k ↔ u.1.length + 1 = 0 + 1
      constructor
      · rintro rfl
        rfl
      · intro h
        apply Subtype.ext
        exact List.length_eq_zero_iff.mp (by omega)
    · change i :: w.1 <+: j :: u.1 at hab
      obtain ⟨rfl, hwu⟩ := List.cons_prefix_cons.mp hab
      rw [hcons, hcons]
      simpa [wordCons, Nat.succ_eq_add_one] using hf.1 i w u hwu (Nat.lt_of_succ_lt_succ hlt)

lemma empty_pack (d k : ℕ) (G : SimpleGraph V) (S : Set V) (v : V) :
    ∃ f, Pack d k 0 G S v f := by
  let f : Fin 0 × Word d k ↪ V := ⟨fun p => p.1.elim0, fun {a} => a.1.elim0⟩
  exact ⟨f, fun i => i.elim0, fun i => i.elim0⟩

lemma pack_step {d k m : ℕ} {G : SimpleGraph V} {S : Set V} {v : V}
    {f : Fin m × Word d k ↪ V} (hf : Pack d k m G S v f)
    {g : Word d k ↪ V} (hg : BranchMap G g)
    (hgS : ∀ w, g w ∈ S ∧ g w ≠ v ∧ (G.Adj v (g w) ↔ w = emptyWord d k))
    (hdis : ∀ w p, g w ≠ f p) :
    ∃ F, Pack d k (m + 1) G S v F := by
  let F (p : Fin (m + 1) × Word d k) : V := Fin.cases (g p.2) (fun i => f (i, p.2)) p.1
  have hinj : Function.Injective F := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · intro h
      have hab := g.injective (show g a = g b from h)
      rw [hab]
    · exact fun h => (hdis a (j, b) h).elim
    · exact fun h => (hdis b (i, a) h.symm).elim
    · intro h
      exact congrArg (fun p : Fin m × Word d k => (p.1.succ, p.2))
        (f.injective (show f (i, a) = f (j, b) from h))
  refine ⟨⟨F, hinj⟩, ?_, ?_⟩
  · intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · exact hg
    · exact hf.1 i
  · intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · exact hgS
    · exact hf.2 i

set_option maxHeartbeats 1000000 in
/-- Either the root supports a full tree, or it lies in a colorable piece with small boundary. -/
lemma tree_or_piece (d k τ : ℕ) (G : SimpleGraph V) (S : Set V)
    (hlocal : ∀ x ∈ S, Paint G (S ∩ G.neighborSet x) τ) (v : V) (hv : v ∈ S) :
    TreeAt d k G S v ∨
      ∃ X ⊆ S, v ∈ X ∧ Paint G X (PieceColors d τ k) ∧ Boundary G S X (BoundarySize d k) := by
  classical
  induction k generalizing S v with
  | zero =>
    left
    refine ⟨⟨fun _ => v, fun {a b} _ => (word_zero a).trans (word_zero b).symm⟩,
      rfl, fun _ => hv, ?_⟩
    intro a b _ hlt
    rw [word_zero a, word_zero b] at hlt
    exact (Nat.lt_irrefl _ hlt).elim
  | succ k ih =>
    by_cases hTree : TreeAt d (k + 1) G S v
    · exact Or.inl hTree
    right
    -- Pack as many disjoint branches as possible, up to the required branching degree.
    let P (m : ℕ) := ∃ f, Pack d k m G S v f
    let m := Nat.findGreatest P d
    have hm : m ≤ d := Nat.findGreatest_le d
    obtain ⟨f, hf⟩ : P m := Nat.findGreatest_spec (Nat.zero_le d) (empty_pack d k G S v)
    have hmd : m < d := by
      refine hm.lt_of_ne ?_
      intro e
      have hd : P d := e ▸ (show P m from ⟨f, hf⟩)
      obtain ⟨g, hg⟩ := hd
      exact hTree (assemble hv hg)
    let W : Finset V := Finset.univ.image f
    have hW : W.card ≤ d * Fintype.card (Word d k) := by
      apply Finset.card_image_le.trans
      simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using
        Nat.mul_le_mul_right (Fintype.card (Word d k)) hm
    let A : Set V := {u | u ∈ S ∧ G.Adj v u ∧ u ∉ W}
    let M : Set V := {x | x ∈ S ∧ x ≠ v ∧ ¬ G.Adj v x ∧ x ∉ W}
    let U := ↥A
    let D (u : U) : Set V := insert u.val M
    have dS (u : U) : D u ⊆ S := by
      intro x hx
      rcases hx with (rfl : x = u.val) | (hx : x ∈ M)
      · exact u.2.1
      · exact hx.1
    have dlocal (u : U) (x : V) (hx : x ∈ D u) :
        Paint G (D u ∩ G.neighborSet x) τ :=
      paint_mono (hlocal x (dS u hx)) (fun _ hy => ⟨dS u hy.1, hy.2⟩)
    have droot (u : U) : u.val ∈ D u := Or.inl rfl
    -- A new branch at any remaining neighbor would enlarge the pack.
    have branchMissing (u : U) : ¬ TreeAt d k G (D u) u.val := by
      rintro ⟨g, hroot, hgD, hgraph⟩
      have hgS : ∀ w, g w ∈ S ∧ g w ≠ v ∧ (G.Adj v (g w) ↔ w = emptyWord d k) := by
        intro w
        refine ⟨dS u (hgD w), ?_, ?_⟩
        · rcases hgD w with (he : g w = u.val) | (hM : g w ∈ M)
          · exact he.trans_ne u.2.2.1.ne.symm
          · exact hM.2.1
        · constructor
          · intro h
            rcases hgD w with (he : g w = u.val) | (hM : g w ∈ M)
            · exact g.injective (he.trans hroot.symm)
            · exact (hM.2.2.1 h).elim
          · rintro rfl
            rw [hroot]
            exact u.2.2.1
      have hgW (w : Word d k) : g w ∉ W := by
        rcases hgD w with (he : g w = u.val) | (hM : g w ∈ M)
        · rw [he]
          exact u.2.2.2
        · exact hM.2.2.2
      have hdis (w : Word d k) (p : Fin m × Word d k) : g w ≠ f p := by
        intro e
        exact hgW w (e.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ p))
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) (Nat.succ_le_of_lt hmd)
        (pack_step hf hgraph hgS hdis)
    have pieces (u : U) : ∃ X ⊆ D u, u.val ∈ X ∧
        Paint G X (PieceColors d τ k) ∧ Boundary G (D u) X (BoundarySize d k) :=
      (ih (D u) (dlocal u) u.val (droot u)).resolve_left (branchMissing u)
    choose Z hZS hZu hZpaint hZbd using pieces
    -- Remove the roots of the pieces before coloring their union.
    let B (u : U) : Set V := Z u \ {u.val}
    have hBM (u : U) : B u ⊆ M := by
      intro x hx
      exact (hZS u hx.1).resolve_left hx.2
    have hBbd (u : U) : Boundary G M (B u) (BoundarySize d k) := by
      intro x hx
      obtain ⟨F, hF, hc⟩ := hZbd u x hx.1
      refine ⟨F, hF, fun y hy hyB he => ?_⟩
      apply hc y (Or.inr hy) _ he
      intro hyZ
      exact hyB ⟨hyZ, fun e => hy.2.2.1 (e ▸ u.2.2.1)⟩
    let Y := ⋃ u : U, B u
    have hYpaint : Paint G Y (PieceColors d τ k * (BoundarySize d k + 1)) :=
      paint_union_pieces B (pieceColors_pos d τ k) hBM
        (fun u => paint_mono (hZpaint u) (fun _ hx => hx.1)) hBbd
    have hApaint : Paint G A τ :=
      paint_mono (hlocal v hv) (fun _ hx => ⟨hx.1, hx.2.1⟩)
    let X := insert v (A ∪ Y)
    have hZX (u : U) : Z u ⊆ X := by
      intro x hx
      by_cases e : x = u.val
      · exact Or.inr (Or.inl (e.symm ▸ u.2))
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨u, hx, e⟩))
    have hXS : X ⊆ S := by
      intro x hx
      rcases hx with (rfl : x = v) | hx
      · exact hv
      rcases hx with (hx : x ∈ A) | (hx : x ∈ Y)
      · exact hx.1
      · obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hx
        exact (hBM u hu).1
    have hxpaint : Paint G X (PieceColors d τ (k + 1)) := by
      change Paint G X (PieceColors d τ k * (BoundarySize d k + 1) + τ + 1)
      rw [Nat.add_comm (PieceColors d τ k * (BoundarySize d k + 1)) τ]
      exact paint_add_one (paint_union hApaint hYpaint) v
    refine ⟨X, hXS, Or.inl rfl, hxpaint, ?_⟩
    intro x hx
    change ∃ F : Finset V, F.card ≤ BoundarySize d k + d * Fintype.card (Word d k) ∧ _
    have outside (y : V) (hy : y ∈ S) (hyX : y ∉ X) (hyW : y ∉ W) : y ∈ M := by
      refine ⟨hy, fun e => hyX (Or.inl e), ?_, hyW⟩
      exact fun he => hyX (Or.inr (Or.inl ⟨hy, he, hyW⟩))
    rcases hx with (rfl : x = v) | hx
    · refine ⟨W, hW.trans (Nat.le_add_left _ _), fun y hy hyX he => ?_⟩
      by_contra hn
      exact (outside y hy hyX hn).2.2.1 he
    have hxZ : ∃ u : U, x ∈ Z u := by
      rcases hx with (hx : x ∈ A) | (hx : x ∈ Y)
      · exact ⟨⟨x, hx⟩, hZu ⟨x, hx⟩⟩
      · obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hx
        exact ⟨u, hu.1⟩
    obtain ⟨u, hxZ⟩ := hxZ
    obtain ⟨F, hF, hc⟩ := hZbd u x hxZ
    refine ⟨F ∪ W, (Finset.card_union_le F W).trans (Nat.add_le_add hF hW), fun y hy hyX he => ?_⟩
    by_cases hyW : y ∈ W
    · exact Finset.mem_union_right _ hyW
    · exact Finset.mem_union_left _ (hc y (Or.inr (outside y hy hyX hyW))
        (fun hyZ => hyX (hZX u hyZ)) he)

def GlobalColors (d k : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => PieceColors d (GlobalColors d k t) k * (BoundarySize d k + 1)

lemma global_colors (d k t : ℕ) (G : SimpleGraph V) (S : Set V)
    (hclique : G.CliqueFreeOn S t) (htree : ∀ x ∈ S, ¬ TreeAt d k G S x) :
    Paint G S (GlobalColors d k t) := by
  classical
  induction t generalizing S with
  | zero => exact (hclique (t := ∅) (by simp) (by simp)).elim
  | succ t ih =>
    have localBound (x : V) (hx : x ∈ S) : Paint G (S ∩ G.neighborSet x) (GlobalColors d k t) := by
      apply ih (S ∩ G.neighborSet x) (SimpleGraph.CliqueFreeOn.of_succ G hclique hx)
      rintro y hy ⟨f, hr, hf, hm⟩
      exact htree y hy.1 ⟨f, hr, fun w => (hf w).1, hm⟩
    have hpiece (x : S) : ∃ X ⊆ S, x.val ∈ X ∧
        Paint G X (PieceColors d (GlobalColors d k t) k) ∧ Boundary G S X (BoundarySize d k) :=
      (tree_or_piece d k _ G S localBound x.val x.2).resolve_left (htree x.val x.2)
    choose X hXS hXx hXP hXB using hpiece
    have hcover : S ⊆ ⋃ x, X x := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hXx ⟨x, hx⟩⟩
    exact paint_mono (paint_union_pieces X (pieceColors_pos d _ k) hXS hXP hXB) hcover

lemma tail_support_length {n : ℕ} {T : SimpleGraph (Fin n)} {r x : Fin n} (p : T.Walk r x) :
    p.support.tail.length = p.length := by
  rw [List.length_tail, p.length_support]
  omega

def walkWord {n : ℕ} {T : SimpleGraph (Fin n)} {r x : Fin n}
    (p : T.Walk r x) (hp : p.IsPath) : Word n n := by
  refine ⟨p.support.tail, ?_⟩
  have hc := Finset.card_le_univ (s := p.support.toFinset)
  rw [List.toFinset_card_of_nodup hp.support_nodup, Fintype.card_fin, p.length_support] at hc
  rw [tail_support_length]
  omega

lemma tail_support_prefix {n : ℕ} {T : SimpleGraph (Fin n)} {r x y : Fin n}
    {p : T.Walk r x} {q : T.Walk r y} (h : p.support <+: q.support) :
    p.support.tail <+: q.support.tail := by
  apply (List.prefix_cons_inj r).mp
  rwa [p.cons_tail_support, q.cons_tail_support]

/-- Label each vertex by the vertices after the root on its unique root path. -/
lemma tree_from_words {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {G : SimpleGraph V} {S : Set V} {v : V} (h : TreeAt n n G S v) :
    ∃ f : Fin n → V, Function.Injective f ∧ (∀ a b, T.Adj a b → G.Adj (f a) (f b)) ∧
      ∃ r : Fin n, ∀ (x : Fin n) (q : T.Walk r x), q.IsPath →
        ∀ i j : ℕ, i < j → j ≤ q.length →
          G.Adj (f (q.getVert i)) (f (q.getVert j)) → j = i + 1 := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  choose p hp huniq using hT.existsUnique_path r
  obtain ⟨F, _, _, hF⟩ := h
  let w (x : Fin n) := walkWord (p x) (hp x)
  have wlen (x : Fin n) : (w x).1.length = (p x).length := tail_support_length (p x)
  have winj : Function.Injective w := by
    intro a b he
    have ht : (p a).support.tail = (p b).support.tail := congrArg Subtype.val he
    have hs : (p a).support = (p b).support := by
      rw [← (p a).cons_tail_support, ← (p b).cons_tail_support, ht]
    have hl := congrArg List.getLast? hs
    simpa only [List.getLast?_eq_getLast_of_ne_nil (Walk.support_ne_nil _),
      Walk.getLast_support, Option.some.injEq] using hl
  have edge_of_concat {a b : Fin n} (e : T.Adj a b) (hq : p b = (p a).concat e) :
      G.Adj (F (w a)) (F (w b)) := by
    have hpre : (w a).1 <+: (w b).1 := by
      apply tail_support_prefix
      rw [hq]
      exact (p a).support_prefix_support_concat e
    have hlen : (w b).1.length = (w a).1.length + 1 := by
      rw [wlen, wlen, hq, Walk.length_concat]
    exact (hF (w a) (w b) hpre (by omega)).mpr hlen
  refine ⟨F ∘ w, F.injective.comp winj, ?_, r, ?_⟩
  · intro a b e
    by_cases ha : a ∈ (p b).support
    · exact edge_of_concat e (hT.isAcyclic.path_concat (hp a) (hp b) e ha)
    · exact (edge_of_concat e.symm (huniq a _ ((hp b).concat ha e.symm)).symm).symm
  · intro x q hq i j hij hj hadj
    have htake (l : ℕ) : q.take l = p (q.getVert l) :=
      huniq (q.getVert l) _ (hq.take l)
    have hlen (l : ℕ) (hl : l ≤ q.length) : (w (q.getVert l)).1.length = l := by
      rw [wlen, ← htake l, Walk.take_length, min_eq_left hl]
    have hpre : (w (q.getVert i)).1 <+: (w (q.getVert j)).1 := by
      apply tail_support_prefix
      rw [← htake i, ← htake j, Walk.support_take, Walk.support_take]
      exact List.take_prefix_take_left (by omega)
    have hi := hlen i (by omega)
    have hj' := hlen j hj
    have := (hF _ _ hpre (by omega)).mp hadj
    omega

end Proof_S_arxiv_2302_08922

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_08922.main := by
  classical
  intro n T hT t _
  open Proof_S_arxiv_2302_08922 in
  exact ⟨GlobalColors n n t, by
    intro V G hG hn
    by_contra h
    have hc := global_colors n n t G Set.univ (SimpleGraph.CliqueFree.cliqueFreeOn G hG)
      (fun v _ hv => h (tree_from_words hT hv))
    obtain ⟨f, hf⟩ := hc
    exact hn ⟨SimpleGraph.Coloring.mk f (fun {_ _} he => hf (Set.mem_univ _) (Set.mem_univ _) he)⟩⟩
