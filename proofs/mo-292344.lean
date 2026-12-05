import OMAStatements.S_mo_292344
import Mathlib

namespace OMA.P_mo_292344

open CategoryTheory Opposite Simplicial

/-- Pull back an edge labelling along a map of vertex sets. -/
def cmp {m n : ℕ} (φ : Fin m → Fin n) (F : Fin n → Fin n → Bool) : Fin m → Fin m → Bool :=
  fun i j => F (φ i) (φ j)

/-- Simplices of the nerve of the monoid `{1, e}` (`true` is `e`): `F i j` is the composite arrow
from vertex `i` to vertex `j`. -/
def PX (n : ℕ) (F : Fin n → Fin n → Bool) : Prop :=
  (∀ i j, j ≤ i → F i j = false) ∧ ∀ i j k, i ≤ j → j ≤ k → F i k = (F i j || F j k)

/-- Simplices of the nerve of the category `Y`: `o i = false` says that vertex `i` is the added
initial object; `F` is the image of the simplex in the nerve of the monoid. -/
def PY (n : ℕ) (o : Fin n → Bool) (F : Fin n → Fin n → Bool) : Prop :=
  PX n F ∧ (∀ i j, i ≤ j → o i = true → o j = true) ∧ (∀ i j, o j = false → F i j = false) ∧
    ∀ i j, i ≤ j → o i = false → o j = true → F i j = true

lemma PX.cmp {m n : ℕ} {φ : Fin m → Fin n} (hφ : Monotone φ) {F : Fin n → Fin n → Bool}
    (h : PX n F) : PX m (cmp φ F) :=
  ⟨fun _ _ hij => h.1 _ _ (hφ hij), fun _ _ _ hij hjk => h.2 _ _ _ (hφ hij) (hφ hjk)⟩

lemma PY.cmp {m n : ℕ} {φ : Fin m → Fin n} (hφ : Monotone φ) {o : Fin n → Bool}
    {F : Fin n → Fin n → Bool} (h : PY n o F) : PY m (fun i => o (φ i)) (cmp φ F) :=
  ⟨h.1.cmp hφ, fun _ _ hij => h.2.1 _ _ (hφ hij), fun _ _ => h.2.2.1 _ _,
    fun _ _ hij => h.2.2.2 _ _ (hφ hij)⟩

/-- The nerve of the monoid `{1, e}`. -/
def XS : SSet.{0} where
  obj Δ := {F : Fin (Δ.unop.len + 1) → Fin (Δ.unop.len + 1) → Bool // PX _ F}
  map f := TypeCat.ofHom fun F =>
    ⟨cmp f.unop.toOrderHom F.1, F.2.cmp f.unop.toOrderHom.monotone⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The nerve of the category `Y`. -/
def YS : SSet.{0} where
  obj Δ := {p : (Fin (Δ.unop.len + 1) → Bool) × (Fin (Δ.unop.len + 1) → Fin (Δ.unop.len + 1) → Bool)
    // PY _ p.1 p.2}
  map f := TypeCat.ofHom fun p =>
    ⟨(fun i => p.1.1 (f.unop.toOrderHom i), cmp f.unop.toOrderHom p.1.2),
      p.2.cmp f.unop.toOrderHom.monotone⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The nerve of the monoid, augmented to a point. -/
def XA : SSet.Augmented.{0} :=
  SimplicialObject.augment XS Unit (TypeCat.ofHom fun _ => ()) (fun _ _ _ => rfl)

/-- The nerve of `Y`, augmented to a point. -/
def YA : SSet.Augmented.{0} :=
  SimplicialObject.augment YS Unit (TypeCat.ofHom fun _ => ()) (fun _ _ _ => rfl)

lemma PY_of_PX {n : ℕ} {F : Fin n → Fin n → Bool} (h : PX n F) : PY n (fun _ => true) F :=
  ⟨h, fun _ _ _ _ => rfl, fun _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩

/-- The inclusion of the nerve of the monoid. -/
def iA : XA ⟶ YA where
  left := { app := fun _ => TypeCat.ofHom fun F => ⟨(fun _ => true, F.1), PY_of_PX F.2⟩
            naturality := fun _ _ _ => rfl }
  right := 𝟙 _
  w := rfl

/-- The retraction induced by the functor sending the new arrow to `e`. -/
def rA : YA ⟶ XA where
  left := { app := fun _ => TypeCat.ofHom fun p => ⟨p.1.2, p.2.1⟩
            naturality := fun _ _ _ => rfl }
  right := 𝟙 _
  w := rfl

lemma iA_rA : iA ≫ rA = 𝟙 XA := rfl


/-- Prepend the initial object: vertex labels. -/
def preO {n : ℕ} (o : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cases (motive := fun _ => Bool) false o

/-- Prepend the initial object: edge labels. -/
def preF {n : ℕ} (o : Fin n → Bool) (F : Fin n → Fin n → Bool) : Fin (n + 1) → Fin (n + 1) → Bool :=
  Fin.cases (motive := fun _ => Fin (n + 1) → Bool) (preO o)
    (fun i => Fin.cases (motive := fun _ => Bool) false (F i))

@[simp] lemma preO_zero {n : ℕ} (o : Fin n → Bool) : preO o 0 = false := rfl

@[simp] lemma preO_succ {n : ℕ} (o : Fin n → Bool) (i : Fin n) : preO o i.succ = o i := by
  simp [preO]

@[simp] lemma preF_zero {n : ℕ} (o : Fin n → Bool) (F : Fin n → Fin n → Bool) (j : Fin (n + 1)) :
    preF o F 0 j = preO o j := rfl

@[simp] lemma preF_succ_zero {n : ℕ} (o : Fin n → Bool) (F : Fin n → Fin n → Bool) (i : Fin n) :
    preF o F i.succ 0 = false := by
  simp [preF]

@[simp] lemma preF_succ_succ {n : ℕ} (o : Fin n → Bool) (F : Fin n → Fin n → Bool) (i j : Fin n) :
    preF o F i.succ j.succ = F i j := by
  simp [preF]

lemma preF_right_zero {n : ℕ} (o : Fin n → Bool) (F : Fin n → Fin n → Bool) (i : Fin (n + 1)) :
    preF o F i 0 = false := by
  induction i using Fin.cases <;> simp

/-- In a simplex of the nerve of `Y`, the arrow from the new object to vertex `k` factors through
vertex `j`. -/
lemma PY.key {n : ℕ} {o : Fin n → Bool} {F : Fin n → Fin n → Bool} (h : PY n o F) {j k : Fin n}
    (hjk : j ≤ k) : o k = (o j || F j k) := by
  have h1 := h.2.1 j k hjk
  have h2 := h.2.2.1 j k
  have h3 := h.2.2.2 j k hjk
  cases hk : o k <;> cases hj : o j <;> cases hF : F j k <;> simp_all

lemma PY.pre {n : ℕ} {o : Fin n → Bool} {F : Fin n → Fin n → Bool} (h : PY n o F) :
    PY (n + 1) (preO o) (preF o F) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      obtain rfl : j = 0 := Fin.le_zero_iff.mp hij
      simp
    | succ i =>
      induction j using Fin.cases with
      | zero => simp
      | succ j => simpa using h.1.1 i j (Fin.succ_le_succ_iff.mp hij)
  · intro i j k hij hjk
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp
      | succ j =>
        induction k using Fin.cases with
        | zero => exact absurd hjk (by simp)
        | succ k => simpa using h.key (Fin.succ_le_succ_iff.mp hjk)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j =>
        induction k using Fin.cases with
        | zero => exact absurd hjk (by simp)
        | succ k =>
          simpa using h.1.2 i j k (Fin.succ_le_succ_iff.mp hij) (Fin.succ_le_succ_iff.mp hjk)
  · intro i j hij
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j => simpa using h.2.1 i j (Fin.succ_le_succ_iff.mp hij)
  · intro i j
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      induction j using Fin.cases with
      | zero => simp
      | succ j => simpa using h.2.2.1 i j
  · intro i j hij
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j => simpa using h.2.2.2 i j (Fin.succ_le_succ_iff.mp hij)

lemma preO_comp {m n : ℕ} (ψ : Fin (m + 1) → Fin (n + 1)) (φ : Fin m → Fin n) (h0 : ψ 0 = 0)
    (hs : ∀ k, ψ k.succ = (φ k).succ) (o : Fin n → Bool) :
    (fun i => preO o (ψ i)) = preO (fun i => o (φ i)) := by
  funext i
  induction i using Fin.cases <;> simp [h0, hs]

lemma preF_comp {m n : ℕ} (ψ : Fin (m + 1) → Fin (n + 1)) (φ : Fin m → Fin n) (h0 : ψ 0 = 0)
    (hs : ∀ k, ψ k.succ = (φ k).succ) (o : Fin n → Bool) (F : Fin n → Fin n → Bool) :
    cmp ψ (preF o F) = preF (fun i => o (φ i)) (cmp φ F) := by
  funext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp [cmp, h0, hs]

lemma PY_zero : PY 1 (fun _ => false) (fun _ _ => false) :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ h => h, fun _ _ _ => rfl,
    fun _ _ _ _ h => by simp at h⟩

/-- Prepending the initial object is a contraction of the nerve of `Y`. -/
def cY : OMA.S_mo_292344.Contraction YA where
  t' := fun _ => ⟨(fun _ => false, fun _ _ => false), PY_zero⟩
  t := fun n p => ⟨(preO p.1.1, preF p.1.1 p.1.2), p.2.pre⟩
  d0_t' := fun _ => rfl
  d0_t := fun n p => by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change preO p.1.1 ((0 : Fin (n + 2)).succAbove i) = p.1.1 i
      simp
    · funext i j
      change preF p.1.1 p.1.2 ((0 : Fin (n + 2)).succAbove i) ((0 : Fin (n + 2)).succAbove j)
        = p.1.2 i j
      simp
  d1_t := fun p => by
    apply Subtype.ext
    apply Prod.ext
    · refine funext fun (i : Fin 1) => ?_
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    · refine funext fun (i : Fin 1) => funext fun (j : Fin 1) => ?_
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
  di_t := fun n i p => Subtype.ext (Prod.ext
    (preO_comp i.succ.succAbove i.succAbove (Fin.succ_succAbove_zero i) (Fin.succ_succAbove_succ i) _)
    (preF_comp i.succ.succAbove i.succAbove (Fin.succ_succAbove_zero i) (Fin.succ_succAbove_succ i) _ _))
  si_t := fun n i p => Subtype.ext (Prod.ext
    (preO_comp i.succ.predAbove i.predAbove Fin.predAbove_right_zero (Fin.succ_predAbove_succ i) _)
    (preF_comp i.succ.predAbove i.predAbove Fin.predAbove_right_zero (Fin.succ_predAbove_succ i) _ _))
  t_t' := fun _ => by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change preO (fun _ : Fin 1 => false) i = false
      induction i using Fin.cases <;> simp
    · funext i j
      change preF (fun _ : Fin 1 => false) (fun _ _ => false) i j = false
      induction i using Fin.cases <;> induction j using Fin.cases <;> simp
  t_t := fun n p => by
    apply Subtype.ext
    apply Prod.ext
    · refine funext fun (i : Fin (n + 3)) => ?_
      change preO (preO p.1.1) i = preO p.1.1 ((0 : Fin (n + 2)).predAbove i)
      induction i using Fin.cases with
      | zero => simp
      | succ i => simp
    · refine funext fun (i : Fin (n + 3)) => funext fun (j : Fin (n + 3)) => ?_
      change preF (preO p.1.1) (preF p.1.1 p.1.2) i j
        = preF p.1.1 p.1.2 ((0 : Fin (n + 2)).predAbove i) ((0 : Fin (n + 2)).predAbove j)
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simp
        | succ j => simp
      | succ i =>
        induction j using Fin.cases with
        | zero => simp [preF_right_zero]
        | succ j => simp
/-- The nondegenerate `1`-simplex `e` of the nerve of the monoid. -/
def eX : XA.left _⦋1⦌ := ⟨fun i j => decide (i < j), by
  constructor
  · intro i j hij
    simpa using hij
  · decide⟩

/-- The nerve of the monoid has only one vertex. -/
lemma vertex_unique (x y : XA.left _⦋0⦌) : x = y := by
  apply Subtype.ext
  refine funext fun (i : Fin 1) => funext fun (j : Fin 1) => ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact (x.2.1 0 0 le_rfl).trans (y.2.1 0 0 le_rfl).symm

/-- The nerve of the monoid `{1, e}` has no maps `t : X_n → X_(n+1)` that satisfy `d^0 t = 1` and
`d^i t = t d^(i-1)` on `1`-simplices and `t t = s^0 t` on vertices. No other relation and no map
on the augmentation is used. -/
lemma noContraction' (t : ∀ n : ℕ, XA.left _⦋n⦌ → XA.left _⦋n + 1⦌)
    (d0 : ∀ x, XA.left.δ 0 (t 1 x) = x)
    (di : ∀ (i : Fin 2) (x), XA.left.δ i.succ (t 1 x) = t 0 (XA.left.δ i x))
    (tt : ∀ x, t 1 (t 0 x) = XA.left.σ 0 (t 0 x)) : False := by
  -- `v` is the vertex, `a = t v` a `1`-simplex.
  obtain ⟨v, hv⟩ : ∃ v, v = XA.left.δ 0 eX := ⟨_, rfl⟩
  have hsub : ∀ x : XA.left _⦋0⦌, x = v := fun x => vertex_unique x v
  -- `t e` is the `2`-simplex `(g, e)` and its composite `e g` is `a`; so `a = e`.
  have h0 : (t 1 eX).1 1 2 = true := congrArg (fun z => z.1 0 1) (d0 eX)
  have h1 : (t 1 eX).1 0 2 = (t 0 v).1 0 1 := by
    have h := congrArg (fun z => z.1 0 1) (di 0 eX)
    rw [hsub (XA.left.δ 0 eX)] at h
    exact h
  have h2 := (t 1 eX).2.2 0 1 2 (by decide) (by decide)
  rw [h0, h1] at h2
  have ha : (t 0 v).1 0 1 = true := by simpa using h2
  -- `t a = s^0 a = (1, a)` has first arrow `1` ...
  have h3 : (t 1 (t 0 v)).1 0 1 = false := by
    rw [tt v]
    exact (t 0 v).2.1 0 0 le_rfl
  -- ... but its last face is `t (d^1 a) = t v = a = e`.
  have h4 : (t 1 (t 0 v)).1 0 1 = (t 0 v).1 0 1 := by
    have h := congrArg (fun z => z.1 0 1) (di 1 (t 0 v))
    rw [hsub (XA.left.δ 1 (t 0 v))] at h
    exact h
  rw [h3, ha] at h4
  exact Bool.false_ne_true h4

/-- The nerve of the monoid `{1, e}` has no contraction. -/
lemma noContraction (c : OMA.S_mo_292344.Contraction XA) : False :=
  noContraction' c.t (c.d0_t 1) (c.di_t 0) (c.t_t 0)

-- Sanity checks of the definition (not used in the disproof).

end OMA.P_mo_292344

/-- Disproof: the nerve of the monoid `{1, e}` is a retract of the contractible nerve of `Y` and
is not contractible. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292344.main) := by
  intro h
  obtain ⟨c⟩ := h OMA.P_mo_292344.XA OMA.P_mo_292344.YA
    ⟨OMA.P_mo_292344.iA, OMA.P_mo_292344.rA, OMA.P_mo_292344.iA_rA⟩ ⟨OMA.P_mo_292344.cY⟩
  exact OMA.P_mo_292344.noContraction c
