import OMAStatements.S_mo_386385

namespace OMA.S_mo_386385.Pf

open OMA.S_mo_386385

universe u1 u2 u3

variable {A : Type*} [Order.Frame A] {R : ℕ → Type*} {X : Type*}

theorem ext_le (M : HStr A R X) {n : ℕ} (xs : Fin n → X) (i : Fin n) :
    M.ext xs ≤ M.eq (xs i) (xs i) :=
  iInf_le (fun j => M.eq (xs j) (xs j)) i

theorem ext_cons_le (M : HStr A R X) {n : ℕ} (y : X) (xs : Fin n → X) :
    M.ext (Fin.cons y xs : Fin (n + 1) → X) ≤ M.ext xs :=
  le_iInf fun i => by
    have h := ext_le M (Fin.cons y xs : Fin (n + 1) → X) i.succ
    simpa only [Fin.cons_succ] using h

theorem ext_cons_le_zero (M : HStr A R X) {n : ℕ} (y : X) (xs : Fin n → X) :
    M.ext (Fin.cons y xs : Fin (n + 1) → X) ≤ M.eq y y := by
  have h := ext_le M (Fin.cons y xs : Fin (n + 1) → X) 0
  simpa only [Fin.cons_zero] using h

theorem eqs_le_ext (M : HStr A R X) {n : ℕ} (xs ys : Fin n → X) :
    (⨅ i, M.eq (xs i) (ys i)) ≤ M.ext ys := by
  refine le_iInf fun i => (iInf_le (fun k => M.eq (xs k) (ys k)) i).trans ?_
  have h := M.eq_trans (ys i) (xs i) (ys i)
  rw [M.eq_symm (ys i) (xs i), inf_idem] at h
  exact h

theorem interp_le_ext (M : HStr A R X) {n : ℕ} (φ : Fml R n) :
    ∀ xs : Fin n → X, M.interp φ xs ≤ M.ext xs := by
  induction φ with
  | eq i j => intro xs; exact inf_le_left
  | rel r f => intro xs; exact inf_le_left
  | top => intro xs; exact le_rfl
  | bot => intro xs; exact bot_le
  | and φ ψ ihφ _ => intro xs; exact inf_le_of_left_le (ihφ xs)
  | or φ ψ ihφ ihψ => intro xs; exact sup_le (ihφ xs) (ihψ xs)
  | imp φ ψ _ _ => intro xs; exact inf_le_left
  | ex φ ih => intro xs; exact iSup_le fun y => (ih _).trans (ext_cons_le M y xs)
  | all φ _ => intro xs; exact inf_le_left

theorem interp_ext (M : HStr A R X) {n : ℕ} (φ : Fml R n) :
    ∀ xs ys : Fin n → X, (⨅ i, M.eq (xs i) (ys i)) ⊓ M.interp φ xs ≤ M.interp φ ys := by
  induction φ with
  | eq i j =>
    intro xs ys
    refine le_inf (inf_le_left.trans (eqs_le_ext M xs ys)) ?_
    have hi : (⨅ k, M.eq (xs k) (ys k)) ≤ M.eq (ys i) (xs i) :=
      (iInf_le (fun k => M.eq (xs k) (ys k)) i).trans (M.eq_symm (xs i) (ys i)).le
    have hj : (⨅ k, M.eq (xs k) (ys k)) ≤ M.eq (xs j) (ys j) :=
      iInf_le (fun k => M.eq (xs k) (ys k)) j
    have h1 : (⨅ k, M.eq (xs k) (ys k)) ⊓ M.interp (Fml.eq i j) xs ≤
        M.eq (ys i) (xs i) ⊓ M.eq (xs i) (xs j) ⊓ M.eq (xs j) (ys j) :=
      le_inf (le_inf (inf_le_left.trans hi) (inf_le_right.trans inf_le_right))
        (inf_le_left.trans hj)
    exact h1.trans ((inf_le_inf_right _ (M.eq_trans _ _ _)).trans (M.eq_trans _ _ _))
  | rel r f =>
    intro xs ys
    refine le_inf (inf_le_left.trans (eqs_le_ext M xs ys)) ?_
    refine le_trans ?_ (M.rel_ext r (xs ∘ f) (ys ∘ f))
    exact inf_le_inf (le_iInf fun k => iInf_le (fun k => M.eq (xs k) (ys k)) (f k))
      inf_le_right
  | top =>
    intro xs ys
    exact inf_le_left.trans (eqs_le_ext M xs ys)
  | bot =>
    intro xs ys
    exact inf_le_right
  | and φ ψ ihφ ihψ =>
    intro xs ys
    exact le_inf ((inf_le_inf_left _ inf_le_left).trans (ihφ xs ys))
      ((inf_le_inf_left _ inf_le_right).trans (ihψ xs ys))
  | or φ ψ ihφ ihψ =>
    intro xs ys
    show (⨅ i, M.eq (xs i) (ys i)) ⊓ (M.interp φ xs ⊔ M.interp ψ xs) ≤
      M.interp φ ys ⊔ M.interp ψ ys
    rw [inf_sup_left]
    exact sup_le_sup (ihφ xs ys) (ihψ xs ys)
  | imp φ ψ ihφ ihψ =>
    intro xs ys
    refine le_inf (inf_le_left.trans (eqs_le_ext M xs ys)) ?_
    rw [le_himp_iff]
    have hE : (⨅ k, M.eq (xs k) (ys k)) = ⨅ k, M.eq (ys k) (xs k) :=
      iInf_congr fun k => M.eq_symm _ _
    have h1 : (⨅ k, M.eq (xs k) (ys k)) ⊓ M.interp φ ys ≤ M.interp φ xs := by
      rw [hE]; exact ihφ ys xs
    have h2 : (⨅ k, M.eq (xs k) (ys k)) ⊓ M.interp (Fml.imp φ ψ) xs ⊓ M.interp φ ys ≤
        (⨅ k, M.eq (xs k) (ys k)) ⊓ (M.interp φ xs ⊓ (M.interp φ xs ⇨ M.interp ψ xs)) :=
      le_inf (inf_le_left.trans inf_le_left)
        (le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans h1)
          (inf_le_left.trans (inf_le_right.trans inf_le_right)))
    exact h2.trans ((inf_le_inf_left _ inf_himp_le).trans (ihψ xs ys))
  | ex φ ih =>
    intro xs ys
    show (⨅ i, M.eq (xs i) (ys i)) ⊓ (⨆ y, M.interp φ (Fin.cons y xs)) ≤
      ⨆ y, M.interp φ (Fin.cons y ys)
    rw [inf_iSup_eq]
    refine iSup_le fun y => le_iSup_of_le y ?_
    refine le_trans ?_ (ih (Fin.cons y xs) (Fin.cons y ys))
    refine le_inf (le_iInf fun k => ?_) inf_le_right
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.cons_zero]
      exact inf_le_right.trans ((interp_le_ext M φ _).trans (ext_cons_le_zero M y xs))
    · simp only [Fin.cons_succ]
      exact inf_le_left.trans (iInf_le (fun k => M.eq (xs k) (ys k)) k)
  | all φ ih =>
    intro xs ys
    refine le_inf (inf_le_left.trans (eqs_le_ext M xs ys)) (le_iInf fun y => ?_)
    rw [le_himp_iff]
    refine le_trans ?_ (ih (Fin.cons y xs) (Fin.cons y ys))
    have h2 : (⨅ y', (M.eq y' y' ⇨ M.interp φ (Fin.cons y' xs))) ⊓ M.eq y y ≤
        M.interp φ (Fin.cons y xs) :=
      (inf_le_inf_right _ (iInf_le (fun y' => (M.eq y' y' ⇨ M.interp φ (Fin.cons y' xs))) y)).trans
        himp_inf_le
    refine le_inf (le_iInf fun k => ?_) ((inf_le_inf_right _ (inf_le_right.trans inf_le_right)).trans h2)
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.cons_zero]
      exact inf_le_right
    · simp only [Fin.cons_succ]
      exact inf_le_left.trans (inf_le_left.trans (iInf_le (fun k => M.eq (xs k) (ys k)) k))

theorem interp_cons_move (M : HStr A R X) {n : ℕ} (φ : Fml R (n + 1)) (y z : X)
    (xs : Fin n → X) (c : A) (h1 : c ≤ M.interp φ (Fin.cons y xs)) (h2 : c ≤ M.eq y z) :
    c ≤ M.interp φ (Fin.cons z xs) := by
  refine le_trans (le_inf (le_iInf fun k => ?_) h1) (interp_ext M φ (Fin.cons y xs) (Fin.cons z xs))
  refine Fin.cases ?_ (fun k => ?_) k
  · simpa only [Fin.cons_zero] using h2
  · have h3 := h1.trans ((interp_le_ext M φ _).trans ((ext_cons_le M y xs).trans (ext_le M xs k)))
    simpa only [Fin.cons_succ] using h3

theorem q3 (M : HStr A R X) (hM : M.Flabby) : M.IsElementary M.globals := by
  unfold HStr.IsElementary
  intro n φ
  induction φ with
  | eq i j => intro xs; rfl
  | rel r f => intro xs; rfl
  | top => intro xs; rfl
  | bot => intro xs; rfl
  | and φ ψ ihφ ihψ =>
    intro xs
    show (M.sub M.globals).interp φ xs ⊓ (M.sub M.globals).interp ψ xs = _
    rw [ihφ xs, ihψ xs]
    rfl
  | or φ ψ ihφ ihψ =>
    intro xs
    show (M.sub M.globals).interp φ xs ⊔ (M.sub M.globals).interp ψ xs = _
    rw [ihφ xs, ihψ xs]
    rfl
  | imp φ ψ ihφ ihψ =>
    intro xs
    show (M.sub M.globals).ext xs ⊓
      ((M.sub M.globals).interp φ xs ⇨ (M.sub M.globals).interp ψ xs) = _
    rw [ihφ xs, ihψ xs]
    rfl
  | ex φ ih =>
    intro xs
    have key : ∀ y : M.globals, (M.sub M.globals).interp φ (Fin.cons y xs) =
        M.interp φ (Fin.cons (y : X) (fun i => (xs i : X))) := by
      intro y
      rw [ih]
      congr 1
      funext k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp
    show (⨆ y, (M.sub M.globals).interp φ (Fin.cons y xs)) =
      ⨆ y, M.interp φ (Fin.cons y (fun i => (xs i : X)))
    simp only [key]
    apply le_antisymm
    · exact iSup_le fun y =>
        le_iSup (fun y' : X => M.interp φ (Fin.cons y' fun i => (xs i : X))) (y : X)
    · refine iSup_le fun y => ?_
      obtain ⟨y', hy', hyy'⟩ := hM y ⊤ le_top
      refine le_iSup_of_le (⟨y', hy'.symm⟩ : M.globals) ?_
      exact interp_cons_move M φ y y' _ _ le_rfl
        ((interp_le_ext M φ _).trans ((ext_cons_le_zero M y _).trans hyy'))
  | all φ ih =>
    intro xs
    have key : ∀ y : M.globals, (M.sub M.globals).interp φ (Fin.cons y xs) =
        M.interp φ (Fin.cons (y : X) (fun i => (xs i : X))) := by
      intro y
      rw [ih]
      congr 1
      funext k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp
    show (M.sub M.globals).ext xs ⊓
        ⨅ y, ((M.sub M.globals).eq y y ⇨ (M.sub M.globals).interp φ (Fin.cons y xs)) =
      M.ext (fun i => (xs i : X)) ⊓
        ⨅ y, (M.eq y y ⇨ M.interp φ (Fin.cons y (fun i => (xs i : X))))
    simp only [key]
    congr 1
    apply le_antisymm
    · refine le_iInf fun y => ?_
      obtain ⟨y', hy', hyy'⟩ := hM y ⊤ le_top
      refine iInf_le_of_le (⟨y', hy'.symm⟩ : M.globals) ?_
      have hg : (M.sub M.globals).eq ⟨y', hy'.symm⟩ ⟨y', hy'.symm⟩ = ⊤ := hy'.symm
      rw [hg, top_himp, le_himp_iff]
      exact interp_cons_move M φ y' y _ _ inf_le_left
        (inf_le_right.trans (hyy'.trans (M.eq_symm y y').le))
    · exact le_iInf fun y => iInf_le_of_le (y : X) le_rfl

theorem fin_dist {ι : Type*} : ∀ (n : ℕ) (f : Fin n → ι → A),
    (⨅ i, ⨆ x, f i x) = ⨆ g : Fin n → ι, ⨅ i, f i (g i)
  | 0, f => le_antisymm (le_iSup_of_le (fun i => Fin.elim0 i) (le_iInf fun i => Fin.elim0 i))
      (iSup_le fun g => le_iInf fun i => (iInf_le _ i).trans (le_iSup (f i) (g i)))
  | n + 1, f => by
    refine le_antisymm ?_ (iSup_le fun g => le_iInf fun i => (iInf_le _ i).trans (le_iSup (f i) (g i)))
    refine (le_inf (iInf_le (fun i => ⨆ x, f i x) 0)
      (le_iInf fun (i : Fin n) => iInf_le (fun i => ⨆ x, f i x) i.succ)).trans ?_
    refine (inf_le_inf_left _ (fin_dist n (fun (i : Fin n) x => f i.succ x)).le).trans ?_
    rw [iSup_inf_eq]
    refine iSup_le fun x => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun g => le_iSup_of_le (Fin.cons x g) (le_iInf fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact inf_le_left
    · simp only [Fin.cons_succ]
      exact inf_le_right.trans (iInf_le (fun j => f j.succ (g j)) j)

def IsSing (M : HStr A R X) (s : X → A) : Prop :=
  (∀ x y, s x ⊓ M.eq x y ≤ s y) ∧ ∀ x y, s x ⊓ s y ≤ M.eq x y

theorem sing_le {M : HStr A R X} {s : X → A} (hs : IsSing M s) (x : X) : s x ≤ M.eq x x := by
  have h := hs.2 x x
  rwa [inf_idem] at h

theorem eq_sing (M : HStr A R X) (x : X) : IsSing M (M.eq x) :=
  ⟨fun y z => M.eq_trans x y z, fun y z => by
    have h := M.eq_trans y x z
    rwa [M.eq_symm y x] at h⟩

theorem res_sing {M : HStr A R X} {s : X → A} (hs : IsSing M s) (b : A) :
    IsSing M (fun z => s z ⊓ b) :=
  ⟨fun x y => le_inf ((inf_le_inf_right _ inf_le_left).trans (hs.1 x y))
      (inf_le_left.trans inf_le_right),
    fun x y => (inf_le_inf inf_le_left inf_le_left).trans (hs.2 x y)⟩

abbrev CY (M : HStr A R X) := X ⊕ {s : X → A // IsSing M s}

def tf (M : HStr A R X) : CY M → X → A
  | Sum.inl x => M.eq x
  | Sum.inr s => s.1

theorem tf_sing (M : HStr A R X) : ∀ a : CY M, IsSing M (tf M a)
  | Sum.inl x => eq_sing M x
  | Sum.inr s => s.2

theorem sing_trans {M : HStr A R X} {s t u : X → A} (hs : IsSing M s) (ht : IsSing M t) :
    (⨆ z, s z ⊓ t z) ⊓ (⨆ z, t z ⊓ u z) ≤ ⨆ z, s z ⊓ u z := by
  rw [iSup_inf_eq]
  refine iSup_le fun z => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun z' => le_iSup_of_le z' (le_inf ?_ (inf_le_right.trans inf_le_right))
  have h1 : s z ⊓ t z ⊓ (t z' ⊓ u z') ≤ s z ⊓ M.eq z z' :=
    le_inf (inf_le_left.trans inf_le_left)
      ((le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_left)).trans (ht.2 z z'))
  exact h1.trans (hs.1 z z')

theorem rel_ext_aux (M : HStr A R X) {n : ℕ} (r : R n) (w w' : Fin n → CY M) :
    (⨅ i, ⨆ z, tf M (w i) z ⊓ tf M (w' i) z) ⊓
        (⨆ zs : Fin n → X, (⨅ i, tf M (w i) (zs i)) ⊓ M.rel r zs) ≤
      ⨆ zs : Fin n → X, (⨅ i, tf M (w' i) (zs i)) ⊓ M.rel r zs := by
  rw [fin_dist n (fun i z => tf M (w i) z ⊓ tf M (w' i) z), iSup_inf_eq]
  refine iSup_le fun g => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun zs => le_iSup_of_le g (le_inf ?_ ?_)
  · exact le_iInf fun i =>
      inf_le_left.trans ((iInf_le (fun i => tf M (w i) (g i) ⊓ tf M (w' i) (g i)) i).trans inf_le_right)
  · refine le_trans (le_inf (le_iInf fun i => ?_) (inf_le_right.trans inf_le_right)) (M.rel_ext r zs g)
    exact (le_inf (inf_le_right.trans (inf_le_left.trans (iInf_le (fun i => tf M (w i) (zs i)) i)))
      (inf_le_left.trans ((iInf_le (fun i => tf M (w i) (g i) ⊓ tf M (w' i) (g i)) i).trans
        inf_le_left))).trans ((tf_sing M (w i)).2 (zs i) (g i))

/-- The completion: all singletons of `M`, with a tagged copy of `M` itself. -/
def C (M : HStr A R X) : HStr A R (CY M) where
  eq a b := ⨆ z, tf M a z ⊓ tf M b z
  eq_symm _ _ := iSup_congr fun _ => inf_comm _ _
  eq_trans a b _ := sing_trans (tf_sing M a) (tf_sing M b)
  rel r w := ⨆ zs : Fin _ → X, (⨅ i, tf M (w i) (zs i)) ⊓ M.rel r zs
  rel_strict _ w i := iSup_le fun zs => le_iSup_of_le (zs i)
    (le_inf (inf_le_left.trans (iInf_le (fun i => tf M (w i) (zs i)) i))
      (inf_le_left.trans (iInf_le (fun i => tf M (w i) (zs i)) i)))
  rel_ext r w w' := rel_ext_aux M r w w'

def W (M : HStr A R X) {n : ℕ} (w : Fin n → CY M) (zs : Fin n → X) : A :=
  ⨅ i, tf M (w i) (zs i)

theorem W_le_ext (M : HStr A R X) {n : ℕ} (w : Fin n → CY M) (zs : Fin n → X) :
    W M w zs ≤ M.ext zs :=
  le_iInf fun i => (iInf_le (fun i => tf M (w i) (zs i)) i).trans (sing_le (tf_sing M (w i)) (zs i))

theorem W_inf (M : HStr A R X) {n : ℕ} (w : Fin n → CY M) (xs ys : Fin n → X) :
    W M w xs ⊓ W M w ys ≤ ⨅ i, M.eq (xs i) (ys i) :=
  le_iInf fun i => (inf_le_inf (iInf_le (fun i => tf M (w i) (xs i)) i)
    (iInf_le (fun i => tf M (w i) (ys i)) i)).trans ((tf_sing M (w i)).2 _ _)

theorem W_cons (M : HStr A R X) {n : ℕ} (a : CY M) (w : Fin n → CY M) (z : X) (zs : Fin n → X) :
    tf M a z ⊓ W M w zs ≤ W M (Fin.cons a w) (Fin.cons z zs) := by
  refine le_iInf fun k => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Fin.cons_zero]
    exact inf_le_left
  · simp only [Fin.cons_succ]
    exact inf_le_right.trans (iInf_le (fun i => tf M (w i) (zs i)) j)

theorem W_cons_le (M : HStr A R X) {n : ℕ} (a : CY M) (w : Fin n → CY M) (zs : Fin (n + 1) → X) :
    W M (Fin.cons a w) zs ≤ W M w (Fin.tail zs) :=
  le_iInf fun j => (iInf_le (fun i => tf M ((Fin.cons a w : Fin (n + 1) → CY M) i) (zs i))
    j.succ).trans (by rw [Fin.cons_succ]; exact le_rfl)

theorem C_ext (M : HStr A R X) {n : ℕ} (w : Fin n → CY M) : (C M).ext w = ⨆ zs, W M w zs := by
  show (⨅ i, ⨆ z, tf M (w i) z ⊓ tf M (w i) z) = ⨆ zs : Fin n → X, ⨅ i, tf M (w i) (zs i)
  simp only [inf_idem]
  exact fin_dist n (fun i z => tf M (w i) z)

theorem pull (M : HStr A R X) {n : ℕ} (w : Fin n → CY M) (φ : Fml R n) (zs : Fin n → X) :
    W M w zs ⊓ (⨆ ys, W M w ys ⊓ M.interp φ ys) ≤ M.interp φ zs := by
  rw [inf_iSup_eq]
  refine iSup_le fun ys => le_trans (le_inf ?_ (inf_le_right.trans inf_le_right)) (interp_ext M φ ys zs)
  exact (le_inf (inf_le_right.trans inf_le_left) inf_le_left).trans (W_inf M w ys zs)

theorem interp_C (M : HStr A R X) {n : ℕ} (φ : Fml R n) :
    ∀ w : Fin n → CY M, (C M).interp φ w = ⨆ zs, W M w zs ⊓ M.interp φ zs := by
  induction φ with
  | eq i j =>
    intro w
    show (C M).ext w ⊓ (⨆ z, tf M (w i) z ⊓ tf M (w j) z) =
      ⨆ zs, W M w zs ⊓ (M.ext zs ⊓ M.eq (zs i) (zs j))
    rw [C_ext]
    apply le_antisymm
    · rw [iSup_inf_eq]
      refine iSup_le fun zs => ?_
      rw [inf_iSup_eq]
      refine iSup_le fun z => le_iSup_of_le zs
        (le_inf inf_le_left (le_inf (inf_le_left.trans (W_le_ext M w zs)) ?_))
      have h1 : W M w zs ⊓ (tf M (w i) z ⊓ tf M (w j) z) ≤ M.eq (zs i) z :=
        (le_inf (inf_le_left.trans (iInf_le (fun i => tf M (w i) (zs i)) i))
          (inf_le_right.trans inf_le_left)).trans ((tf_sing M (w i)).2 _ _)
      have h2 : W M w zs ⊓ (tf M (w i) z ⊓ tf M (w j) z) ≤ M.eq z (zs j) :=
        (le_inf (inf_le_right.trans inf_le_right)
          (inf_le_left.trans (iInf_le (fun i => tf M (w i) (zs i)) j))).trans ((tf_sing M (w j)).2 _ _)
      exact (le_inf h1 h2).trans (M.eq_trans _ _ _)
    · refine iSup_le fun zs => le_inf (le_iSup_of_le zs inf_le_left)
        (le_iSup_of_le (zs i) (le_inf (inf_le_left.trans (iInf_le (fun i => tf M (w i) (zs i)) i)) ?_))
      have h := (tf_sing M (w j)).1 (zs j) (zs i)
      refine le_trans (le_inf (inf_le_left.trans (iInf_le (fun i => tf M (w i) (zs i)) j)) ?_) h
      exact inf_le_right.trans (inf_le_right.trans (M.eq_symm _ _).le)
  | rel r f =>
    intro w
    show (C M).ext w ⊓ (⨆ ys : Fin _ → X, (⨅ k, tf M ((w ∘ f) k) (ys k)) ⊓ M.rel r ys) =
      ⨆ zs, W M w zs ⊓ (M.ext zs ⊓ M.rel r (zs ∘ f))
    rw [C_ext]
    apply le_antisymm
    · rw [iSup_inf_eq]
      refine iSup_le fun zs => ?_
      rw [inf_iSup_eq]
      refine iSup_le fun ys => le_iSup_of_le zs
        (le_inf inf_le_left (le_inf (inf_le_left.trans (W_le_ext M w zs)) ?_))
      refine le_trans (le_inf (le_iInf fun k => ?_) (inf_le_right.trans inf_le_right))
        (M.rel_ext r ys (zs ∘ f))
      exact (le_inf (inf_le_right.trans (inf_le_left.trans
          (iInf_le (fun k => tf M ((w ∘ f) k) (ys k)) k)))
        (inf_le_left.trans (iInf_le (fun i => tf M (w i) (zs i)) (f k)))).trans
          ((tf_sing M (w (f k))).2 _ _)
    · refine iSup_le fun zs => le_inf (le_iSup_of_le zs inf_le_left)
        (le_iSup_of_le (zs ∘ f) (le_inf ?_ (inf_le_right.trans inf_le_right)))
      exact le_iInf fun k => inf_le_left.trans (iInf_le (fun i => tf M (w i) (zs i)) (f k))
  | top =>
    intro w
    show (C M).ext w = ⨆ zs, W M w zs ⊓ M.ext zs
    rw [C_ext]
    exact iSup_congr fun zs => (inf_eq_left.mpr (W_le_ext M w zs)).symm
  | bot =>
    intro w
    show (⊥ : A) = ⨆ zs, W M w zs ⊓ ⊥
    simp
  | and φ ψ ihφ ihψ =>
    intro w
    show (C M).interp φ w ⊓ (C M).interp ψ w = ⨆ zs, W M w zs ⊓ (M.interp φ zs ⊓ M.interp ψ zs)
    rw [ihφ w, ihψ w]
    apply le_antisymm
    · rw [iSup_inf_eq]
      refine iSup_le fun zs => ?_
      rw [inf_iSup_eq]
      refine iSup_le fun ys => le_iSup_of_le zs (le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) ?_))
      refine le_trans (le_inf ?_ (inf_le_right.trans inf_le_right)) (interp_ext M ψ ys zs)
      exact (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_left)).trans
        (W_inf M w ys zs)
    · exact iSup_le fun zs => le_inf (le_iSup_of_le zs (inf_le_inf_left _ inf_le_left))
        (le_iSup_of_le zs (inf_le_inf_left _ inf_le_right))
  | or φ ψ ihφ ihψ =>
    intro w
    show (C M).interp φ w ⊔ (C M).interp ψ w = ⨆ zs, W M w zs ⊓ (M.interp φ zs ⊔ M.interp ψ zs)
    rw [ihφ w, ihψ w]
    apply le_antisymm
    · exact sup_le (iSup_mono fun zs => inf_le_inf_left _ le_sup_left)
        (iSup_mono fun zs => inf_le_inf_left _ le_sup_right)
    · refine iSup_le fun zs => ?_
      rw [inf_sup_left]
      exact sup_le_sup (le_iSup (fun zs => W M w zs ⊓ M.interp φ zs) zs)
        (le_iSup (fun zs => W M w zs ⊓ M.interp ψ zs) zs)
  | imp φ ψ ihφ ihψ =>
    intro w
    show (C M).ext w ⊓ ((C M).interp φ w ⇨ (C M).interp ψ w) =
      ⨆ zs, W M w zs ⊓ (M.ext zs ⊓ (M.interp φ zs ⇨ M.interp ψ zs))
    rw [ihφ w, ihψ w, C_ext]
    apply le_antisymm
    · rw [iSup_inf_eq]
      refine iSup_le fun zs => le_iSup_of_le zs
        (le_inf inf_le_left (le_inf (inf_le_left.trans (W_le_ext M w zs)) ?_))
      rw [le_himp_iff]
      have h1 : W M w zs ⊓ M.interp φ zs ≤ ⨆ ys, W M w ys ⊓ M.interp φ ys :=
        le_iSup (fun ys => W M w ys ⊓ M.interp φ ys) zs
      calc W M w zs ⊓ ((⨆ ys, W M w ys ⊓ M.interp φ ys) ⇨ ⨆ ys, W M w ys ⊓ M.interp ψ ys) ⊓
            M.interp φ zs
          ≤ W M w zs ⊓ ((⨆ ys, W M w ys ⊓ M.interp φ ys) ⊓
            ((⨆ ys, W M w ys ⊓ M.interp φ ys) ⇨ ⨆ ys, W M w ys ⊓ M.interp ψ ys)) :=
            le_inf (inf_le_left.trans inf_le_left)
              (le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans h1)
                (inf_le_left.trans inf_le_right))
        _ ≤ W M w zs ⊓ (⨆ ys, W M w ys ⊓ M.interp ψ ys) := inf_le_inf_left _ inf_himp_le
        _ ≤ M.interp ψ zs := pull M w ψ zs
    · refine iSup_le fun zs => le_inf (le_iSup_of_le zs inf_le_left) ?_
      rw [le_himp_iff]
      calc W M w zs ⊓ (M.ext zs ⊓ (M.interp φ zs ⇨ M.interp ψ zs)) ⊓
            (⨆ ys, W M w ys ⊓ M.interp φ ys)
          ≤ W M w zs ⊓ (M.interp φ zs ⊓ (M.interp φ zs ⇨ M.interp ψ zs)) :=
            le_inf (inf_le_left.trans inf_le_left)
              (le_inf ((inf_le_inf_right _ inf_le_left).trans (pull M w φ zs))
                (inf_le_left.trans (inf_le_right.trans inf_le_right)))
        _ ≤ W M w zs ⊓ M.interp ψ zs := inf_le_inf_left _ inf_himp_le
        _ ≤ ⨆ ys, W M w ys ⊓ M.interp ψ ys := le_iSup (fun ys => W M w ys ⊓ M.interp ψ ys) zs
  | ex φ ih =>
    intro w
    show (⨆ a, (C M).interp φ (Fin.cons a w)) =
      ⨆ zs, W M w zs ⊓ ⨆ y, M.interp φ (Fin.cons y zs)
    simp only [ih]
    apply le_antisymm
    · refine iSup_le fun a => iSup_le fun zs' => ?_
      refine le_iSup_of_le (Fin.tail zs') (le_inf (inf_le_left.trans (W_cons_le M a w zs'))
        (le_iSup_of_le (zs' 0) ?_))
      rw [Fin.cons_self_tail]
      exact inf_le_right
    · refine iSup_le fun zs => ?_
      rw [inf_iSup_eq]
      refine iSup_le fun y => le_iSup_of_le (Sum.inl y)
        (le_iSup_of_le (Fin.cons y zs) (le_inf ?_ inf_le_right))
      refine le_trans (le_inf ?_ inf_le_left) (W_cons M (Sum.inl y) w y zs)
      exact inf_le_right.trans ((interp_le_ext M φ _).trans (ext_cons_le_zero M y zs))
  | all φ ih =>
    intro w
    show (C M).ext w ⊓ ⨅ a, ((C M).eq a a ⇨ (C M).interp φ (Fin.cons a w)) =
      ⨆ zs, W M w zs ⊓ (M.ext zs ⊓ ⨅ y, (M.eq y y ⇨ M.interp φ (Fin.cons y zs)))
    simp only [ih]
    rw [C_ext]
    apply le_antisymm
    · rw [iSup_inf_eq]
      refine iSup_le fun zs => le_iSup_of_le zs (le_inf inf_le_left
        (le_inf (inf_le_left.trans (W_le_ext M w zs)) (le_iInf fun y => ?_)))
      rw [le_himp_iff]
      have hE : M.eq y y ≤ (C M).eq (Sum.inl y) (Sum.inl y) :=
        le_iSup_of_le y (le_inf le_rfl le_rfl)
      have h1 : (⨅ a, ((C M).eq a a ⇨ ⨆ zs', W M (Fin.cons a w) zs' ⊓ M.interp φ zs')) ⊓
          M.eq y y ≤ ⨆ zs', W M (Fin.cons (Sum.inl y) w) zs' ⊓ M.interp φ zs' :=
        (inf_le_inf (iInf_le (fun a => ((C M).eq a a ⇨
          ⨆ zs', W M (Fin.cons a w) zs' ⊓ M.interp φ zs')) (Sum.inl y)) hE).trans himp_inf_le
      have h2 : W M w zs ⊓ M.eq y y ≤ W M (Fin.cons (Sum.inl y) w) (Fin.cons y zs) :=
        (le_inf inf_le_right inf_le_left).trans (W_cons M (Sum.inl y) w y zs)
      calc W M w zs ⊓ (⨅ a, ((C M).eq a a ⇨ ⨆ zs', W M (Fin.cons a w) zs' ⊓ M.interp φ zs')) ⊓
            M.eq y y
          ≤ W M (Fin.cons (Sum.inl y) w) (Fin.cons y zs) ⊓
            ⨆ zs', W M (Fin.cons (Sum.inl y) w) zs' ⊓ M.interp φ zs' :=
            le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans h2)
              ((inf_le_inf_right _ inf_le_right).trans h1)
        _ ≤ M.interp φ (Fin.cons y zs) := pull M (Fin.cons (Sum.inl y) w) φ (Fin.cons y zs)
    · refine iSup_le fun zs => le_inf (le_iSup_of_le zs inf_le_left) (le_iInf fun a => ?_)
      rw [le_himp_iff]
      show _ ⊓ (⨆ z, tf M a z ⊓ tf M a z) ≤ _
      rw [inf_iSup_eq]
      refine iSup_le fun z => le_iSup_of_le (Fin.cons z zs) (le_inf ?_ ?_)
      · exact (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_left)).trans
          (W_cons M a w z zs)
      · have h3 : W M w zs ⊓ (M.ext zs ⊓ ⨅ y, (M.eq y y ⇨ M.interp φ (Fin.cons y zs))) ≤
            (M.eq z z ⇨ M.interp φ (Fin.cons z zs)) :=
          inf_le_right.trans (inf_le_right.trans
            (iInf_le (fun y => (M.eq y y ⇨ M.interp φ (Fin.cons y zs))) z))
        exact le_trans (le_inf (inf_le_left.trans h3)
          (inf_le_right.trans (inf_le_left.trans (sing_le (tf_sing M a) z)))) himp_inf_le

theorem inl_elem (M : HStr A R X) {n : ℕ} (φ : Fml R n) (xs : Fin n → X) :
    (C M).interp φ (Sum.inl ∘ xs) = M.interp φ xs := by
  rw [interp_C]
  apply le_antisymm
  · refine iSup_le fun zs => ?_
    have h : W M (Sum.inl ∘ xs) zs ≤ ⨅ i, M.eq (zs i) (xs i) :=
      le_iInf fun i => (iInf_le (fun i => tf M ((Sum.inl ∘ xs) i) (zs i)) i).trans
        (M.eq_symm (xs i) (zs i)).le
    exact (inf_le_inf_right _ h).trans (interp_ext M φ zs xs)
  · exact le_iSup_of_le xs (le_inf (interp_le_ext M φ xs) le_rfl)

theorem inl_eq (M : HStr A R X) (x y : X) : (C M).eq (Sum.inl x) (Sum.inl y) = M.eq x y := by
  apply le_antisymm
  · refine iSup_le fun z => ?_
    show M.eq x z ⊓ M.eq y z ≤ M.eq x y
    have h := M.eq_trans x z y
    rw [M.eq_symm z y] at h
    exact h
  · refine le_iSup_of_le y (le_inf le_rfl ?_)
    show M.eq x y ≤ M.eq y y
    have h := M.eq_trans y x y
    rw [M.eq_symm y x, inf_idem] at h
    exact h

theorem inl_rel (M : HStr A R X) {n : ℕ} (r : R n) (xs : Fin n → X) :
    (C M).rel r (Sum.inl ∘ xs) = M.rel r xs := by
  apply le_antisymm
  · refine iSup_le fun zs => ?_
    have h : (⨅ i, tf M ((Sum.inl ∘ xs) i) (zs i)) ≤ ⨅ i, M.eq (zs i) (xs i) :=
      le_iInf fun i => (iInf_le (fun i => tf M ((Sum.inl ∘ xs) i) (zs i)) i).trans
        (M.eq_symm (xs i) (zs i)).le
    exact (inf_le_inf_right _ h).trans (M.rel_ext r zs xs)
  · exact le_iSup_of_le xs (le_inf (le_iInf fun i => M.rel_strict r xs i) le_rfl)

theorem C_restr (M : HStr A R X) : (C M).HasRestriction := by
  intro a b hb
  refine ⟨Sum.inr ⟨fun z => tf M a z ⊓ b, res_sing (tf_sing M a) b⟩, ?_, ?_⟩
  · show b = ⨆ z, (tf M a z ⊓ b) ⊓ (tf M a z ⊓ b)
    simp only [inf_idem]
    rw [← iSup_inf_eq]
    have hb' : b ≤ ⨆ z, tf M a z := hb.trans (iSup_mono fun z => inf_le_left)
    exact (inf_eq_right.mpr hb').symm
  · show (⨆ z, (tf M a z ⊓ b) ⊓ (tf M a z ⊓ b)) ≤ ⨆ z, (tf M a z ⊓ b) ⊓ tf M a z
    exact iSup_mono fun z => inf_le_inf_left _ inf_le_left

theorem C_amalg (M : HStr A R X) : (C M).HasAmalgamation := by
  intro S hS
  have hu : IsSing M (fun z => ⨆ t : S, tf M t.1 z) := by
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · show (⨆ t : S, tf M t.1 x) ⊓ M.eq x y ≤ ⨆ t : S, tf M t.1 y
      rw [iSup_inf_eq]
      exact iSup_mono fun t => (tf_sing M t.1).1 x y
    · show (⨆ t : S, tf M t.1 x) ⊓ (⨆ t : S, tf M t.1 y) ≤ M.eq x y
      rw [iSup_inf_eq]
      refine iSup_le fun t => ?_
      rw [inf_iSup_eq]
      refine iSup_le fun t' => ?_
      have hc : tf M t.1 x ⊓ tf M t'.1 y ≤ (C M).eq t.1 t'.1 :=
        (inf_le_inf (le_iSup_of_le x (le_inf le_rfl le_rfl))
          (le_iSup_of_le y (le_inf le_rfl le_rfl))).trans (hS t.1 t.2 t'.1 t'.2)
      refine (le_inf le_rfl hc).trans ?_
      show tf M t.1 x ⊓ tf M t'.1 y ⊓ (⨆ z, tf M t.1 z ⊓ tf M t'.1 z) ≤ M.eq x y
      rw [inf_iSup_eq]
      refine iSup_le fun z => ?_
      have h1 : tf M t.1 x ⊓ tf M t'.1 y ⊓ (tf M t.1 z ⊓ tf M t'.1 z) ≤ M.eq x z :=
        (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans
          ((tf_sing M t.1).2 x z)
      have h2 : tf M t.1 x ⊓ tf M t'.1 y ⊓ (tf M t.1 z ⊓ tf M t'.1 z) ≤ M.eq z y :=
        (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right)).trans
          ((tf_sing M t'.1).2 z y)
      exact (le_inf h1 h2).trans (M.eq_trans x z y)
  refine ⟨Sum.inr ⟨fun z => ⨆ t : S, tf M t.1 z, hu⟩, ?_, ?_⟩
  · refine iSup_le fun t => iSup_le fun ht => ?_
    show (⨆ z, tf M t z ⊓ tf M t z) ≤ ⨆ z, (⨆ t : S, tf M t.1 z) ⊓ (⨆ t : S, tf M t.1 z)
    exact iSup_mono fun z => inf_le_inf (le_iSup (fun t : S => tf M t.1 z) ⟨t, ht⟩)
      (le_iSup (fun t : S => tf M t.1 z) ⟨t, ht⟩)
  · intro t ht
    show (⨆ z, tf M t z ⊓ tf M t z) ≤ ⨆ z, tf M t z ⊓ (⨆ t : S, tf M t.1 z)
    exact iSup_mono fun z => inf_le_inf_left _ (le_iSup (fun t : S => tf M t.1 z) ⟨t, ht⟩)

theorem C_gen (M : HStr A R X) (a : CY M) : (C M).Generated (Set.range Sum.inl) a := by
  have hs : IsSing M (tf M a) := tf_sing M a
  let t : X → CY M := fun x =>
    Sum.inr ⟨fun z => M.eq x z ⊓ tf M a x, res_sing (eq_sing M x) (tf M a x)⟩
  have htt : ∀ x, (C M).eq (t x) (t x) = tf M a x := by
    intro x
    show (⨆ z, (M.eq x z ⊓ tf M a x) ⊓ (M.eq x z ⊓ tf M a x)) = tf M a x
    simp only [inf_idem]
    apply le_antisymm
    · exact iSup_le fun z => inf_le_right
    · exact le_iSup_of_le x (le_inf (sing_le hs x) le_rfl)
  refine HStr.Generated.amalgamate (Set.range t) ?_ ?_ ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine HStr.Generated.restrict (y := Sum.inl x) (HStr.Generated.base ⟨x, rfl⟩) ?_
    show (⨆ z, (M.eq x z ⊓ tf M a x) ⊓ (M.eq x z ⊓ tf M a x)) ≤
      ⨆ z, (M.eq x z ⊓ tf M a x) ⊓ M.eq x z
    exact iSup_mono fun z => inf_le_inf_left _ inf_le_left
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [htt, htt]
    show tf M a x ⊓ tf M a y ≤ ⨆ z, (M.eq x z ⊓ tf M a x) ⊓ (M.eq y z ⊓ tf M a y)
    refine le_iSup_of_le x (le_inf (le_inf (inf_le_left.trans (sing_le hs x)) inf_le_left)
      (le_inf ?_ inf_le_right))
    exact (hs.2 x y).trans (M.eq_symm x y).le
  · rw [iSup_range]
    simp only [htt]
    show (⨆ z, tf M a z ⊓ tf M a z) = ⨆ x, tf M a x
    simp only [inf_idem]
  · rintro _ ⟨x, rfl⟩
    rw [htt]
    show tf M a x ≤ ⨆ z, (M.eq x z ⊓ tf M a x) ⊓ tf M a z
    exact le_iSup_of_le x (le_inf (le_inf (sing_le hs x) le_rfl) le_rfl)

theorem q1 {A : Type u1} [Order.Frame A] {R : ℕ → Type u2} {X : Type u3} (M : HStr A R X) :
    ∃ (Y : Type (max u1 u3)) (N : HStr A R Y) (f : X → Y),
      IsElemEmb M N f ∧ N.HasRestriction ∧ N.HasAmalgamation ∧ ∀ y : Y, N.Generated (Set.range f) y :=
  ⟨CY M, C M, Sum.inl, ⟨Sum.inl_injective, inl_eq M, fun _ r xs => inl_rel M r xs,
    fun _ φ xs => inl_elem M φ xs⟩, C_restr M, C_amalg M, C_gen M⟩

end OMA.S_mo_386385.Pf

theorem OMA.solution : type_of% @OMA.S_mo_386385.main :=
  ⟨fun _ _ _ _ M => OMA.S_mo_386385.Pf.q1 M, fun _ _ _ _ M hM => OMA.S_mo_386385.Pf.q3 M hM⟩
