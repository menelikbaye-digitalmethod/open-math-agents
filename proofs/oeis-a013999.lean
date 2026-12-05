import OMAStatements.S_oeis_a013999
import Mathlib

-- Credit: @jsnider3

namespace OMAa013999

open Finset Function
open scoped Classical
open OMA.S_oeis_a013999

noncomputable def outputs {X A : Type} [Fintype A] (f : X → A) : Finset A := by
  classical
  exact univ.filter (fun y => ∃ x, f x = y)

@[simp] lemma mem_outputs {X A : Type} [Fintype A] {f : X → A} {y : A} :
    y ∈ outputs f ↔ ∃ x, f x = y := by classical simp [outputs]

lemma outputs_congr {X Y A B : Type} [Fintype A] [Fintype B] (f : X → A) (g : Y → B)
    (h : X → Y) (hk : ∀ x x', f x = f x' ↔ g (h x) = g (h x'))
    (hs : ∀ y, ∃ x, g (h x) = g y) : (outputs f).card = (outputs g).card := by
  classical
  apply card_bij (fun a ha => g (h (mem_outputs.mp ha).choose))
  · intro a ha
    exact mem_outputs.mpr ⟨_, rfl⟩
  · intro a ha b hb hab
    exact (mem_outputs.mp ha).choose_spec.symm.trans
      (((hk _ _).mpr hab).trans (mem_outputs.mp hb).choose_spec)
  · intro b hb
    obtain ⟨y,rfl⟩ := mem_outputs.mp hb
    obtain ⟨x,hx⟩ := hs y
    refine ⟨f x, mem_outputs.mpr ⟨x,rfl⟩, ?_⟩
    exact ((hk _ _).mp (mem_outputs.mp (show f x ∈ outputs f from
      mem_outputs.mpr ⟨x,rfl⟩)).choose_spec).trans hx

lemma split_outputs {X A : Type} [Fintype A] (g : X → A) (b : X → Bool) :
    (outputs (fun x => (g x, b x))).card = (outputs g).card +
      ((outputs g).filter (fun a => (∃ x, g x = a ∧ b x = true) ∧
                                    (∃ x, g x = a ∧ b x = false))).card := by
  classical
  let s (v : Bool) := (outputs g).filter fun a => ∃ x, g x = a ∧ b x = v
  have hu : s true ∪ s false = outputs g := by
    ext a
    simp only [s, mem_union, mem_filter, mem_outputs]
    constructor
    · tauto
    · rintro ⟨x,rfl⟩
      cases h : b x <;> grind
  have he : outputs (fun x => (g x, b x)) =
      (s true).image (fun a => (a,true)) ∪ (s false).image (fun a => (a,false)) := by
    ext ⟨a,v⟩
    cases v <;> simp [s] <;> grind
  rw [he, card_union_of_disjoint, card_image_of_injective, card_image_of_injective,
    ← card_union_add_card_inter, hu]
  · congr 1
    apply congrArg Finset.card
    ext a
    simp [s]
    tauto
  · exact fun _ _ h => (Prod.mk.inj h).1
  · exact fun _ _ h => (Prod.mk.inj h).1
  · simp [Finset.disjoint_left]

abbrev Rank (V : Type) := V ↪ ℤ

-- The missing edges form a path on the first p labels.
def Edge {m : ℕ} (s : Finset (Fin m)) (p : ℕ) (x y : Fin m) : Prop :=
  x ∈ s ∧ y ∈ s ∧ x ≠ y ∧
    ¬ ((x.val + 1 = y.val ∧ y.val < p) ∨ (y.val + 1 = x.val ∧ x.val < p))

noncomputable def pat {m : ℕ} (s : Finset (Fin m)) (p : ℕ) (f : Rank (Fin m))
    (x y : Fin m) : Bool := by
  classical exact decide (Edge s p x y ∧ f x < f y)

lemma pat_eq {m} {s : Finset (Fin m)} {p} {f g : Rank (Fin m)} :
    pat s p f = pat s p g ↔ ∀ x y, Edge s p x y → (f x < f y ↔ g x < g y) := by
  classical
  simp only [funext_iff, pat, decide_eq_decide]
  grind

noncomputable def count {m} (s : Finset (Fin m)) (p : ℕ) : ℤ :=
  (outputs (pat s p)).card

-- Doubling the ranks leaves room to place u immediately on either side of v.
def near {V : Type} [DecidableEq V] (f : Rank V) (u v : V) (b : Bool) : Rank V where
  toFun x := if x = u then 2 * f v + (if b then 1 else -1) else 2 * f x
  inj' := by
    intro x y h
    cases b <;> by_cases hx : x = u <;> by_cases hy : y = u <;> simp [hx,hy] at h <;> first | exact hx.trans hy.symm | exact f.injective (by omega) | omega

lemma near_other {V : Type} [DecidableEq V] (f : Rank V) {u v x : V} (b)
    (hx : x ≠ u) : near f u v b x = 2 * f x := by change (if x = u then _ else _) = _; simp [hx]

lemma near_self {V : Type} [DecidableEq V] (f : Rank V) (u v : V) (b) :
    near f u v b u = 2 * f v + (if b then 1 else -1) := by change (if u = u then _ else _) = _; simp

lemma near_cmp {V : Type} [DecidableEq V] (f : Rank V) {u v x y : V} (b)
    (hx : x ≠ y) (hxy : ¬ (x = u ∧ y = v ∨ x = v ∧ y = u)) :
    near f u v b x < near f u v b y ↔
      f (if x = u then v else x) < f (if y = u then v else y) := by
  have hf : ∀ a b, f a = f b → a = b := fun _ _ h => f.injective h
  by_cases h : x = u <;> by_cases h' : y = u <;> cases b <;>
    simp_all [near_self, near_other] <;> grind

-- Restore the edge between u and v. An orientation has two extensions
-- precisely when its ranks on their common neighbors permit contracting u onto v.
lemma recurrence {m p : ℕ} (s : Finset (Fin m)) (u v : Fin m)
    (hu : u.val = p) (hv : v.val = p+1) (us : u ∈ s) (vs : v ∈ s) :
    count s (p+2) = count s (p+1) - count (s.erase u) p := by
  classical
  let g := pat s (p+2)
  let b := fun f : Rank (Fin m) => decide (f u < f v)
  let d := fun x : Fin m => if x = u then v else x
  have uv : u ≠ v := by intro h; subst v; omega
  have edges : ∀ x y, Edge s (p+1) x y ↔
      Edge s (p+2) x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    intro x y
    simp only [Edge, Fin.ext_iff]
    grind
  have avoid : ∀ x y, Edge s (p+2) x y → ¬ (x = u ∧ y = v ∨ x = v ∧ y = u) := by
    simp only [Edge]
    grind
  have drop : ∀ x y, Edge s (p+2) x y → Edge (s.erase u) p (d x) (d y) := by
    intro x y
    simp only [d, Edge, mem_erase, Fin.ext_iff]
    split_ifs <;> grind
  have keep : ∀ x y, Edge (s.erase u) p x y → Edge s (p+2) x y ∧ d x = x ∧ d y = y := by
    intro x y
    simp only [Edge, mem_erase, d, Fin.ext_iff]
    split_ifs <;> grind
  have move (f : Rank (Fin m)) (t : Bool) (x y) (he : Edge s (p+2) x y) :
      near f u v t x < near f u v t y ↔ f (d x) < f (d y) :=
    near_cmp f t he.2.2.1 (avoid x y he)
  have cmp (f : Rank (Fin m)) : b (near f u v false) = true ∧ b (near f u v true) = false := by
    simp [b,near_self,near_other f _ uv.symm]
  have hbig : (outputs (pat s (p+1))).card = (outputs fun f => (g f, b f)).card := by
    apply outputs_congr _ _ id _ (fun y => ⟨y,rfl⟩)
    intro f h
    have hf := f.injective.ne uv
    have hh := h.injective.ne uv
    simp only [id_eq, Prod.mk.injEq, b, decide_eq_decide, g, pat_eq, edges]
    grind
  have hsmall : (outputs (fun f => g (near f u v false))).card =
      (outputs (pat (s.erase u) p)).card := by
    apply outputs_congr _ _ id _ (fun y => ⟨y,rfl⟩)
    intro f h
    simp only [id_eq,g,pat_eq]
    constructor
    · intro ht x y he
      obtain ⟨hxy,hx,hy⟩ := keep x y he
      simpa only [move _ _ _ _ hxy, hx, hy] using ht x y hxy
    · intro ht x y he
      simpa only [move _ _ _ _ he] using ht (d x) (d y) (drop x y he)
  have both : (outputs g).filter (fun a => (∃ f, g f = a ∧ b f = true) ∧
      (∃ f, g f = a ∧ b f = false)) = outputs (fun f => g (near f u v false)) := by
    ext a
    simp only [mem_filter, mem_outputs]
    constructor
    · rintro ⟨_, ⟨f,rfl,hf⟩, h⟩
      obtain ⟨j,hj,hb⟩ := h
      have agree := pat_eq.mp hj
      have hf' : f u < f v := by simpa [b] using hf
      have hj' : j v < j u := by
        have := j.injective.ne uv
        simp [b] at hb
        omega
      refine ⟨f,pat_eq.mpr ?_⟩
      intro x y he
      rw [move _ _ _ _ he]
      have twin (z : Fin m) (hz : Edge s (p+2) u z) : f v < f z ↔ f u < f z := by
        have ez : Edge s (p+2) v z := by
          simp only [Edge] at hz ⊢
          grind
        have h₁ := agree u z hz
        have h₂ := agree v z ez
        omega
      have symmE (i k) : Edge s (p+2) i k → Edge s (p+2) k i := by
        simp only [Edge]
        grind
      by_cases hx : x = u
      · subst x
        have hy := he.2.2.1.symm
        simpa [d,hy] using twin y he
      · by_cases hy : y = u
        · subst y
          have hh := twin x (symmE _ _ he)
          have h₁ := f.injective.ne hx
          have h₂ : x ≠ v := by have := avoid _ _ he; grind
          have h₃ := f.injective.ne h₂
          simp [d,hx]
          omega
        · simp [d,hx,hy]
    · rintro ⟨f,rfl⟩
      refine ⟨⟨_,rfl⟩, ⟨_,rfl,(cmp f).1⟩, near f u v true, ?_, (cmp f).2⟩
      exact pat_eq.mpr fun x y he => (move _ _ x y he).trans (move _ _ x y he).symm
  have h := split_outputs g b
  rw [both,hsmall,← hbig] at h
  unfold count
  dsimp only [g] at h
  omega

def fromEquiv {m} (s : Finset (Fin m)) (e : s ≃ Fin s.card) : Rank (Fin m) where
  toFun x := if hx : x ∈ s then ((e ⟨x,hx⟩).val : ℤ) else - (x.val : ℤ) - 1
  inj' := by
    intro x y h
    dsimp only at h
    split_ifs at h with hx hy hy
    · have he : e ⟨x,hx⟩ = e ⟨y,hy⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (e.injective he)
    · omega
    · omega
    · exact Fin.ext (by omega)

lemma fromEquiv_on {m} {s : Finset (Fin m)} (e : s ≃ Fin s.card) (x : s) :
    fromEquiv s e x = ((e x).val : ℤ) := by
  change (if h : x.val ∈ s then _ else _) = _
  simp [x.property]

lemma normalize {V : Type} [Fintype V] {k} (h : Fintype.card V = k) (f : V ↪ ℤ) :
    ∃ e : V ≃ Fin k, ∀ x y, e x < e y ↔ f x < f y := by
  classical
  let _ : LinearOrder V := LinearOrder.lift' f f.injective
  let e := (Fintype.orderIsoFinOfCardEq V h).symm
  exact ⟨e.toEquiv, fun _ _ => e.lt_iff_lt⟩

-- A complete graph records the entire relative order of its active vertices.
lemma complete_count {m p} (s : Finset (Fin m)) (hp : p ≤ 1) :
    count s p = s.card.factorial := by
  classical
  have hEdge (x y : Fin m) : Edge s p x y ↔ x ∈ s ∧ y ∈ s ∧ x ≠ y := by
    simp only [Edge]
    grind
  have h := outputs_congr (id : (s ≃ Fin s.card) → _) (pat s p) (fromEquiv s) (by
    intro e j
    constructor
    · intro h
      rw [show e = j from h]
    · intro h
      have agree := pat_eq.mp h
      have hh (x y : s) : e x < e y ↔ j x < j y := by
        by_cases he : x = y
        · simp [he]
        have := agree x y ((hEdge _ _).mpr ⟨x.2,y.2,fun h => he (Subtype.ext h)⟩)
        simpa only [fromEquiv_on, Int.ofNat_lt, Fin.val_fin_lt] using this
      have mono : StrictMono (fun i => j (e.symm i)) := by
        intro i k hik
        apply (hh _ _).mp
        simpa using hik
      have eqid : (fun i => j (e.symm i)) = id :=
        (mono.range_inj strictMono_id).mp (by
          rw [Set.range_id]
          exact Set.range_eq_univ.mpr (j.surjective.comp e.symm.surjective))
      apply Equiv.ext
      intro x
      simpa using (congrFun eqid (e x)).symm) (by
    intro f
    obtain ⟨e,heq⟩ := normalize (Fintype.card_coe s)
      (⟨fun x : s => f x, f.injective.comp Subtype.val_injective⟩ : s ↪ ℤ)
    refine ⟨e,pat_eq.mpr ?_⟩
    intro x y he
    let i : s := ⟨x,he.1⟩
    let j : s := ⟨y,he.2.1⟩
    change fromEquiv s e i < fromEquiv s e j ↔ f i < f j
    rw [fromEquiv_on,fromEquiv_on,Int.ofNat_lt]
    exact heq i j)
  have hh : outputs (id : (s ≃ Fin s.card) → _) = univ := by ext; simp
  rw [hh, card_univ, Fintype.card_equiv (s.orderIsoOfFin rfl).symm.toEquiv,
    Fintype.card_coe] at h
  unfold count
  exact_mod_cast h.symm

lemma rank_exists {V : Type} [Finite V] (r : V → V → Prop)
    (hr : ∀ x, ¬ Relation.TransGen r x x) :
    ∃ f : Rank V, ∀ x y, r x y → f x < f y := by
  classical
  let _ : PartialOrder V := {
    le := Relation.ReflTransGen r
    le_refl := fun _ => .refl
    le_trans := fun _ _ _ => Relation.ReflTransGen.trans
    le_antisymm := by
      intro a b h k
      rw [Relation.reflTransGen_iff_eq_or_transGen] at h k
      rcases h with h | h
      · exact h.symm
      rcases k with k | k
      · exact k
      exact (hr a (h.trans k)).elim }
  let _ : Finite (LinearExtension V) := ‹Finite V›
  obtain ⟨e⟩ := nonempty_orderEmbedding_of_finite_infinite (LinearExtension V) ℤ
  refine ⟨⟨fun x => e (toLinearExtension x),fun _ _ h => e.injective h⟩, ?_⟩
  intro x y h
  apply e.strictMono
  apply lt_of_le_of_ne (toLinearExtension.monotone (Relation.ReflTransGen.single h))
  intro he
  have hh : x = y := he
  subst y
  exact hr x (.single h)

lemma count_eq (m : ℕ) : (acyclicOrientations m : ℤ) = count (m := m) univ m := by
  classical
  have adj (x y : Fin m) : Edge univ m x y ↔ (SimpleGraph.pathGraph m)ᶜ.Adj x y := by
    simp [Edge, SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj,x.isLt,y.isLt]
  have eqs (r : Fin m → Fin m → Bool) :
      IsAcyclicOrientation (SimpleGraph.pathGraph m)ᶜ r ↔ r ∈ outputs (pat univ m) := by
    rw [mem_outputs]
    constructor
    · rintro ⟨hg,ht,_,hc⟩
      obtain ⟨f,hf⟩ := rank_exists _ hc
      refine ⟨f,funext fun x => funext fun y => ?_⟩
      have ha := hg x y
      have hb := ht x y
      have h₁ := hf x y
      have h₂ := hf y x
      simp only [pat,adj]
      cases h : r x y <;> simp_all
      grind
    · rintro ⟨f,rfl⟩
      have hh (x y : Fin m) : pat univ m f x y = true ↔
          (SimpleGraph.pathGraph m)ᶜ.Adj x y ∧ f x < f y := by simp [pat,adj]
      refine ⟨fun x y h => ((hh _ _).mp h).1, ?_, ?_, ?_⟩
      · intro x y h
        have := f.injective.ne h.ne
        rw [hh,hh]
        grind [SimpleGraph.Adj.symm]
      · intro x y h
        have := ((hh _ _).mp h).2
        cases hb : pat univ m f y x
        · rfl
        · have := ((hh _ _).mp hb).2
          omega
      · intro x hc
        have transLt : ∀ a b, Relation.TransGen (fun i j => pat univ m f i j = true) a b →
            f a < f b := by
          intro a b h
          induction h with
          | single h => exact ((hh _ _).mp h).2
          | tail _ h ih => exact ih.trans ((hh _ _).mp h).2
        exact lt_irrefl _ (transLt _ _ hc)
  have card := Nat.card_congr (Equiv.subtypeEquivRight eqs)
  simpa only [acyclicOrientations,count,Nat.card_eq_fintype_card,Fintype.card_coe] using congrArg (fun k : ℕ => (k : ℤ)) card

def term (p t k : ℕ) : ℤ :=
  ((p-k).choose k : ℤ) * (-1)^k * ((t-k).factorial : ℤ)

lemma term_zero {p t k : ℕ} (h : p < 2*k) : term p t k = 0 := by
  simp [term,Nat.choose_eq_zero_of_lt (show p-k < k by omega)]

lemma term_step (p t k : ℕ) :
    term (p+2) t (k+1) = term (p+1) t (k+1) - term p (t-1) k := by
  by_cases hk : k ≤ p
  · simp only [term, show p+2-(k+1) = p-k+1 by omega,
      show p+1-(k+1) = p-k by omega, show t-1-k = t-(k+1) by omega,
      Nat.choose_succ_succ',Nat.cast_add,pow_succ]
    ring
  · rw [term_zero (by omega),term_zero (by omega),term_zero (by omega), sub_zero]

def formula (m p t : ℕ) : ℤ := ∑ k ∈ range (m+1), term p t k

lemma formula_base {m p t : ℕ} (hp : p ≤ 1) : formula m p t = t.factorial := by
  unfold formula
  rw [sum_eq_single 0]
  · simp [term]
  · intro k _ hk
    exact term_zero (by omega)
  · simp

lemma formula_step {m p t : ℕ} (hp : p+2 ≤ m) :
    formula m (p+2) t = formula m (p+1) t - formula m p (t-1) := by
  unfold formula
  rw [sum_range_succ',sum_range_succ' (term (p+1) t),sum_range_succ (term p (t-1))]
  simp only [term_step, sum_sub_distrib,term_zero (show p < 2*m by omega), add_zero]
  have h0 : term (p+2) t 0 = term (p+1) t 0 := by simp [term]
  rw [h0]
  abel

lemma count_formula {m p} (s : Finset (Fin m)) (hp : p ≤ m)
    (hs : ∀ x : Fin m, x.val < p → x ∈ s) : count s p = formula m p s.card := by
  induction p using Nat.twoStepInduction generalizing s with
  | zero => rw [complete_count s (by omega), formula_base (by omega)]
  | one => rw [complete_count s (by omega), formula_base (by omega)]
  | more p ih ih' =>
    let u : Fin m := ⟨p,by omega⟩
    let v : Fin m := ⟨p+1,by omega⟩
    have hu : u ∈ s := hs _ (by dsimp [u]; omega)
    have hv : v ∈ s := hs _ (by dsimp [v]; omega)
    rw [recurrence s u v rfl rfl hu hv, formula_step hp,
      ih' s (by omega) (fun x hx => hs x (by omega)), ih (s.erase u) (by omega),
      card_erase_of_mem hu]
    intro x hx
    exact mem_erase.mpr ⟨fun h => by subst x; simp [u] at hx,hs _ (by omega)⟩

end OMAa013999

theorem OMA.solution : type_of% @OMA.S_oeis_a013999.main := by
  intro n
  rw [OMAa013999.count_eq, OMAa013999.count_formula _ (by omega) (by simp)]
  simp only [Finset.card_univ,Fintype.card_fin, OMAa013999.formula, OMA.S_oeis_a013999.a]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · apply Finset.range_mono
    omega
  · intro k hk
    simp only [Finset.mem_sdiff,Finset.mem_range] at hk
    exact OMAa013999.term_zero (by omega)
  · intro k hk
    have := Finset.mem_range.mp hk
    simp only [OMAa013999.term,show n+1-k = n-k+1 by omega]
