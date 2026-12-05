import OMAStatements.S_mo_269925
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.IncMatrix
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic
import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.EquivFin

/-! The sum-of-squares identity underlying the signed Laplacian bound.
The sum is indexed by functions selecting an edge for each vertex; regrouping
by multiplicities gives the multiset form of permanental Cauchy–Binet. -/

open scoped BigOperators

namespace PermanentalGram

variable {V E R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]

def selectedProduct (B : Matrix V E R) (f : V → E) : R :=
  ∏ i, B i (f i)

def selectedPermanent (B : Matrix V E R) (f : V → E) : R :=
  (B.submatrix id f).permanent

theorem selectedPermanent_eq (B : Matrix V E R) (f : V → E) :
    selectedPermanent B f = ∑ σ : Equiv.Perm V, selectedProduct B (f ∘ σ) := by
  unfold selectedPermanent Matrix.permanent
  refine Fintype.sum_bijective _ inv_involutive.bijective _ _ ?_
  intro σ
  apply Fintype.prod_equiv σ
  simp

theorem selectedPermanent_comp (B : Matrix V E R) (f : V → E) (σ : Equiv.Perm V) :
    selectedPermanent B (f ∘ σ) = selectedPermanent B f := by
  exact Matrix.permanent_permute_rows σ (B.submatrix id f)

variable [Fintype E]

theorem permanent_mul_transpose (B : Matrix V E R) :
    (B * B.transpose).permanent = ∑ f : V → E, selectedProduct B f * selectedPermanent B f := by
  classical
  unfold Matrix.permanent
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  unfold selectedPermanent Matrix.permanent
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [mul_comm]
  rfl

theorem factorial_mul_permanent_eq_sum_squares (B : Matrix V E R) :
    (Nat.factorial (Fintype.card V) : R) * (B * B.transpose).permanent =
      ∑ f : V → E, selectedPermanent B f ^ 2 := by
  classical
  have horbit (σ : Equiv.Perm V) :
      (∑ f : V → E, selectedProduct B (f ∘ σ) * selectedPermanent B f) =
        ∑ f : V → E, selectedProduct B f * selectedPermanent B f := by
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl E)) _ _ ?_
    intro f
    change selectedProduct B (f ∘ σ) * selectedPermanent B f =
      selectedProduct B (f ∘ σ) * selectedPermanent B (f ∘ σ)
    rw [selectedPermanent_comp]
  calc
    _ = ∑ σ : Equiv.Perm V, (B * B.transpose).permanent := by
      simp [Fintype.card_perm, nsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm V, ∑ f : V → E,
          selectedProduct B (f ∘ σ) * selectedPermanent B f := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [horbit, permanent_mul_transpose]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.sum_mul, ← selectedPermanent_eq, pow_two]

/-- The lower bound supplied by doubled-column selections. The fiber
hypothesis says those selections agree at most twice after all column
permutations. For signed incidence matrices the indices are tree-edge pairs. -/
theorem lower_bound_of_double_selections
    (B : Matrix V E ℤ) {I : Type*} [Fintype I]
    (select : I → V → E)
    (hsquare : ∀ i, selectedPermanent B (select i) ^ 2 = 4)
    (hfiber : ∀ g : V → E,
      by classical
         exact (Finset.univ.filter fun a : I × Equiv.Perm V => select a.1 ∘ a.2 = g).card ≤ 2) :
    (2 : ℤ) * Fintype.card I ≤ (B * B.transpose).permanent := by
  classical
  let f (a : I × Equiv.Perm V) : V → E := select a.1 ∘ a.2
  let S := Finset.univ.image f
  have hcard : Fintype.card I * (Fintype.card V).factorial ≤ 2 * S.card := by
    simpa [S, Fintype.card_prod, Fintype.card_perm] using
      Finset.card_le_mul_card_image (f := f) Finset.univ 2 (fun g _ => hfiber g)
  have hc : (Fintype.card I : ℤ) * ((Fintype.card V).factorial : ℤ) ≤
      2 * (S.card : ℤ) := by exact_mod_cast hcard
  have hsum : (4 : ℤ) * S.card ≤
       ∑ g : V → E, selectedPermanent B g ^ 2 := by
    calc
      _ = ∑ g ∈ S, selectedPermanent B g ^ 2 := by
        have H (g) (hg : g ∈ S) : selectedPermanent B g ^ 2 = (4 : ℤ) := by
          obtain ⟨⟨i, σ⟩, -, rfl⟩ := Finset.mem_image.mp hg
          simpa only [f, selectedPermanent_comp] using hsquare i
        rw [Finset.sum_congr rfl H]
        simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
         intro g _ _
         exact sq_nonneg _)
  rw [← factorial_mul_permanent_eq_sum_squares] at hsum
  have hfactorial : (0 : ℤ) < ((Fintype.card V).factorial : ℤ) := by positivity
  apply le_of_mul_le_mul_left _ hfactorial
  linear_combination 2 * hc + hsum

end PermanentalGram

namespace SignedIncidence

open scoped Sym2 Classical

variable {V : Type*} [LinearOrder V]

def orderedColumn (sign : V → V → ℤ) (a b i : V) : ℤ :=
  if i = a then 1 else if i = b then -sign a b else 0

def edgeColumn (sign : V → V → ℤ) : Sym2 V → V → ℤ :=
  Sym2.lift ⟨fun a b => if a < b then orderedColumn sign a b else orderedColumn sign b a,
    by
      intro a b
      obtain h | rfl | h := lt_trichotomy a b
      · simp [h, not_lt_of_ge h.le]
      · rfl
      · simp [h, not_lt_of_ge h.le]⟩

theorem edgeColumn_mk (sign : V → V → ℤ) (a b i : V) :
    edgeColumn sign s(a, b) i =
      (if a < b then orderedColumn sign a b else orderedColumn sign b a) i := rfl

noncomputable def matrix (G : SimpleGraph V) (sign : V → V → ℤ) : Matrix V (Sym2 V) ℤ := by
  classical
  exact Matrix.of fun i e => if e ∈ G.edgeSet then edgeColumn sign e i else 0

theorem matrix_apply (G : SimpleGraph V) (sign : V → V → ℤ) (i : V) (e : Sym2 V) :
    matrix G sign i e = if e ∈ G.edgeSet then edgeColumn sign e i else 0 := by
  classical
  rfl

theorem matrix_eq_zero_of_not_mem (G : SimpleGraph V) (sign : V → V → ℤ)
    (i : V) (e : Sym2 V) (h : i ∉ e) : matrix G sign i e = 0 := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, not_or] at h
    by_cases hlt : a < b <;> simp [matrix_apply, edgeColumn_mk, hlt, orderedColumn, h.1, h.2]

theorem matrix_entry_square (G : SimpleGraph V) (sign : V → V → ℤ)
    (hs : ∀ i j, G.Adj i j → sign i j = 1 ∨ sign i j = -1) (i : V) (e : Sym2 V) :
    matrix G sign i e * matrix G sign i e = if e ∈ G.incidenceSet i then 1 else 0 := by
  classical
  have col (a b : V) (hab : G.Adj a b) :
      orderedColumn sign a b i * orderedColumn sign a b i =
        if i = a ∨ i = b then 1 else 0 := by
    by_cases hi : i = a
    · simp [orderedColumn, hi]
    · by_cases hj : i = b
      · obtain h | h := hs a b hab <;> simp [orderedColumn, hj, h, hab.ne.symm]
      · simp [orderedColumn, hi, hj]
  induction e using Sym2.ind with
  | _ a b =>
    simp only [matrix_apply, SimpleGraph.mem_edgeSet, edgeColumn_mk,
      SimpleGraph.mk'_mem_incidenceSet_iff]
    by_cases hab : G.Adj a b
    · simp only [hab, if_true, true_and]
      by_cases hlt : a < b
      · rw [if_pos hlt]
        exact col a b hab
      · rw [if_neg hlt]
        simpa only [or_comm] using col b a hab.symm
    · simp [hab]

theorem matrix_cross (G : SimpleGraph V) (sign : V → V → ℤ)
    (hs : ∀ i j, G.Adj i j → sign i j = sign j i) (i j : V) (hij : i ≠ j) :
    matrix G sign i s(i, j) * matrix G sign j s(i, j) =
      if G.Adj i j then -sign i j else 0 := by
  classical
  simp only [matrix_apply, SimpleGraph.mem_edgeSet, edgeColumn_mk]
  by_cases ha : G.Adj i j
  · by_cases hlt : i < j <;> simp [ha, hlt, orderedColumn, hij, hij.symm, hs _ _ ha]
  · simp [ha]

variable [Fintype V]

noncomputable def laplacian (G : SimpleGraph V) (sign : V → V → ℤ) :
    Matrix V V ℤ := by
  classical
  exact Matrix.of fun i j => if i = j then ((Finset.univ.filter (G.Adj i)).card : ℤ)
    else if G.Adj i j then -sign i j else 0

theorem gram_eq_laplacian (G : SimpleGraph V) (sign : V → V → ℤ)
    (hsymm : ∀ i j, G.Adj i j → sign i j = sign j i)
    (hs : ∀ i j, G.Adj i j → sign i j = 1 ∨ sign i j = -1) :
    matrix G sign * (matrix G sign).transpose = laplacian G sign := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, laplacian, Matrix.of_apply]
  by_cases hij : i = j
  · subst j
    let : Fintype (G.neighborSet i) := Fintype.ofFinite _
    rw [if_pos rfl, Finset.sum_congr rfl (fun e _ => matrix_entry_square G sign hs i e)]
    change (∑ e, G.incMatrix ℤ i e) = _
    rw [G.sum_incMatrix_apply]
    congr 1
    unfold SimpleGraph.degree SimpleGraph.neighborFinset
    congr 1
    ext v
    simp
  · rw [if_neg hij, Finset.sum_eq_single s(i, j)]
    · exact matrix_cross G sign hsymm i j hij
    · intro e _ he
      by_cases hi : i ∈ e
      · have hj : j ∉ e := fun h => he ((Sym2.mem_and_mem_iff hij).mp ⟨hi, h⟩)
        simp [matrix_eq_zero_of_not_mem G sign j e hj]
      · simp [matrix_eq_zero_of_not_mem G sign i e hi]
    · simp

theorem permanent_nonneg (G : SimpleGraph V) (sign : V → V → ℤ)
    (hsymm : ∀ i j, G.Adj i j → sign i j = sign j i)
    (hs : ∀ i j, G.Adj i j → sign i j = 1 ∨ sign i j = -1) :
    0 ≤ (laplacian G sign).permanent := by
  have hp : (0 : ℤ) < ((Fintype.card V).factorial : ℤ) := by positivity
  have he := PermanentalGram.factorial_mul_permanent_eq_sum_squares (matrix G sign)
  rw [gram_eq_laplacian G sign hsymm hs] at he
  have hn : (0 : ℤ) ≤ ∑ f, PermanentalGram.selectedPermanent (matrix G sign) f ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [← he] at hn
  exact nonneg_of_mul_nonneg_right hn hp

end SignedIncidence

/-! A permutation supported by rootward moves on a tree with a doubled
root edge is either the identity or the transposition of the endpoints. -/

open scoped BigOperators

namespace RootwardPermutation

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem identity_or_swap (σ : Equiv.Perm V) (r v : V) (hne : r ≠ v)
    (depth : V → ℕ) (hrv : depth v = depth r + 1)
    (hroot : σ r = r ∨ σ r = v)
    (hstep : ∀ i, i ≠ r → σ i ≠ i → depth (σ i) + 1 = depth i) :
    σ = 1 ∨ σ = Equiv.swap r v := by
  classical
  let away := Finset.univ.erase r
  let moved := away.filter fun i => σ i ≠ i
  let delta (i : V) : ℤ := (depth (σ i) : ℤ) - (depth i : ℤ)
  have hsum : ∑ i, delta i = 0 := by
    have hs : (∑ i, (depth (σ i) : ℤ)) = ∑ i, (depth i : ℤ) :=
      Fintype.sum_equiv σ _ _ (fun _ => rfl)
    dsimp [delta]
    rw [Finset.sum_sub_distrib, hs, sub_self]
  have haway : ∑ i ∈ away, delta i = -(moved.card : ℤ) := by
    have ha (i) (hi : i ∈ away) : delta i = if σ i ≠ i then -1 else 0 := by
      have hir : i ≠ r := (Finset.mem_erase.mp hi).1
      by_cases hx : σ i = i
      · simp [delta, hx]
      · have ds := hstep i hir hx
        simp only [if_pos hx, delta]
        omega
    rw [Finset.sum_congr rfl ha, ← Finset.sum_filter]
    simp [moved]
  have hbalance : -(moved.card : ℤ) + delta r = 0 := by
    have hh := Finset.sum_erase_add Finset.univ delta (Finset.mem_univ r)
    change (∑ i ∈ away, delta i) + delta r = ∑ i, delta i at hh
    rwa [haway, hsum] at hh
  rcases hroot with hr | hr
  · left
    have hc : moved.card = 0 := by
      have : delta r = 0 := by simp [delta, hr]
      omega
    apply Equiv.ext
    intro i
    change σ i = i
    by_cases hir : i = r
    · subst i
      exact hr
    · by_contra hs
      have hm : i ∈ moved := by simp [moved, away, hir, hs]
      rw [Finset.card_eq_zero.mp hc] at hm
      simp at hm
  · right
    have hc : moved.card = 1 := by
      have : delta r = 1 := by
        simp [delta, hr, hrv]
      omega
    have hvm : v ∈ moved := by
      have hmove : σ v ≠ v := by
        intro hf
        exact hne (σ.injective (hr.trans hf.symm))
      simp [moved, away, hne.symm, hmove]
    have hsingle : moved = {v} := by
      exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hvm)
        (by simp [hc])).symm
    have hfixed (i : V) (hir : i ≠ r) (hiv : i ≠ v) : σ i = i := by
      by_contra hm
      have hmem : i ∈ moved := by simp [moved, away, hir, hm]
      rw [hsingle] at hmem
      exact hiv (Finset.mem_singleton.mp hmem)
    have hv : σ v = r := by
      obtain ⟨i, hi⟩ := σ.surjective r
      have hiv : i = v := by
        by_contra hn
        by_cases hir : i = r
        · subst i
          exact hne (hi.symm.trans hr)
        · exact hir ((hfixed i hir hn).symm.trans hi)
      simpa [hiv] using hi
    apply Equiv.ext
    intro i
    by_cases hir : i = r
    · subst i
      simpa using hr
    · by_cases hiv : i = v
      · subst i
        simpa using hv
      · simpa [Equiv.swap_apply_of_ne_of_ne hir hiv] using hfixed i hir hiv

/-- The repeated root edge has permanent contribution of absolute value two. -/
theorem selected_permanent_sq
    {E : Type*} (B : Matrix V E ℤ) (f : V → E) (r v : V) (hne : r ≠ v)
    (hf : f r = f v) (depth : V → ℕ) (hrv : depth v = depth r + 1)
    (hdiag : ∀ i, B i (f i) ^ 2 = 1)
    (hroot : ∀ j, B j (f r) ≠ 0 → j = r ∨ j = v)
    (hstep : ∀ i j, i ≠ r → j ≠ i → B j (f i) ≠ 0 → depth j + 1 = depth i) :
    (B.submatrix id f).permanent ^ 2 = 4 := by
  classical
  let τ := Equiv.swap r v
  have hτ : τ ≠ 1 := by
    intro he
    have h := congrArg (fun p : Equiv.Perm V => p r) he
    exact hne (by simpa [τ] using h.symm)
  let J : Finset (Equiv.Perm V) := {1, τ}
  let w (σ : Equiv.Perm V) : ℤ := ∏ i, B (σ i) (f i)
  have hzero : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm V)), σ ∉ J → w σ = 0 := by
    intro σ _ hJ
    by_contra hh
    have hterm : ∀ i, B (σ i) (f i) ≠ 0 := by
      intro i hi
      exact hh (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hσ := identity_or_swap σ r v hne depth hrv (hroot _ (hterm r))
      (fun i hir his => hstep i (σ i) hir his (hterm i))
    exact hJ (by simpa [J, τ] using hσ)
  have hprod : w τ = w 1 := by
    apply Fintype.prod_equiv τ
    intro i
    have he : f (τ i) = f i := by
      by_cases hr : i = r
      · subst i
        simpa [τ] using hf.symm
      · by_cases hv : i = v
        · subst i
          simpa [τ] using hf
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hr hv]
    simp only [Equiv.Perm.one_apply, he]
  have hone : w 1 ^ 2 = 1 := by
    simp [w, ← Finset.prod_pow, hdiag]
  have hp : (B.submatrix id f).permanent = w 1 + w τ := by
    change ∑ σ, w σ = _
    rw [← Finset.sum_subset (Finset.subset_univ J) hzero, Finset.sum_pair hτ.symm]
  rw [hp, hprod, ← two_mul, mul_pow, hone]
  norm_num

end RootwardPermutation

/-! Rootward orientation of the undirected edges of a finite tree. -/

open SimpleGraph
open scoped Sym2

namespace TreeOrientation

variable {V : Type*} {T : SimpleGraph V}

noncomputable def path (hT : T.IsTree) (r x : V) : T.Walk x r :=
  Classical.choose (hT.existsUnique_path x r).exists

theorem path_isPath (hT : T.IsTree) (r x : V) : (path hT r x).IsPath :=
  Classical.choose_spec (hT.existsUnique_path x r).exists

noncomputable def parent (hT : T.IsTree) (r x : V) : V := (path hT r x).snd

theorem parent_adj (hT : T.IsTree) (r x : V) (hx : x ≠ r) : T.Adj x (parent hT r x) := by
  let p := path hT r x
  exact (p.firstDart (Walk.not_nil_of_ne hx)).adj

theorem path_length (hT : T.IsTree) (r x : V) : (path hT r x).length = T.dist x r := by
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist x r
  have he : path hT r x = p :=
    (hT.existsUnique_path x r).unique (path_isPath hT r x) hp
  rw [he, hlen]

theorem parent_dist (hT : T.IsTree) (r x : V) (hx : x ≠ r) :
    T.dist (parent hT r x) r + 1 = T.dist x r := by
  let p := path hT r x
  have he : path hT r (parent hT r x) = p.tail :=
    (hT.existsUnique_path (parent hT r x) r).unique
      (path_isPath hT r (parent hT r x)) (path_isPath hT r x).tail
  rw [← path_length hT r _, ← path_length hT r x, he]
  exact Walk.length_tail_add_one (Walk.not_nil_of_ne hx)

theorem parent_eq_of_adj (hT : T.IsTree) (r v : V) (h : T.Adj v r) : parent hT r v = r := by
  have he : path hT r v = Walk.cons h Walk.nil :=
    (hT.existsUnique_path v r).unique (path_isPath hT r v)
      ((Walk.cons_isPath_iff _ _).2 ⟨Walk.IsPath.nil, by simpa using h.ne⟩)
  simp [parent, he]

noncomputable def rootEdge (hT : T.IsTree) (r : V) (x : {x : V // x ≠ r}) : T.edgeSet :=
  ⟨s(x.val, parent hT r x), parent_adj hT r _ x.property⟩

theorem rootEdge_injective (hT : T.IsTree) (r : V) : Function.Injective (rootEdge hT r) := by
  intro x y he
  have h : s(x.val, parent hT r x) = s(y.val, parent hT r y) := congrArg Subtype.val he
  rcases (Sym2.mk_eq_mk_iff (p := (x.val, parent hT r x))
    (q := (y.val, parent hT r y))).mp h with hsame | hswap
  · exact Subtype.ext (congrArg Prod.fst hsame)
  · have hxy : x.val = parent hT r y := congrArg Prod.fst hswap
    have hyx : parent hT r x = y.val := congrArg Prod.snd hswap
    have hx := parent_dist hT r x x.property
    have hy := parent_dist hT r y y.property
    rw [hyx] at hx
    rw [← hxy] at hy
    omega

theorem rootEdge_surjective [Fintype V] (hT : T.IsTree) (r : V) :
    Function.Surjective (rootEdge hT r) := by
  classical
  let : Fintype T.edgeSet := Fintype.ofFinite _
  let : Nonempty V := ⟨r⟩
  have hTcard : Fintype.card T.edgeSet + 1 = Fintype.card V := by
    simpa [edgeFinset] using hT.card_edgeFinset
  have hr : Fintype.card {x : V // x ≠ r} + 1 = Fintype.card V := by
    rw [Fintype.card_subtype_compl]
    simp
    exact Nat.sub_add_cancel Fintype.card_pos
  exact ((Fintype.bijective_iff_injective_and_card (rootEdge hT r)).mpr
    ⟨rootEdge_injective hT r, by omega⟩).2

end TreeOrientation

/-! Counting permutations of a selection with one repeated pair. -/

namespace DoubledFibers

variable {V E I : Type*} [DecidableEq V]

theorem perm_eq_or_swap {f : V → E} {r v : V} (hne : r ≠ v)
    (hcollision : ∀ x y, x ≠ y → f x = f y →
      (x = r ∧ y = v) ∨ (x = v ∧ y = r))
    (σ : Equiv.Perm V) (hs : ∀ x, f (σ x) = f x) :
    σ = 1 ∨ σ = Equiv.swap r v := by
  have hsupp (x : V) (hr : x ≠ r) (hv : x ≠ v) : σ x = x := by
    by_contra h
    rcases hcollision (σ x) x h (hs x) with h | h
    · exact hv h.2
    · exact hr h.2
  have hr : σ r = r ∨ σ r = v := by
    by_cases h : σ r = r
    · exact Or.inl h
    · rcases hcollision (σ r) r h (hs r) with h | h
      · exact (hne h.2).elim
      · exact Or.inr h.1
  have hv : σ v = r ∨ σ v = v := by
    by_cases h : σ v = v
    · exact Or.inr h
    · rcases hcollision (σ v) v h (hs v) with h | h
      · exact Or.inl h.1
      · exact (hne h.2.symm).elim
  rcases hr with hr | hr
  · left
    have hv' : σ v = v := hv.resolve_left fun hv' => hne (σ.injective (hr.trans hv'.symm))
    ext x
    by_cases hx : x = r
    · simpa [hx] using hr
    · by_cases hy : x = v
      · simpa [hy] using hv'
      · simpa using hsupp x hx hy
  · right
    have hv' : σ v = r := hv.resolve_right fun hv' => hne (σ.injective (hr.trans hv'.symm))
    ext x
    by_cases hx : x = r
    · simpa [hx] using hr
    · by_cases hy : x = v
      · simpa [hy] using hv'
      · simpa [Equiv.swap_apply_of_ne_of_ne hx hy] using hsupp x hx hy

theorem fiber_le_two [Fintype V] [Fintype I] (select : I → V → E) (mark : I → E)
    (root tip : I → V) (hne : ∀ i, root i ≠ tip i)
    (hends : ∀ i, select i (root i) = mark i ∧ select i (tip i) = mark i)
    (hcollision : ∀ i x y, x ≠ y → select i x = select i y →
      (x = root i ∧ y = tip i) ∨ (x = tip i ∧ y = root i))
    (hkey : ∀ i j, Set.range (select i) = Set.range (select j) →
      mark i = mark j → i = j)
    (g : V → E) :
    by classical
       exact (Finset.univ.filter fun a : I × Equiv.Perm V => select a.1 ∘ a.2 = g).card ≤ 2 := by
  classical
  let F := Finset.univ.filter fun a : I × Equiv.Perm V => select a.1 ∘ a.2 = g
  change F.card ≤ 2
  by_cases hF : F.Nonempty
  · obtain ⟨⟨i, σ⟩, ha⟩ := hF
    have hσ : select i ∘ σ = g := (Finset.mem_filter.mp ha).2
    have hrange (j : I) (π : Equiv.Perm V) :
        Set.range (select j ∘ π) = Set.range (select j) := by
      ext e
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨π x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨π.symm x, by simp⟩
    let second : I × Equiv.Perm V := ⟨i, Equiv.swap (root i) (tip i) * σ⟩
    have hsub : F ⊆ {(i, σ), second} := by
      rintro ⟨j, ρ⟩ hb
      have hρ : select j ∘ ρ = g := (Finset.mem_filter.mp hb).2
      have hsame (x : V) : select j (ρ (σ.symm x)) = select i x := by
        have hh := congrFun (hρ.trans hσ.symm) (σ.symm x)
        simpa [Function.comp_def] using hh
      have he : mark j = mark i := by
        have hneq : ρ (σ.symm (root i)) ≠ ρ (σ.symm (tip i)) :=
          fun hh => hne i (σ.symm.injective (ρ.injective hh))
        have hc : select j (ρ (σ.symm (root i))) = select j (ρ (σ.symm (tip i))) := by
          rw [hsame, hsame, (hends i).1, (hends i).2]
        have hmark : select j (ρ (σ.symm (root i))) = mark j := by
          rcases hcollision j _ _ hneq hc with h | h
          · rw [h.1, (hends j).1]
          · rw [h.1, (hends j).2]
        exact hmark.symm.trans ((hsame (root i)).trans (hends i).1)
      have hij : j = i := hkey j i
        ((hrange j ρ).symm.trans ((congrArg Set.range (hρ.trans hσ.symm)).trans (hrange i σ))) he
      subst j
      have h : ∀ x, select i ((ρ * σ⁻¹) x) = select i x := hsame
      rcases perm_eq_or_swap (hne i) (hcollision i) (ρ * σ⁻¹) h with h | h
      · have h' := congrArg (fun a => a * σ) h
        have hh : ρ = σ := by simpa [mul_assoc] using h'
        simp [hh]
      · have h' := congrArg (fun a => a * σ) h
        have hh : ρ = Equiv.swap (root i) (tip i) * σ := by simpa [mul_assoc] using h'
        simp [second, hh]
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    simp [he]

end DoubledFibers

namespace SignedSpanning

open SimpleGraph
open scoped BigOperators Sym2 Classical

variable {V : Type*} {G : SimpleGraph V}

structure MarkedTree (G : SimpleGraph V) where
  tree : SimpleGraph V
  le_graph : tree ≤ G
  isTree : tree.IsTree
  edge : Sym2 V
  edge_mem : edge ∈ tree.edgeSet

theorem MarkedTree.ext' (a b : MarkedTree G) (ht : a.tree = b.tree) (he : a.edge = b.edge) :
    a = b := by
  cases a
  cases b
  cases ht
  cases he
  rfl

noncomputable def MarkedTree.equiv :
    MarkedTree G ≃ Σ T : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}, T.val.edgeSet where
  toFun a := ⟨⟨a.tree, a.le_graph, a.isTree⟩, ⟨a.edge, a.edge_mem⟩⟩
  invFun a := ⟨a.1.val, a.1.property.1, a.1.property.2, a.2.val, a.2.property⟩
  left_inv := by rintro ⟨⟩; rfl
  right_inv := by rintro ⟨⟨_, _, _⟩, _, _⟩; rfl

theorem repr (e : Sym2 V) : ∃ p : V × V, e = s(p.1, p.2) := by
  induction e using Sym2.ind with
  | _ u v => exact ⟨(u, v), rfl⟩

noncomputable def ends (a : MarkedTree G) : V × V := Classical.choose (repr a.edge)
noncomputable def root (a : MarkedTree G) := (ends a).1
noncomputable def tip (a : MarkedTree G) := (ends a).2

theorem marked_eq (a : MarkedTree G) : a.edge = s(root a, tip a) :=
  Classical.choose_spec (repr a.edge)

theorem marked_adj (a : MarkedTree G) : a.tree.Adj (root a) (tip a) := by
  have he := a.edge_mem
  rw [marked_eq a] at he
  exact he

noncomputable def select (a : MarkedTree G) (x : V) : Sym2 V :=
  if x = root a then a.edge else s(x, TreeOrientation.parent a.isTree (root a) x)

theorem select_root (a : MarkedTree G) : select a (root a) = a.edge := by simp [select]

theorem select_tip (a : MarkedTree G) : select a (tip a) = a.edge := by
  rw [select, if_neg (marked_adj a).ne.symm,
    TreeOrientation.parent_eq_of_adj a.isTree _ _ (marked_adj a).symm,
    Sym2.eq_swap, ← marked_eq a]

theorem select_mem (a : MarkedTree G) (x : V) : select a x ∈ a.tree.edgeSet := by
  by_cases h : x = root a
  · simpa [select, h] using a.edge_mem
  · rw [select, if_neg h]
    exact TreeOrientation.parent_adj a.isTree _ _ h

theorem select_contains (a : MarkedTree G) (x : V) : x ∈ select a x := by
  by_cases h : x = root a
  · rw [h, select_root, marked_eq]
    simp
  · simp [select, h]

theorem range_select [Fintype V] (a : MarkedTree G) : Set.range (select a) = a.tree.edgeSet := by
  ext e
  constructor
  · rintro ⟨x, rfl⟩
    exact select_mem a x
  · intro he
    obtain ⟨x, hx⟩ := TreeOrientation.rootEdge_surjective a.isTree (root a) ⟨e, he⟩
    exact ⟨x, by simpa [select, x.property, TreeOrientation.rootEdge] using congrArg Subtype.val hx⟩

theorem select_away_injective (a : MarkedTree G) {x y : V} (hx : x ≠ root a) (hy : y ≠ root a)
    (h : select a x = select a y) : x = y := by
  apply congrArg Subtype.val (TreeOrientation.rootEdge_injective a.isTree (root a) (
    show TreeOrientation.rootEdge a.isTree (root a) ⟨x, hx⟩ =
      TreeOrientation.rootEdge a.isTree (root a) ⟨y, hy⟩ from
        Subtype.ext (by simpa [TreeOrientation.rootEdge, select, hx, hy] using h)))

theorem select_collision (a : MarkedTree G) (x y : V) (hne : x ≠ y)
    (h : select a x = select a y) :
    (x = root a ∧ y = tip a) ∨ (x = tip a ∧ y = root a) := by
  by_cases hx : x = root a
  · subst x
    exact Or.inl ⟨rfl, select_away_injective a hne.symm (marked_adj a).ne.symm
      (h.symm.trans ((select_root a).trans (select_tip a).symm))⟩
  · by_cases hy : y = root a
    · subst y
      exact Or.inr ⟨select_away_injective a hx (marked_adj a).ne.symm
        (h.trans ((select_root a).trans (select_tip a).symm)), rfl⟩
    · exact (hne (select_away_injective a hx hy h)).elim

variable [Fintype V]

theorem select_sq [LinearOrder V] (sign : V → V → ℤ)
    (hs : ∀ i j, G.Adj i j → sign i j = 1 ∨ sign i j = -1) (a : MarkedTree G) :
    PermanentalGram.selectedPermanent (SignedIncidence.matrix G sign) (select a) ^ 2 = 4 := by
  classical
  have hadj := marked_adj a
  apply RootwardPermutation.selected_permanent_sq _ _ _ _ hadj.ne
    ((select_root a).trans (select_tip a).symm) (fun x => a.tree.dist x (root a))
  · simpa using dist_eq_one_iff_adj.mpr hadj.symm
  · intro x
    rw [pow_two, SignedIncidence.matrix_entry_square G sign hs]
    apply if_pos
    exact ⟨SimpleGraph.edgeSet_mono a.le_graph (select_mem a x), select_contains a x⟩
  · intro j hj
    have he : j ∈ select a (root a) :=
      not_not.mp (fun h => hj (SignedIncidence.matrix_eq_zero_of_not_mem G sign _ _ h))
    rwa [select_root, marked_eq, Sym2.mem_iff] at he
  · intro i j hi hij hzero
    have he : j ∈ select a i :=
      not_not.mp (fun h => hzero (SignedIncidence.matrix_eq_zero_of_not_mem G sign _ _ h))
    rw [select, if_neg hi, Sym2.mem_iff, or_iff_right hij] at he
    rw [he]
    exact TreeOrientation.parent_dist a.isTree _ _ hi

theorem marked_card [Fintype (MarkedTree G)] :
    Fintype.card (MarkedTree G) =
      Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree} * (Fintype.card V - 1) := by
  classical
  let : Fintype {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := Fintype.ofFinite _
  let : ∀ T : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}, Fintype T.val.edgeSet :=
    fun _ => Fintype.ofFinite _
  rw [Fintype.card_congr (MarkedTree.equiv (G := G)), Fintype.card_sigma]
  have hc (T : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}) :
      Fintype.card T.val.edgeSet = Fintype.card V - 1 := by
    have ht : Fintype.card T.val.edgeSet + 1 = Fintype.card V := by
      simpa [SimpleGraph.edgeFinset] using T.property.2.card_edgeFinset
    omega
  simp [hc, Nat.card_eq_fintype_card, mul_comm]

theorem permanent_bound [LinearOrder V] (G : SimpleGraph V) (sign : V → V → ℤ)
    (hsymm : ∀ i j, G.Adj i j → sign i j = sign j i)
    (hs : ∀ i j, G.Adj i j → sign i j = 1 ∨ sign i j = -1)
    [Nonempty V] :
    (2 : ℤ) * ((Fintype.card V : ℤ) - 1) *
      Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree} ≤
      (SignedIncidence.laplacian G sign).permanent := by
  classical
  let : Fintype {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := Fintype.ofFinite _
  let : ∀ T : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}, Fintype T.val.edgeSet :=
    fun _ => Fintype.ofFinite _
  let : Fintype (MarkedTree G) := Fintype.ofEquiv _ MarkedTree.equiv.symm
  have hf := DoubledFibers.fiber_le_two (select (G := G)) MarkedTree.edge root tip
    (fun a => (marked_adj a).ne) (fun a => ⟨select_root a, select_tip a⟩) select_collision
    (fun a b h he => a.ext' b (SimpleGraph.edgeSet_inj.mp
      ((range_select a).symm.trans (h.trans (range_select b)))) he)
  have h := PermanentalGram.lower_bound_of_double_selections (SignedIncidence.matrix G sign)
    select (select_sq sign hs) hf
  rw [SignedIncidence.gram_eq_laplacian G sign hsymm hs, marked_card (G := G)] at h
  have hv : 1 ≤ Fintype.card V := Fintype.card_pos
  push_cast [Nat.cast_sub hv] at h
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

end SignedSpanning

theorem OMA.solution : type_of% @OMA.S_mo_269925.main := by
  intro V _ deq _ G _ sign hsymm hs
  classical
  let equiv := Fintype.equivFin V
  let : LinearOrder V := LinearOrder.lift' equiv equiv.injective
  have he : SignedIncidence.laplacian G sign = OMA.S_mo_269925.signedLaplacian G sign := by
    ext i j
    by_cases h : i = j <;> simp [SignedIncidence.laplacian, OMA.S_mo_269925.signedLaplacian, h]
  have hp (M : Matrix V V ℤ) :
      @Matrix.permanent V (fun a b => LinearOrder.toDecidableEq a b) _ ℤ _ M =
      @Matrix.permanent V deq _ ℤ _ M :=
    congrArg (fun d => @Matrix.permanent V d _ ℤ _ M) (Subsingleton.elim _ _)
  simpa only [he, hp] using SignedSpanning.permanent_bound G sign hsymm hs
