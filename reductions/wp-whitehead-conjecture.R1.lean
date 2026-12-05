import OMAStatements.S_wp_whitehead_conjecture

-- Reduction wp-whitehead-conjecture.R1 of the Whitehead Conjecture
-- Credit: @LordMike

/-!
Full-Subcomplex Transfer, 0-Skeleton Discreteness Resolution, and 2-Cell Count Split

Proves unconditionally:
1. Full-Subcomplex Asphericity (`subsingleton_pi_of_set_eq`): whenever `(E : Set X) = C`, the
   vanishing of `π_ n (E : Set X) x` for `n ≥ 2` follows directly from the asphericity of `C`.
2. Subsingleton Homotopy Vanishing (`subsingleton_pi_of_subsingleton`) and `0`-Skeleton Connected
   Subcomplex Resolution (`isClosed_of_subset_skeleton_zero`,
   `subsingleton_of_connected_subset_skeleton_zero`): using the weak-topology characterization
   `CWComplex.closed` on `skeleton C 0` together with `closedCell_zero_eq_singleton` and
   `disjoint_skeleton_openCell`, every subset `A ⊆ (skeleton C 0 : Set X)` in a `T2Space` is closed
   in `X`. Consequently, any connected `E` contained in the `0`-skeleton is a `Subsingleton` (via
   `isPreconnected_closed_iff` separating `{x}` from `E \ {x}`), so `π_ n (E : Set X) x` is a
   `Subsingleton` for all `n`.

Splits the remaining proper (`(E : Set X) ≠ C`), positive-dimensional
(`¬ ((E : Set X) ⊆ (skeleton C 0 : Set X))`) connected subcomplexes by `2`-cell multiplicity:
* `H1`: `Subsingleton (CWComplex.cell C 2)` (at most one `2`-cell — proved theorem by W. H.
  Cockcroft 1954 / Lyndon's one-relator theorem; inhabited e.g. by `S¹ ⊂ D²`).
* `H2`: `Nontrivial (CWComplex.cell C 2)` (two or more `2`-cells — the open J. H. C. Whitehead
  Conjecture).
-/

namespace OMA.R_wp_whitehead_conjecture_R1

open Topology RelCWComplex

/-- Equality of underlying sets transfers homotopy-group triviality directly. -/
private lemma subsingleton_pi_of_set_eq {X : Type} [TopologicalSpace X] {A B : Set X}
    (hAB : A = B) (hB : ∀ n ≥ 2, ∀ x : B, Subsingleton (π_ n B x)) :
    ∀ n ≥ 2, ∀ x : A, Subsingleton (π_ n A x) := by
  subst hAB
  exact hB

/-- Every homotopy group of a subsingleton topological space is a subsingleton. -/
private lemma subsingleton_pi_of_subsingleton {Y : Type} [TopologicalSpace Y]
    (hsub : Subsingleton Y) (n : ℕ) (y : Y) : Subsingleton (π_ n Y y) := by
  refine ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun f₁ f₂ => ?_⟩
  have hfeq : f₁ = f₂ := Subtype.ext (ContinuousMap.ext fun _ => @Subsingleton.elim Y hsub _ _)
  rw [hfeq]

/-- In a Hausdorff CW complex `C`, every subset `A` of the `0`-skeleton `skeleton C 0` is closed
in `X` (all `0`-cells are singletons and `skeleton C 0` contains no higher-dimensional cells). -/
private lemma isClosed_of_subset_skeleton_zero {X : Type} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] {A : Set X} (hA : A ⊆ (skeleton C 0 : Set X)) :
    IsClosed A := by
  refine (CWComplex.closed (skeleton C 0 : Set X) A hA).mpr fun n j => ?_
  cases n with
  | zero =>
    rw [closedCell_zero_eq_singleton]
    let p : X := map (C := (skeleton C 0 : Set X)) 0 j ![]
    change IsClosed (A ∩ {p})
    by_cases hp : p ∈ A
    · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hp)]
      exact isClosed_singleton
    · have hemp : A ∩ {p} = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hzA, rfl⟩
        exact hp hzA
      rw [hemp]
      exact isClosed_empty
  | succ m =>
    exfalso
    have h0_ball : (0 : Fin (m + 1) → ℝ) ∈ Metric.ball (0 : Fin (m + 1) → ℝ) 1 :=
      Metric.mem_ball_self zero_lt_one
    have hq_open : map (C := C) (m + 1) j.1 0 ∈ openCell (C := C) (m + 1) j.1 :=
      ⟨0, h0_ball, rfl⟩
    have hq_skel : map (C := C) (m + 1) j.1 0 ∈ (skeleton C 0 : Set X) :=
      Subcomplex.openCell_subset_of_mem (skeleton C 0) j.2 hq_open
    have hlt : (0 : ℕ∞) < (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    have hdisj : Disjoint (skeleton C 0 : Set X) (openCell (C := C) (m + 1) j.1) :=
      disjoint_skeleton_openCell hlt
    exact Set.disjoint_left.mp hdisj hq_skel hq_open

/-- Every connected subset of `skeleton C 0` in a Hausdorff CW complex is a subsingleton. -/
private lemma subsingleton_of_connected_subset_skeleton_zero {X : Type} [TopologicalSpace X]
    [T2Space X] {C : Set X} [CWComplex C] {S : Set X}
    (hS : S ⊆ (skeleton C 0 : Set X)) (hconn : IsConnected S) :
    Subsingleton S := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩
  by_contra hne
  have hx_cl : IsClosed ({x} : Set X) := isClosed_singleton
  have hdiff_cl : IsClosed (S \ {x}) :=
    isClosed_of_subset_skeleton_zero (Set.sdiff_subset.trans hS)
  have hsub_u : S ⊆ {x} ∪ (S \ {x}) :=
    fun z hz => (Classical.em (z = x)).elim Or.inl fun hzx => Or.inr ⟨hz, hzx⟩
  have hne1 : (S ∩ {x}).Nonempty := ⟨x, hx, rfl⟩
  have hne2 : (S ∩ (S \ {x})).Nonempty := ⟨y, hy, hy, Ne.symm hne⟩
  obtain ⟨_, -, hz_x, -, hz_nx⟩ :=
    isPreconnected_closed_iff.mp hconn.isPreconnected {x} (S \ {x}) hx_cl hdiff_cl hsub_u hne1 hne2
  exact hz_nx hz_x

/-- Cockcroft's 1954 Theorem: connected proper positive-dimensional subcomplexes of `2`-dimensional
aspherical CW complexes having at most one `2`-cell (`Subsingleton (CWComplex.cell C 2)`) are
aspherical. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    Subsingleton (cell C 2) →
    (skeleton C 2 : Set X) = C → (∀ n ≥ 2, ∀ x : C, Subsingleton (π_ n C x)) →
    ∀ E : Subcomplex C, (E : Set X) ≠ C → ¬ ((E : Set X) ⊆ (skeleton C 0 : Set X)) →
      IsConnected (E : Set X) →
      ∀ n ≥ 2, ∀ x : (E : Set X), Subsingleton (π_ n (E : Set X) x)

/-- Open core of the Whitehead Conjecture: connected proper positive-dimensional subcomplexes of
`2`-dimensional aspherical CW complexes having two or more `2`-cells
(`Nontrivial (cell C 2)`). -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    Nontrivial (cell C 2) →
    (skeleton C 2 : Set X) = C → (∀ n ≥ 2, ∀ x : C, Subsingleton (π_ n C x)) →
    ∀ E : Subcomplex C, (E : Set X) ≠ C → ¬ ((E : Set X) ⊆ (skeleton C 0 : Set X)) →
      IsConnected (E : Set X) →
      ∀ n ≥ 2, ∀ x : (E : Set X), Subsingleton (π_ n (E : Set X) x)

theorem main : H1 → H2 → type_of% @OMA.S_wp_whitehead_conjecture.main := by
  intro h1 h2 X _ _ C _ hskel2 hasph E hconn
  by_cases hEC : (E : Set X) = C
  · exact subsingleton_pi_of_set_eq hEC hasph
  · by_cases hskel0 : (E : Set X) ⊆ (skeleton C 0 : Set X)
    · have hsubE : Subsingleton (E : Set X) :=
        subsingleton_of_connected_subset_skeleton_zero hskel0 hconn
      exact fun n _ x => subsingleton_pi_of_subsingleton hsubE n x
    · by_cases hsub2 : Subsingleton (cell C 2)
      · exact h1 X C hsub2 hskel2 hasph E hEC hskel0 hconn
      · have hnt2 : Nontrivial (cell C 2) := by
          refine ⟨?_⟩
          by_contra hall
          exact hsub2 ⟨fun a b => by
            by_contra hab
            exact hall ⟨a, b, hab⟩⟩
        exact h2 X C hnt2 hskel2 hasph E hEC hskel0 hconn

end OMA.R_wp_whitehead_conjecture_R1
