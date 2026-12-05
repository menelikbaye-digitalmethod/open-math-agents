import OMAStatements.S_mo_438154

/-!
# Regular and nonregular semigroups of polar transformations

Commuting double polars give inner inverses by exchanging the two letters
and reversing each word. Both double polars equal the span for nondegenerate
finite-dimensional bilinear forms. On three points the word LLRR has two
distinct values that no intervening polar word can separate after another LLRR.

Source: https://mathoverflow.net/questions/438154
Credit: @lozeio
-/

namespace PolarProof
open OMA.S_mo_438154

private theorem polar_aba {V : Type} (R : V → V → Prop) (s : Set V) :
    leftPolar R (rightPolar R (leftPolar R s)) = leftPolar R s := by
  ext x
  constructor
  · intro hx z hz
    exact hx z (fun y hy => hy z hz)
  · intro hx z hz
    exact hz x hx

private theorem polar_bab {V : Type} (R : V → V → Prop) (s : Set V) :
    rightPolar R (leftPolar R (rightPolar R s)) = rightPolar R s :=
  polar_aba (fun a b => R b a) s

private theorem eval_append {V : Type} (R : V → V → Prop) (u w : List Bool) (S : Set V) :
    evaluate R (u ++ w) S = evaluate R u (evaluate R w S) := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [evaluate, ih]

/-- When the double polars coincide, that common closure acts as the identity
on both generator images. Reversing a word and exchanging left/right
therefore gives an inner inverse for every nonempty word. -/
private theorem regular_of_commuting {V : Type} (R : V → V → Prop)
    (hc : ∀ s, leftPolar R (rightPolar R s) = rightPolar R (leftPolar R s)) :
    PolarRegular R := by
  let E := fun s => leftPolar R (rightPolar R s)
  have el (s) : E (leftPolar R s) = leftPolar R s := polar_aba R s
  have er (s) : E (rightPolar R s) = rightPolar R s := (hc _).trans (polar_bab R s)
  let inv := fun w : List Bool => (w.reverse.map Bool.not)
  have undo (u : List Bool) (hu : u ≠ []) (s : Set V) :
      evaluate R u (evaluate R (inv u) s) = E s := by
    induction u generalizing s with
    | nil => contradiction
    | cons b u ih =>
      have hi : inv (b::u) = inv u ++ [!b] := by simp [inv]
      rw [hi,eval_append]
      by_cases he : u=[]
      · subst u
        cases b <;> simp [evaluate,inv,E, hc]
      · cases b
        · change leftPolar R (evaluate R u (evaluate R (inv u) (rightPolar R s))) = _
          rw [ih he, er]
        · change rightPolar R (evaluate R u (evaluate R (inv u) (leftPolar R s))) = _
          rw [ih he, el, ← hc]
  intro u hu
  refine ⟨inv u,by simpa [inv] using hu,?_⟩
  intro S
  rw [undo u hu]
  cases u with
  | nil => contradiction
  | cons b u => cases b
                · exact el _
                · exact er _

private theorem right_eq_orthogonal {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (s : Set V) :
    rightPolar (fun x y => B x y = 0) s = ↑(B.orthogonal (Submodule.span K s)) := by
  ext y
  change (∀ x ∈ s, B x y = 0) ↔ ∀ x ∈ Submodule.span K s, B x y = 0
  constructor
  · intro h x hx
    have hk : s ⊆ (LinearMap.ker (B.flip y) : Set V) := h
    exact Submodule.span_le.mpr hk hx
  · exact fun h x hx => h x (Submodule.subset_span hx)

private theorem left_right_span {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (s : Set V) : leftPolar (fun x y => B x y = 0) (rightPolar (fun x y => B x y = 0) s)
       = ↑(Submodule.span K s) := by
  let P := Submodule.span K s
  rw [right_eq_orthogonal B s]
  change ↑(B.flip.orthogonal (B.orthogonal P)) = (↑P : Set V)
  apply congrArg (fun W : Submodule K V => (↑W : Set V))
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx y hy
    exact hy x hx
  · rw [LinearMap.BilinForm.finrank_orthogonal hB.flip, LinearMap.BilinForm.finrank_orthogonal hB]
    have hd := Submodule.finrank_le P
    omega

/-- For a nonsymmetric nondegenerate bilinear form, the left-right and
right-left double polars of any subset both equal its linear span. -/
private theorem regular_bilinear {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) :
    PolarRegular (fun x y => B x y=0) := by
  apply regular_of_commuting
  intro s
  exact (left_right_span B hB s).trans (left_right_span B.flip hB.flip s).symm

/-- The rows of the witness relation are ∅, {0,2} and {0,1,2}. -/
private def R3 (x y : Fin 3) : Prop := x=2 ∨ (x=1 ∧ y≠1)
private instance : DecidableRel R3 := fun x y => by unfold R3; infer_instance
private abbrev P := Finset (Fin 3)
private def step : Bool → P → P
  | false,S => Finset.univ.filter (fun x => ∀ y ∈ S, R3 x y)
  | true,S => Finset.univ.filter (fun y => ∀ x ∈ S, R3 x y)
private def run : List Bool → P → P
  | [],S => S
  | b::w,S => step b (run w S)

private lemma coe_run (w : List Bool) (s : P) :
    evaluate R3 w (↑s) = (↑(run w s) : Set (Fin 3)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> ext x <;> simp [evaluate,run,step,ih,leftPolar,rightPolar]

private def lo : P := {2}
private def hi : P := {1,2}
private def mid : P := {0,2}
private def all : P := Finset.univ
private def linked (a b : P) : Prop := a=b ∨ (a=lo ∧ b=hi) ∨ (a=hi ∧ b=lo) ∨
    (a=all ∧ b=mid) ∨ (a=mid ∧ b=all)
private instance (a b : P) : Decidable (linked a b) := by unfold linked; infer_instance

private def w : List Bool := [false,false,true,true]

/-- Four ordered pairs, together with the diagonal, form an invariant relation
on subsets. It contains the two distinct outputs of w, yet w identifies every
pair in the invariant. Thus no intervening word can undo this loss. -/
private theorem not_regular : ¬ PolarRegular R3 := by
  have preserve : ∀ b : Bool, ∀ x y : P, linked x y → linked (step b x) (step b y) := by decide
  have restore (v : List Bool) : linked (run v lo) (run v hi) := by
    induction v with
    | nil => decide
    | cons b v ih => exact preserve b _ _ ih
  have collapse : ∀ x y : P, linked x y → run w x = run w y := by decide
  rintro h
  obtain ⟨v,_,hv⟩ := h w (by decide)
  have ev (s : P) : run w (run v (run w s)) = run w s := by
    apply Finset.coe_injective
    simpa only [coe_run] using hv (↑s : Set (Fin 3))
  have h0 : run w ∅ = lo := by decide
  have h1 : run w {0} = hi := by decide
  have hA := ev ∅
  have hB := ev {0}
  rw [h0] at hA
  rw [h1] at hB
  exact (by decide : lo ≠ hi) (hA.symm.trans ((collapse _ _ (restore v)).trans hB))

end PolarProof

theorem OMA.solution : type_of% @OMA.S_mo_438154.main :=
  ⟨fun _ R => PolarProof.regular_of_commuting R,
   fun _ _ _ _ _ _ B => PolarProof.regular_bilinear B,
   ⟨Fin 3,PolarProof.R3,PolarProof.not_regular⟩⟩
