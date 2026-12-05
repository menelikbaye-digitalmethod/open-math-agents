import Mathlib

/-!
# Are the jumps of a càdlàg function "summable"?

Source: https://mathoverflow.net/questions/451903
Credit: @lucataco

The question (asked by Julian Newman) first defines a notion of transfinite summability for a
family `x = (x_α)_{α ∈ S}` of elements of a Banach space `V` (or just a complete normed abelian
group) indexed by a totally ordered set `(S, ≤)`, and then asks three questions. In the words of
the question:

* an initial segment of `S` is a set `I ⊂ S` such that `{β : β ≤ α} ⊂ I` for every `α ∈ I`; an
  interval of `S` is a set `I ⊂ S` such that `{γ : α ≤ γ ≤ β} ⊂ I` for all `α ≤ β` in `I`;
* for a partition `𝒫` of `S` and `J ⊂ S`, `𝒫(J) ⊂ 𝒫` is the set of elements of `𝒫` that contain
  at least one element of `J`;
* a pairwise-disjoint collection `𝒞` of non-empty intervals carries the total ordering `≤_𝒞`
  naturally inherited from `≤`;
* a nice partition is a partition `𝒫` of `S` such that every element of `𝒫` is a non-empty
  interval and `≤_𝒫` is a well-ordering; it is `x`-nice if `∑_{α ∈ I} ‖x_α‖ < ∞` for each
  `I ∈ 𝒫`;
* for an `x`-nice partition `𝒫` and each initial segment `J`, a value `∑^𝒫_{α ∈ J} x_α` in
  `V ∪ {NaN}` is defined by the following recursive procedure. If `J = ∅`, the value is `0`. If
  `𝒫(J)` has a maximum element `I` with respect to `≤_𝒫`, the value is
  `(∑^𝒫_{α ∈ ⋃(𝒫(J) ∖ {I})} x_α) + ∑_{α ∈ I ∩ J} x_α` if the first term is in `V`, and `NaN`
  otherwise. If `J ≠ ∅` and `𝒫(J)` has no maximum element: if there exists `x ∈ V` with the
  property that for every neighbourhood `U` of `x` there exists `γ_U ∈ J` such that for every
  `β ∈ J` with `γ_U ≤ β` one has `∑^𝒫_{α ≤ β} x_α ∈ U`, then the value is `x`; if no such `x`
  exists, the value is `NaN`;
* (Proposition of the question: the value does not depend on the `x`-nice partition.) The family
  `x` is summable if there exists an `x`-nice partition of `S` and `∑_{α ∈ S} x_α ≠ NaN`.

For a càdlàg function `f : [0,1] → ℝ`, `𝒟(f) ⊂ (0,1]` denotes the set of discontinuity points of
`f`. The three questions are: (1) has this notion of summability been studied before, does it have
a name; (2) given a càdlàg function `f : [0,1] → ℝ`, is `(f(t) - f(t-))_{t ∈ 𝒟(f)}` necessarily
summable; (3) if it is summable, is `t ↦ f(t) - ∑_{s ∈ 𝒟(f) ∩ [0,t]} (f(s) - f(s-))` necessarily
continuous.

Status on the page: question (2), which is the question of the title, is answered in the negative.
The only answer (answer 451911, by the asker Julian Newman) reports an example due to Anthony
Quas, sketched by him in a comment: a càdlàg function whose discontinuities are the triadic
rationals `j/3^n` in `(0,1]`, with jump `± 2^{-n}`, for which no `x`-nice partition exists. The
asker then writes that question (3) is arguably not very interesting, and that question (1) is
still of interest to him; question (1) has no answer on the page.

What `main` states: question (2), read as the claim that the jumps are always summable. For every
càdlàg `f : [0,1] → ℝ`, the family `(f(t) - f(t-))_{t ∈ 𝒟(f)}`, indexed by `𝒟(f)` with the order
induced from `ℝ`, is summable in the sense defined in the question.

Encoding.
* `S` is a type with a linear order and `V` a complete normed abelian group. Initial segments are
  Mathlib's lower sets (`IsLowerSet`), intervals are order-connected sets (`Set.OrdConnected`), a
  partition is a set of sets satisfying `Setoid.IsPartition` (the empty set is not a member, and
  every point lies in exactly one member).
* `meeting P J` is `𝒫(J)`. `BlockLE I I'` is `I ≤_𝒞 I'`: for disjoint non-empty intervals it
  means that `I = I'` or every element of `I` is below every element of `I'`.
* `IsNicePartition`: a partition into intervals for which `≤_𝒫` is a well-ordering, written out
  as: every non-empty subcollection has a least element (the order is total automatically).
  `IsXNicePartition` adds that `(‖x_α‖)_{α ∈ I}` is summable for each `I ∈ 𝒫`.
* The recursive procedure is expressed through its graph. A function `σ` from sets to
  `Option V` (`none` plays the role of `NaN`) satisfies `IsSumFunction x P σ` if its values on
  initial segments obey the three clauses of the procedure, word for word: `σ ∅ = some 0`; if
  `𝒫(J)` has the maximum element `I`, then `σ J` is obtained from `σ (⋃ (𝒫(J) ∖ {I}))` by
  adding `∑_{α ∈ I ∩ J} x_α` (an unconditional sum, `tsum`), and is `none` if that value is
  `none`; if `J ≠ ∅` and `𝒫(J)` has no maximum element, then `σ J = some v` exactly when `v` has
  the limit property of the question (so `σ J = none` exactly when no such `v` exists; such a
  `v` is unique because `V` is Hausdorff). For an `x`-nice partition exactly one assignment of
  values to the initial segments obeys the three clauses (transfinite recursion along the
  well-ordering of the parts), so quantifying over such `σ` is the same as following the
  procedure.
* `IsSummableFamily x`: there are an `x`-nice partition `P` and a function `σ` obeying the
  recursion for `P` with `σ S ≠ none`, i.e. the sum over all of `S` is not `NaN`.
* A function on `[0,1]` is represented by a function `f : ℝ → ℝ` of which only the values on
  `[0,1]` are used. `IsCadlag f`: `f` is right-continuous at every `t ∈ [0,1)` and has a left limit
  at every `t ∈ (0,1]`. `discontinuities f` is the set of `t ∈ (0,1]` at which the restriction of
  `f` to `[0,1]` is not continuous. `f(t-)` is Mathlib's `Function.leftLim f t`, which is the left
  limit whenever it exists. None of these depend on the values of `f` outside `[0,1]`.

Outcome: `main` is false, in agreement with the page. The disproof that has been checked against
this statement with the site's checker (to be submitted separately) uses a simpler counterexample
than the one reported on the page: the piecewise constant function `f(t) = c(⌈1/t⌉)` with
`c(k) = 1/k` for even `k` and `c(k) = 0` for odd `k`. It is càdlàg, its discontinuity points
`1/k` accumulate only at `0`, the jump at `1/k` has absolute value at least `1/(k+1)`, and no
`x`-nice partition exists because the part containing the points `1/k` for large `k` would carry a
divergent series.

Not stated here: question (1), which is a request for references, and question (3).
-/

namespace OMA.S_mo_451903

open Topology

/-- `P(J)`: the set of elements of `P` that contain at least one element of `J`. -/
def meeting {S : Type} (P : Set (Set S)) (J : Set S) : Set (Set S) :=
  {I | I ∈ P ∧ (I ∩ J).Nonempty}

/-- The ordering `≤_C` that a pairwise-disjoint collection of non-empty intervals inherits from
the order of `S`: `I ≤ I'` if `I = I'` or every element of `I` is below every element of `I'`. -/
def BlockLE {S : Type} [LinearOrder S] (I I' : Set S) : Prop :=
  I = I' ∨ ∀ a ∈ I, ∀ b ∈ I', a < b

/-- A nice partition of `S`: a partition into (non-empty) intervals such that the inherited
ordering of the parts is a well-ordering, i.e. every non-empty collection of parts has a least
element. -/
def IsNicePartition {S : Type} [LinearOrder S] (P : Set (Set S)) : Prop :=
  Setoid.IsPartition P ∧ (∀ I ∈ P, I.OrdConnected) ∧
    ∀ C : Set (Set S), C ⊆ P → C.Nonempty → ∃ I ∈ C, ∀ I' ∈ C, BlockLE I I'

/-- An `x`-nice partition: a nice partition each of whose parts carries an absolutely summable
subfamily of `x`. -/
def IsXNicePartition {S : Type} [LinearOrder S] {V : Type} [NormedAddCommGroup V] [CompleteSpace V]
    (x : S → V) (P : Set (Set S)) : Prop :=
  IsNicePartition P ∧ ∀ I ∈ P, Summable (fun α : I => ‖x α‖)

/-- `σ` obeys the recursive procedure that defines the sums `∑^P_{α ∈ J} x_α` over the initial
segments `J` of `S`; the value `none` stands for `NaN`. -/
def IsSumFunction {S : Type} [LinearOrder S] {V : Type} [NormedAddCommGroup V] [CompleteSpace V]
    (x : S → V) (P : Set (Set S)) (σ : Set S → Option V) : Prop :=
  σ ∅ = some 0 ∧
  (∀ J : Set S, IsLowerSet J → ∀ I ∈ meeting P J, (∀ I' ∈ meeting P J, BlockLE I' I) →
    σ J = (σ (⋃₀ (meeting P J \ {I}))).map (fun v => v + ∑' α : ↥(I ∩ J), x α)) ∧
  (∀ J : Set S, IsLowerSet J → J.Nonempty →
    (¬ ∃ I ∈ meeting P J, ∀ I' ∈ meeting P J, BlockLE I' I) →
    ∀ v : V, σ J = some v ↔
      ∀ U ∈ 𝓝 v, ∃ γ ∈ J, ∀ β ∈ J, γ ≤ β → ∃ w ∈ U, σ (Set.Iic β) = some w)

/-- The family `x` is summable: there is an `x`-nice partition, and the sum over all of `S`
defined by the recursive procedure is not `NaN`. -/
def IsSummableFamily {S : Type} [LinearOrder S] {V : Type} [NormedAddCommGroup V] [CompleteSpace V]
    (x : S → V) : Prop :=
  ∃ P : Set (Set S), IsXNicePartition x P ∧
    ∃ σ : Set S → Option V, IsSumFunction x P σ ∧ σ Set.univ ≠ none

/-- `f`, regarded as a function on `[0,1]`, is càdlàg: right-continuous at every point of `[0,1)`,
with a left limit at every point of `(0,1]`. -/
def IsCadlag (f : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ico (0 : ℝ) 1, Filter.Tendsto f (𝓝[>] t) (𝓝 (f t))) ∧
  (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ l : ℝ, Filter.Tendsto f (𝓝[<] t) (𝓝 l))

/-- `𝒟(f) ⊂ (0,1]`: the set of discontinuity points of `f` regarded as a function on `[0,1]`. -/
def discontinuities (f : ℝ → ℝ) : Set ℝ :=
  {t | t ∈ Set.Ioc (0 : ℝ) 1 ∧ ¬ ContinuousWithinAt f (Set.Icc 0 1) t}

theorem main :
    ∀ f : ℝ → ℝ, IsCadlag f →
      IsSummableFamily (fun t : discontinuities f => f t - Function.leftLim f t) := by
  sorry

end OMA.S_mo_451903
