import OMAStatements.S_mo_515645
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum.Ineq

/-!
Giovanni Rossi (https://arxiv.org/abs/2611.34537, Section 5) describes the weighted quotient of adjacent
ordered-partition ranks by their ordered block sizes. We use a specific
linear correction of proportional splitting or merging on this quotient.

Send each row's mass to its neighbors in proportion to their capacities.
Scale the column loads by a common factor and cap each result at the
column capacity. Choose the factor so that the total mass is unchanged.
With the original edge masses as conductances, solve the linear equations
for this change in column loads while keeping the row sums fixed. Each hypothesis asks for nonnegative corrected edge
masses in one direction. The unknown is a potential on the receiving shapes.

For computation, represent a composition by its cuts between successive positions.
The shape weights are n! divided by the product of the block-size factorials.
A pair of shapes is adjacent when the finer cut set inserts one cut. With baseline
mass b(x,y), row mass w(x), load L(y), and capacity v(y), solve the scalar
equation sum_y min(v(y), μ L(y)) = sum_x w(x) by sorting the rational
breakpoints v(y)/L(y) of the positive-load columns. Then solve the grounded
weighted Laplacian system for the potential changing L(y) to min(v(y), μ L(y)).
The row potentials are the weighted means of the column potentials.

A directed rational residual check suffices for strict edge positivity.
For the error potential at an edge, cut the graph at a value between its
endpoint values. Every crossing error current has the same sign and their sum
equals the sum of the residuals on that side of the cut. Thus an approximate
corrected current exceeding half the ℓ1 residual has strictly positive exact
current. This tests the proposed fixed electrical correction independently of
whether another flow exists.

The exact tests cover all 496 adjacent rank pairs for n ≤ 32, including
15 pairs requiring a rational residual certificate. The other 481 pairs
use exact baseline comparisons with μ = 1 and q = 0, including both
directions at the tie (3,2). An independent Fraction-only check covers
all 66 adjacent pairs through n = 12. Only (10,7) requires a correction
there. Direct rational elimination gives μ = 28/25 and strictly positive
current on all 252 quotient edges. Floating-point
checks also cover all 561 pairs for n ≤ 34 and the near-tie pair (35,25).

For the upward baseline, set d = n - k and D(t) = ∑_i (2^(t_i) - 2)
on the finer shapes. The load-to-capacity ratio at t is
∑_i 1 / (D(t) + (2^(t_i) - 1)(2^(t_(i+1)) - 1) + 1).
In particular an overloaded shape satisfies
∑_i (2^(t_i) - 2 t_i) < 3 k - 2 n. For d ≥ 3 and k ≥ 2d - 4 the
maximum ratio is k/(2d) - (d-2)/(d(d+1)). A part of size at least
three bounds the ratio by k/(2d+2). Otherwise there are d-1 doubles.
The number of mixed adjacent pairs plus twice the number of double-double
pairs is at least 2d-4. The three reciprocal denominators are 1/(2d),
1/(2d+2), and 1/(2d+8), with twice the middle one at least their
outer sum. The maximum is attained when the doubles are isolated and
both endpoints are doubles.

The initial rule that redistributed clipped excess proportional to absolute
unused capacity failed at n = 28, k = 20. Its negative edge joins the coarser
cuts {1,2,3,12,13,...,27} to the finer cuts obtained by adding 8. Scaling
baseline loads before capping repairs this example.

The column walk sends t to a row s with probability b(s,t)/L(t), then
to a column j with probability b(s,j)/w(s). The lemmas at the end give
the Poisson equation for this walk and its finite Green expansion.
The forcing is constant on the uncapped shapes. A one-step contraction
with unit cost for each cut swap is too strong. For n = 28 and k = 20,
compare the finer shape (2,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,2,3)
with the shape obtained by swapping cut 25 for cut 1. The two transition
laws have overlap less than 0.140, whereas the forcing difference is
greater than 0.420. In particular, even optimal one-step transport
cannot bound the accumulated forcing by that unit swap cost.

Another sufficient matching rule uses the multiplicity profile λ of the
finer composition. Assign a charge u(λ,a) to each block of size a.
At the merge slot i, indexed from zero, use the weight
((k-i) u(λ,a) + (i+1) u(λ,b))/k for adjacent sizes a and b.
The fine load is the sum of the block charges. Summing over all labeled
splits of one coarse block gives a factor (k+1)/k by reversal of the
split. Thus both level constraints can be checked on multiplicity
profiles. In weighted mass terms this chooses the first block by its
charge and the second uniformly from the remaining blocks. The two
charge identities below justify the cancellation of positions.
Exact linear-program certificates pass all upward pairs through n = 64.
This restricted family fails downward at (46,33), (57,41) and (64,46).
Exact dual witnesses supported on profiles with at most one block of
size at least three certify 137 first-descending rank pairs through n = 240.

There is also an asymptotic obstruction to uniform partner choice.
Write d = n - k, and consider the fine profile with one block of size j,
d-j doubles, and k-d+j singletons. The capacity of the coarse profile
with one block of size j+2 bounds each of its size-2 and size-j charges
by k/((k+1) choose(j+2,2)). This uses the two ordered splits of the
exceptional block into sizes 2 and j. The fine profile therefore needs
singleton charge at least
L_j = (1 - (d-j+1) k/((k+1) choose(j+2,2))) / (k-d+j).
In the coarse profile with exception j, the splits 2 into (1,1)
and j into (1,j-1) already require load at least
(k+1)/k times (2(d-j+1)L_j + j L_(j-1)).
If d/k tends to ρ in (1/3,1) and j/k tends to x in (0,(3ρ-1)/2),
this lower bound tends to (2ρ-x)/(1-ρ+x), which is greater than one.
In particular this applies at descending rank pairs near the mode.
At (n,k,j) = (5000,3608,189) the same rational bound is already
381705465452161/378506241599200.

Even before this asymptotic obstruction, potentials depending only on a
block-size profile can miss the variation among its orderings. At n = 10
and k = 7, write x for the potential on the double-double profile minus
that on the single-triple profile. For proportional baseline correction,
isolated doubles at the two ends force 13/12 - x/16 ≤ 1 by their five
singleton-singleton merges and two mixed merges. A triple at an end forces
23/28 + (465/784) x ≤ 1 by its six singleton-singleton merges and one
mixed merge. These inequalities are incompatible.
-/

namespace OMA.R_mo_515645_R1

open Finset

/- The electrical correction with capped proportional loads from coarser to finer. -/
open scoped Classical in
def H1 : Prop :=
  ∀ (n k : ℕ), k < n →
    k.factorial * Nat.stirlingSecond n k ≤ (k + 1).factorial * Nat.stirlingSecond n (k + 1) →
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := a
  let v := b
  let E := joins
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin (k + 1) → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
    ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t)

/- The electrical correction with capped proportional loads from finer to coarser. -/
open scoped Classical in
def H2 : Prop :=
  ∀ (n k : ℕ), k < n →
    (k + 1).factorial * Nat.stirlingSecond n (k + 1) ≤ k.factorial * Nat.stirlingSecond n k →
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := b
  let v := a
  let E := fun t s => joins s t
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin k → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
    ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t)

end OMA.R_mo_515645_R1

open Finset

namespace OMA.R_mo_515645_R1

lemma fiber_count_comp_perm {D K : Type*} [Fintype D] [DecidableEq K]
    (f : D → K) (e : Equiv.Perm D) (j : K) :
    (univ.filter fun i => f (e i) = j).card = (univ.filter fun i => f i = j).card := by
  classical
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    simpa using hi
  · intro i hi i' hi' he
    exact e.injective he
  · intro i hi
    exact ⟨e.symm i, by simpa using hi, e.apply_symm_apply i⟩

lemma exists_perm_of_fiber_count_eq {D K : Type*} [Fintype D] [DecidableEq K]
    {f h : D → K}
    (hs : ∀ j, (univ.filter fun i => f i = j).card = (univ.filter fun i => h i = j).card) :
    ∃ e : Equiv.Perm D, ∀ i, f (e i) = h i := by
  classical
  let es (j : K) : {i // h i = j} ≃ {i // f i = j} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using (hs j).symm)
  refine ⟨(Equiv.sigmaFiberEquiv h).symm.trans
    ((Equiv.sigmaCongrRight es).trans (Equiv.sigmaFiberEquiv f)), ?_⟩
  intro i
  exact (es (h i) ⟨i, rfl⟩).2

lemma fiber_count_merge_congr {D K L : Type*} [Fintype D] [DecidableEq K] [DecidableEq L]
    {f h : D → K} (g : K → L)
    (hs : ∀ j, (univ.filter fun i => f i = j).card = (univ.filter fun i => h i = j).card)
    (j : L) :
    (univ.filter fun i => g (f i) = j).card = (univ.filter fun i => g (h i) = j).card := by
  obtain ⟨e, he⟩ := exists_perm_of_fiber_count_eq hs
  simpa only [Function.comp_apply, he] using (fiber_count_comp_perm (g ∘ f) e j).symm

lemma fiber_count_comp_eq_sum {D K L : Type*} [Fintype D] [Fintype K]
    [DecidableEq K] [DecidableEq L] (f : D → K) (g : K → L) (j : L) :
    (univ.filter fun i => g (f i) = j).card =
      ∑ k ∈ univ.filter (fun k => g k = j), (univ.filter fun i => f i = k).card := by
  classical
  have hmap (i : D) (hi : i ∈ univ.filter fun i => g (f i) = j) :
      f i ∈ univ.filter fun k => g k = j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun k hk => congrArg Finset.card ?_
  have hkg : g k = j := (Finset.mem_filter.mp hk).2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun hi => ⟨by rwa [hi], hi⟩⟩

lemma merge_preimage_count_eq {D K L : Type*}
    [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] [DecidableEq L]
    (g : K → L) (s : K → ℕ) {u v : D → L}
    (hs : ∀ j, (univ.filter fun i => u i = j).card = (univ.filter fun i => v i = j).card) :
    (univ.filter fun f : D → K =>
      (∀ j, (univ.filter fun i => f i = j).card = s j) ∧ g ∘ f = u).card =
    (univ.filter fun f : D → K =>
      (∀ j, (univ.filter fun i => f i = j).card = s j) ∧ g ∘ f = v).card := by
  classical
  obtain ⟨e, he⟩ := exists_perm_of_fiber_count_eq hs
  apply Finset.card_bij (fun f _ => f ∘ e)
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    refine ⟨fun j => (fiber_count_comp_perm f e j).trans (hf.1 j), ?_⟩
    funext i
    exact (congrFun hf.2 (e i)).trans (he i)
  · intro f hf f' hf' hff'
    funext i
    simpa only [Function.comp_apply,e.apply_symm_apply] using congrFun hff' (e.symm i)
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    refine ⟨f ∘ e.symm, ⟨fun j => (fiber_count_comp_perm f e.symm j).trans (hf.1 j), ?_⟩, ?_⟩
    · funext i
      have hu : u i = v (e.symm i) := by simpa only [e.apply_symm_apply] using he (e.symm i)
      exact (congrFun hf.2 (e.symm i)).trans hu.symm
    · funext i
      simp only [Function.comp_apply,e.symm_apply_apply]

open scoped Classical in
lemma regular_map_card_ratios {X Y : Type*} [DecidableEq Y]
    (U : Finset X) (V : Finset Y) (g : X → Y) (d : ℕ) (hd : 0 < d)
    (hmap : ∀ x ∈ U, g x ∈ V) (hreg : ∀ y ∈ V, (U.filter fun x => g x = y).card = d) :
    (∀ (A : Finset X) (B : Finset Y), A ⊆ U → B ⊆ V →
      (∀ x ∈ A, g x ∈ B) →
      (A.card : ℚ) / U.card ≤ (B.card : ℚ) / V.card) ∧
    (∀ (A : Finset Y) (B : Finset X), A ⊆ V → B ⊆ U →
      (∀ x ∈ U, g x ∈ A → x ∈ B) →
      (A.card : ℚ) / V.card ≤ (B.card : ℚ) / U.card) := by
  have hcard : U.card = d * V.card := le_antisymm
    (Finset.card_le_mul_card_image_of_maps_to hmap d fun y hy => (hreg y hy).le)
    (Finset.mul_card_image_le_card_of_maps_to hmap d fun y hy => (hreg y hy).ge)
  by_cases hV : 0 < V.card
  · have hVq : 0 < (V.card : ℚ) := by exact_mod_cast hV
    have hUq : 0 < (U.card : ℚ) := by
      rw [hcard, Nat.cast_mul]
      exact mul_pos (by exact_mod_cast hd) hVq
    constructor
    · intro A B hA hB hAB
      have hAB' : A.card ≤ d * B.card := Finset.card_le_mul_card_image_of_maps_to hAB d
        fun y hy => (Finset.card_le_card (Finset.filter_subset_filter _ hA)).trans
          (hreg y (hB hy)).le
      have hq : (A.card : ℚ) ≤ (d : ℚ) * B.card := by exact_mod_cast hAB'
      apply (div_le_div_iff₀ hUq hVq).mpr
      rw [hcard, Nat.cast_mul]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right hq hVq.le
    · intro A B hA hB hAB
      let C := U.filter fun x => g x ∈ A
      have hCA : ∀ x ∈ C, g x ∈ A := fun x hx => (Finset.mem_filter.mp hx).2
      have hCB : C ⊆ B := fun x hx =>
        hAB x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
      have hreg' : ∀ y ∈ A, d ≤ (C.filter fun x => g x = y).card := by
        intro y hy
        have hcf : (C.filter fun x => g x = y) = U.filter fun x => g x = y := by
          ext x
          simp only [C, Finset.mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hy⟩, h.2⟩⟩
        rw [hcf, hreg y (hA hy)]
      have hAB' : d * A.card ≤ B.card :=
        (Finset.mul_card_image_le_card_of_maps_to hCA d hreg').trans
          (Finset.card_le_card hCB)
      have hq : (d : ℚ) * A.card ≤ B.card := by exact_mod_cast hAB'
      apply (div_le_div_iff₀ hVq hUq).mpr
      rw [hcard, Nat.cast_mul]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right hq hVq.le
  · have hv : V.card = 0 := by omega
    have hu : U.card = 0 := by simp [hcard, hv]
    simp only [hv, hu, Nat.cast_zero, div_zero, le_refl, implies_true, and_self]

lemma surjective_of_positive_fiber_counts {D K : Type*} [Fintype D] [DecidableEq K]
    (f : D → K) (hf : ∀ j, 0 < (univ.filter fun i => f i = j).card) :
    Function.Surjective f := by
  intro j
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (hf j)
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

open scoped Classical in
lemma surjection_shape_transport {D K L : Type*}
    [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (g : K → L) (hg : Function.Surjective g) (s : K → ℕ) (t : L → ℕ)
    (hpush : ∀ j, ∑ k ∈ univ.filter (fun k => g k = j), s k = t j)
    (hs : ∃ f : {f : D → K // Function.Surjective f}, ∀ j,
      (univ.filter fun i => f.1 i = j).card = s j) :
    let X := {f : D → K // Function.Surjective f}
    let Y := {f : D → L // Function.Surjective f}
    let merge (f : X) : Y := ⟨g ∘ f.1, hg.comp f.2⟩
    let fine (f : X) : Prop := ∀ j, (univ.filter fun i => f.1 i = j).card = s j
    let coarse (f : Y) : Prop := ∀ j, (univ.filter fun i => f.1 i = j).card = t j
    (∀ (A : Finset X) (B : Finset Y), (∀ x ∈ A, merge x ∈ B) →
      ((A.filter fine).card : ℚ) / (univ.filter fine).card ≤
      ((B.filter coarse).card : ℚ) / (univ.filter coarse).card) ∧
    (∀ (A : Finset Y) (B : Finset X), (∀ y ∈ A, ∀ x, merge x = y → x ∈ B) →
      ((A.filter coarse).card : ℚ) / (univ.filter coarse).card ≤
      ((B.filter fine).card : ℚ) / (univ.filter fine).card) := by
  intro X Y merge fine coarse
  let U : Finset X := univ.filter fine
  let V : Finset Y := univ.filter coarse
  obtain ⟨f₀, hf₀⟩ := hs
  have hspos (j : K) : 0 < s j := by
    obtain ⟨i, hi⟩ := f₀.2 j
    rw [← hf₀ j]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have mapFine (f : X) (hf : fine f) : coarse (merge f) := by
    intro j
    change (univ.filter fun i => g (f.1 i) = j).card = t j
    rw [fiber_count_comp_eq_sum f.1 g j, ← hpush j]
    exact Finset.sum_congr rfl fun k _ => hf k
  have hmap (f : X) (hf : f ∈ U) : merge f ∈ V :=
    mem_filter.mpr ⟨mem_univ _, mapFine f (mem_filter.mp hf).2⟩
  let d := (U.filter fun f => merge f = merge f₀).card
  have hd : 0 < d := by
    exact Finset.card_pos.mpr ⟨f₀, mem_filter.mpr ⟨by simp [U, fine, hf₀], rfl⟩⟩
  have hraw (y : Y) : (U.filter fun f => merge f = y).card =
      (univ.filter fun f : D → K =>
        (∀ j, (univ.filter fun i => f i = j).card = s j) ∧ g ∘ f = y.1).card := by
    apply Finset.card_bij (fun f _ => f.1)
    · intro f hf
      simp only [U, fine, mem_filter, mem_univ, true_and] at hf ⊢
      exact ⟨hf.1, congrArg Subtype.val hf.2⟩
    · intro f _ f' _ hf
      exact Subtype.ext hf
    · intro f hf
      simp only [mem_filter, mem_univ, true_and] at hf
      have hfSurj := surjective_of_positive_fiber_counts f (fun j => (hf.1 j).symm ▸ hspos j)
      refine ⟨⟨f, hfSurj⟩, ?_, rfl⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hf.1⟩, Subtype.ext hf.2⟩
  have hreg (y : Y) (hy : y ∈ V) : (U.filter fun f => merge f = y).card = d := by
    rw [hraw y]
    dsimp only [d]
    rw [hraw]
    have hyc : coarse y := (mem_filter.mp hy).2
    have h0c : coarse (merge f₀) := mapFine f₀ hf₀
    exact merge_preimage_count_eq g s (fun j => (hyc j).trans (h0c j).symm)
  obtain ⟨hdown, hup⟩ := regular_map_card_ratios U V merge d hd hmap hreg
  constructor
  · intro A B hA
    apply hdown (A.filter fine) (B.filter coarse)
      (Finset.filter_subset_filter _ (subset_univ A))
      (Finset.filter_subset_filter _ (subset_univ B))
    intro x hx
    exact mem_filter.mpr ⟨hA x (mem_filter.mp hx).1, mapFine x (mem_filter.mp hx).2⟩
  · intro A B hA
    apply hup (A.filter coarse) (B.filter fine)
      (Finset.filter_subset_filter _ (subset_univ A))
      (Finset.filter_subset_filter _ (subset_univ B))
    intro x hx hxx
    exact mem_filter.mpr ⟨hA (merge x) (mem_filter.mp hxx).1 x rfl, (mem_filter.mp hx).2⟩

lemma duplicate_label_exists {k : ℕ} (a : Fin k) :
    ∃ g : Fin (k + 1) → Fin k, ∃ s : Fin k → Fin (k + 1), ∃ extra : Fin (k + 1),
      Monotone g ∧ (∀ i, g (s i) = i) ∧ g extra = a ∧
      (∀ i, i ≠ extra → s (g i) = i) ∧ ∀ i, s i ≠ extra := by
  let g (i : Fin (k + 1)) : Fin k :=
    ⟨if i.val ≤ a.val then i.val else i.val - 1, by split <;> omega⟩
  let s (i : Fin k) : Fin (k + 1) :=
    ⟨if i.val ≤ a.val then i.val else i.val + 1, by split <;> omega⟩
  let extra : Fin (k + 1) := ⟨a.val + 1, by omega⟩
  refine ⟨g, s, extra, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    change (if x.val ≤ a.val then x.val else x.val - 1) ≤
      (if y.val ≤ a.val then y.val else y.val - 1)
    change x.val ≤ y.val at h
    split <;> (try split) <;> omega
  · intro x
    apply Fin.ext
    change (if _ ≤ a.val then (s x).val else (s x).val - 1) = x.val
    dsimp only [s]
    split <;> (try split) <;> omega
  · apply Fin.ext
    change (if a.val + 1 ≤ a.val then a.val + 1 else a.val + 1 - 1) = a.val
    split <;> omega
  · intro x hx
    have hne : x.val ≠ a.val + 1 := fun hc => hx (Fin.ext hc)
    apply Fin.ext
    change (if _ ≤ a.val then (g x).val else (g x).val + 1) = x.val
    dsimp only [g]
    split <;> (try split) <;> omega
  · intro x hx
    have h := congrArg Fin.val hx
    change (if x.val ≤ a.val then x.val else x.val + 1) = a.val + 1 at h
    split at h <;> omega

lemma refine_word_succ {n k : ℕ} (hnk : k < n) (f : Fin n → Fin k)
    (hf : Function.Surjective f) :
    ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∃ e : Fin n → Fin (k + 1), Function.Surjective e ∧ g ∘ e = f := by
  classical
  have hninj : ¬Function.Injective f := by
    intro hi
    have := Fintype.card_le_of_injective f hi
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨x, y, hxy, hne⟩ : ∃ x y, f x = f y ∧ x ≠ y := by
    by_contra hc
    apply hninj
    intro x y h
    by_contra hne
    exact hc ⟨x, y, h, hne⟩
  obtain ⟨g, s, extra, hg, hgs, hge, hsg, hse⟩ := duplicate_label_exists (f x)
  let e (i : Fin n) : Fin (k + 1) := if i = x then extra else s (f i)
  refine ⟨g, hg, fun j => ⟨s j, hgs j⟩, e, ?_, ?_⟩
  · intro j
    by_cases hj : j = extra
    · exact ⟨x, by simp [e, hj]⟩
    · obtain ⟨i, hi⟩ := hf (g j)
      by_cases hix : i = x
      · refine ⟨y, ?_⟩
        have hy : f y = g j := hxy.symm.trans (hix ▸ hi)
        simp [e, hne.symm, hy, hsg j hj]
      · exact ⟨i, by simp [e, hix, hi, hsg j hj]⟩
  · funext i
    by_cases hi : i = x
    · simpa [e, hi] using hge
    · simp [e, hi, hgs]

open scoped Classical in
lemma shape_neighbors (n k : ℕ) (hk : k < n) :
    let C := {f : Fin n → Fin k // Function.Surjective f}
    let D := {f : Fin n → Fin (k + 1) // Function.Surjective f}
    let x (f : C) (i : Fin k) : Fin (n + 1) :=
      ⟨(univ.filter fun a => f.1 a = i).card, Nat.lt_succ_of_le (by
        simpa only [Fintype.card_fin] using
          Finset.card_le_univ (univ.filter fun a => f.1 a = i))⟩
    let y (f : D) (i : Fin (k + 1)) : Fin (n + 1) :=
      ⟨(univ.filter fun a => f.1 a = i).card, Nat.lt_succ_of_le (by
        simpa only [Fintype.card_fin] using
          Finset.card_le_univ (univ.filter fun a => f.1 a = i))⟩
    let a (s : Fin k → Fin (n + 1)) : ℚ := (univ.filter fun f => x f = s).card
    let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ := (univ.filter fun f => y f = t).card
    let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
      0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
        ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
    (∀ s, 0 < a s → 0 < ∑ t, @ite ℚ (joins s t) (Classical.propDecidable _) (b t) 0) ∧
    (0 < k → ∀ t, 0 < b t → 0 < ∑ s, @ite ℚ (joins s t) (Classical.propDecidable _) (a s) 0) := by
  intro C D x y a b joins
  have pa (c : C) : 0 < a (x c) := by
    change 0 < ((univ.filter fun f => x f = x c).card : ℚ)
    have h : 0 < (univ.filter fun f => x f = x c).card := card_pos.mpr ⟨c, by simp⟩
    exact_mod_cast h
  have pb (d : D) : 0 < b (y d) := by
    change 0 < ((univ.filter fun f => y f = y d).card : ℚ)
    have h : 0 < (univ.filter fun f => y f = y d).card := card_pos.mpr ⟨d, by simp⟩
    exact_mod_cast h
  have hjoin (c : C) (d : D) (g : Fin (k + 1) → Fin k)
      (hmon : Monotone g) (hgs : Function.Surjective g) (hg : g ∘ d.1 = c.1) :
      joins (x c) (y d) := by
    refine ⟨pa c, pb d, g, hmon, hgs, fun i => ?_⟩
    change (univ.filter fun j => c.1 j = i).card =
      ∑ j ∈ univ.filter (fun j => g j = i), (univ.filter fun m => d.1 m = j).card
    rw [← hg]
    exact fiber_count_comp_eq_sum d.1 g i
  constructor
  · intro s hpos
    change 0 < ((univ.filter fun f => x f = s).card : ℚ) at hpos
    have hpos' : 0 < (univ.filter fun f => x f = s).card := by exact_mod_cast hpos
    obtain ⟨c, hc⟩ := card_pos.mp hpos'
    have hc : x c = s := (mem_filter.mp hc).2
    obtain ⟨g, hmon, hgs, f, hfs, hf⟩ := refine_word_succ hk c.1 c.2
    let d : D := ⟨f, hfs⟩
    have he : joins s (y d) := hc ▸ hjoin c d g hmon hgs hf
    refine Finset.sum_pos' (fun t _ => ?_) ⟨y d, mem_univ _, ?_⟩
    · split
      · dsimp [b]
        exact Nat.cast_nonneg _
      · exact le_rfl
    · simpa only [if_pos he] using pb d
  · intro hk0 t hpos
    change 0 < ((univ.filter fun f => y f = t).card : ℚ) at hpos
    have hpos' : 0 < (univ.filter fun f => y f = t).card := by exact_mod_cast hpos
    obtain ⟨d, hd⟩ := card_pos.mp hpos'
    have hd : y d = t := (mem_filter.mp hd).2
    obtain ⟨g, sec, extra, hmon, hsec, -⟩ := duplicate_label_exists (⟨0, hk0⟩ : Fin k)
    have hgs : Function.Surjective g := fun i => ⟨sec i, hsec i⟩
    let c : C := ⟨g ∘ d.1, hgs.comp d.2⟩
    have he : joins (x c) t := hd ▸ hjoin c d g hmon hgs rfl
    refine Finset.sum_pos' (fun s _ => ?_) ⟨x c, mem_univ _, ?_⟩
    · split
      · dsimp [a]
        exact Nat.cast_nonneg _
      · exact le_rfl
    · simpa only [if_pos he] using pa c

end OMA.R_mo_515645_R1

open Finset
namespace OMA.R_mo_515645_R1

lemma exists_function_of_fiber_counts {D K : Type*}
    [Fintype D] [Fintype K] [DecidableEq K] (s : K → ℕ)
    (hs : ∑ j, s j = Fintype.card D) :
    ∃ f : D → K, ∀ j, (univ.filter fun i => f i = j).card = s j := by
  classical
  let e : D ≃ Σ j, Fin (s j) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hs])
  refine ⟨fun i => (e i).1, fun j => ?_⟩
  rw [← Fintype.card_fin (s j), ← Fintype.card_subtype]
  let fiber : {z : Σ j, Fin (s j) // z.1 = j} ≃ Fin (s j) :=
    { toFun := fun z => z.2 ▸ z.1.2
      invFun := fun a => ⟨⟨j, a⟩, rfl⟩
      left_inv := by rintro ⟨⟨i, a⟩, rfl⟩; rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_congr ((Equiv.subtypeEquiv e fun _ => Iff.rfl).trans fiber)

lemma fiber_word_card_mul_factorial {D K : Type*}
    [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] (f : D → K) :
    (univ.filter fun h : D → K =>
      ∀ j, (univ.filter fun i => h i = j).card = (univ.filter fun i => f i = j).card).card *
      (∏ j : K, ((univ.filter fun i => f i = j).card).factorial) =
    (Fintype.card D).factorial := by
  classical
  let W := {h : D → K // ∀ j,
    (univ.filter fun i => h i = j).card = (univ.filter fun i => f i = j).card}
  let P (h : W) := {e : Equiv.Perm D // f ∘ e = h.1}
  let w (e : Equiv.Perm D) : W := ⟨f ∘ e, fun j => fiber_count_comp_perm f e j⟩
  let total : Equiv.Perm D ≃ Σ h, P h :=
    { toFun := fun e => ⟨w e, ⟨e, rfl⟩⟩
      invFun := fun z => z.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨h, ⟨e, he⟩⟩
        have hh : w e = h := Subtype.ext he
        subst h
        rfl }
  have hc : Fintype.card (Equiv.Perm D) = ∑ h : W, Fintype.card (P h) := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr total
  let stable := {p : Equiv.Perm D // f ∘ p = f}
  let S (j : K) := {i // f i = j}
  let restrict (e : stable) (j : K) : Equiv.Perm (S j) :=
    { toFun := fun i => ⟨e.1 i.1, (congrFun e.2 i.1).trans i.2⟩
      invFun := fun i => ⟨e.1.symm i.1, by
        have hp := congrFun e.2 (e.1.symm i.1)
        simpa only [Function.comp_apply, e.1.apply_symm_apply, i.2] using hp.symm⟩
      left_inv := fun i => Subtype.ext (e.1.symm_apply_apply i.1)
      right_inv := fun i => Subtype.ext (e.1.apply_symm_apply i.1) }
  let glue (es : ∀ j, Equiv.Perm (S j)) : stable :=
    ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight es).trans (Equiv.sigmaFiberEquiv f)),
      funext fun i => (es (f i) ⟨i, rfl⟩).2⟩
  let stableEquiv : stable ≃ ∀ j, Equiv.Perm (S j) :=
    { toFun := restrict
      invFun := glue
      left_inv := by
        intro e
        apply Subtype.ext
        apply Equiv.ext
        intro i
        rfl
      right_inv := by
        intro es
        funext j
        apply Equiv.ext
        rintro ⟨i, hi⟩
        change f i = j at hi
        subst j
        rfl }
  have hsum (h : W) : Fintype.card (P h) =
      ∏ j : K, ((univ.filter fun i => f i = j).card).factorial := by
    obtain ⟨e, he⟩ := exists_perm_of_fiber_count_eq (fun j => (h.2 j).symm)
    let translate : P h ≃ stable :=
      { toFun := fun p => ⟨e.symm.trans p.1, funext fun i =>
          (congrFun p.2 (e.symm i)).trans
            (by simpa only [e.apply_symm_apply] using (he (e.symm i)).symm)⟩
        invFun := fun p => ⟨e.trans p.1, funext fun i => (congrFun p.2 (e i)).trans (he i)⟩
        left_inv := by intro p; apply Subtype.ext; ext i; simp
        right_inv := by intro p; apply Subtype.ext; ext i; simp }
    rw [Fintype.card_congr translate, Fintype.card_congr stableEquiv, Fintype.card_pi]
    simp only [Fintype.card_perm, S, Fintype.card_subtype]
  simp only [hsum, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    Fintype.card_perm, Fintype.card_subtype, W] at hc
  exact hc.symm

open scoped Classical in
lemma card_surjective_shape_mul_factorial (n k : ℕ) (s : Fin k → ℕ)
    (hs : ∀ j, 0 < s j) (hsum : ∑ j, s j = n) :
    (univ.filter fun f : {f : Fin n → Fin k // Function.Surjective f} =>
      ∀ j, (univ.filter fun i => f.1 i = j).card = s j).card *
      (∏ j, (s j).factorial) = n.factorial := by
  obtain ⟨f, hf⟩ := exists_function_of_fiber_counts (D := Fin n) s (by simpa using hsum)
  have heq : (univ.filter fun g : {g : Fin n → Fin k // Function.Surjective g} =>
      ∀ j, (univ.filter fun i => g.1 i = j).card = s j).card =
    (univ.filter fun g : Fin n → Fin k => ∀ j, (univ.filter fun i => g i = j).card = s j).card := by
    apply Finset.card_bij (fun g _ => g.1)
    · intro g hg
      simpa only [mem_filter, mem_univ, true_and] using (mem_filter.mp hg).2
    · intro g _ g' _ hgg'
      exact Subtype.ext hgg'
    · intro g hg
      have hg' := (mem_filter.mp hg).2
      let gs := surjective_of_positive_fiber_counts g fun j => (hg' j).symm ▸ hs j
      exact ⟨⟨g, gs⟩, mem_filter.mpr ⟨mem_univ _, hg'⟩, rfl⟩
  rw [heq]
  simpa only [hf, Fintype.card_fin] using fiber_word_card_mul_factorial f

open scoped Classical in
lemma bounded_shape_weight (n k : ℕ) (s : Fin k → Fin (n + 1)) :
    let X := {f : Fin n → Fin k // Function.Surjective f}
    let shape (f : X) (i : Fin k) : Fin (n + 1) :=
      ⟨(univ.filter fun a => f.1 a = i).card, Nat.lt_succ_of_le (by
        simpa only [Fintype.card_fin] using
          Finset.card_le_univ (univ.filter fun a => f.1 a = i))⟩
    (univ.filter fun f => shape f = s).card =
      if (∀ j, 0 < (s j).val) ∧ ∑ j, (s j).val = n then
        n.factorial / (∏ j, (s j).val.factorial) else 0 := by
  intro X shape
  have ht (f : X) : shape f = s ↔ ∀ j, (univ.filter fun i => f.1 i = j).card = (s j).val :=
    ⟨fun h j => congrArg (fun x : Fin k → Fin (n + 1) => (x j).val) h,
      fun h => funext fun j => Fin.ext (h j)⟩
  split
  · rename_i hs
    have hp' (U : Finset (Fin k)) : 0 < ∏ j ∈ U, (s j).val.factorial := by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert j U hj ih =>
        rw [Finset.prod_insert hj]
        exact Nat.mul_pos (Nat.factorial_pos _) ih
    have hp : 0 < ∏ j, (s j).val.factorial := hp' univ
    have hc := card_surjective_shape_mul_factorial n k (fun j => (s j).val) hs.1 hs.2
    simp only [← ht] at hc
    rw [← hc, Nat.mul_div_cancel _ hp]
  · rename_i hs
    by_contra h
    have hn : 0 < (univ.filter fun f => shape f = s).card := by omega
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hn
    have hf := (ht f).mp (mem_filter.mp hf).2
    apply hs
    constructor
    · intro j
      obtain ⟨i, hi⟩ := f.2 j
      rw [← hf j]
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    · have hc := (Finset.card_eq_sum_card_fiberwise
        (s := (univ : Finset (Fin n))) (f := f.1) (t := (univ : Finset (Fin k)))
        fun i _ => mem_univ (f.1 i))
      simpa only [hf, Finset.card_univ, Fintype.card_fin] using hc.symm

end OMA.R_mo_515645_R1

namespace OMA.R_mo_515645_R1.PartitionTransport

open Finset

open scoped Classical in
lemma weighted_hall {X Y S T : Type*} [Fintype Y] [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T]
    (shapeX : X → S) (shapeY : Y → T) [Fintype X]
    (rel : X → Y → Prop) (f : S → T → ℚ)
    (nonneg : ∀ i j, 0 ≤ f i j)
    (rows : ∀ i, ∑ j : T, f i j = ((univ.filter fun x => shapeX x = i).card : ℚ))
    (cols : ∀ j, ∑ i : S, f i j ≤ ((univ.filter fun y => shapeY y = j).card : ℚ))
    (regular : ∀ (i : S) (j : T), 0 < f i j → ∀ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y, rel x y → y ∈ B) →
      ((A.filter fun x => shapeX x = i).card : ℚ) /
          ((univ.filter fun x => shapeX x = i).card : ℚ) ≤
      ((B.filter fun y => shapeY y = j).card : ℚ) /
          ((univ.filter fun y => shapeY y = j).card : ℚ)) :
    ∃ e : X ↪ Y, ∀ x, rel x (e x) := by
  let neighbors (x : X) := univ.filter (rel x)
  have hall : ∀ A : Finset X, A.card ≤ (A.biUnion neighbors).card := by
    intro A
    let B := A.biUnion neighbors
    let a (i : S) : ℚ := (A.filter fun x => shapeX x = i).card
    let b (j : T) : ℚ := (B.filter fun y => shapeY y = j).card
    let w (i : S) : ℚ := (univ.filter fun x => shapeX x = i).card
    let v (j : T) : ℚ := (univ.filter fun y => shapeY y = j).card
    have aw i : a i ≤ w i := by
      dsimp only [a, w]
      exact_mod_cast card_le_card (filter_subset_filter (fun x => shapeX x = i) (subset_univ A))
    have bv j : b j ≤ v j := by
      dsimp only [b, v]
      exact_mod_cast card_le_card (filter_subset_filter (fun y => shapeY y = j) (subset_univ B))
    have anz i : 0 ≤ a i := by dsimp [a]; positivity
    have bnz j : 0 ≤ b j := by dsimp [b]; positivity
    have vv j : 0 ≤ v j := by dsimp [v]; positivity
    have hca : (A.card : ℚ) = ∑ i : S, a i := by
      dsimp only [a]
      rw [← Nat.cast_sum]
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise
        (s := A) (f := shapeX) (t := univ) fun x _ => mem_univ (shapeX x))
    have hcb : (B.card : ℚ) = ∑ j : T, b j := by
      dsimp only [b]
      rw [← Nat.cast_sum]
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise
        (s := B) (f := shapeY) (t := univ) fun y _ => mem_univ (shapeY y))
    have hratio i j : f i j * (a i / w i) ≤ f i j * (b j / v j) := by
      rcases (nonneg i j).eq_or_lt with hz | hp
      · rw [← hz]; simp
      · apply mul_le_mul_of_nonneg_left _ (nonneg i j)
        exact regular i j hp A B fun x hx y hy =>
          mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
    have hleft i : ∑ j : T, f i j * (a i / w i) = a i := by
      rw [← sum_mul, rows i]
      change w i * (a i / w i) = a i
      by_cases he : w i = 0
      · have ha : a i = 0 := le_antisymm (he ▸ aw i) (anz i)
        simp [he, ha]
      · field_simp
    have hright j : ∑ i : S, f i j * (b j / v j) ≤ b j := by
      rw [← sum_mul]
      by_cases he : v j = 0
      · simp [he, bnz j]
      · calc
          _ ≤ v j * (b j / v j) :=
            mul_le_mul_of_nonneg_right (cols j) (div_nonneg (bnz j) (vv j))
          _ = b j := by field_simp
    have hc : (A.card : ℚ) ≤ B.card := calc
      (A.card : ℚ) = ∑ i : S, a i := hca
      _ = ∑ i : S, ∑ j : T, f i j * (a i / w i) :=
        sum_congr rfl fun i _ => (hleft i).symm
      _ ≤ ∑ i : S, ∑ j : T, f i j * (b j / v j) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hratio i j
      _ = ∑ j : T, ∑ i : S, f i j * (b j / v j) := sum_comm
      _ ≤ ∑ j : T, b j := sum_le_sum fun j _ => hright j
      _ = B.card := hcb.symm
    exact_mod_cast hc
  obtain ⟨e, he, hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' neighbors).mp hall
  exact ⟨⟨e, he⟩, fun x => (mem_filter.mp (hm x)).2⟩

open scoped Classical in
lemma electrical_flow {S T : Type*} [Fintype S] [Fintype T]
    (w : S → ℚ) (v : T → ℚ) (edge : S → T → Prop)
    (hw : ∀ s, 0 ≤ w s) (hv : ∀ t, 0 ≤ v t) :
    let b (s : S) (t : T) :=
      if edge s t then w s * v t / (∑ u : T, if edge s u then v u else 0) else 0
    let load (t : T) := ∑ s : S, b s t
    let rowMean (q : T → ℚ) (s : S) := (∑ t : T, b s t * q t) / w s
    (∀ s, 0 < w s → 0 < ∑ t : T, if edge s t then v t else 0) →
    (∃ μ : ℚ, 1 ≤ μ ∧ ∃ q : T → ℚ, (∀ s t, edge s t → q t ≤ 1 + rowMean q s) ∧
      (∀ t, ∑ s : S, b s t * (1 + rowMean q s - q t) = min (v t) (μ * load t))) →
    ∃ f : S → T → ℚ, (∀ s t, 0 ≤ f s t) ∧
      (∀ s t, 0 < f s t → edge s t) ∧
      (∀ s, ∑ t : T, f s t = w s) ∧ (∀ t, ∑ s : S, f s t ≤ v t) := by
  intro b load rowMean hneighbor
  rintro ⟨μ, _, q, hq, hcols⟩
  have bn s t : 0 ≤ b s t := by
    dsimp [b]
    split
    · apply div_nonneg (mul_nonneg (hw s) (hv t))
      apply sum_nonneg
      intro u _
      split <;> simp [hv]
    · simp
  have brow s : ∑ t : T, b s t = w s := by
    by_cases h : w s = 0
    · simp [b, h]
    have hd := hneighbor s (lt_of_le_of_ne (hw s) (Ne.symm h))
    let denom := ∑ t : T, if edge s t then v t else 0
    calc
      ∑ t : T, b s t = ∑ t : T, (w s / denom) * (if edge s t then v t else 0) := by
        apply sum_congr rfl
        intro t _
        by_cases he : edge s t
        · simp [b, he, denom, div_mul_eq_mul_div]
        · simp [b, he]
      _ = w s := by
        rw [← mul_sum]
        change w s / denom * denom = w s
        exact div_mul_cancel₀ _ hd.ne'
  let f s t := b s t * (1 + rowMean q s - q t)
  have f0 s t (h : ¬edge s t) : f s t = 0 := by simp [f, b, h]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro s t
    by_cases h : edge s t
    · exact mul_nonneg (bn s t) (sub_nonneg.mpr (hq s t h))
    · simp [f0 s t h]
  · intro s t h
    by_contra hn
    simp [f0 s t hn] at h
  · intro s
    by_cases h : w s = 0
    · simp [f, b, h]
    have hm : w s * rowMean q s = ∑ t : T, b s t * q t := by
      dsimp [rowMean]
      field_simp
    calc
      ∑ t : T, f s t = (∑ t : T, b s t) * (1 + rowMean q s) -
          ∑ t : T, b s t * q t := by
        simp [f, mul_sub, sum_sub_distrib, sum_mul]
      _ = w s := by rw [brow]; rw [mul_add, mul_one, hm]; ring
  · intro t
    change ∑ s : S, b s t * (1 + rowMean q s - q t) ≤ v t
    rw [hcols]
    exact min_le_left _ _

end OMA.R_mo_515645_R1.PartitionTransport

namespace OMA.R_mo_515645_R1.PartitionRank

open scoped Classical in
lemma cardinal_surjections_step (n k : ℕ) :
    Fintype.card {f : Fin (n + 1) → Fin (k + 1) // Function.Surjective f} =
      (k + 1) * (Fintype.card {f : Fin n → Fin (k + 1) // Function.Surjective f} +
        Fintype.card {f : Fin n → Fin k // Function.Surjective f}) := by
  let W := {f : Fin (n + 1) → Fin (k + 1) // Function.Surjective f}
  let Old := {f : Fin n → Fin (k + 1) // Function.Surjective f}
  let New := {f : Fin n → Fin k // Function.Surjective f}
  let lastVal (f : W) := f.1 (Fin.last n)
  have piece (j : Fin (k + 1)) :
      Fintype.card {f : W // lastVal f = j} = Fintype.card Old + Fintype.card New := by
    let put (i : Fin k) : Fin (k + 1) := (finSuccAboveEquiv j i).1
    have put_ne i : put i ≠ j := (finSuccAboveEquiv j i).2
    have put_inj : Function.Injective put := fun _ _ h =>
      (finSuccAboveEquiv j).injective (Subtype.ext h)
    let step : Old ⊕ New → {f : W // lastVal f = j} :=
      fun f => match f with
      | .inl a =>
          ⟨⟨Fin.snoc a.1 j, fun t => by
            obtain ⟨i, hi⟩ := a.2 t
            exact ⟨i.castSucc, by simpa only [Fin.snoc_castSucc] using hi⟩⟩,
           by simpa only [lastVal] using
             (Fin.snoc_last (n := n) (α := fun _ => Fin (k + 1)) j a.1)⟩
      | .inr a =>
          ⟨⟨Fin.snoc (put ∘ a.1) j, fun t => by
            by_cases ht : t = j
            · exact ⟨Fin.last n, by simpa only [Fin.snoc_last] using ht.symm⟩
            · let u := (finSuccAboveEquiv j).symm ⟨t, ht⟩
              obtain ⟨i, hi⟩ := a.2 u
              refine ⟨i.castSucc, ?_⟩
              rw [Fin.snoc_castSucc, Function.comp_apply, hi]
              exact congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨t, ht⟩)⟩,
           by simpa only [lastVal] using
             (Fin.snoc_last (n := n) (α := fun _ => Fin (k + 1)) j (put ∘ a.1))⟩
    have step_inj : Function.Injective step := by
      intro a b h
      have eval (i : Fin n) : (step a).1.1 i.castSucc = (step b).1.1 i.castSucc :=
        congrArg (fun f : {f : W // lastVal f = j} => f.1.1 i.castSucc) h
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          have hab : a = b := Subtype.ext (funext fun i => by simpa [step] using eval i)
          exact congrArg Sum.inl hab
        | inr b =>
          obtain ⟨i, hi⟩ := a.2 j
          have he : a.1 i = put (b.1 i) := by simpa [step] using eval i
          exact ((put_ne _) (he ▸ hi)).elim
      | inr a =>
        cases b with
        | inl b =>
          obtain ⟨i, hi⟩ := b.2 j
          have he : put (a.1 i) = b.1 i := by simpa [step] using eval i
          exact ((put_ne _) (he.trans hi)).elim
        | inr b =>
          have hab : a = b := Subtype.ext (funext fun i => put_inj (by simpa [step] using eval i))
          exact congrArg Sum.inr hab
    have step_surj : Function.Surjective step := by
      intro f
      let a (i : Fin n) := f.1.1 i.castSucc
      have last_eq : f.1.1 (Fin.last n) = j := f.2
      have snoc_eq : Fin.snoc a j = f.1.1 := calc
        Fin.snoc a j = Fin.snoc a (f.1.1 (Fin.last n)) :=
          congrArg (fun t : Fin (k + 1) => Fin.snoc (α := fun _ => Fin (k + 1)) a t) last_eq.symm
        _ = f.1.1 := Fin.snoc_init_self f.1.1
      by_cases h : Function.Surjective a
      · exact ⟨Sum.inl ⟨a, h⟩, Subtype.ext (Subtype.ext snoc_eq)⟩
      · have hits (t : Fin (k + 1)) (ht : t ≠ j) : ∃ i, a i = t := by
          obtain ⟨i, hi⟩ := f.1.2 t
          have hilast : i ≠ Fin.last n := fun hlast => ht (hi.symm.trans (hlast ▸ last_eq))
          obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq.mpr hilast
          exact ⟨u, hi⟩
        have avoids (i : Fin n) : a i ≠ j := by
          intro he
          apply h
          intro t
          by_cases ht : t = j
          · exact ⟨i, he.trans ht.symm⟩
          · exact hits t ht
        let a' (i : Fin n) := (finSuccAboveEquiv j).symm ⟨a i, avoids i⟩
        have ha' : Function.Surjective a' := by
          intro t
          obtain ⟨i, hi⟩ := hits (put t) (put_ne t)
          refine ⟨i, (finSuccAboveEquiv j).injective ?_⟩
          rw [Equiv.apply_symm_apply]
          exact Subtype.ext hi
        have back : put ∘ a' = a := by
          funext i
          exact congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨a i, avoids i⟩)
        refine ⟨Sum.inr ⟨a', ha'⟩, Subtype.ext (Subtype.ext ?_)⟩
        change Fin.snoc (put ∘ a') j = f.1.1
        rwa [back]
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.ofBijective step ⟨step_inj, step_surj⟩).symm
  change Fintype.card W = _
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv lastVal), Fintype.card_sigma]
  simp only [piece, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

open scoped Classical in
lemma cardinal_surjections (n k : ℕ) :
    Fintype.card {f : Fin n → Fin k // Function.Surjective f} =
      k.factorial * Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have h : Unique {f : Fin 0 → Fin 0 // Function.Surjective f} :=
        ⟨⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩⟩,
          fun f => Subtype.ext (funext fun i => Fin.elim0 i)⟩
      let _ := h
      simp
    | succ k =>
      have h : IsEmpty {f : Fin 0 → Fin (k + 1) // Function.Surjective f} :=
        ⟨fun f => (f.2 0).elim fun i _ => Fin.elim0 i⟩
      let _ := h
      simp [Nat.stirlingSecond_zero_succ]
  | succ n ih =>
    cases k with
    | zero =>
      have h : IsEmpty {f : Fin (n + 1) → Fin 0 // Function.Surjective f} :=
        ⟨fun f => Fin.elim0 (f.1 0)⟩
      let _ := h
      simp [Nat.stirlingSecond_succ_zero]
    | succ k =>
      rw [cardinal_surjections_step, ih, ih, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      ring

end OMA.R_mo_515645_R1.PartitionRank

namespace OMA.R_mo_515645_R1.SpernerRank

theorem scaled_stirling_succ (n k : ℕ) :
    (k + 1).factorial * Nat.stirlingSecond (n + 1) (k + 1) =
      (k + 1) * ((k + 1).factorial * Nat.stirlingSecond n (k + 1) +
        k.factorial * Nat.stirlingSecond n k) := by
  rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
  simp only [Nat.mul_add]
  ac_rfl

/-- A cross-product form of log-concavity for the ordered Stirling numbers. -/
theorem ordered_stirling_cross (n i j : ℕ) (hij : i ≤ j) :
    (i.factorial * Nat.stirlingSecond n i) *
        ((j + 1).factorial * Nat.stirlingSecond n (j + 1)) ≤
      ((i + 1).factorial * Nat.stirlingSecond n (i + 1)) *
        (j.factorial * Nat.stirlingSecond n j) := by
  induction n generalizing i j with
  | zero =>
      simp [Nat.stirlingSecond_zero_succ]
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hij
      · exact Nat.le_of_eq (Nat.mul_comm _ _)
      cases i with
      | zero =>
          simp [Nat.stirlingSecond_succ_zero]
      | succ i =>
          cases j with
          | zero => omega
          | succ j =>
              let f (k : ℕ) := k.factorial * Nat.stirlingSecond n k
              have h₁ : f (i+1) * f (j+2) ≤ f (i+2) * f (j+1) :=
                ih (i+1) (j+1) (by omega)
              have h₂ : f (i+1) * f (j+1) ≤ f (i+2) * f j :=
                ih (i+1) j (by omega)
              have h₃ : f i * f (j+2) ≤ f (i+1) * f (j+1) :=
                ih i (j+1) (by omega)
              have h₄ : f i * f (j+1) ≤ f (i+1) * f j :=
                ih i j (by omega)
              have hsum :
                  (f (i+1) + f i) * (f (j+2) + f (j+1)) ≤
                    (f (i+2) + f (i+1)) * (f (j+1) + f j) := by
                simp only [Nat.add_mul, Nat.mul_add]
                omega
              have hscale : (i+1) * (j+2) ≤ (i+2) * (j+1) := by
                calc
                  (i+1) * (j+2) = (i+1)*(j+1) + (i+1)  := by
                    change (i+1)*((j+1)+1) = _
                    rw [Nat.mul_add, Nat.mul_one]
                  _ ≤ (i+1)*(j+1) + (j+1) := Nat.add_le_add_left (by omega) _
                  _ = (i+2) * (j+1) := by
                    change _ = ((i+1)+1)*(j+1)
                    exact ((Nat.add_mul (i+1) 1 (j+1)).trans (by rw [Nat.one_mul])).symm
              simp only [scaled_stirling_succ]
              calc
                _ = ((i+1)*(j+2)) * ((f (i+1)+f i)*(f (j+2)+f (j+1))) := by unfold f; ac_rfl
                _ ≤ ((i+2)*(j+1)) * ((f (i+2)+f (i+1))*(f (j+1)+f j)) :=
                  Nat.mul_le_mul hscale hsum
                _ = _ := by unfold f; ac_rfl

/-- The number k! S(n,k) of ordered k-block partitions is unimodal in k. -/
theorem exists_ordered_stirling_mode (n : ℕ) (hn : 0 < n) :
    ∃ p ∈ Finset.Icc 1 n,
      (∀ i : ℕ, 1 ≤ i → i < p →
        i.factorial * Nat.stirlingSecond n i ≤
          (i + 1).factorial * Nat.stirlingSecond n (i + 1)) ∧
      (∀ i : ℕ, p ≤ i → i < n →
        (i + 1).factorial * Nat.stirlingSecond n (i + 1) ≤
          i.factorial * Nat.stirlingSecond n i) := by
  let f (k : ℕ) := k.factorial * Nat.stirlingSecond n k
  have hnonempty : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨Nat.le_refl _, hn⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 n) f hnonempty
  refine ⟨p, hp, ?_⟩
  change (∀ i : ℕ, 1 ≤ i → i < p → f i ≤ f (i + 1)) ∧
    (∀ i : ℕ, p ≤ i → i < n → f (i + 1) ≤ f i)
  obtain ⟨hp1, hpn⟩ := Finset.mem_Icc.mp hp
  have hcross (i j : ℕ) (hij : i ≤ j) : f i * f (j+1) ≤ f (i+1) * f j :=
    ordered_stirling_cross n i j hij
  by_cases hp₀ : f p = 0
  · constructor
    · intro i hi hip
      have hi_max : f i ≤ f p := hmax i (Finset.mem_Icc.mpr ⟨hi, by omega⟩)
      rw [hp₀] at hi_max
      exact Nat.le_trans hi_max (Nat.zero_le _)
    · intro i hip hin
      have hi_max : f (i+1) ≤ f p := hmax (i+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hp₀] at hi_max
      exact Nat.le_trans hi_max (Nat.zero_le _)
  have hp_pos : 0 < f p := Nat.pos_of_ne_zero hp₀
  constructor
  · intro i hi hip
    apply Nat.le_of_not_gt
    intro hdec
    have hp_prev : p - 1 + 1 = p := by omega
    have hc := hcross i (p-1) (by omega)
    rw [hp_prev] at hc
    have hlt := Nat.mul_lt_mul_of_pos_right hdec hp_pos
    have hle := Nat.mul_le_mul_left (f (i+1))
      (hmax (p-1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    exact (Nat.lt_irrefl _) (Nat.lt_of_lt_of_le hlt (Nat.le_trans hc hle))
  · intro i hip hin
    apply Nat.le_of_not_gt
    intro hinc
    have hc := hcross p i hip
    have hlt := Nat.mul_lt_mul_of_pos_left hinc hp_pos
    have hle := Nat.mul_le_mul_right (f i)
      (hmax (p+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    exact (Nat.lt_irrefl _) (Nat.lt_of_lt_of_le hlt (Nat.le_trans hc hle))

end OMA.R_mo_515645_R1.SpernerRank

namespace OMA.R_mo_515645_R1.PartitionAssembly

/-- Advance the bottom level by one. The only comparisons needed to preserve
cardinality are those between vertices in strictly different levels. -/
theorem pushLowest {α : Type*} [DecidableEq α]
    (rank : α → ℕ) (R : α → α → Prop)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {l top : ℕ} (hlt : l < top)
    (step : {x // rank x = l} ↪ {x // rank x = l + 1})
    (hstep : ∀ x, R (step x).val x.val)
    (A : Finset α)
    (hbound : ∀ x ∈ A, l ≤ rank x ∧ rank x ≤ top)
    (hanti : ∀ x ∈ A, ∀ y ∈ A, rank y < rank x → ¬ R x y) :
    ∃ B : Finset α, B.card = A.card ∧
      (∀ x ∈ B, l + 1 ≤ rank x ∧ rank x ≤ top) ∧
      (∀ x ∈ B, ∀ y ∈ B, rank y < rank x → ¬ R x y) := by
  let f (x : α) : α :=
    if hx : rank x = l then (step ⟨x, hx⟩).val else x
  have hinj : Set.InjOn f ↑A := by
    intro x hx y hy hxy
    change x ∈ A at hx
    change y ∈ A at hy
    by_cases hxl : rank x = l <;> by_cases hyl : rank y = l
    · have hs : step ⟨x, hxl⟩ = step ⟨y, hyl⟩ :=
        Subtype.ext (by simpa [f, hxl, hyl] using hxy)
      exact congrArg Subtype.val (step.injective hs)
    · have hs : (step ⟨x, hxl⟩).val = y := by simpa [f, hxl, hyl] using hxy
      have hr : rank y = l + 1 := hs ▸ (step ⟨x, hxl⟩).property
      have hrel : R y x := hs ▸ hstep ⟨x, hxl⟩
      exact (hanti y hy x hx (by omega) hrel).elim
    · have hs : (step ⟨y, hyl⟩).val = x := by simpa [f, hxl, hyl] using hxy.symm
      have hr : rank x = l + 1 := hs ▸ (step ⟨y, hyl⟩).property
      have hrel : R x y := hs ▸ hstep ⟨y, hyl⟩
      exact (hanti x hx y hy (by omega) hrel).elim
    · simpa [f, hxl, hyl] using hxy
  refine ⟨A.image f, Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    by_cases hul : rank u = l
    · simpa [f, hul, (step ⟨u, hul⟩).property] using
        (show l + 1 ≤ l + 1 ∧ l + 1 ≤ top from ⟨le_rfl, by omega⟩)
    · have h := hbound u hu
      simpa [f, hul] using
        (show l + 1 ≤ rank u ∧ rank u ≤ top from ⟨by omega, h.2⟩)
  · intro x hx y hy hlt hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    by_cases hul : rank u = l
    · have hrank : rank (f u) = l + 1 := by
        simpa [f, hul] using (step ⟨u, hul⟩).property
      have hother : l + 1 ≤ rank (f v) := by
        by_cases hvl : rank v = l
        · simp [f, hvl, (step ⟨v, hvl⟩).property]
        · have hvbound := (hbound v hv).1
          simpa [f, hvl] using (show l + 1 ≤ rank v by omega)
      omega
    · have hfu : f u = u := by simp [f, hul]
      rw [hfu] at hlt hxy
      by_cases hvl : rank v = l
      · have hfv : f v = (step ⟨v, hvl⟩).val := by simp [f, hvl]
        have hrv : rank (f v) = l + 1 := hfv.symm ▸ (step ⟨v, hvl⟩).property
        have hrel : R (f v) v := hfv.symm ▸ hstep ⟨v, hvl⟩
        exact hanti u hu v hv (by omega) (htrans hxy hrel)
      · have hfv : f v = v := by simp [f, hvl]
        rw [hfv] at hlt hxy
        exact hanti u hu v hv hlt hxy

theorem pushBelow {α : Type*} [DecidableEq α]
    (rank : α → ℕ) (R : α → α → Prop)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {r top : ℕ} (hrt : r ≤ top)
    (step : ∀ l < r, {x // rank x = l} ↪ {x // rank x = l + 1})
    (hstep : ∀ l hl x, R (step l hl x).val x.val)
    (A : Finset α)
    (hbound : ∀ x ∈ A, rank x ≤ top)
    (hanti : ∀ x ∈ A, ∀ y ∈ A, rank y < rank x → ¬ R x y) :
    ∃ B : Finset α, B.card = A.card ∧
      (∀ x ∈ B, r ≤ rank x ∧ rank x ≤ top) ∧
      (∀ x ∈ B, ∀ y ∈ B, rank y < rank x → ¬ R x y) := by
  suffices h : ∀ k ≤ r, ∃ B : Finset α, B.card = A.card ∧
      (∀ x ∈ B, k ≤ rank x ∧ rank x ≤ top) ∧
      (∀ x ∈ B, ∀ y ∈ B, rank y < rank x → ¬ R x y) from h r le_rfl
  intro k
  induction k with
  | zero =>
      exact fun _ => ⟨A, rfl, fun x hx => ⟨Nat.zero_le _, hbound x hx⟩, hanti⟩
  | succ k ih =>
      intro hk
      obtain ⟨B, hcard, hbnd, hbanti⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
      have hkr : k < r := by omega
      obtain ⟨C, hccard, hcbnd, hcanti⟩ :=
        pushLowest rank R (fun h₁ h₂ => htrans h₁ h₂)
          (show k < top by omega) (step k hkr) (hstep k hkr) B hbnd hbanti
      exact ⟨C, hccard.trans hcard, hcbnd, hcanti⟩

/-- Push the lower ranks upwards and measure the upper ranks in reverse to
apply the same argument again. -/
theorem assembleAtRank {α : Type*} [DecidableEq α]
    (rank : α → ℕ) (R : α → α → Prop)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {r top : ℕ} (hrt : r ≤ top) (htop : ∀ x, rank x ≤ top)
    (up : ∀ l < r, {x // rank x = l} ↪ {x // rank x = l + 1})
    (hup : ∀ l hl x, R (up l hl x).val x.val)
    (down : ∀ l, r ≤ l → l < top → {x // rank x = l + 1} ↪ {x // rank x = l})
    (hdown : ∀ l hrl hlt x, R x.val (down l hrl hlt x).val)
    (A : Finset α)
    (hanti : ∀ x ∈ A, ∀ y ∈ A, rank y < rank x → ¬ R x y) :
    ∃ B : Finset α, B.card = A.card ∧ ∀ x ∈ B, rank x = r := by
  obtain ⟨B, hcard, hlevels, hBanti⟩ :=
    pushBelow rank R (fun h₁ h₂ => htrans h₁ h₂) hrt up hup A (fun x _ => htop x) hanti
  let revRank (x : α) := top - rank x
  let revR (x y : α) := R y x
  have hrevR : ∀ {x y z}, revR x y → revR y z → revR x z := by
    intro x y z hxy hyz
    exact htrans hyz hxy
  have hrevbound (x : α) (hx : x ∈ B) : revRank x ≤ top - r := by
    dsimp [revRank]
    have hx' := (hlevels x hx).1
    omega
  have hrevAnti : ∀ x ∈ B, ∀ y ∈ B, revRank y < revRank x → ¬ revR x y := by
    intro x hx y hy hxy
    change top - rank y < top - rank x at hxy
    exact hBanti y hy x hx (by omega)
  let revUp (l : ℕ) (hl : l < top - r) :
      {x // revRank x = l} ↪ {x // revRank x = l + 1} := by
    have hl' : r ≤ top - (l + 1) := by omega
    have ht' : top - (l + 1) < top := by omega
    let fromRev (x : {x // revRank x = l}) :
        {x // rank x = top - (l + 1) + 1} := ⟨x.val, by
          have hx := x.property
          change top - rank x.val = l at hx
          have hb := htop x.val
          omega⟩
    let toRev (x : {x // rank x = top - (l + 1)}) :
        {x // revRank x = l + 1} := ⟨x.val, by
          have hx := x.property
          change top - rank x.val = l + 1
          omega⟩
    refine ⟨fun x => toRev (down _ hl' ht' (fromRev x)), ?_⟩
    intro x y hxy
    have hval := congrArg Subtype.val hxy
    have hys : down _ hl' ht' (fromRev x) = down _ hl' ht' (fromRev y) := Subtype.ext hval
    have hfrom : fromRev x = fromRev y := (down _ hl' ht').injective hys
    exact Subtype.ext (congrArg (fun z => z.val) hfrom)
  have hrevUp : ∀ l hl x, revR (revUp l hl x).val x.val := by
    intro l hl x
    have hx : top - rank x.val = l := x.property
    have hb := htop x.val
    exact hdown (top - (l + 1)) (by omega) (by omega) ⟨x.val, by omega⟩
  obtain ⟨C, hCcard, hClevels, _⟩ :=
    pushBelow revRank revR (fun h₁ h₂ => hrevR h₁ h₂) (r := top - r)
      (top := top - r) le_rfl revUp hrevUp B hrevbound hrevAnti
  refine ⟨C, hCcard.trans hcard, ?_⟩
  intro x hx
  obtain ⟨hle, hge⟩ := hClevels x hx
  dsimp [revRank] at hle hge
  have hb := htop x
  omega

end OMA.R_mo_515645_R1.PartitionAssembly

namespace OMA.R_mo_515645_R1

open Finset
open OMA.R_mo_515645_R1.PartitionTransport OMA.R_mo_515645_R1.PartitionRank


open scoped Classical in
set_option maxHeartbeats 2000000 in
lemma word_match_up (h : H1) (n k : ℕ) (hk : k < n)
    (hsize : k.factorial * Nat.stirlingSecond n k ≤ (k + 1).factorial * Nat.stirlingSecond n (k + 1)) :
  (∃ f : {u : Fin n → Fin k // Function.Surjective u} ↪
      {u : Fin n → Fin (k + 1) // Function.Surjective u},
    ∀ u, ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, g ((f u).1 i) = u.1 i) := by
  let C := {f : Fin n → Fin k // Function.Surjective f}
  let D := {f : Fin n → Fin (k + 1) // Function.Surjective f}
  let x (f : C) (i : Fin k) : Fin (n + 1) :=
    ⟨(univ.filter fun a => f.1 a = i).card, Nat.lt_succ_of_le (by
      simpa only [Fintype.card_fin] using
        Finset.card_le_univ (univ.filter fun a => f.1 a = i))⟩
  let y (f : D) (i : Fin (k + 1)) : Fin (n + 1) :=
    ⟨(univ.filter fun a => f.1 a = i).card, Nat.lt_succ_of_le (by
      simpa only [Fintype.card_fin] using
        Finset.card_le_univ (univ.filter fun a => f.1 a = i))⟩
  let a (s : Fin k → Fin (n + 1)) : ℚ := (univ.filter fun f => x f = s).card
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ := (univ.filter fun f => y f = t).card
  let aFormula (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let bFormula (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joinFormula (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < aFormula s ∧ 0 < bFormula t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := aFormula
  let v := bFormula
  let E := joinFormula
  have hn := (shape_neighbors n k hk).1
  have hq := h n k hk hsize
  have ha : aFormula = a := by
    funext s
    dsimp only [aFormula, a]
    exact congrArg (fun z : ℕ => (z : ℚ)) (bounded_shape_weight n k s).symm
  have hb : bFormula = b := by
    funext t
    dsimp only [bFormula, b]
    exact congrArg (fun z : ℕ => (z : ℚ)) (bounded_shape_weight n (k + 1) t).symm
  have hneighbor : ∀ s, 0 < w s →
      0 < ∑ t, @ite ℚ (E s t) (Classical.propDecidable _) (v t) 0 := by
    simpa only [w, v, E, joinFormula, ha, hb] using hn
  have hw : ∀ s, 0 ≤ w s := fun s => Nat.cast_nonneg _
  have hv : ∀ t, 0 ≤ v t := fun t => Nat.cast_nonneg _
  have recipe := electrical_flow w v E hw hv
  have result := (recipe hneighbor) hq
  obtain ⟨f, f0, fedge, frow, fcol⟩ := result
  have frow' s : ∑ t, f s t = ((univ.filter fun u => x u = s).card : ℚ) := by
    simpa only [w, ha, hb, a, b] using frow s
  have fcol' t : ∑ s, f s t ≤ ((univ.filter fun u => y u = t).card : ℚ) := by
    simpa only [v, ha, hb, a, b] using fcol t
  apply weighted_hall x y (fun u v => ∃ g : Fin (k + 1) → Fin k,
    Monotone g ∧ Function.Surjective g ∧ ∀ i, g (v.1 i) = u.1 i)
    f f0 frow' fcol'
  intro s t hp A B hAB
  obtain ⟨has, hbt, g, hmono, hs, hpush⟩ := fedge s t hp
  have hx (u : C) : x u = s ↔ ∀ i, (univ.filter fun j => u.1 j = i).card = (s i).val :=
    ⟨fun h i => congrArg (fun f => (f i).val) h, fun h => funext fun i => Fin.ext (h i)⟩
  have hy (v : D) : y v = t ↔ ∀ i, (univ.filter fun j => v.1 j = i).card = (t i).val :=
    ⟨fun h i => congrArg (fun f => (f i).val) h, fun h => funext fun i => Fin.ext (h i)⟩
  rw [hb] at hbt
  have hb' : 0 < (univ.filter fun f => y f = t).card := by
    change 0 < ((univ.filter fun f => y f = t).card : ℚ) at hbt
    exact_mod_cast hbt
  obtain ⟨z, hz⟩ := card_pos.mp hb'
  have hz := (mem_filter.mp hz).2
  have bound := (surjection_shape_transport g hs (fun i => (t i).val)
    (fun i => (s i).val) (fun i => (hpush i).symm) ⟨z, (hy z).mp hz⟩).2 A B
  have hbound := bound (fun u hu v hmerge =>
    hAB u hu v ⟨g, hmono, hs, fun i => congrFun (congrArg Subtype.val hmerge) i⟩)
  convert hbound using 3 <;>
    apply congrArg Finset.card <;>
    ext z <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx, hy]

open scoped Classical in
set_option maxHeartbeats 2000000 in
lemma word_match_down (h : H2) (n k : ℕ) (hk : k < n)
    (hsize : (k + 1).factorial * Nat.stirlingSecond n (k + 1) ≤ k.factorial * Nat.stirlingSecond n k) :
  (∃ f : {u : Fin n → Fin (k + 1) // Function.Surjective u} ↪
      {u : Fin n → Fin k // Function.Surjective u},
    ∀ u, ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, g (u.1 i) = (f u).1 i) := by
  let C := {f : Fin n → Fin k // Function.Surjective f}
  let D := {f : Fin n → Fin (k + 1) // Function.Surjective f}
  let x (f : C) (i : Fin k) : Fin (n + 1) :=
    ⟨(univ.filter fun a => f.1 a = i).card, Nat.lt_succ_of_le (by
      simpa only [Fintype.card_fin] using
        Finset.card_le_univ (univ.filter fun a => f.1 a = i))⟩
  let y (f : D) (i : Fin (k + 1)) : Fin (n + 1) :=
    ⟨(univ.filter fun a => f.1 a = i).card, Nat.lt_succ_of_le (by
      simpa only [Fintype.card_fin] using
        Finset.card_le_univ (univ.filter fun a => f.1 a = i))⟩
  let a (s : Fin k → Fin (n + 1)) : ℚ := (univ.filter fun f => x f = s).card
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ := (univ.filter fun f => y f = t).card
  let aFormula (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let bFormula (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joinFormula (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < aFormula s ∧ 0 < bFormula t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := bFormula
  let v := aFormula
  let E := fun t s => joinFormula s t
  have hkpos : 0 < k := by
    by_contra hn
    have hz : k = 0 := by omega
    subst k
    cases n with
    | zero => omega
    | succ n => simp [Nat.stirlingSecond_one_right, Nat.stirlingSecond_succ_zero] at hsize
  have hn := (shape_neighbors n k hk).2 hkpos
  have hq := h n k hk hsize
  have ha : aFormula = a := by
    funext s
    dsimp only [aFormula, a]
    exact congrArg (fun z : ℕ => (z : ℚ)) (bounded_shape_weight n k s).symm
  have hb : bFormula = b := by
    funext t
    dsimp only [bFormula, b]
    exact congrArg (fun z : ℕ => (z : ℚ)) (bounded_shape_weight n (k + 1) t).symm
  have hneighbor : ∀ s, 0 < w s →
      0 < ∑ t, @ite ℚ (E s t) (Classical.propDecidable _) (v t) 0 := by
    simpa only [w, v, E, joinFormula, ha, hb] using hn
  have hw : ∀ s, 0 ≤ w s := fun s => Nat.cast_nonneg _
  have hv : ∀ t, 0 ≤ v t := fun t => Nat.cast_nonneg _
  have recipe := electrical_flow w v E hw hv
  have result := (recipe hneighbor) hq
  obtain ⟨f, f0, fedge, frow, fcol⟩ := result
  have frow' s : ∑ t, f s t = ((univ.filter fun u => y u = s).card : ℚ) := by
    simpa only [w, ha, hb, a, b] using frow s
  have fcol' t : ∑ s, f s t ≤ ((univ.filter fun u => x u = t).card : ℚ) := by
    simpa only [v, ha, hb, a, b] using fcol t
  apply weighted_hall y x (fun u v => ∃ g : Fin (k + 1) → Fin k,
    Monotone g ∧ Function.Surjective g ∧ ∀ i, g (u.1 i) = v.1 i)
    f f0 frow' fcol'
  intro t s hp A B hAB
  obtain ⟨has, hbt, g, hmono, hs, hpush⟩ := fedge t s hp
  have hx (u : C) : x u = s ↔ ∀ i, (univ.filter fun j => u.1 j = i).card = (s i).val :=
    ⟨fun h i => congrArg (fun f => (f i).val) h, fun h => funext fun i => Fin.ext (h i)⟩
  have hy (v : D) : y v = t ↔ ∀ i, (univ.filter fun j => v.1 j = i).card = (t i).val :=
    ⟨fun h i => congrArg (fun f => (f i).val) h, fun h => funext fun i => Fin.ext (h i)⟩
  rw [hb] at hbt
  have hb' : 0 < (univ.filter fun f => y f = t).card := by
    change 0 < ((univ.filter fun f => y f = t).card : ℚ) at hbt
    exact_mod_cast hbt
  obtain ⟨z, hz⟩ := card_pos.mp hb'
  have hz := (mem_filter.mp hz).2
  have bound := (surjection_shape_transport g hs (fun i => (t i).val)
    (fun i => (s i).val) (fun i => (hpush i).symm) ⟨z, (hy z).mp hz⟩).1 A B
  have hbound := bound
    (fun u hu => hAB u hu ⟨g ∘ u.1, hs.comp u.2⟩ ⟨g, hmono, hs, fun _ => rfl⟩)
  convert hbound using 3 <;>
    apply congrArg Finset.card <;>
    ext z <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx, hy]

end OMA.R_mo_515645_R1

namespace OMA.R_mo_515645_R1

open Finset OMA.S_mo_515645

lemma refines_trans {n : ℕ} {x y z : OrderedPartition n}
    (hxy : Refines x y) (hyz : Refines y z) : Refines x z := by
  obtain ⟨g, hg, hgs, h₁⟩ := hxy
  obtain ⟨f, hf, hfs, h₂⟩ := hyz
  exact ⟨f ∘ g, hf.comp hg, hfs.comp hgs, fun i => by
    rw [Function.comp_apply, h₁ i, h₂ i]⟩

open scoped Classical in
lemma word_level_equiv {n k : ℕ} (hk : k ≤ n) :
    ∃ e : {f : Fin n → Fin k // Function.Surjective f} ≃
        {x : OrderedPartition n // x.1.val = k},
      ∀ f, (e f).1 = ⟨⟨k, Nat.lt_succ_of_le hk⟩, f⟩ := by
  let put (f : {f : Fin n → Fin k // Function.Surjective f}) :
      {x : OrderedPartition n // x.1.val = k} := ⟨⟨⟨k, by omega⟩, f⟩, rfl⟩
  have inj : Function.Injective put := by
    intro f g h
    have heq := (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2
    exact eq_of_heq heq
  have surj : Function.Surjective put := by
    rintro ⟨⟨i, f⟩, hi⟩
    have he : i = (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) := Fin.ext hi
    subst i
    exact ⟨f, rfl⟩
  exact ⟨Equiv.ofBijective put ⟨inj, surj⟩, fun _ => rfl⟩

open scoped Classical in
lemma ranked_match_up (h : H1) {n k : ℕ} (hk : k < n)
    (hsize : k.factorial * Nat.stirlingSecond n k ≤ (k + 1).factorial * Nat.stirlingSecond n (k + 1)) :
    ∃ e : {x : OrderedPartition n // x.1.val = k} ↪
          {x : OrderedPartition n // x.1.val = k + 1},
      ∀ x, Refines (e x).val x.val := by
  obtain ⟨eC, hC⟩ := word_level_equiv (Nat.le_of_lt hk)
  obtain ⟨eD, hD⟩ := word_level_equiv (Nat.succ_le_of_lt hk)
  obtain ⟨f, hf⟩ := word_match_up h n k hk hsize
  refine ⟨(eC.symm.toEmbedding.trans f).trans eD.toEmbedding, ?_⟩
  intro x
  change Refines (eD (f (eC.symm x))).val x.val
  rw [← eC.apply_symm_apply x, hC, hD]
  simpa only [Refines, Equiv.symm_apply_apply] using hf (eC.symm x)

open scoped Classical in
lemma ranked_match_down (h : H2) {n k : ℕ} (hk : k < n)
    (hsize : (k + 1).factorial * Nat.stirlingSecond n (k + 1) ≤ k.factorial * Nat.stirlingSecond n k) :
    ∃ e : {x : OrderedPartition n // x.1.val = k + 1} ↪
          {x : OrderedPartition n // x.1.val = k},
      ∀ x, Refines x.val (e x).val := by
  obtain ⟨eC, hC⟩ := word_level_equiv (Nat.le_of_lt hk)
  obtain ⟨eD, hD⟩ := word_level_equiv (Nat.succ_le_of_lt hk)
  obtain ⟨f, hf⟩ := word_match_down h n k hk hsize
  refine ⟨(eD.symm.toEmbedding.trans f).trans eC.toEmbedding, ?_⟩
  intro x
  change Refines x.val (eC (f (eD.symm x))).val
  rw [← eD.apply_symm_apply x, hD, hC]
  simpa only [Refines, Equiv.symm_apply_apply] using hf (eD.symm x)

open scoped Classical in
theorem main : H1 → H2 → type_of% @OMA.S_mo_515645.main := by
  intro h1 h2 n hn A hA
  let rank (x : OrderedPartition n) := x.1.val
  let count (k : ℕ) := k.factorial * Nat.stirlingSecond n k
  obtain ⟨r, hr, hinc, hdec⟩ := OMA.R_mo_515645_R1.SpernerRank.exists_ordered_stirling_mode n hn
  obtain ⟨hrpos, hrle⟩ := mem_Icc.mp hr
  have hinc' (k : ℕ) (hk : k < r) : count k ≤ count (k + 1) := by
    by_cases hk₀ : k = 0
    · subst k
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      simp [count, Nat.stirlingSecond_succ_zero]
    · exact hinc k (Nat.pos_of_ne_zero hk₀) hk
  have hup (k : ℕ) (hk : k < r) :
      ∃ e : {x // rank x = k} ↪ {x // rank x = k + 1},
        ∀ x, Refines (e x).val x.val :=
    ranked_match_up h1 (hk.trans_le hrle) (hinc' k hk)
  have hdown (k : ℕ) (hkr : r ≤ k) (hk : k < n) :
      ∃ e : {x // rank x = k + 1} ↪ {x // rank x = k},
        ∀ x, Refines x.val (e x).val :=
    ranked_match_down h2 hk (hdec k hkr hk)
  obtain ⟨B, hBA, hBr⟩ := OMA.R_mo_515645_R1.PartitionAssembly.assembleAtRank rank Refines
    (fun hxy hyz => refines_trans hxy hyz) hrle
    (fun x => Nat.le_of_lt_succ x.1.isLt)
    (fun k hk => (hup k hk).choose) (fun k hk => (hup k hk).choose_spec)
    (fun k hrk hkn => (hdown k hrk hkn).choose) (fun k hrk hkn => (hdown k hrk hkn).choose_spec)
    A (fun x hx y hy hxy => hA x hx y hy (fun h => by subst y; exact (lt_irrefl _ hxy)))
  obtain ⟨e, _⟩ := word_level_equiv hrle
  have hcard : (univ.filter fun x => rank x = r).card = count r := by
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, OMA.R_mo_515645_R1.PartitionRank.cardinal_surjections]
  refine ⟨r, hrpos, hrle, ?_⟩
  change A.card ≤ count r
  rw [← hBA, ← hcard]
  exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, hBr x hx⟩

end OMA.R_mo_515645_R1

namespace OMA.R_mo_515645_R1.SpernerPotential

open Finset

/-- On a positive-load column, the electrical column equation is the
Poisson equation for the column-to-row-to-column transition matrix. -/
lemma column_balance_iff_poisson {S T : Type*} [Fintype S] [Fintype T]
    (w : S → ℚ) (b : S → T → ℚ) (q : T → ℚ) (t : T) (target : ℚ)
    (hL : (∑ s, b s t) ≠ 0) :
    (∑ s : S, b s t * (1 + (∑ j : T, b s j * q j) / w s - q t)) = target ↔
      q t - ∑ j : T, ((∑ s : S, (b s t * b s j) / w s) / (∑ s : S, b s t)) * q j =
        1 - target / (∑ s : S, b s t) := by
  let L := ∑ s : S, b s t
  let E := ∑ s : S, b s t * ((∑ j : T, b s j * q j) / w s)
  change (∑ s : S, b s t * (1 + (∑ j : T, b s j * q j) / w s - q t)) = target ↔
      q t - ∑ j : T, ((∑ s : S, (b s t * b s j) / w s) / L) * q j =
        1 - target / L
  have hn : L ≠ 0 := hL
  have hcol :
      (∑ s : S, b s t * (1 + (∑ j : T, b s j * q j) / w s - q t)) =
        L + E - L * q t := by
    simp only [mul_sub, mul_add, mul_one, sum_sub_distrib, sum_add_distrib]
    rw [← sum_mul]
  have htransition :
      (∑ j : T, ((∑ s : S, (b s t * b s j) / w s) / L) * q j) = E / L := by
    calc
      _ = (∑ j : T, (∑ s : S, (b s t * b s j) / w s) * q j) / L := by
        rw [div_eq_mul_inv, sum_mul]
        apply sum_congr rfl
        intro j _
        ring
      _ = E / L := by
        apply congrArg (fun z : ℚ => z / L)
        simp only [sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro s _
        simp only [div_eq_mul_inv]
        rw [mul_left_comm (b s t), sum_mul]
        apply sum_congr rfl
        intro j _
        ring
  rw [hcol, htransition]
  constructor
  · intro h
    apply mul_right_cancel₀ hn
    calc
      (q t - E / L) * L = q t * L - E := by rw [sub_mul, div_mul_cancel₀ _ hn]
      _ = L - target := by rw [← h]; ring
      _ = (1 - target / L) * L := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hn]
  · intro h
    have hh := congrArg (fun z : ℚ => z * L) h
    change (q t - E / L) * L = (1 - target / L) * L at hh
    simp only [sub_mul, one_mul, div_mul_cancel₀ _ hn] at hh
    calc
      L + E - L * q t = L - (q t * L - E) := by ring
      _ = L - (L - target) := congrArg (fun z : ℚ => L - z) hh
      _ = target := by ring

/-- Exact finite Green-series expansion. A bound on the remaining iterated
Markov term turns this identity into an edge-strain estimate. -/
lemma green_prefix {T : Type*}
    (P : (T → ℚ) → (T → ℚ)) (Padd : ∀ f g, P (f + g) = P f + P g)
    (q drift : T → ℚ) (h : q = drift + P q) (N : ℕ) (t : T) :
    q t = (∑ j ∈ range N, ((P^[j]) drift) t) + ((P^[N]) q) t := by
  have hadd : ∀ n : ℕ, ∀ f g : T → ℚ, (P^[n]) (f + g) = (P^[n]) f + (P^[n]) g := by
    intro n
    induction n with
    | zero => intro f g; rfl
    | succ n ih =>
      intro f g
      simp only [Function.iterate_succ_apply', ih, Padd]
  induction N with
  | zero => simp
  | succ n ih =>
    have hq : ((P^[n]) q) t = ((P^[n]) drift) t + ((P^[n+1]) q) t := by
      calc
        _ = ((P^[n]) (drift + P q)) t := congrFun (congrArg (P^[n]) h) t
        _ = _ := by rw [hadd, Function.iterate_succ_apply]; rfl
    rw [sum_range_succ, add_assoc, ← hq]
    exact ih

end OMA.R_mo_515645_R1.SpernerPotential

namespace OMA.R_mo_515645_R1.SpernerProfileCharges

open Finset

/-- With these positional coefficients the fine-level load depends only on
the multiset of block charges. -/
lemma positional_charge_sum {k : ℕ} (hk : 0 < k) (u : Fin (k + 1) → ℚ) :
    (∑ i : Fin k, (((k : ℚ) - i.val) * u i.castSucc +
      ((i.val : ℚ) + 1) * u i.succ) / (k : ℚ)) = ∑ j : Fin (k + 1), u j := by
  have hl :
      (∑ i : Fin k, ((k : ℚ) - i.val) * u i.castSucc) =
        ∑ j : Fin (k + 1), ((k : ℚ) - j.val) * u j := by
    rw [Fin.sum_univ_castSucc]
    simp
  have hr :
      (∑ i : Fin k, ((i.val : ℚ) + 1) * u i.succ) =
        ∑ j : Fin (k + 1), (j.val : ℚ) * u j := by
    rw [Fin.sum_univ_succ]
    simp [Nat.cast_add]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_add_distrib, hl, hr, ← sum_add_distrib]
  have h (j : Fin (k + 1)) :
      ((k : ℚ) - j.val) * u j + (j.val : ℚ) * u j = (k : ℚ) * u j := by ring
  simp_rw [h, ← mul_sum]
  have hkn : (k : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  field_simp

/-- If the split involution preserves multiplicities, the two positional
coefficients combine after summing all labeled splits. -/
lemma symmetric_split_charge {A : Type*} [Fintype A] (rev : A ≃ A)
    (mult weight : A → ℚ) (hsym : ∀ a, mult (rev a) = mult a) (c d : ℚ) :
    (∑ a : A, mult a * (c * weight a + d * weight (rev a))) =
      (c + d) * ∑ a : A, mult a * weight a := by
  have hr : (∑ a : A, mult a * weight (rev a)) = ∑ a : A, mult a * weight a := by
    calc
      _ = ∑ a : A, mult (rev a) * weight (rev a) := by simp only [hsym]
      _ = _ := Equiv.sum_comp rev (fun a => mult a * weight a)
  calc
    _ = ∑ a : A, (c * (mult a * weight a) + d * (mult a * weight (rev a))) := by
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hr, add_mul]

end OMA.R_mo_515645_R1.SpernerProfileCharges

namespace OMA.R_mo_515645_R1.SpernerObstructions

open Finset

/-- A potential constant on each block-size profile cannot correct both
extremal column orders at n = 10 and k = 7. -/
lemma impossible_two_profile_column_bounds (x : ℚ)
    (hB : 13 / 12 - x / 16 ≤ 1)
    (hA : 23 / 28 + (465 / 784) * x ≤ 1) : False := by
  have hB' : (52 / 3 : ℚ) - x ≤ 16 := calc
    _ = (13 / 12 - x / 16) * 16 := by ring
    _ ≤ (1 : ℚ) * 16 := mul_le_mul_of_nonneg_right hB (by decide)
    _ = _ := one_mul _
  have hB'' : (52 / 3 : ℚ) - 16 ≤ x := (sub_le_iff_le_add).2
    (by simpa [add_comm] using (sub_le_iff_le_add).1 hB')
  have hlo : (4 / 3 : ℚ) ≤ x := by norm_num at hB'' ⊢; exact hB''
  have ha' : x * (465 / 784 : ℚ) ≤ 1 - 23 / 28 := (le_sub_iff_add_le).2
    (by simpa [mul_comm, add_comm] using hA)
  have hhi : x ≤ (28 / 93 : ℚ) := calc
    _ ≤ (1 - 23 / 28) / (465 / 784) := (le_div_iff₀ (by norm_num)).2 ha'
    _ = _ := by norm_num
  exact (show ¬ ((4 / 3 : ℚ) ≤ 28 / 93) by norm_num) (hlo.trans hhi)

open scoped Classical in
lemma transport_cost_ge_one_sub_overlap {X : Type*} [Fintype X]
    (m c : X → X → ℚ) (p q : X → ℚ)
    (hm : ∀ x y, 0 ≤ m x y) (hc : ∀ x y, 0 ≤ c x y)
    (ha : ∀ x y, x ≠ y → 1 ≤ c x y)
    (hp : ∀ x, ∑ y, m x y = p x) (hq : ∀ y, ∑ x, m x y = q y)
    (h : ∑ x, p x = 1) :
    1 - ∑ x, min (p x) (q x) ≤ ∑ x, ∑ y, m x y * c x y := by
  have hdiag (x : X) : m x x ≤ min (p x) (q x) := by
    apply le_min
    · rw [← hp]
      exact single_le_sum (fun y _ => hm x y) (mem_univ x)
    · rw [← hq]
      exact single_le_sum (fun y _ => hm y x) (mem_univ x)
  have hoff (x : X) : p x - m x x ≤ ∑ y, m x y * c x y := by
    rw [← hp]
    have hsingle : (∑ y : X, if y = x then m x x else 0) = m x x := by simp
    rw [← hsingle, ← sum_sub_distrib]
    apply sum_le_sum
    intro y _
    by_cases hy : y = x
    · subst y
      simpa using mul_nonneg (hm x x) (hc x x)
    · have h' := mul_le_mul_of_nonneg_left (ha x y (Ne.symm hy)) (hm x y)
      simpa [hy] using h'
  calc
    _ ≤ 1 - ∑ x, m x x := sub_le_sub_left (sum_le_sum fun x _ => hdiag x) _
    _ = ∑ x, (p x - m x x) := by rw [sum_sub_distrib, h]
    _ ≤ _ := sum_le_sum fun x _ => hoff x

end OMA.R_mo_515645_R1.SpernerObstructions
