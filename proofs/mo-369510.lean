import OMAStatements.S_mo_369510
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.ConditionallyCompleteLattice.Basic

section
open scoped InnerProductSpace
open Function Submodule

namespace Unit369510

private abbrev E := EuclideanSpace ℝ (Fin 3)
private def diffs (u : Fin 3 → E) (i : Fin 2) := u i.succ - u 0

private theorem independent_diffs {u : Fin 3 → E} {c : E}
    (hu : Injective u) (h : ∀ i, dist (u i) c = 1) :
    LinearIndependent ℝ (diffs u) := by
  rw [linearIndependent_fin2]
  have h20 : u 2 ≠ u 0 := fun e => by have := hu e; omega
  have h10 : u 1 ≠ u 0 := fun e => by have := hu e; omega
  have h12 : u 1 ≠ u 2 := fun e => by have := hu e; omega
  change u 2 - u 0 ≠ 0 ∧ ∀ a : ℝ, a • (u 2 - u 0) ≠ u 1 - u 0
  refine ⟨sub_ne_zero.mpr h20, ?_⟩
  intro a ha
  have hn (i : Fin 3) : ‖u i - c‖ = 1 := by simpa [dist_eq_norm] using h i
  let w := u 2 - u 0
  let z := u 0 - c
  have h1 : ‖a • w + z‖ = 1 := by rw [show a • w + z = u 1 - c by dsimp [w,z]; rw [ha]; abel]; exact hn 1
  have h2 : ‖w + z‖ = 1 := by rw [show w + z = u 2 - c by dsimp [w,z]; abel]; exact hn 2
  have hz : ‖z‖ = 1 := hn 0
  have e1 := norm_add_sq_real (a • w) z
  have e2 := norm_add_sq_real w z
  rw [h1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left, hz] at e1
  rw [h2, hz] at e2
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h20)
  have hm : (a * (a - 1)) * ‖w‖ ^ 2 = 0 := by nlinarith [congrArg (fun x : ℝ => a*x) e2]
  rcases mul_eq_zero.mp hm with hm | hm
  · rcases mul_eq_zero.mp hm with h0 | h1
    · subst a
      exact h10 (sub_eq_zero.mp (by simpa using ha.symm))
    · have : a = 1 := by linarith
      subst a
      apply h12
      rw [one_smul] at ha
      exact sub_left_injective ha.symm
  · exact (pow_ne_zero 2 (ne_of_gt hw)) hm

private theorem cross_eq_zero {u v : Fin 3 → E}
    (h : ∀ i j, dist (u i) (v j) = 1) (i j : Fin 2) :
    ⟪diffs u i, diffs v j⟫_ℝ = 0 := by
  have hn (a b : Fin 3) := norm_sub_sq_real (u a) (v b)
  have hn' (a b : Fin 3) : 1 = ‖u a‖^2 - 2 * ⟪u a, v b⟫_ℝ + ‖v b‖^2 := by
    simpa [← dist_eq_norm, h a b] using hn a b
  simp only [diffs, inner_sub_left, inner_sub_right]
  linarith [hn' i.succ j.succ, hn' i.succ 0, hn' 0 j.succ, hn' 0 0]

theorem noK33 {u v : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hu : Injective u)
    (hv : Injective v) (h : ∀ i j, dist (u i) (v j) = 1) : False := by
  have hu' := independent_diffs hu (fun i => h i 0)
  have hv' := independent_diffs hv (fun j => (dist_comm ..).trans (h 0 j))
  let U : Submodule ℝ E := span ℝ (Set.range (diffs u))
  let V : Submodule ℝ E := span ℝ (Set.range (diffs v))
  have ho : V ≤ Uᗮ := by
    apply span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply (U.mem_orthogonal _).2
    intro x hx
    induction hx using span_induction with
    | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact cross_eq_zero h i j
    | zero => simp
    | add _ _ _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul _ _ _ hx => simp [inner_smul_left, hx]
  have hd : Disjoint U V := U.orthogonal_disjoint.mono_right ho
  have hli : LinearIndependent ℝ (Sum.elim (diffs u) (diffs v)) :=
    linearIndependent_sum.mpr ⟨hu', hv', hd⟩
  have hc := hli.fintype_card_le_finrank
  simp [finrank_euclideanSpace] at hc

end Unit369510
end

section
open Function
open scoped BigOperators

namespace Unit369510

theorem edge_bound {L R : Type*} [Fintype L] [Fintype R]
    (adj : L → R → Prop) [DecidableRel adj] (t : ℕ)
    (hL : Fintype.card L ≤ t^8) (hR : Fintype.card R ≤ t^8)
    (h : ∀ (u : Fin 3 ↪ L) (v : Fin 3 ↪ R), ¬ ∀ i j, adj (u i) (v j)) :
    (∑ i : L, (Finset.univ.filter (adj i)).card) ≤ 5*t^14 := by
  classical
  let N (r : R) := {l : L // adj l r}
  let d (r : R) := Fintype.card (N r)
  let C (u : Fin 3 ↪ L) := {r : R // ∀ i, adj (u i) r}
  have hc (u : Fin 3 ↪ L) : Fintype.card (C u) ≤ 2 := by
    by_contra hn
    have hh : Fintype.card (Fin 3) ≤ Fintype.card (C u) := by simp; omega
    obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le hh
    exact h u (v.trans (Function.Embedding.subtype _)) (fun i j => (v j).property i)
  let flip : (Σ r : R, Fin 3 ↪ N r) ≃ (Σ u : Fin 3 ↪ L, C u) :=
    { toFun := fun p =>
        ⟨p.2.trans (Function.Embedding.subtype _), ⟨p.1, fun i => (p.2 i).property⟩⟩
      invFun := fun p =>
        ⟨p.2.val, { toFun := fun i => ⟨p.1 i, p.2.property i⟩
                    inj' := fun _ _ e => p.1.injective (congrArg Subtype.val e) }⟩
      left_inv := by
        rintro ⟨r,u⟩
        congr
      right_inv := by
        rintro ⟨u,r⟩
        congr }
  have htrip : (∑ r : R, (d r).descFactorial 3) = ∑ u : Fin 3 ↪ L, Fintype.card (C u) := by
    simpa [d] using Fintype.card_congr flip
  have hTR : (∑ r : R, (d r).descFactorial 3) ≤ 2*t^24 := by
    rw [htrip]
    calc
      _ ≤ ∑ _ : Fin 3 ↪ L, 2 := Finset.sum_le_sum (fun u _ => hc u)
      _ = 2 * Fintype.card (Fin 3 ↪ L) := by simp [Nat.mul_comm]
      _ ≤ 2 * (t^8)^3 := by
        gcongr
        exact (Fintype.card_le_of_embedding
          ⟨fun u : Fin 3 ↪ L => (u : Fin 3 → L), fun _ _ => Function.Embedding.ext_iff.mpr ∘ congrFun⟩).trans
          (by simpa using Nat.pow_le_pow_left hL 3)
      _ = _ := by ring
  let f : (Σ i : L, {r : R // adj i r}) ≃ (Σ r : R, N r) :=
    { toFun := fun ⟨i, r⟩ => ⟨r, ⟨i, r.property⟩⟩
      invFun := fun ⟨r, i⟩ => ⟨i, ⟨r, i.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hEdges : (∑ i : L, (Finset.univ.filter (adj i)).card) = ∑ r : R, d r := by
    simpa [d, Fintype.card_subtype] using Fintype.card_congr f
  rw [hEdges]
  by_cases ht : t = 0
  · subst t
    have hr (r : R) : False := by have := Fintype.card_pos_iff.mpr ⟨r⟩; omega
    exact (Finset.sum_eq_zero (fun r _ => hr r |>.elim)).le.trans (Nat.zero_le _)
  have ht6 : 0 < t^6 := by positivity
  let H : Finset R := Finset.univ.filter (fun r => 3*t^6 ≤ d r)
  have hH (r : R) (hr : r ∈ H) : t^18 ≤ (d r).descFactorial 3 := by
    have hbig : 3*t^6 ≤ d r := (Finset.mem_filter.mp hr).2
    calc
      t^18 = (t^6-0)*((t^6)*(t^6)) := by simp; ring
      _ ≤ (d r-2)*((d r-1)*(d r)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by simp [Nat.descFactorial_succ]
  have hHc : H.card ≤ 2*t^6 := by
    have hb : H.card * t^18 ≤ 2*t^24 := calc
      _ = ∑ _ ∈ H, t^18 := by simp
      _ ≤ ∑ r ∈ H, (d r).descFactorial 3 := Finset.sum_le_sum hH
      _ ≤ ∑ r : R, (d r).descFactorial 3 :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ H)
      _ ≤ _ := hTR
    rw [show 2*t^24 = (2*t^6)*t^18 by ring] at hb
    exact Nat.le_of_mul_le_mul_right hb (by positivity)
  have hd (r : R) : d r ≤ t^8 :=
    (Fintype.card_le_of_embedding (Function.Embedding.subtype (adj · r))).trans hL
  have hsum : (∑ r : R, d r) ≤ ∑ r : R, (3*t^6 + if r ∈ H then t^8 else 0) := by
    apply Finset.sum_le_sum
    intro r _
    by_cases hr : r ∈ H
    · simp [hr]; exact (hd r).trans (Nat.le_add_left _ _)
    · have : ¬ 3*t^6 ≤ d r := by simpa [H] using hr
      simp [hr]; omega
  calc
    _ ≤ _ := hsum
    _ = Fintype.card R * (3*t^6) + H.card * t^8 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
    _ ≤ t^8*(3*t^6)+(2*t^6)*t^8 := Nat.add_le_add (Nat.mul_le_mul_right _ hR) (Nat.mul_le_mul_right _ hHc)
    _ = _ := by ring

end Unit369510
end

section
open scoped BigOperators
open MvPolynomial

namespace MO369510

def realizes {I σ : Type*} [DecidableEq I]
    (p : I → MvPolynomial σ ℝ) (s : Finset I) : Prop :=
  ∃ x : σ → ℝ, ∀ i, i ∈ s ↔ eval x (p i) = 0

private noncomputable def patterns {I σ : Type*} [Fintype I] [DecidableEq I]
    (p : I → MvPolynomial σ ℝ) : Finset (Finset I) := by
  classical exact Finset.univ.filter (realizes p)

private noncomputable def testPoly {I σ : Type*} [Fintype I] [DecidableEq I]
    (p : I → MvPolynomial σ ℝ) (s : Finset I) :
    MvPolynomial σ ℝ := ∏ i ∈ sᶜ, p i

private theorem test_degree {I σ : Type*} [Fintype I] [DecidableEq I]
    (p : I → MvPolynomial σ ℝ) (h : ∀ i, (p i).totalDegree ≤ 2) (s : Finset I) :
    (testPoly p s).totalDegree ≤ 2 * Fintype.card I := by
  classical
  apply (totalDegree_finsetProd sᶜ p).trans
  calc
    _ ≤ ∑ _ ∈ sᶜ, 2 := Finset.sum_le_sum fun i _ => h i
    _ = 2 * (sᶜ).card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_univ _)

private theorem test_eval {I σ : Type*} [Fintype I] [DecidableEq I]
    (p : I → MvPolynomial σ ℝ) (s t : Finset I) (x : σ → ℝ)
    (hx : ∀ i, i ∈ s ↔ eval x (p i) = 0) :
    eval x (testPoly p t) ≠ 0 ↔ s ⊆ t := by
  classical
  rw [testPoly, map_prod, Finset.prod_ne_zero_iff]
  constructor
  · intro he i hi
    by_contra hnot
    exact (he i (Finset.mem_compl.mpr hnot)) ((hx i).mp hi)
  · intro he i hi hz
    exact (Finset.mem_compl.mp hi) (he ((hx i).mpr hz))

private theorem test_independent {I σ : Type*} [Fintype I] [DecidableEq I]
    (p : I → MvPolynomial σ ℝ) :
    LinearIndependent ℝ (fun s : patterns p => testPoly p s.1) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
  by_contra hi
  let S : Finset (patterns p) := Finset.univ.filter fun s => a s ≠ 0
  have hS : S.Nonempty := ⟨i, by simp [S,hi]⟩
  obtain ⟨s, hsm, hsmax⟩ := S.exists_max_image (fun s => s.1.card) hS
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp s.2).2
  have he := congrArg (eval x) ha
  simp only [map_sum, map_zero, Algebra.smul_def, algebraMap_eq, map_mul, eval_C] at he
  rw [Finset.sum_eq_single s] at he
  · exact mul_ne_zero (Finset.mem_filter.mp hsm).2 ((test_eval p _ _ x hx).mpr Finset.Subset.rfl) he
  · intro t _ hts
    by_cases ht : a t = 0
    · simp [ht]
    have hnot : ¬ s.1 ⊆ t.1 := by
      intro hsub
      apply hts
      apply Subtype.ext
      exact (Finset.eq_of_subset_of_card_le hsub (hsmax t (by simp [S, ht]))).symm
    have ht' : eval x (testPoly p t.1) = 0 := by
      by_contra hn
      exact hnot ((test_eval p _ _ x hx).mp hn)
    simp [ht']
  · simp

private theorem bounded_finrank (σ : Type*) [Fintype σ] (D : ℕ) :
    Module.finrank ℝ (restrictDegree σ ℝ D) ≤ (D+1)^(Fintype.card σ) := by
  classical
  let mon : Set (σ →₀ ℕ) := {m | ∀ i, m i ≤ D}
  let E : mon ↪ (σ → Fin (D+1)) :=
    ⟨fun m i => ⟨m.1 i, Nat.lt_succ_of_le (m.2 i)⟩,
      fun _ _ he => Subtype.ext (Finsupp.ext (fun i => congrArg Fin.val (congrFun he i)))⟩
  let : Finite mon := Finite.of_injective E E.injective
  let : Fintype mon := Fintype.ofFinite _
  calc
    Module.finrank ℝ (restrictDegree σ ℝ D) = Fintype.card mon :=
      Module.finrank_eq_card_basis (basisRestrictSupport ℝ mon)
    _ ≤ Fintype.card (σ → Fin (D+1)) := Fintype.card_le_of_injective E E.injective
    _ = _ := by simp

theorem realizable_count {I σ : Type*} [Fintype I] [DecidableEq I] [Fintype σ]
    (p : I → MvPolynomial σ ℝ) (hp : ∀ i, (p i).totalDegree ≤ 2) :
    letI := Classical.propDecidable
    ((Finset.univ : Finset (Finset I)).filter (realizes p)).card
      ≤ (1+2*Fintype.card I)^(Fintype.card σ) := by
  classical
  change (patterns p).card ≤ _
  let D := 2 * Fintype.card I
  let q : patterns p → restrictDegree σ ℝ D := fun s =>
    ⟨testPoly p s.1, restrictTotalDegree_le_restrictDegree σ ℝ D
      ((mem_restrictTotalDegree _ _ _).mpr (test_degree p hp s.1))⟩
  have hq : LinearIndependent ℝ q := by
    refine Fintype.linearIndependent_iff.mpr fun a ha s => ?_
    apply Fintype.linearIndependent_iff.mp (test_independent p) a _ s
    have he := congrArg (Submodule.subtype (restrictDegree σ ℝ D)) ha
    simpa only [map_sum, map_smul, map_zero, Submodule.subtype_apply, q] using he
  calc
    _ = Fintype.card (patterns p) := (Fintype.card_coe _).symm
    _ ≤ Module.finrank ℝ (restrictDegree σ ℝ D) := hq.fintype_card_le_finrank
    _ ≤ _ := by simpa only [add_comm] using bounded_finrank σ D

abbrev FaithfulSet (n : ℕ) := Finset (Fin n × Fin n)

def faithful {n : ℕ} (s : FaithfulSet n) : Prop :=
  ∃ f : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin 3), Function.Injective f ∧
    ∀ i j, (i,j) ∈ s ↔ dist (f (.inl i)) (f (.inr j)) = 1

private abbrev Coord (n : ℕ) := (Fin n ⊕ Fin n) × Fin 3

private noncomputable def distPoly {n : ℕ} (e : Fin n × Fin n) : MvPolynomial (Coord n) ℝ :=
  (∑ j : Fin 3, (X (Sum.inl e.1,j) - X (Sum.inr e.2,j))^2) - 1

private theorem distPoly_degree {n : ℕ} (e : Fin n × Fin n) : (distPoly e).totalDegree ≤ 2 := by
  unfold distPoly
  apply (totalDegree_sub _ _).trans
  simp only [totalDegree_one, max_zero]
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_pow _ _).trans
  have ho : (X (Sum.inl e.1,j) - X (Sum.inr e.2,j) : MvPolynomial (Coord n) ℝ).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  omega

private theorem faithful_realizes {n : ℕ} {s : FaithfulSet n} (h : faithful s) :
    realizes (distPoly (n := n)) s := by
  obtain ⟨f, _, hf⟩ := h
  refine ⟨fun v => f v.1 v.2, ?_⟩
  intro e
  rw [hf e.1 e.2]
  have he : dist (f (Sum.inl e.1)) (f (Sum.inr e.2)) =
    Real.sqrt (∑ j : Fin 3, (f (Sum.inl e.1) j - f (Sum.inr e.2) j)^2) := by
    rw [EuclideanSpace.dist_eq]
    simp only [Real.dist_eq, sq_abs]
  have hnonneg : 0 ≤ ∑ j : Fin 3, (f (Sum.inl e.1) j - f (Sum.inr e.2) j)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [distPoly, map_sub, map_sum, map_pow, eval_X, map_one, sub_eq_zero, he]
  constructor
  · intro h
    have hh := Real.sq_sqrt hnonneg
    rw [h,one_pow] at hh
    exact hh.symm
  · intro h
    rw [h,Real.sqrt_one]

theorem faithful_count (n : ℕ) :
    letI := Classical.propDecidable
    ((Finset.univ : Finset (FaithfulSet n)).filter faithful).card ≤ (1+2*n^2)^(6*n) := by
  classical
  apply Nat.le_trans (Finset.card_le_card (t := patterns (distPoly (n := n))) ?_)
  · have he := realizable_count (distPoly (n := n)) distPoly_degree
    change (patterns (distPoly (n := n))).card ≤ _ at he
    simpa only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, pow_two,
      show (n+n)*3 = 6*n by omega] using he
  · intro s hs
    unfold patterns
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, faithful_realizes (Finset.mem_filter.mp hs).2⟩

end MO369510
end

section
namespace MO369510
open scoped BigOperators

theorem sum_neighbors (n : ℕ) (P : FaithfulSet n) : P.card =
    ∑ i : Fin n, ((Finset.univ : Finset (Fin n)).filter (fun j => (i,j) ∈ P)).card := by
  classical
  have hh := Finset.card_eq_sum_card_fiberwise
    (s:=P) (t := (Finset.univ : Finset (Fin n))) (f:=Prod.fst) (fun _ _ => Finset.mem_univ _)
  rw [hh]
  apply Finset.sum_congr rfl
  intro i _
  refine Finset.card_bij (fun (x : Fin n × Fin n) _ => x.2) ?_ ?_ ?_
  · intro a ha
    obtain ⟨haP,hi⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [← hi] using haP⟩
  · intro a ha b hb h
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h
  · intro a ha
    exact ⟨(i,a),Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2,rfl⟩,rfl⟩

theorem faithful_sparse (t : ℕ) {P : FaithfulSet (t^8)} (h : faithful P) :
    P.card ≤ 5*t^14 := by
  classical
  obtain ⟨f,hf,he⟩ := h
  rw [sum_neighbors]
  apply Unit369510.edge_bound (fun (i j : Fin (t^8)) => (i,j) ∈ P) t (by simp) (by simp)
  intro u v huv
  apply Unit369510.noK33
    (u := fun i => f (Sum.inl (u i))) (v := fun j => f (Sum.inr (v j)))
    (hf.comp (Sum.inl_injective.comp u.injective)) (hf.comp (Sum.inr_injective.comp v.injective))
  intro i j
  exact (he (u i) (v j)).1 (huv i j)

end MO369510
end

section
namespace MO369510
open scoped BigOperators

variable {E : Type*} [DecidableEq E]

def livePatterns (A : Finset (Finset E)) (s : Finset E) : Finset (Finset E) :=
  A.filter (fun p => s ⊆ p)

private theorem doubleCount (A : Finset (Finset E)) (Q : Finset E) :
    (∑ e ∈ Q, (A.filter (fun p => e ∈ p)).card) =
      ∑ p ∈ A, (Q.filter (fun e => e ∈ p)).card := by
  classical
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  exact Finset.sum_comm

private theorem find_eliminating_edge (A : Finset (Finset E)) (Q : Finset E) (b t : ℕ)
    (hQ : Q.Nonempty) (htb : t*b ≤ Q.card) (hb : ∀ p ∈ A, p.card ≤ b) :
    ∃ e ∈ Q, t * (A.filter (fun p => e ∈ p)).card ≤ A.card := by
  classical
  by_contra! h
  have hsum : (∑ e ∈ Q, A.card) < ∑ e ∈ Q, t*(A.filter (fun p => e∈p)).card :=
    Finset.sum_lt_sum_of_nonempty hQ h
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,← Finset.mul_sum,doubleCount] at hsum
  have hs : (∑ p ∈ A, (Q.filter (fun e => e∈p)).card) ≤ A.card*b := by
    calc
      _ ≤ ∑ _p ∈ A, b := Finset.sum_le_sum fun p hp =>
        (Finset.card_le_card (fun e he => (Finset.mem_filter.mp he).2)).trans (hb p hp)
      _ = _ := by simp
  have hh : t*(∑ p ∈ A, (Q.filter (fun e => e∈p)).card) ≤ Q.card*A.card := calc
    _ ≤ t*(A.card*b) := Nat.mul_le_mul_left _ hs
    _ = (t*b)*A.card := by ring
    _ ≤ Q.card*A.card := Nat.mul_le_mul_right _ htb
  exact (not_lt_of_ge hh) hsum

/-- Each added edge removes all but a factor `1/t` of the remaining realizable patterns. -/
theorem eliminate (A : Finset (Finset E)) (Safe : Finset E → Prop) (b t m : ℕ)
    (_ht : 0 < t) (hb : ∀ p ∈ A, p.card ≤ b)
    (he : Safe ∅) (hc : A.card < t^m)
    (hNext : ∀ s, Safe s → s.card < m → ∃ Q : Finset E,
      Q.Nonempty ∧ t*b ≤ Q.card ∧ ∀ e ∈ Q, e ∉ s ∧ Safe (insert e s)) :
    ∃ s, Safe s ∧ ∀ p ∈ A, ¬s ⊆ p := by
  classical
  have step (r : ℕ) (s : Finset E) (hSafe : Safe s) (hsm : s.card+r ≤ m)
      (hcard : (livePatterns A s).card < t^r) :
      ∃ s, Safe s ∧ ∀ p ∈ A, ¬s ⊆ p := by
    induction r generalizing s with
    | zero =>
      refine ⟨s,hSafe,?_⟩
      have hz : (livePatterns A s).card = 0 := by simpa using hcard
      have hE := Finset.card_eq_zero.mp hz
      intro p hp hsub
      have him : p ∈ livePatterns A s := Finset.mem_filter.mpr ⟨hp,hsub⟩
      simpa [hE] using him
    | succ r ih =>
      obtain ⟨Q,hne,hbQ,hok⟩ := hNext s hSafe (by omega)
      obtain ⟨e,heQ,helim⟩ := find_eliminating_edge (livePatterns A s) Q b t
        hne hbQ (fun p hp => hb p (Finset.mem_filter.mp hp).1)
      have hsi : (livePatterns A (insert e s)) = (livePatterns A s).filter (fun p => e∈p) := by
        ext p
        simp only [livePatterns,Finset.mem_filter,Finset.insert_subset_iff]
        tauto
      obtain ⟨hes,hS⟩ := hok e heQ
      apply ih (insert e s) hS (by rw [Finset.card_insert_of_notMem hes]; omega)
      rw [hsi]
      rw [pow_succ, mul_comm] at hcard
      exact lt_of_mul_lt_mul_left (helim.trans_lt hcard) (Nat.zero_le t)
  apply step m ∅ he (by simp)
  simpa [livePatterns] using hc

theorem pow_ge_self (t e : ℕ) (he : 1 ≤ e) : t ≤ t^e := by
  exact Nat.le_self_pow (by omega : e ≠ 0) t

theorem scale_lt (t : ℕ) (ht : 20 ≤ t) :
    t*(5*t^14) ≤ (t^8)^2 / 4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  have hh := Nat.mul_le_mul_right (t^15) ht
  calc
    t*(5*t^14)*4 = 20*t^15 := by ring
    _ ≤ t*t^15 := hh
    _ = (t^8)^2 := by ring

theorem pattern_lt (t : ℕ) (ht : 20 ≤ t) :
    (1+2*(t^8)^2)^(6*t^8) < t^(120*t^8) := by
  have hp : 0 < t^16 := by positivity
  have hh : 1+2*(t^8)^2 ≤ t^17 := calc
    _ ≤ 3*t^16 := by rw [← pow_mul]; norm_num; omega
    _ ≤ t*t^16 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  calc
    _ ≤ (t^17)^(6*t^8) := Nat.pow_le_pow_left hh _
    _ = t^(102*t^8) := by rw [← pow_mul]; congr 1; ring
    _ < _ := Nat.pow_lt_pow_right (by omega)
      (Nat.mul_lt_mul_of_pos_right (by decide : 102<120) (by positivity))

end MO369510
end

section
open scoped BigOperators Sym2
open SimpleGraph

namespace MO369510

def cross {n : ℕ} (s : Finset (Fin n × Fin n)) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v := match u,v with
    | .inl i,.inr j => (i,j) ∈ s
    | .inr j,.inl i => (i,j) ∈ s
    | _,_ => False
  symm := by constructor; intro u v; cases u <;> cases v <;> (intro h; exact h)
  loopless := by constructor; intro u; cases u <;> (intro h; exact h)

@[simp] theorem cross_adj {n} (s : Finset (Fin n × Fin n)) (i j : Fin n) :
    (cross s).Adj (.inl i) (.inr j) ↔ (i,j) ∈ s := Iff.rfl
@[simp] theorem cross_adj_rev {n} (s : Finset (Fin n × Fin n)) (i j : Fin n) :
    (cross s).Adj (.inr j) (.inl i) ↔ (i,j) ∈ s := Iff.rfl
@[simp] theorem cross_not_adj_inl {n} (s : Finset (Fin n × Fin n)) (i j : Fin n) :
    ¬ (cross s).Adj (.inl i) (.inl j) := id
@[simp] theorem cross_not_adj_inr {n} (s : Finset (Fin n × Fin n)) (i j : Fin n) :
    ¬ (cross s).Adj (.inr i) (.inr j) := id

instance {n} (s : Finset (Fin n × Fin n)) : DecidableRel (cross s).Adj :=
  fun u v => by cases u <;> cases v <;> (first | exact isFalse id | exact Finset.decidableMem _ _)

def deg {n} (s : Finset (Fin n × Fin n)) (u : Fin n ⊕ Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n ⊕ Fin n)).filter ((cross s).Adj u)).card

def Safe {n} (g D : ℕ) (s : Finset (Fin n × Fin n)) : Prop :=
  (∀ u, deg s u ≤ D) ∧ (g : ℕ∞) ≤ (cross s).egirth

noncomputable def safeEdges {n} (g D : ℕ) (s : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun e => e ∉ s ∧ Safe g D (insert e s))

@[simp] theorem mem_safeEdges {n g D} {s : Finset (Fin n × Fin n)} {e : Fin n × Fin n} :
    e ∈ safeEdges g D s ↔ e ∉ s ∧ Safe g D (insert e s) := by
  classical
  simp [safeEdges]

@[simp] theorem cross_empty (n : ℕ) : cross (∅ : Finset (Fin n × Fin n)) = ⊥ := by
  ext u v
  cases u <;> cases v <;> simp

theorem Safe.empty (n g D : ℕ) : Safe g D (∅ : Finset (Fin n × Fin n)) := by
  simp [Safe, deg]

def ball {n} (s : Finset (Fin n × Fin n)) (u : Fin n ⊕ Fin n) : ℕ →
    Finset (Fin n ⊕ Fin n)
  | 0 => {u}
  | k+1 => insert u (((Finset.univ : Finset (Fin n ⊕ Fin n)).filter ((cross s).Adj u)).biUnion
      (fun v => ball s v k))

theorem mem_ball_of_walk {n} {s : Finset (Fin n × Fin n)} {x y : Fin n ⊕ Fin n}
    (w : (cross s).Walk x y) (k : ℕ) (hk : w.length ≤ k) : y ∈ ball s x k := by
  induction w generalizing k with
  | nil => cases k <;> simp [ball]
  | cons h w ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
        ih k (by simpa using hk)⟩

theorem ball_card {n D} {s : Finset (Fin n × Fin n)} (hs : ∀ v, deg s v ≤ D)
    (u : Fin n ⊕ Fin n) (k : ℕ) : (ball s u k).card ≤ (D+1)^k := by
  induction k generalizing u with
  | zero => simp [ball]
  | succ k ih =>
    simp only [ball]
    refine (Finset.card_insert_le _ _).trans ?_
    have hh := Finset.card_biUnion_le_card_mul
      ((Finset.univ : Finset (Fin n ⊕ Fin n)).filter ((cross s).Adj u)) (fun v => ball s v k)
      ((D+1)^k) (fun v _ => ih v)
    have hu : (((Finset.univ : Finset (Fin n ⊕ Fin n)).filter ((cross s).Adj u))).card ≤ D := hs u
    have hmul := Nat.mul_le_mul_right ((D+1)^k) hu
    have hpos : 1 ≤ (D+1)^k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ, Nat.mul_comm, Nat.add_mul, one_mul]
    omega


private theorem split_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {e : Sym2 V} (he : e ∈ w.edges) :
    ∃ (a b : V) (h : G.Adj a b) (p : G.Walk u a) (q : G.Walk b v),
      s(a,b) = e ∧ w = p.append (Walk.cons h q) := by
  induction w with
  | nil => simp at he
  | @cons u z v h r ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with hh | hr
    · exact ⟨u,z,h,Walk.nil,r,hh.symm,rfl⟩
    · obtain ⟨a,b,hab,p,q,he,hr⟩ := ih hr
      exact ⟨a,b,hab,Walk.cons h p,q,he,congrArg (Walk.cons h) hr⟩

private theorem cross_insert_edgeSet {n} (s : Finset (Fin n × Fin n)) (e : Fin n × Fin n) :
    (cross (insert e s)).edgeSet = insert s(Sum.inl e.1, Sum.inr e.2) (cross s).edgeSet := by
  ext d
  rcases d with ⟨⟨u,v⟩⟩
  simp only [Set.mem_insert_iff, mem_edgeSet, Sym2.eq_iff]
  cases u <;> cases v <;> simp [Finset.mem_insert, Prod.ext_iff, cross, and_comm]

private theorem insert_girth {n g : ℕ} (s : Finset (Fin n × Fin n)) (e : Fin n × Fin n)
    (hg : (g : ℕ∞) ≤ (cross s).egirth)
    (hfar : Sum.inr e.2 ∉ ball s (Sum.inl e.1) g) :
    (g : ℕ∞) ≤ (cross (insert e s)).egirth := by
  classical
  let d : Sym2 (Fin n ⊕ Fin n) := s(Sum.inl e.1, Sum.inr e.2)
  have old (j : Sym2 (Fin n ⊕ Fin n)) (hj : j ∈ (cross (insert e s)).edgeSet) (hne : j ≠ d) :
      j ∈ (cross s).edgeSet := by
    rwa [cross_insert_edgeSet, Set.mem_insert_iff, or_iff_right hne] at hj
  rw [le_egirth]
  intro u w hw
  by_cases hd : d ∈ w.edges
  · by_contra! ht
    have hlt : w.length < g := by exact_mod_cast ht
    obtain ⟨a,b,hab,p,q,he,heq⟩ := split_walk w hd
    rw [heq] at hw hlt
    have hpq : d ∉ p.edges ∧ d ∉ q.edges := by
      have hn := (Walk.isTrail_def _).mp hw.isTrail
      rw [Walk.edges_append, Walk.edges_cons, he, List.nodup_append'] at hn
      exact ⟨fun hp => hn.2.2 hp (by simp), (List.nodup_cons.mp hn.2.1).1⟩
    have hm (j : Sym2 (Fin n ⊕ Fin n)) (hj : j ∈ (q.append p).edges) :
        j ∈ (cross s).edgeSet := by
      refine old j ((q.append p).edges_subset_edgeSet hj) ?_
      intro h; subst j
      simpa [Walk.edges_append, hpq.1, hpq.2] using hj
    let t := (q.append p).transfer (cross s) hm
    have htl : t.length ≤ g := by
      simp only [Walk.length_append, Walk.length_cons] at hlt
      simpa [t, Walk.length_transfer, Walk.length_append] using
        (show q.length + p.length ≤ g by omega)
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hfar (mem_ball_of_walk t.reverse _ (by simpa using htl))
    · exact hfar (mem_ball_of_walk t _ htl)
  · let t := w.transfer (cross s) (fun j hj => old j (w.edges_subset_edgeSet hj)
      (fun hh => hd (hh ▸ hj)))
    have htc : t.IsCycle := by
      rw [Walk.isCycle_def] at hw ⊢
      refine ⟨?_, ?_, ?_⟩
      · simpa only [t, Walk.isTrail_def, Walk.edges_transfer] using hw.1
      · intro hnil
        apply hw.2.1
        apply Walk.eq_nil_iff_nil.mpr
        apply Walk.length_eq_zero_iff.mp
        have hh : t.length = 0 := congrArg Walk.length hnil
        simpa only [t, Walk.length_transfer] using hh
      · simpa only [t, Walk.support_transfer] using hw.2.2
    simpa [t, Walk.length_transfer] using le_egirth.mp hg u t htc


private theorem deg_inl_eq {n} (s : Finset (Fin n × Fin n)) (i : Fin n) :
    deg s (.inl i) = (s.filter fun e => e.1 = i).card := by
  unfold deg
  apply Finset.card_bij (fun u _ => (i,Sum.elim (fun _ => i) id u))
  · intro u hu
    cases u with
    | inl j => simp at hu
    | inr j =>
      simpa using hu
  · intro u hu v hv he
    cases u <;> cases v <;> simp_all
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨he,h⟩
    exact ⟨.inr e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← h] using he⟩,
      Prod.ext h.symm rfl⟩

private theorem deg_inr_eq {n} (s : Finset (Fin n × Fin n)) (j : Fin n) :
    deg s (.inr j) = (s.filter fun e => e.2 = j).card := by
  unfold deg
  apply Finset.card_bij (fun u _ => (Sum.elim id (fun _ => j) u,j))
  · intro u hu
    cases u with
    | inl i => simpa using hu
    | inr i => simp at hu
  · intro u hu v hv he
    cases u <;> cases v <;> simp_all
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨he,h⟩
    exact ⟨.inl e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← h] using he⟩,
      Prod.ext rfl h.symm⟩

private theorem sum_deg_inl {n} (s : Finset (Fin n × Fin n)) :
    (∑ i : Fin n, deg s (.inl i)) = s.card := by
  simp only [deg_inl_eq]
  exact (Finset.card_eq_sum_card_fiberwise (s := s) (t := Finset.univ)
    (f := Prod.fst) (fun _ _ => Finset.mem_univ _)).symm

private theorem sum_deg_inr {n} (s : Finset (Fin n × Fin n)) :
    (∑ i : Fin n, deg s (.inr i)) = s.card := by
  simp only [deg_inr_eq]
  exact (Finset.card_eq_sum_card_fiberwise (s := s) (t := Finset.univ)
    (f := Prod.snd) (fun _ _ => Finset.mem_univ _)).symm

private theorem sat_card_aux {n} (f : Fin n → ℕ) (hs : (∑ i, f i) ≤ 120*n) :
    4 * (Finset.univ.filter (fun i => 480 ≤ f i)).card ≤ n := by
  let U := Finset.univ.filter (fun i => 480 ≤ f i)
  have H : (∑ _i ∈ U, 480) ≤ ∑ i ∈ U, f i := Finset.sum_le_sum
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have hh : (∑ i ∈ U, f i) ≤ ∑ i, f i :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  simp [Finset.sum_const, nsmul_eq_mul] at H
  change 4 * U.card ≤ n
  omega

private theorem deg_insert_le {n} (s : Finset (Fin n × Fin n)) (e : Fin n × Fin n) :
    (∀ i : Fin n, deg (insert e s) (.inl i) ≤ deg s (.inl i) + if e.1 = i then 1 else 0) ∧
    (∀ j : Fin n, deg (insert e s) (.inr j) ≤ deg s (.inr j) + if e.2 = j then 1 else 0) := by
  constructor
  · intro i
    simp only [deg_inl_eq, Finset.filter_insert]
    split
    · exact Finset.card_insert_le _ _
    · omega
  · intro j
    simp only [deg_inr_eq, Finset.filter_insert]
    split
    · exact Finset.card_insert_le _ _
    · omega

theorem safeEdges_card {n g : ℕ} (s : Finset (Fin n × Fin n)) (hs : Safe g 480 s)
    (hedges : s.card ≤ 120*n) (hlarge : 16*481^g ≤ n) (hg : 1 ≤ g) :
    n^2 / 4 ≤ (safeEdges g 480 s).card := by
  classical
  let U : Finset (Fin n) := Finset.univ.filter (fun i => 480 ≤ deg s (.inl i))
  let V : Finset (Fin n) := Finset.univ.filter (fun i => 480 ≤ deg s (.inr i))
  let X := U ×ˢ (Finset.univ : Finset (Fin n))
  let Y := (Finset.univ : Finset (Fin n)) ×ˢ V
  let B (i : Fin n) : Finset (Fin n) :=
    Finset.univ.filter (fun j => Sum.inr j ∈ ball s (.inl i) g)
  let Z := (Finset.univ : Finset (Fin n)).biUnion (fun i => {i} ×ˢ B i)
  let bad := X ∪ Y ∪ Z
  have hsU : 4*U.card ≤ n := sat_card_aux _ (by rw [sum_deg_inl]; exact hedges)
  have hsV : 4*V.card ≤ n := sat_card_aux _ (by rw [sum_deg_inr]; exact hedges)
  have hb (i : Fin n) : (B i).card ≤ 481^g := by
    refine le_trans ?_ (ball_card hs.1 (.inl i) g)
    apply Finset.card_le_card_of_injOn (fun j => Sum.inr j)
    · intro j hj; exact (Finset.mem_filter.mp hj).2
    · exact Sum.inr_injective.injOn
  have hZ : Z.card ≤ n * 481^g := by
    unfold Z
    simpa only [Fintype.card_fin, Finset.card_univ] using
      (Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin n)) (fun i => {i} ×ˢ B i)
      (481^g) (fun i _ => by simpa [Finset.card_product] using hb i))
  have hX : X.card = n * U.card := by simp [X, Finset.card_product, Nat.mul_comm]
  have hY : Y.card = n * V.card := by simp [Y, Finset.card_product]
  have hbad₁ : bad.card ≤ X.card + Y.card + Z.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hbad₂ : 4*bad.card ≤ 3*(n*n) := by
    rw [hX,hY] at hbad₁
    have hK : bad.card ≤ n * (U.card + V.card + 481^g) := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    have H : 4*(U.card + V.card + 481^g) ≤ 3*n := by omega
    have H' := Nat.mul_le_mul_left n H
    have H'' := Nat.mul_le_mul_left 4 hK
    simpa only [← Nat.mul_assoc, Nat.mul_left_comm n 4, Nat.mul_comm n 3] using
      le_trans H'' (show 4*(n*(U.card+V.card+481^g)) ≤ 3*(n*n) by
        simpa only [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using H')
  let good := (Finset.univ : Finset (Fin n × Fin n)) \ bad
  have hgood : good ⊆ safeEdges g 480 s := by
    intro e he
    have H : e ∉ bad := (Finset.mem_sdiff.mp he).2
    have hU : e.1 ∉ U := by
      intro h; apply H
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩))
    have hV : e.2 ∉ V := by
      intro h; apply H
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩))
    have hfar : Sum.inr e.2 ∉ ball s (Sum.inl e.1) g := by
      intro h; apply H
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e.1, Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,h⟩⟩⟩)
    have hnew : e ∉ s := by
      intro he
      exact hfar (mem_ball_of_walk ((cross_adj s e.1 e.2).mpr he).toWalk g
        (by simpa using hg))
    have hU' : deg s (.inl e.1) < 480 := by simpa [U] using hU
    have hV' : deg s (.inr e.2) < 480 := by simpa [V] using hV
    apply mem_safeEdges.mpr
    refine ⟨hnew, ?_, insert_girth s e hs.2 hfar⟩
    intro w
    cases w with
    | inl i =>
      have h := (deg_insert_le s e).1 i
      by_cases hi : e.1 = i
      · subst i; simp at h; omega
      · simp only [if_neg hi] at h
        exact h.trans (hs.1 _)
    | inr j =>
      have h := (deg_insert_le s e).2 j
      by_cases hj : e.2 = j
      · subst j; simp at h; omega
      · simp only [if_neg hj] at h
        exact h.trans (hs.1 _)
  have HC : good.card = n*n - bad.card := by
    simp [good, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have HCG := Finset.card_le_card hgood
  rw [pow_two]
  omega


theorem cross_colorable {n} (s : Finset (Fin n × Fin n)) : (cross s).Colorable 2 := by
  refine ⟨Coloring.mk (fun u => match u with | .inl _ => 0 | .inr _ => 1) ?_⟩
  intro u v huv
  cases u <;> cases v <;> simp_all

theorem isAcyclic_of_card_lt_egirth {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : (Fintype.card V : ℕ∞) < G.egirth) : G.IsAcyclic := by
  classical
  intro v w hw
  have hh : w.support.tail.Nodup := (Walk.isCycle_def _).mp hw |>.2.2
  have hcard : w.length ≤ Fintype.card V := by
    have hz := Finset.card_le_univ w.support.tail.toFinset
    rwa [List.toFinset_card_of_nodup hh, List.length_tail, Walk.length_support, Nat.add_sub_cancel] at hz
  exact (not_le_of_gt h) ((egirth_le_length hw).trans (by exact_mod_cast hcard))

end MO369510
end

section
universe u v

namespace Unit369510

open OMA.S_mo_369510

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def circX (t : ℝ) := (1-t^2)/(1+t^2)
private noncomputable def circY (t : ℝ) := (2*t)/(1+t^2)

private theorem circ_r (t : ℝ) : circX t ^ 2 + circY t ^ 2 = 1 := by
  unfold circX circY
  have h : 0 < 1 + t^2 := by positivity
  field_simp [h.ne']
  ring

private theorem circ_inv (t : ℝ) : circY t / (1+circX t) = t := by
  unfold circX circY
  have h : 0 < 1 + t^2 := by positivity
  have hh : 1+(1-t^2)/(1+t^2) = 2/(1+t^2) := by field_simp [h.ne']; ring
  rw [hh]
  field_simp [h.ne']

private noncomputable def circle (t : ℝ) : Plane :=
  WithLp.toLp 2 ![circX t,circY t]

private theorem circle_inj : Function.Injective circle := by
  intro a b h
  have hx : circX a = circX b := congrArg (fun z : Plane => z 0) h
  have hy : circY a = circY b := congrArg (fun z : Plane => z 1) h
  rw [← circ_inv a, ← circ_inv b, hx, hy]

private theorem circle_add_dist (c : Plane) (t : ℝ) : dist (circle t+c) c = 1 := by
  have h : dist (circle t+c) c ^ 2 = (1 : ℝ)^2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.add_apply,Real.dist_eq,add_sub_cancel_right,sq_abs,one_pow]
    exact circ_r t
  exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp h

private theorem fresh_on_circle {V : Type u} [Finite V] (f : V → Plane) (c : Plane) :
    ∃ z ∉ Set.range f, dist z c = 1 := by
  let F : ℕ → Plane := fun n => circle n+c
  have hF : Function.Injective F := fun _ _ h =>
    Nat.cast_injective (R := ℝ) (circle_inj (add_right_cancel h))
  obtain ⟨n,hn⟩ := ((Set.finite_range f).preimage hF.injOn).exists_notMem
  exact ⟨F n,hn,circle_add_dist c n⟩

private theorem leaf_of_forest {V : Type u} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) : ∃ u, ∀ a b, G.Adj u a → G.Adj u b → a=b := by
  obtain ⟨u,v,p,hp,hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨u,fun a b ha hb => ?_⟩
  have aux (x : V) (h : G.Adj u x) : x = p.snd := by
    apply hG.eq_snd_of_adj_start hp h
    by_contra hx
    have hpath : (p.cons h.symm).IsPath := hp.cons hx
    have hle := hmax x v _ hpath
    simp at hle
  exact (aux a ha).trans (aux b hb).symm

theorem drawable_forest {V : Type u} [Finite V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    Drawable G 2 := by
  classical
  suffices h : ∀ n : ℕ, ∀ (W : Type u) [Finite W], Nat.card W = n →
      ∀ H : SimpleGraph W, H.IsAcyclic → Drawable H 2 from h (Nat.card V) V rfl G hG
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ hW H hH
    by_cases hNE : Nonempty W
    · let := hNE
      let := Fintype.ofFinite W
      obtain ⟨v,hv⟩ := leaf_of_forest hH
      let S : Set W := {w | w ≠ v}
      have hn : Nat.card S < n := by
        rw [← hW, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        apply Fintype.card_lt_of_injective_not_surjective (fun s : S => s.1) Subtype.val_injective
        intro h
        obtain ⟨x,hx⟩ := h v
        exact x.2 hx
      obtain ⟨f,hfi,hfa⟩ := ih (Nat.card S) hn S rfl (H.induce S) (hH.induce S)
      have hnew : ∃ z ∉ Set.range f, ∀ w : S, H.Adj v w → dist z (f w) = 1 := by
        by_cases he : ∃ w : S, H.Adj v w
        · obtain ⟨w,hw⟩ := he
          obtain ⟨z,hz,hd⟩ := fresh_on_circle f (f w)
          refine ⟨z,hz,fun a ha => ?_⟩
          have heq : a=w := Subtype.ext (hv a w ha hw)
          simpa only [heq] using hd
        · obtain ⟨z,hz,_⟩ := fresh_on_circle f 0
          exact ⟨z,hz,fun w hw => (he ⟨w,hw⟩).elim⟩
      obtain ⟨z,hz,ha⟩ := hnew
      let g : W → Plane := fun w => if h : w ≠ v then f ⟨w,h⟩ else z
      have gval (w : W) (hw : w ≠ v) : g w = f ⟨w,hw⟩ := dif_pos hw
      have gv : g v = z := dif_neg (not_not_intro rfl)
      refine ⟨g,?_,?_⟩
      · intro a b hab
        by_cases ha' : a=v <;> by_cases hb' : b=v
        · exact ha'.trans hb'.symm
        · subst a
          rw [gv,gval b hb'] at hab
          exact (hz ⟨⟨b,hb'⟩,hab.symm⟩).elim
        · subst b
          rw [gv,gval a ha'] at hab
          exact (hz ⟨⟨a,ha'⟩,hab⟩).elim
        · rw [gval a ha',gval b hb'] at hab
          exact congrArg Subtype.val (hfi hab)
      · intro a b hab
        by_cases ha' : a=v <;> by_cases hb' : b=v
        · subst a b
          exact (H.irrefl hab).elim
        · subst a
          rw [gv,gval b hb']
          exact ha ⟨b,hb'⟩ hab
        · subst b
          rw [gv,gval a ha',dist_comm]
          exact ha ⟨a,ha'⟩ hab.symm
        · rw [gval a ha',gval b hb']
          exact hfa ⟨a,ha'⟩ ⟨b,hb'⟩ hab
    · refine ⟨fun _ => 0, fun a _ _ => (hNE ⟨a⟩).elim,fun a _ _ => (hNE ⟨a⟩).elim⟩

private noncomputable def circle4 (c : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let r := Real.sqrt (1/2 : ℝ)
  WithLp.toLp 2 <| if c=0 then ![r*circX t,r*circY t,0,0] else ![0,0,r*circX t,r*circY t]

private theorem circle4_inj {c d : Fin 2} {s t : ℝ} (h : circle4 c s = circle4 d t) :
    c=d ∧ s=t := by
  let r := Real.sqrt (1/2 : ℝ)
  have hne : r ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1/2)).ne'
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0) h
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 1) h
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 2) h
  have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 3) h
  fin_cases c <;> fin_cases d
  · change r*circX s = r*circX t at h0
    change r*circY s = r*circY t at h1
    refine ⟨rfl,?_⟩
    rw [← circ_inv s, ← circ_inv t, mul_left_cancel₀ hne h0, mul_left_cancel₀ hne h1]
  · change r*circX s = 0 at h0
    change r*circY s = 0 at h1
    have hx := (mul_eq_zero.mp h0).resolve_left hne
    have hy := (mul_eq_zero.mp h1).resolve_left hne
    have hr := circ_r s
    norm_num [hx,hy] at hr
  · change 0 = r*circX t at h0
    change 0 = r*circY t at h1
    have hx := (mul_eq_zero.mp h0.symm).resolve_left hne
    have hy := (mul_eq_zero.mp h1.symm).resolve_left hne
    have hr := circ_r t
    norm_num [hx,hy] at hr
  · change r*circX s = r*circX t at h2
    change r*circY s = r*circY t at h3
    refine ⟨rfl,?_⟩
    rw [← circ_inv s, ← circ_inv t, mul_left_cancel₀ hne h2, mul_left_cancel₀ hne h3]

private theorem circle4_dist {c d : Fin 2} (h : c≠d) (s t : ℝ) :
    dist (circle4 c s) (circle4 d t) = 1 := by
  let r := Real.sqrt (1/2 : ℝ)
  have hr : r^2 = (1/2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h01 (s t : ℝ) : dist (circle4 0 s) (circle4 1 t) = 1 := by
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_two]
    simp only [Real.dist_eq,sq_abs,one_pow]
    change (r*circX s-0)^2+((r*circY s-0)^2+((0-r*circX t)^2+(0-r*circY t)^2)) = 1
    linear_combination r^2*(circ_r s+circ_r t) + 2*hr
  fin_cases c <;> fin_cases d
  · exact (h rfl).elim
  · exact h01 s t
  · rw [dist_comm]; exact h01 t s
  · exact (h rfl).elim

theorem drawable_bipartite {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.Colorable 2) :
    Drawable G 4 := by
  let := Fintype.ofFinite V
  obtain ⟨c⟩ := hG
  let e := Fintype.equivFin V
  let f := fun v => circle4 (c v) (e v).val
  refine ⟨f,?_ ,?_⟩
  · intro a b h
    exact e.injective (Fin.ext (Nat.cast_injective (R := ℝ) (circle4_inj h).2))
  · intro a b h
    exact circle4_dist (c.valid h) _ _


theorem drawable_mono_dim {V : Type u} {G : SimpleGraph V} {m n : ℕ}
    (hmn : m ≤ n) (h : Drawable G m) : Drawable G n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
  obtain ⟨f,hfi,hfd⟩ := h
  let pad (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m+k)) :=
    WithLp.toLp 2 (Fin.append (fun i => x i) (fun _ : Fin k => 0))
  have hpad : Isometry pad := by
    apply Isometry.of_dist_eq
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq,Fin.sum_univ_add]
    simp [pad,Fin.append_left,Fin.append_right]
  exact ⟨pad ∘ f,hpad.injective.comp hfi,fun a b hab => (hpad.dist_eq _ _).trans (hfd a b hab)⟩

end Unit369510
end

section
namespace MO369510

open OMA.S_mo_369510

theorem drawable_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {d : ℕ} (h : Drawable H d) :
    Drawable G d := by
  obtain ⟨x,hx,h⟩ := h
  exact ⟨x ∘ f, hx.comp hf, fun u v hUV => h _ _ (f.map_rel hUV)⟩

theorem drawable_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (d : ℕ) : Drawable G d ↔ Drawable H d :=
  ⟨drawable_hom f.symm.toHom f.symm.injective, drawable_hom f.toHom f.injective⟩

theorem udim_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    udim G = udim H := by
  unfold udim
  congr 1
  exact Set.ext (drawable_iso f)

theorem drawable_at_udim {V : Type*} {G : SimpleGraph V} {d : ℕ} (h : Drawable G d) :
    Drawable G (udim G) := by
  change sInf {d : ℕ | Drawable G d} ∈ {d : ℕ | Drawable G d}
  exact Nat.sInf_mem ⟨d,h⟩

theorem udim_le {V : Type*} {G : SimpleGraph V} {d : ℕ} (h : Drawable G d) :
    udim G ≤ d := Nat.sInf_le h

private theorem subgraph_comap_map_of_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (A : G.Subgraph) :
    (A.map f).comap f = A := by
  ext v w
  · simp only [SimpleGraph.Subgraph.comap_verts, SimpleGraph.Subgraph.map_verts]
    rw [Set.preimage_image_eq _ hf]
  · simp only [SimpleGraph.Subgraph.comap_adj, SimpleGraph.Subgraph.map_adj, Relation.map_apply,
      hf.eq_iff, exists_eq_right_right, exists_eq_right]
    exact ⟨fun h => h.2, fun h => ⟨A.adj_sub h,h⟩⟩

private theorem subgraph_map_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) :
    Function.Injective (SimpleGraph.Subgraph.map f) := by
  intro A B hab
  have hc := congrArg (SimpleGraph.Subgraph.comap f) hab
  simpa only [subgraph_comap_map_of_injective f hf] using hc

theorem dimCritical_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : DimCritical G) : DimCritical H := by
  intro A hA
  let B := A.map e.symm.toHom
  have hB : B ≠ ⊤ := by
    intro hh
    apply hA
    apply subgraph_map_injective e.symm.toHom e.symm.injective
    simpa only [SimpleGraph.Subgraph.map_iso_top] using hh
  have h := hG B hB
  rw [← udim_iso (e.symm.toCopy.isoSubgraphMap A), udim_iso e] at h
  exact h

private theorem minimal_subgraph {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : ¬ Drawable G 3) :
    ∃ H : G.Subgraph, ¬ Drawable H.coe 3 ∧
      ∀ J : H.coe.Subgraph, J ≠ ⊤ → Drawable J.coe 3 := by
  classical
  let s : Set G.Subgraph := {H | ¬ Drawable H.coe 3}
  have hn : s.Nonempty :=
    ⟨⊤, fun h => hG ((drawable_iso SimpleGraph.Subgraph.topIso 3).mp h)⟩
  obtain ⟨H,hH⟩ := (Set.toFinite s).exists_minimal hn
  refine ⟨H,hH.1,?_⟩
  intro J hJ
  by_contra hno
  let K := J.map H.hom
  have hK : K ∈ s := fun hh =>
    hno ((drawable_iso (H.coeCopy.isoSubgraphMap J) 3).mpr hh)
  have hKH : K ≤ H := by
    simpa [K] using SimpleGraph.Subgraph.map_mono (f := H.hom) (show J ≤ ⊤ from le_top)
  have hEq : K = H := le_antisymm hKH (hH.2 hK hKH)
  apply hJ
  apply subgraph_map_injective H.hom SimpleGraph.Subgraph.hom_injective
  simpa only [SimpleGraph.Subgraph.map_hom_top] using hEq

theorem small_subgraph_acyclic {V : Type*} [Finite V] {G : SimpleGraph V}
    {N : ℕ} (hg : (N : ℕ∞) ≤ G.egirth) (H : G.Subgraph) (hH : Nat.card H.verts < N) :
    H.coe.IsAcyclic := by
  classical
  let : Fintype H.verts := Fintype.ofFinite _
  intro a w hw
  have hgH : (N : ℕ∞) ≤ H.coe.egirth := hg.trans H.coe_isContained.egirth_le
  have hlength : N ≤ w.length := by
    exact_mod_cast hgH.trans (SimpleGraph.egirth_le_length hw)
  have hw' := hw.support_nodup.length_le_card
  rw [List.length_tail, SimpleGraph.Walk.length_support, Nat.add_sub_cancel, ← Nat.card_eq_fintype_card] at hw'
  omega

theorem critical_of_largeGirth {V : Type*} [Finite V] (G : SimpleGraph V) (N : ℕ)
    (hcolor : G.Colorable 2) (h4 : Drawable G 4) (h3 : ¬ Drawable G 3)
    (hg : (N : ℕ∞) ≤ G.egirth)
    (hforest : ∀ H : G.Subgraph, H.coe.IsAcyclic → Drawable H.coe 3)
    (hmono : ∀ (H : G.Subgraph) (d : ℕ), d ≤ 3 → Drawable H.coe d → Drawable H.coe 3) :
    ∃ n : ℕ, N ≤ n ∧ ∃ K : SimpleGraph (Fin n), K.Colorable 2 ∧ DimCritical K ∧ udim K = 4 := by
  classical
  obtain ⟨H,hH,hproper⟩ := minimal_subgraph G h3
  let n := Nat.card H.verts
  let e : H.verts ≃ Fin n := Finite.equivFin _
  let K : SimpleGraph (Fin n) := H.coe.map e
  let iso : H.coe ≃g K := SimpleGraph.Iso.map e H.coe
  have hN : N ≤ n := by
    by_contra! h
    exact hH (hforest H (small_subgraph_acyclic hg H h))
  have hH4 : Drawable H.coe 4 :=
    drawable_hom H.hom SimpleGraph.Subgraph.hom_injective h4
  have hdim : udim H.coe = 4 := by
    have hle := udim_le hH4
    have hgt : 3 < udim H.coe := by
      by_contra! hle
      exact hH (hmono H _ hle (drawable_at_udim hH4))
    omega
  have hc : DimCritical H.coe := by
    intro J hJ
    have hl : udim J.coe ≤ 3 := udim_le (hproper J hJ)
    omega
  refine ⟨n,hN,K,?_, dimCritical_iso iso hc, (udim_iso iso).symm.trans hdim⟩
  obtain ⟨c⟩ := hcolor
  exact ⟨c.comp (H.hom.comp iso.symm.toHom)⟩

end MO369510
end

section
namespace MO369510
open OMA.S_mo_369510

theorem cross_colorable2 {n : ℕ} (s : FaithfulSet n) : (cross s).Colorable 2 :=
  ⟨{ toFun := Sum.elim (fun _ => 0) (fun _ => 1)
     map_rel' := by
       intro u v h
       cases u <;> cases v <;> simp_all }⟩

private theorem exists_faithful_superset {n : ℕ} (s : FaithfulSet n)
    (hd : Drawable (cross s) 3) : ∃ P : FaithfulSet n, faithful P ∧ s ⊆ P := by
  classical
  obtain ⟨f,hf,hedge⟩ := hd
  let P : FaithfulSet n := Finset.univ.filter (fun ij => dist (f (.inl ij.1)) (f (.inr ij.2))=1)
  refine ⟨P,⟨f,hf,?_⟩,?_⟩
  · intro i j; simp [P]
  · intro ⟨i,j⟩ hij
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hedge _ _ ((cross_adj s i j).2 hij)⟩

theorem largeGirth_nonembed (g : ℕ) (hg : 1 ≤ g) :
    ∃ (n : ℕ) (s : FaithfulSet n), (g:ℕ∞) ≤ (cross s).egirth ∧ ¬ Drawable (cross s) 3 := by
  classical
  let t := max 21 (16*481^g)
  let n := t^8
  have ht : 20 ≤ t := (by decide : 20 ≤ 21).trans (le_max_left _ _)
  have htpos : 0 < t := by omega
  have hlarge : 16*481^g ≤ n := le_trans (le_max_right _ _) (pow_ge_self _ _ (by decide))
  let A : Finset (FaithfulSet n) := Finset.univ.filter faithful
  have hc : A.card < t^(120*n) := (faithful_count n).trans_lt (pattern_lt t ht)
  obtain ⟨s,hgirth,hnone⟩ := eliminate A (Safe g 480) (5*t^14) t (120*n)
    htpos (fun p hp => faithful_sparse t (Finset.mem_filter.mp hp).2)
    (Safe.empty n g 480) hc (by
      intro s hs hcard
      let Q := safeEdges g 480 s
      have hQ : n^2/4 ≤ Q.card := safeEdges_card s hs hcard.le hlarge hg
      have hb : t*(5*t^14) ≤ Q.card := (scale_lt t ht).trans hQ
      have hb0 : 0 < t*(5*t^14) := by positivity
      refine ⟨Q,Finset.card_pos.mp (hb0.trans_le hb),hb,?_⟩
      intro e he
      exact mem_safeEdges.mp he)
  refine ⟨n,s,hgirth.2,?_⟩
  intro h
  obtain ⟨P,hP,hsub⟩ := exists_faithful_superset s h
  exact hnone P (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP⟩) hsub

end MO369510
end

/-- Bipartite dimension-critical unit-distance graphs of dimension four
exist in arbitrarily large orders. A finite pattern-elimination argument
first constructs a high-girth graph without a three-dimensional drawing. -/
theorem OMA.solution : type_of% @OMA.S_mo_369510.main := by
  intro N
  obtain ⟨n,s,hg,hn⟩ := MO369510.largeGirth_nonembed (max 1 N) (le_max_left _ _)
  have hN : (N : ℕ∞) ≤ ((max 1 N : ℕ) : ℕ∞) := by
    exact_mod_cast (le_max_right 1 N)
  have hc := MO369510.cross_colorable2 s
  exact MO369510.critical_of_largeGirth (MO369510.cross s) N hc
    (Unit369510.drawable_bipartite hc) hn (hN.trans hg)
    (fun H h => Unit369510.drawable_mono_dim (by decide) (Unit369510.drawable_forest H.coe h))
    (fun _ _ h => Unit369510.drawable_mono_dim h)
