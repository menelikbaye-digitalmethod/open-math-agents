import FormalConjectures.ErdosProblems.«604»
import Mathlib

/-! Pinned distances on polynomially parametrized plane curves.

For a union of nonconstant real polynomial curves of total degree D, a circle
with any given center meets that union in at most 2D points. Thus if M points
other than a pin are in the union, at least M/(2D) distances occur at that pin.
No injectivity assumption on the parametrizations is needed. This settles
the logarithmic scale for any representation with sufficiently concentrated
points on a union of curves, including pins outside those curves.

H1 is the algebraic-integer specialization from the earlier R1 of this problem
by NicholasWierenga, whose H1 has been proved by PetrouilFan. H2 asks for the
logarithmic bound only for algebraic-integer sets with the curve concentration
bounded at every pin. The finite curve estimate is proved in this file. -/

namespace OMA.R_Erdos604_erdos_604_variants_sqrt_log_R2
open Finset Polynomial Filter
open scoped EuclideanGeometry

private theorem coordinate_bounded {u v a b r : ℝ}
    (h : (u-a)^2+(v-b)^2 = r^2) : |u| ≤ |a|+|r| := by
  have hs : (u-a)^2 ≤ r^2 := by nlinarith [sq_nonneg (v-b)]
  have hd := sq_le_sq.mp hs
  calc |u| = |(u-a)+a| := by rw [sub_add_cancel]
       _ ≤ |u-a|+|a| := abs_add_le .. 
       _ ≤ |a|+|r| := by linarith

private theorem circle_polynomial_ne (P Q : ℝ[X]) (a b r : ℝ)
    (hn : 0 < P.degree ∨ 0 < Q.degree) :
    (P-C a)^2 + (Q-C b)^2 - C (r^2) ≠ 0 := by
  intro h
  have evals (t : ℝ) : (P.eval t-a)^2+(Q.eval t-b)^2 = r^2 := by
    have ht := congrArg (Polynomial.eval t) h
    simpa [sub_eq_zero] using ht
  rcases hn with hP|hQ
  · obtain ⟨t,ht⟩ := ((P.abs_tendsto_atTop hP).eventually_gt_atTop (|a|+|r|)).exists
    exact (not_lt_of_ge (coordinate_bounded (evals t))) ht
  · obtain ⟨t,ht⟩ := ((Q.abs_tendsto_atTop hQ).eventually_gt_atTop (|b|+|r|)).exists
    exact (not_lt_of_ge (coordinate_bounded (u:=Q.eval t) (v:=P.eval t) (a:=b) (b:=a)
      (r:=r) (by rw [add_comm]; exact evals t))) ht

private theorem circle_polynomial_degree (P Q : ℝ[X]) (a b r : ℝ) :
    ((P-C a)^2 + (Q-C b)^2 - C (r^2)).natDegree ≤ 2*max P.natDegree Q.natDegree := by
  have hp : (P-C a).natDegree ≤ P.natDegree := by simpa using natDegree_sub_le P (C a)
  have hq : (Q-C b).natDegree ≤ Q.natDegree := by simpa using natDegree_sub_le Q (C b)
  have hab := natDegree_add_le ((P-C a)^2) ((Q-C b)^2)
  have hsub := natDegree_sub_le ((P-C a)^2+(Q-C b)^2) (C (r^2))
  simp only [natDegree_pow,natDegree_C, max_eq_left (Nat.zero_le _)] at hab hsub
  omega

/-- A circle meets a nonconstant polynomially parametrized real curve in at most twice
the larger coordinate degree, with no condition on the pin or on self-intersections. -/
theorem curve_fiber (S : Finset ℝ²) (P Q : ℝ[X]) (x : ℝ²) (r : ℝ)
    (hn : 0 < P.degree ∨ 0 < Q.degree)
    (on_curve : ∀ y ∈ S, ∃ t, y = (fun t : ℝ => (!₂[P.eval t, Q.eval t] : ℝ²)) t) (on_circle : ∀ y ∈ S, dist x y = r) :
    S.card ≤ 2 * max P.natDegree Q.natDegree := by
  classical
  let F := (P-C (x 0))^2 + (Q-C (x 1))^2 - C (r^2)
  have hne : F ≠ 0 := circle_polynomial_ne P Q _ _ _ hn
  have inc : S ⊆ F.roots.toFinset.image ((fun t : ℝ => (!₂[P.eval t, Q.eval t] : ℝ²))) := by
    intro y hy
    obtain ⟨t,rfl⟩ := on_curve y hy
    refine mem_image.mpr ⟨t,?_,rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
    have e := EuclideanSpace.dist_sq_eq ((fun t : ℝ => (!₂[P.eval t, Q.eval t] : ℝ²)) t) x
    rw [dist_comm ((fun t : ℝ => (!₂[P.eval t, Q.eval t] : ℝ²)) t) x,on_circle _ hy,Fin.sum_univ_two,Real.dist_eq,Real.dist_eq,
      sq_abs,sq_abs] at e
    change r^2 = (P.eval t-x 0)^2 + (Q.eval t-x 1)^2 at e
    simpa [F,sub_eq_zero] using e.symm
  exact (card_le_card inc).trans (card_image_le.trans
    (F.roots.toFinset_card_le.trans ((Polynomial.card_roots' F).trans
      (circle_polynomial_degree P Q _ _ _))))

/-- Every pin sees at least the occupied part of the curve divided by twice its degree. -/
theorem curve_pin_count (A S : Finset ℝ²) (P Q : ℝ[X]) (x : ℝ²)
    (hn : 0 < P.degree ∨ 0 < Q.degree) (hs : S ⊆ A.erase x)
    (on_curve : ∀ y ∈ S, ∃ t, y = (fun t : ℝ => (!₂[P.eval t, Q.eval t] : ℝ²)) t) :
    S.card ≤ (2 * max P.natDegree Q.natDegree) * distinctDistancesFrom A x := by
  classical
  let D := (A.erase x).image (fun y => dist y x)
  have hm : ∀ y ∈ S, dist y x ∈ D := fun y hy => mem_image_of_mem _ (hs hy)
  have hd : distinctDistancesFrom A x = D.card := by
    unfold distinctDistancesFrom
    congr 1
    ext z
    simp [D]
  rw [hd]
  calc S.card = ∑ r ∈ D, (S.filter fun y => dist y x = r).card :=
          Finset.card_eq_sum_card_fiberwise hm
       _ ≤ ∑ _r ∈ D, 2*max P.natDegree Q.natDegree := Finset.sum_le_sum fun r _ =>
          curve_fiber _ P Q x r hn
            (fun y hy => on_curve y (mem_filter.mp hy).1)
            (fun y hy => (dist_comm x y).trans (mem_filter.mp hy).2)
       _ = _ := by simp [mul_comm]

/-- One bound for a union of curves: the relevant parameter is the sum of the
degrees, even when the curves intersect or the parametrizations are not injective. -/
theorem curve_union_pin_count {ι : Type*} (I : Finset ι) (P Q : ι → ℝ[X])
    (A S : Finset ℝ²) (x : ℝ²)
    (hn : ∀ i ∈ I, 0 < (P i).degree ∨ 0 < (Q i).degree) (hs : S ⊆ A.erase x)
    (cover : ∀ y ∈ S, ∃ i ∈ I, ∃ t, y = (fun t : ℝ => (!₂[(P i).eval t, (Q i).eval t] : ℝ²)) t) :
    S.card ≤ (2 * ∑ i ∈ I, max (P i).natDegree (Q i).natDegree) * distinctDistancesFrom A x := by
  classical
  let pieces := fun i => S.filter (fun y => ∃ t, y = (fun t : ℝ => (!₂[(P i).eval t, (Q i).eval t] : ℝ²)) t)
  have sub : S ⊆ I.biUnion pieces := by
    intro y hy
    obtain ⟨i,hi,ht⟩ := cover y hy
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hy,ht⟩⟩
  calc S.card ≤ (I.biUnion pieces).card := Finset.card_le_card sub
       _ ≤ ∑ i ∈ I, (pieces i).card := Finset.card_biUnion_le
       _ ≤ ∑ i ∈ I, (2 * max (P i).natDegree (Q i).natDegree) * distinctDistancesFrom A x :=
          Finset.sum_le_sum fun i hi => curve_pin_count A (pieces i) (P i) (Q i) x (hn i hi)
            (fun y hy => hs (mem_filter.mp hy).1) (fun y hy => (mem_filter.mp hy).2)
       _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Every finite planar configuration admits one of the same size with algebraic integer
coordinates and no increase in its largest pinned distance count. -/
def H1 : Prop :=
  ∀ A : Finset ℝ², ∃ B : Finset ℝ², B.card = A.card ∧
    (∀ b ∈ B, ∀ i : Fin 2, IsIntegral ℤ (b i)) ∧
    B.sup (distinctDistancesFrom B) ≤ A.sup (distinctDistancesFrom A)

open Classical in
/-- The remaining arithmetic bound is needed only in the absence of a sufficiently
populated finite union of polynomial curves of small total degree. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℝ², B.card = n →
    (∀ b ∈ B, ∀ i : Fin 2, IsIntegral ℤ (b i)) →
    (∀ x ∈ B, ∀ (m : ℕ) (P Q : Fin m → ℝ[X]) (S : Finset ℝ²),
      (∀ i, 0 < (P i).degree ∨ 0 < (Q i).degree) → S ⊆ B.erase x →
      (∀ y ∈ S, ∃ (i : Fin m) (t : ℝ), y = (!₂[(P i).eval t,(Q i).eval t] : ℝ²)) →
      (S.card : ℝ) ≤ ((2 * ∑ i, max (P i).natDegree (Q i).natDegree : ℕ) : ℝ) *
        ((n : ℝ) / (n : ℝ).log.sqrt)) →
    C * ((n : ℝ) / (n : ℝ).log.sqrt) ≤ ((B.sup (distinctDistancesFrom B) : ℕ) : ℝ)

theorem main :
    H1 → H2 → type_of% @Erdos604.erdos_604.variants.sqrt_log := by
  classical
  intro htransfer
  rintro ⟨C, hC, harithmetic⟩
  let c : ℝ := min C 1
  have hc : 0 < c := lt_min hC (by norm_num)
  refine Asymptotics.isBigO_iff.mpr ⟨c⁻¹, ?_⟩
  filter_upwards [harithmetic, eventually_ge_atTop (1 : ℕ)] with n hn hnpos
  obtain ⟨X, hX⟩ := Infinite.exists_subset_card_eq ℝ² n
  have hnonempty :
      {m : ℕ | ∃ A : Finset ℝ², A.card = n ∧ A.sup (distinctDistancesFrom A) = m}.Nonempty :=
    ⟨_, X, hX, rfl⟩
  have hminimum : ∃ A : Finset ℝ², A.card = n ∧
      A.sup (distinctDistancesFrom A) = Erdos604.pinnedDistinctDistances n :=
    Nat.sInf_mem hnonempty
  obtain ⟨A, hA, hsup⟩ := hminimum
  obtain ⟨B, hB, hcoord, hle⟩ := htransfer A
  have hBn : B.card = n := hB.trans hA
  let scale : ℝ := (n : ℝ) / (n : ℝ).log.sqrt
  have hs0 : 0 ≤ scale := by dsimp [scale]; positivity
  have hdom : ((B.sup (distinctDistancesFrom B) : ℕ) : ℝ) ≤ Erdos604.pinnedDistinctDistances n := by
    rw [← hsup]
    exact_mod_cast hle
  have hbound : c * ((n : ℝ) / (n : ℝ).log.sqrt) ≤
      (Erdos604.pinnedDistinctDistances n : ℝ) := by
    by_cases sparse : ∀ x ∈ B, ∀ (m : ℕ) (P Q : Fin m → ℝ[X]) (S : Finset ℝ²),
      (∀ i, 0 < (P i).degree ∨ 0 < (Q i).degree) → S ⊆ B.erase x →
      (∀ y ∈ S, ∃ (i : Fin m) (t : ℝ), y = (!₂[(P i).eval t,(Q i).eval t] : ℝ²)) →
      (S.card : ℝ) ≤ ((2 * ∑ i, max (P i).natDegree (Q i).natDegree : ℕ) : ℝ) *
        ((n : ℝ) / (n : ℝ).log.sqrt)
    · exact (mul_le_mul_of_nonneg_right (min_le_left C 1) hs0).trans
        ((hn B hBn hcoord sparse).trans hdom)
    · push Not at sparse
      obtain ⟨x,hx,m,P,Q,S,deg,sub,image,excess⟩ := sparse
      let D : ℕ := 2 * ∑ i, max (P i).natDegree (Q i).natDegree
      have finite := curve_union_pin_count Finset.univ P Q B S x (fun i _ => deg i) sub
        (fun y hy => by obtain ⟨i,t,ht⟩ := image y hy; exact ⟨i,Finset.mem_univ i,t,ht⟩)
      have real_bound : (S.card : ℝ) ≤ (D : ℝ) * (distinctDistancesFrom B x : ℝ) := by
        exact_mod_cast finite
      have pin : scale ≤ (distinctDistancesFrom B x : ℝ) := by
        by_contra! small
        have le := real_bound.trans (mul_le_mul_of_nonneg_left small.le (by positivity))
        exact (not_lt_of_ge le) excess
      have sup : distinctDistancesFrom B x ≤ B.sup (distinctDistancesFrom B) := Finset.le_sup hx
      have one : c * scale ≤ scale := by
        calc c * scale ≤ 1 * scale := mul_le_mul_of_nonneg_right (min_le_right C 1) hs0
             _ = _ := one_mul _
      exact one.trans (pin.trans ((Nat.cast_le.mpr sup).trans hdom))
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n : ℝ) / (n : ℝ).log.sqrt by positivity),
    abs_of_nonneg (show 0 ≤ (Erdos604.pinnedDistinctDistances n : ℝ) by positivity)]
  calc
    _ ≤ (Erdos604.pinnedDistinctDistances n : ℝ) / c :=
      (le_div_iff₀ hc).2 (by simpa only [mul_comm c] using hbound)
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

end OMA.R_Erdos604_erdos_604_variants_sqrt_log_R2
