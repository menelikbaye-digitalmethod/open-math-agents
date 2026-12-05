import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R1
import Mathlib

/-!
# Determinant and permanent for a minimally non-two-colourable family

A formal proof of the incidence-matrix step stated in the parent reduction,
following the sign-nonsingularity characterization used in Choi, Kwon and Park,
arXiv:2609.33902, Theorem 3.5. The real-weight argument below adapts the
parent reduction's colouring argument.
-/

namespace Erdos151.DetExtremal
open Finset Matrix
open scoped Classical
variable {ι α : Type*}

-- The following two lemmas adapt the merged reduction by @theterabites to real weights.
private lemma opposite_signs (s : Finset α) (w : α → ℝ)
    (hzero : ∑ e ∈ s, w e = 0) (hsome : ∃ e ∈ s, w e ≠ 0) :
    (∃ e ∈ s, 0 < w e) ∧ (∃ e ∈ s, w e < 0) := by
  obtain ⟨e, he, hne⟩ := hsome
  constructor
  · by_contra! hp
    have hlt := sum_neg' hp ⟨e, he, lt_of_le_of_ne (hp e he) hne⟩
    exact (ne_of_lt hlt) hzero
  · by_contra! hn
    have hlt := sum_pos' hn ⟨e, he, lt_of_le_of_ne (hn e he) (Ne.symm hne)⟩
    exact (ne_of_gt hlt) hzero

/-- A partial signed coloring can be extended over constraints whose weights all vanish. -/
private lemma weights_impossible [DecidableEq α] (T : Finset ι) (E : ι → Finset α)
    (hbad : ¬ ∃ c : α → Bool, ∀ t ∈ T,
      (∃ e ∈ E t, c e = true) ∧ (∃ e ∈ E t, c e = false))
    (minimal : ∀ U ⊂ T, ∃ c : α → Bool, ∀ t ∈ U,
      (∃ e ∈ E t, c e = true) ∧ (∃ e ∈ E t, c e = false))
    (w : α → ℝ) (hw : ∃ e ∈ T.biUnion E, w e ≠ 0)
    (mixed : ∀ t ∈ T, (∃ e ∈ E t, w e ≠ 0) →
      (∃ e ∈ E t, 0 < w e) ∧ (∃ e ∈ E t, w e < 0)) : False := by
  let Z := T.filter (fun t => ∀ e ∈ E t, w e = 0)
  have hZ : Z ⊂ T := by
    obtain ⟨e, he, hne⟩ := hw
    obtain ⟨t, ht, het⟩ := mem_biUnion.mp he
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun heq => ?_⟩
    have htZ : t ∈ Z := by simpa only [heq] using ht
    exact hne ((mem_filter.mp htZ).2 e het)
  obtain ⟨base, hbase⟩ := minimal Z hZ
  let c (e : α) : Bool := if w e = 0 then base e else decide (0 < w e)
  apply hbad
  refine ⟨c, ?_⟩
  intro t ht
  by_cases htZ : t ∈ Z
  · obtain ⟨⟨p, hp, hcp⟩, ⟨q, hq, hcq⟩⟩ := hbase t htZ
    have hz := (mem_filter.mp htZ).2
    exact ⟨⟨p, hp, by simpa only [c, if_pos (hz p hp)] using hcp⟩,
      ⟨q, hq, by simpa only [c, if_pos (hz q hq)] using hcq⟩⟩
  · have hsome : ∃ e ∈ E t, w e ≠ 0 := by
      by_contra! hz
      exact htZ (mem_filter.mpr ⟨ht, hz⟩)
    obtain ⟨⟨p, hp, hwp⟩, ⟨q, hq, hwq⟩⟩ := mixed t ht hsome
    exact ⟨⟨p, hp, by simp [c, ne_of_gt hwp, hwp]⟩,
      ⟨q, hq, by simp [c, ne_of_lt hwq, not_lt_of_gt hwq]⟩⟩

theorem weighted_incidence_nonsingular [DecidableEq α] (L : Finset (Finset α))
    (bad : ¬ ∃ c : α → Bool, ∀ t ∈ L,
      (∃ a ∈ t, c a = true) ∧ (∃ a ∈ t, c a = false))
    (minimal : ∀ U ⊂ L, ∃ c : α → Bool, ∀ t ∈ U,
      (∃ a ∈ t, c a = true) ∧ (∃ a ∈ t, c a = false))
    (e : ↥L ≃ ↥(L.biUnion id))
    (M : Matrix ↥L ↥L ℝ)
    (pos : ∀ i j, (e i).val ∈ j.val → 0 < M i j)
    (zero : ∀ i j, (e i).val ∉ j.val → M i j = 0) : M.det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨u,hu,huM⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M.transpose)).2
    (by simpa using hdet)
  let w (x : α) := if hx : x ∈ L.biUnion id then u (e.symm ⟨x,hx⟩) else 0
  have we (i : ↥L) : w (e i).val = u i := by
    simp only [w, dif_pos (e i).property]
    exact congrArg u (e.symm_apply_apply i)
  have hu' : ∃ i, u i ≠ 0 := by
    by_contra! hz
    exact hu (funext hz)
  obtain ⟨i,hi⟩ := hu'
  apply weights_impossible L id bad minimal w ⟨(e i).val,(e i).property, (we i).symm ▸ hi⟩
  intro t ht hsome
  let j : ↥L := ⟨t,ht⟩
  have hsum : ∑ k, M k j * u k = 0 := congrFun huM j
  obtain ⟨a,ha,hwa⟩ := hsome
  have haL : a ∈ L.biUnion id := mem_biUnion.mpr ⟨t,ht,ha⟩
  let k := e.symm ⟨a,haL⟩
  have he : (e k).val = a := by simp [k]
  have hkj : (e k).val ∈ j.val := he ▸ ha
  have hk : M k j * u k ≠ 0 := mul_ne_zero (pos k j hkj).ne' (by rwa [← we,he])
  obtain ⟨⟨p,_,hp⟩,⟨q,_,hq⟩⟩ := opposite_signs univ (fun k => M k j * u k)
    hsum ⟨k,mem_univ _,hk⟩
  have hp' : (e p).val ∈ j.val := by
    by_contra h
    simp [zero p j h] at hp
  have hq' : (e q).val ∈ j.val := by
    by_contra h
    simp [zero q j h] at hq
  exact ⟨⟨(e p).val,hp', (we p).trans_gt ((mul_pos_iff_of_pos_left (pos p j hp')).mp hp)⟩,
    ⟨(e q).val,hq', (we q).trans_lt (neg_of_mul_neg_right hq (pos q j hq').le)⟩⟩

end Erdos151.DetExtremal


namespace Erdos151.DetExtremal

/-- All perfect matchings of a sign-nonsingular positive support have the same
permutation sign. The interpolation stays strictly positive on the support
for interior parameters, even when neither endpoint uses an entry. -/
theorem sign_coherent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → Prop) [DecidableRel A]
    (nonsing : ∀ M : Matrix ι ι ℝ, (∀ i j, A i j → 0 < M i j) →
      (∀ i j, ¬ A i j → M i j = 0) → M.det ≠ 0)
    (σ τ : Equiv.Perm ι) (hσ : ∀ j, A (σ j) j) (hτ : ∀ j, A (τ j) j) :
    Equiv.Perm.sign σ = Equiv.Perm.sign τ := by
  let P (π : Equiv.Perm ι) := (1 : Matrix ι ι ℝ).submatrix id π
  let B : Matrix ι ι ℝ := Matrix.of fun i j => if A i j then 1 else 0
  let M (t : ℝ) := (1-t) • P σ + t • P τ + (t*(1-t)) • B
  have pentry (π : Equiv.Perm ι) (i j : ι) : P π i j = if i = π j then 1 else 0 := by
    simp [P, Matrix.submatrix_apply, Matrix.one_apply]
  have pnonneg (π : Equiv.Perm ι) (i j : ι) : 0 ≤ P π i j := by
    rw [pentry]; split <;> norm_num
  have Pdet (π : Equiv.Perm ι) : (P π).det = ((Equiv.Perm.sign π : ℤ) : ℝ) := by
    simp [P, Matrix.det_permute']
  have end0 : (M 0).det = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by simpa [M] using Pdet σ
  have end1 : (M 1).det = ((Equiv.Perm.sign τ : ℤ) : ℝ) := by simpa [M] using Pdet τ
  have cont : Continuous (fun t => (M t).det) := by
    apply Continuous.matrix_det
    unfold M
    fun_prop
  have nonzero (t : ℝ) (ht : t ∈ Set.Ioo 0 1) : (M t).det ≠ 0 := by
    apply nonsing
    · intro i j hij
      simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, B, Matrix.of_apply, if_pos hij, mul_one]
      exact add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (pnonneg σ i j))
          (mul_nonneg ht.1.le (pnonneg τ i j))) (mul_pos ht.1 (sub_pos.mpr ht.2))
    · intro i j hij
      have h1 : i ≠ σ j := fun h => hij (h ▸ hσ j)
      have h2 : i ≠ τ j := fun h => hij (h ▸ hτ j)
      simp [M, Matrix.add_apply, Matrix.smul_apply, pentry, h1, h2, B, hij]
  have noRoot : ¬ (0 : ℝ) ∈ (fun t => (M t).det) '' Set.Ioo 0 1 := by
    rintro ⟨t, ht, hz⟩
    exact nonzero t ht hz
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h' | h'
  · exact h.trans h'.symm
  · exfalso
    apply noRoot
    apply intermediate_value_Ioo' zero_le_one cont.continuousOn
    norm_num [Set.mem_Ioo, end0, end1, h, h']
  · exfalso
    apply noRoot
    apply intermediate_value_Ioo zero_le_one cont.continuousOn
    norm_num [Set.mem_Ioo, end0, end1, h, h']
  · exact h.trans h'.symm

end Erdos151.DetExtremal


theorem signCoherent_abs_det_eq_permanent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → ι → Prop) [DecidableRel S]
    (h : ∀ p q : Equiv.Perm ι, (∀ j, S (p j) j) → (∀ j, S (q j) j) →
      (Equiv.Perm.sign p : ℤ) = (Equiv.Perm.sign q : ℤ)) :
    let A : Matrix ι ι ℤ := fun i j => if S i j then 1 else 0
    |A.det| = A.permanent := by
  classical
  let A : Matrix ι ι ℤ := fun i j => if S i j then 1 else 0
  change |A.det| = A.permanent
  obtain ⟨u, hu⟩ : ∃ u : ℤˣ, ∀ p : Equiv.Perm ι, (∀ j, S (p j) j) →
      (Equiv.Perm.sign p : ℤ) = (u : ℤ) := by
    by_cases hex : ∃ q : Equiv.Perm ι, ∀ j, S (q j) j
    · obtain ⟨q, hq⟩ := hex
      exact ⟨Equiv.Perm.sign q, fun p hp => h p q hp hq⟩
    · exact ⟨1, fun p hp => (hex ⟨p, hp⟩).elim⟩
  have hdet : A.det = (u : ℤ) * A.permanent := by
    rw [Matrix.det_apply', Matrix.permanent, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : ∀ j, S (p j) j
    · simp [hu p hp]
    · obtain ⟨j, hj⟩ := not_forall.mp hp
      have hz : ∏ i, A (p i) i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [A, hj])
      simp [hz]
  have hnonneg : 0 ≤ A.permanent := by
    apply Finset.sum_nonneg
    intro p _
    apply Finset.prod_nonneg
    intro i _
    by_cases hs : S (p i) i <;> simp [A, hs]
  rw [hdet, abs_mul, abs_of_nonneg hnonneg]
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp


theorem OMA.solution : OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1.H1 := by
  classical
  intro α _ L _ _ bad minimal e
  let S (i j : ↥L) : Prop := (e i).val ∈ j.val
  apply signCoherent_abs_det_eq_permanent S
  intro σ τ hσ hτ
  exact congrArg (fun z : ℤˣ => (z : ℤ))
    (Erdos151.DetExtremal.sign_coherent S
      (Erdos151.DetExtremal.weighted_incidence_nonsingular L bad minimal e) σ τ hσ hτ)
