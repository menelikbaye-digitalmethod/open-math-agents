import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R1_H2_R1
import Mathlib

-- Apply the singular-sample estimate at its observed density. A hyperplane
-- of monomial evaluation vectors gives a polynomial through the same points.
-- Singular-sample averaging by @cristian-frunze, PR #71415.
-- Polynomial realization and the subtype counting bijection by @bennybuoy, PR #70017.
open EuclideanGeometry MvPolynomial
open scoped Classical

namespace SingularSample

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

/-- A kernel vector of a singular matrix (zero otherwise). -/
noncomputable def kerVec (M : Matrix I I ℝ) : I → ℝ :=
  if h : M.det = 0 then Classical.choose (Matrix.exists_mulVec_eq_zero_iff.mpr h) else 0

theorem kerVec_spec (M : Matrix I I ℝ) (h : M.det = 0) :
    kerVec M ≠ 0 ∧ M.mulVec (kerVec M) = 0 := by
  unfold kerVec
  rw [dif_pos h]
  exact Classical.choose_spec (Matrix.exists_mulVec_eq_zero_iff.mpr h)

/-- The normal of a hyperplane through all rows of the sample `u` except row `i`. -/
noncomputable def hyp (v : X → I → ℝ) (i : I) (u : I → X) : I → ℝ :=
  kerVec (Matrix.updateRow (Matrix.of (fun k => v (u k))) i 0)

theorem hyp_det (v : X → I → ℝ) (i : I) (u : I → X) :
    (Matrix.updateRow (Matrix.of (fun k => v (u k))) i 0).det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp)

theorem hyp_ne (v : X → I → ℝ) (i : I) (u : I → X) : hyp v i u ≠ 0 :=
  (kerVec_spec _ (hyp_det v i u)).1

theorem hyp_orth (v : X → I → ℝ) (i : I) (u : I → X) (k : I) (hk : k ≠ i) :
    ∑ j, hyp v i u j * v (u k) j = 0 := by
  have h := congrFun (kerVec_spec _ (hyp_det v i u)).2 k
  simp only [Matrix.mulVec, dotProduct, Matrix.updateRow_ne hk, Matrix.of_apply,
    Pi.zero_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem hyp_update (v : X → I → ℝ) (i : I) (u : I → X) (x : X) :
    hyp v i (Function.update u i x) = hyp v i u := by
  unfold hyp
  congr 1
  ext k j
  by_cases hk : k = i
  · subst hk; simp
  · simp [Matrix.updateRow_ne hk, Function.update_of_ne hk]

theorem exists_row (v : X → I → ℝ) (u : I → X) (h : (Matrix.of (fun k => v (u k))).det = 0) :
    ∃ i, ∑ j, hyp v i u j * v (u i) j = 0 := by
  obtain ⟨c, hc, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  refine ⟨i, ?_⟩
  have hcol : ∀ j, ∑ k, c k * v (u k) j = 0 := fun j => by
    have := congrFun hcM j
    simpa [Matrix.vecMul, dotProduct] using this
  have h1 : ∑ k, c k * ∑ j, hyp v i u j * v (u k) j = 0 := by
    calc ∑ k, c k * ∑ j, hyp v i u j * v (u k) j
        = ∑ j, hyp v i u j * ∑ k, c k * v (u k) j := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
      _ = 0 := by simp [hcol]
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [hyp_orth v i u k hk, mul_zero])
    (by simp)] at h1
  exact (mul_eq_zero.mp h1).resolve_left hi

theorem count_row (v : X → I → ℝ) (i : I) :
    Fintype.card X * (Finset.univ.filter (fun u : I → X => ∑ j, hyp v i u j * v (u i) j = 0)).card =
      ∑ u : I → X, (Finset.univ.filter (fun x : X => ∑ j, hyp v i u j * v x j = 0)).card := by
  classical
  let φ : (I → X) × X → (I → X) × X := fun p => (Function.update p.1 i p.2, p.1 i)
  have hφ : Function.Involutive φ := by
    rintro ⟨u, x⟩
    simp [φ]
  have key : ∑ p : (I → X) × X, (if ∑ j, hyp v i p.1 j * v p.2 j = 0 then 1 else 0 : ℕ)
      = ∑ p : (I → X) × X, (if ∑ j, hyp v i p.1 j * v (p.1 i) j = 0 then 1 else 0 : ℕ) := by
    refine Fintype.sum_equiv (hφ.toPerm φ) _ _ (fun p => ?_)
    simp [φ, hyp_update]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at key
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at key
  rw [Finset.card_filter, Finset.mul_sum]
  simp only [Finset.card_filter]
  rw [key]

end SingularSample

open SingularSample in
private theorem hyperplaneMass :
  ∀ (I X : Type) [Fintype I] [Nonempty I] [DecidableEq I] [Fintype X]
    (v : X → I → ℝ) (α : ℝ), 0 < α →
    α * (Fintype.card X : ℝ)^(Fintype.card I) ≤
      (Finset.univ.filter (fun u : I → X => (Matrix.of (fun i => v (u i))).det = 0)).card →
    ∃ w : I → ℝ, w ≠ 0 ∧
      (α / Fintype.card I) * Fintype.card X ≤
        (Finset.univ.filter (fun x : X => ∑ j, w j * v x j = 0)).card := by
  intro I X _ _ _ _ v α hα hsing
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hn : 0 < Fintype.card I := Fintype.card_pos
  have hnR : (0 : ℝ) < Fintype.card I := by exact_mod_cast hn
  have i0 : I := Classical.arbitrary I
  rcases (Fintype.card X).eq_zero_or_pos with hN | hN
  · have h := hcon (fun _ => 1) (Function.ne_iff.mpr ⟨i0, one_ne_zero⟩)
    rw [hN, Nat.cast_zero, mul_zero] at h
    exact absurd h (not_lt.mpr (Nat.cast_nonneg _))
  have hNR : (0 : ℝ) < Fintype.card X := by exact_mod_cast hN
  have : Nonempty X := Fintype.card_pos_iff.mp hN
  set n := Fintype.card I with hn_def
  set N := Fintype.card X with hN_def
  -- one row
  have hrow : ∀ i : I, ((Finset.univ.filter
      (fun u : I → X => ∑ j, hyp v i u j * v (u i) j = 0)).card : ℝ) <
        α / n * (N : ℝ) ^ n := by
    intro i
    have hc := count_row v i
    have hcR : (N : ℝ) * ((Finset.univ.filter
        (fun u : I → X => ∑ j, hyp v i u j * v (u i) j = 0)).card : ℝ) =
        ∑ u : I → X, ((Finset.univ.filter (fun x : X => ∑ j, hyp v i u j * v x j = 0)).card : ℝ) := by
      exact_mod_cast hc
    have hlt : ∑ u : I → X, ((Finset.univ.filter
        (fun x : X => ∑ j, hyp v i u j * v x j = 0)).card : ℝ) <
        ∑ _u : I → X, α / n * N :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun u _ => hcon (hyp v i u) (hyp_ne v i u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul] at hlt
    push_cast at hlt
    have : (N : ℝ) * ((Finset.univ.filter
        (fun u : I → X => ∑ j, hyp v i u j * v (u i) j = 0)).card : ℝ) <
        (N : ℝ) * (α / n * (N : ℝ) ^ n) := by
      rw [hcR]; linarith
    exact lt_of_mul_lt_mul_left this hNR.le
  -- cover
  have hcover : (Finset.univ.filter (fun u : I → X => (Matrix.of (fun i => v (u i))).det = 0)) ⊆
      Finset.univ.biUnion (fun i => Finset.univ.filter
        (fun u : I → X => ∑ j, hyp v i u j * v (u i) j = 0)) := by
    intro u hu
    obtain ⟨i, hi⟩ := exists_row v u (Finset.mem_filter.mp hu).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hle : ((Finset.univ.filter (fun u : I → X => (Matrix.of (fun i => v (u i))).det = 0)).card : ℝ)
      ≤ ∑ i : I, ((Finset.univ.filter
        (fun u : I → X => ∑ j, hyp v i u j * v (u i) j = 0)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hlt2 : ∑ i : I, ((Finset.univ.filter
        (fun u : I → X => ∑ j, hyp v i u j * v (u i) j = 0)).card : ℝ) <
      ∑ _i : I, α / n * (N : ℝ) ^ n :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hrow i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt2
  have heq : (n : ℝ) * (α / n * (N : ℝ) ^ n) = α * (N : ℝ) ^ n := by
    field_simp
  linarith

private lemma polynomial_of_weights {d : ℕ} (w : Fin (d+1) × Fin (d+1) → ℝ) (hw : w ≠ 0) :
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ 2*d ∧
      ∀ p : ℝ², eval (fun i => p i) G = ∑ j, w j * (p 0 ^ j.1.val * p 1 ^ j.2.val) := by
  classical
  let e (j : Fin (d+1) × Fin (d+1)) : Fin 2 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm ![j.1.val, j.2.val]
  have h0 (j) : e j 0 = j.1.val := by simp [e]
  have h1 (j) : e j 1 = j.2.val := by simp [e]
  have hinj : Function.Injective e := by
    intro j k h
    apply Prod.ext <;> apply Fin.ext
    · simpa only [h0] using congrArg (fun a : Fin 2 →₀ ℕ => a 0) h
    · simpa only [h1] using congrArg (fun a : Fin 2 →₀ ℕ => a 1) h
  let G : MvPolynomial (Fin 2) ℝ := ∑ j, monomial (e j) (w j)
  refine ⟨G, ?_, ?_, ?_⟩
  · intro hz
    apply hw
    funext j
    have hc := congrArg (coeff (e j)) hz
    simpa [G, coeff_sum, hinj.eq_iff] using hc
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_monomial_le (e j) (w j)).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    simp only [id_eq, h0, h1]
    have := j.1.isLt
    have := j.2.isLt
    omega
  · intro p
    dsimp [G]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, h0, h1]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R1_H2_R1.H2 := by
  classical
  intro r hr
  cases r with
  | zero => omega
  | succ d =>
    intro n S hSn hn
    let I := Fin (d + 1) × Fin (d + 1)
    let k := (d + 1) * (d + 1)
    let v (p : ↥S) (j : I) := p.val 0 ^ j.1.val * p.val 1 ^ j.2.val
    let bad := Finset.univ.filter (fun u : I → ↥S => (Matrix.of (fun i => v (u i))).det = 0)
    have hI : Fintype.card I = k := by simp [I, k]
    have hk : 0 < k := by dsimp [k]; positivity
    by_cases hzero : bad.card = 0
    · refine ⟨1, one_ne_zero, by simp, ?_⟩
      change (bad.card : ℝ) ≤ _
      rw [hzero, Nat.cast_zero]
      positivity
    obtain ⟨u, _⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
    have hS : 0 < S.card := Finset.card_pos.mpr ⟨(u (0,0)).val, (u (0,0)).property⟩
    have hSR : (0 : ℝ) < S.card := by exact_mod_cast hS
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    let α : ℝ := bad.card / ((S.card : ℝ)^(k-1) * S.card)
    have hα : 0 < α := by
      have hB : (0 : ℝ) < bad.card := by exact_mod_cast Nat.pos_of_ne_zero hzero
      dsimp [α]
      positivity
    have hpow : (S.card : ℝ)^k = (S.card : ℝ)^(k-1) * S.card := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have heq : α * (S.card : ℝ)^k = bad.card := by
      rw [hpow]
      exact div_mul_cancel₀ _ (by positivity)
    obtain ⟨w, hw, hm⟩ := hyperplaneMass I (↥S) v α hα (by
      simpa only [hI, Fintype.card_coe] using heq.le)
    obtain ⟨F, hF, hdeg, hev⟩ := polynomial_of_weights w hw
    let Z := S.filter (fun p => eval (fun i => p i) F = 0)
    have hc : (Finset.univ.filter (fun p : ↥S => ∑ j, w j * v p j = 0)).card = Z.card := by
      apply Finset.card_bij (fun p _ => p.val)
      · intro p hp
        exact Finset.mem_filter.mpr ⟨p.property, (hev p.val).trans (Finset.mem_filter.mp hp).2⟩
      · intro p _ q _ h
        exact Subtype.ext h
      · intro p hp
        obtain ⟨hpS,hpF⟩ := Finset.mem_filter.mp hp
        exact ⟨⟨p,hpS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hev p).symm.trans hpF⟩, rfl⟩
    have hmass : α / k * S.card ≤ (Z.card : ℝ) := by
      simpa only [hI, Fintype.card_coe, hc] using hm
    have hscale : α / k * S.card = (bad.card : ℝ) / ((k : ℝ) * (S.card : ℝ)^(k-1)) := by
      dsimp only [α]
      field_simp [hSR.ne', hkR.ne'] <;> ring
    rw [hscale] at hmass
    have hb := (div_le_iff₀ (by positivity : 0 < (k : ℝ) * (S.card : ℝ)^(k-1))).mp hmass
    refine ⟨F, hF, hdeg.trans (by omega), ?_⟩
    change (bad.card : ℝ) ≤ (k : ℝ) * (n : ℝ)^(k-1) * (Z.card : ℝ)
    calc
      _ ≤ (k : ℝ) * (S.card : ℝ)^(k-1) * Z.card := by simpa only [mul_comm (Z.card : ℝ)] using hb
      _ ≤ _ := by gcongr <;> exact_mod_cast hSn
