import OMAStatements.S_mo_159365
import Mathlib

namespace OMA.MO159365Proof
open OMA.S_mo_159365

lemma joint_nonneg {α : Type} {D M : ℕ} (f : α → Fin D → Fin M) (S : Finset α) (p : Fin M × Fin D) :
    0 ≤ joint f S p := by
  unfold joint
  apply div_nonneg
  · apply Finset.sum_nonneg; intro x _; split_ifs <;> norm_num
  · positivity

lemma sum_joint {α : Type} {D M : ℕ} (f : α → Fin D → Fin M) (S : Finset α) (hS : 0 < S.card)
    (hD : 0 < D) : ∑ p, joint f S p = 1 := by
  classical
  unfold joint
  rw [← Finset.sum_div, Fintype.sum_prod_type, Finset.sum_comm]
  have h1 : ∀ r : Fin D, (∑ y : Fin M, ∑ x ∈ S, if f x r = y then (1 : ℚ) else 0) = S.card := by
    intro r
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (S.card : ℚ) ≠ 0 := by positivity
  have : (D : ℚ) ≠ 0 := by positivity
  field_simp

lemma sum_target {D M : ℕ} (hM : 0 < M) (hD : 0 < D) : ∑ p : Fin M × Fin D, (target p : ℚ) = 1 := by
  unfold target
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  have : (M : ℚ) ≠ 0 := by positivity
  have : (D : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma upper (ℓ : ℕ) (ε : ℚ) (hε1 : ε < 1) (M D : ℕ) (hM : 0 < M) (hD : 0 < D) (α : Type)
    (f : α → Fin D → Fin M) (S : Finset α) (hS : S.card = 2 ^ ℓ)
    (h : tvd (joint f S) target ≤ ε) : (M : ℚ) ≤ (2 ^ ℓ : ℚ) / (1 - ε) := by
  classical
  have hSpos : 0 < S.card := by rw [hS]; positivity
  have hK : (S.card : ℚ) = 2 ^ ℓ := by rw [hS]; push_cast; ring
  set J := joint f S with hJ
  set T : Fin M × Fin D → ℚ := target with hT
  have hTv : ∀ p, T p = 1 / ((M : ℚ) * D) := fun p => rfl
  have hpt : ∀ p, J p + T p - 2 * (if J p = 0 then 0 else T p) ≤ |J p - T p| := by
    intro p
    split_ifs with h0
    · rw [h0]; simp [abs_neg]
      rw [abs_of_nonneg (by rw [hTv]; positivity)]
    · linarith [le_abs_self (J p - T p)]
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hpt p)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hJ, sum_joint f S hSpos hD, hT, sum_target hM hD] at hsum
  -- bound the support sum
  have hsupp : (∑ p, if J p = 0 then (0 : ℚ) else T p) ≤ (S.card : ℚ) / M := by
    have hite : ∀ p, (if J p = 0 then (0 : ℚ) else T p) = if ¬ J p = 0 then T p else 0 := by
      intro p; split_ifs <;> simp_all
    simp_rw [hite]
    rw [← Finset.sum_filter]
    have hsub : Finset.univ.filter (fun p => ¬ J p = 0) ⊆
        (S ×ˢ (Finset.univ : Finset (Fin D))).image (fun q => (f q.1 q.2, q.2)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      by_contra hnot
      apply hp
      rw [hJ]; unfold joint
      rw [div_eq_zero_iff]; left
      apply Finset.sum_eq_zero
      intro x hx
      rw [if_neg]
      intro hfx
      apply hnot
      exact Finset.mem_image.2 ⟨(x, p.2), Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩,
        by rw [hfx]⟩
    calc (∑ p ∈ Finset.univ.filter (fun p => ¬ J p = 0), T p)
        ≤ ∑ p ∈ (S ×ˢ (Finset.univ : Finset (Fin D))).image (fun q => (f q.1 q.2, q.2)), T p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by rw [hTv]; positivity)
      _ = (((S ×ˢ (Finset.univ : Finset (Fin D))).image (fun q => (f q.1 q.2, q.2))).card : ℚ) *
            (1 / ((M : ℚ) * D)) := by
          rw [Finset.sum_congr rfl (fun p _ => hTv p), Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((S.card * D : ℕ) : ℚ) * (1 / ((M : ℚ) * D)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := Finset.card_image_le (s := S ×ˢ (Finset.univ : Finset (Fin D)))
            (f := fun q => (f q.1 q.2, q.2))
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
      _ = (S.card : ℚ) / M := by
          have : (D : ℚ) ≠ 0 := by positivity
          have : (M : ℚ) ≠ 0 := by positivity
          push_cast; field_simp
  have htvd : 1 - (S.card : ℚ) / M ≤ tvd J T := by
    unfold tvd; linarith
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have h1 : 1 - (S.card : ℚ) / M ≤ ε := htvd.trans h
  rw [le_div_iff₀ (by linarith), ← hK]
  have : (S.card : ℚ) / M * M = S.card := by field_simp
  nlinarith


lemma count_eq {α : Type} [Fintype α] [DecidableEq α] (M : ℕ) (x x' : α) (hne : x ≠ x') :
    (M : ℚ) * ((Finset.univ.filter (fun h : α → Fin M => h x = h x')).card : ℚ) =
      (Fintype.card (α → Fin M) : ℚ) := by
  have e1 : (Finset.univ.filter (fun h : α → Fin M => h x = h x')).card =
      Fintype.card ({z : α // z ≠ x'} → Fin M) := by
    rw [← Fintype.card_subtype]
    apply Fintype.card_congr
    exact {
      toFun := fun h z => h.1 z.1
      invFun := fun g => ⟨fun z => if hz : z = x' then g ⟨x, hne⟩ else g ⟨z, hz⟩, by
        simp [hne]⟩
      left_inv := by
        intro h
        apply Subtype.ext
        funext z
        simp only
        split_ifs with hz
        · rw [hz, ← h.2]
        · rfl
      right_inv := by
        intro g
        funext z
        simp [z.2] }
  have hc : Fintype.card {z : α // z ≠ x'} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.2 ⟨x⟩
  rw [e1, Fintype.card_fun, Fintype.card_fun, hc]
  simp only [Fintype.card_fin]
  push_cast
  rw [← pow_succ']
  congr 1
  omega

lemma numeric (ℓ : ℕ) (ε : ℚ) (hε0 : 0 < ε) :
    ((achievableM ℓ ε : ℚ) - 1) / (4 * 2 ^ ℓ) ≤ ε ^ 2 := by
  set s := loss ε with hs
  have h2s : 1 / ε ≤ (2 : ℚ) ^ s := by
    have hr : ((1 / ε : ℚ) : ℝ) ≤ ((2 : ℚ) ^ s : ℚ) := by
      push_cast
      have hc : Real.logb 2 ((ε : ℝ)⁻¹) ≤ (s : ℝ) := by
        rw [hs]; unfold loss; exact Nat.le_ceil _
      have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε0
      calc (1 : ℝ) / (ε : ℝ) = (ε : ℝ)⁻¹ := by ring
        _ = (2 : ℝ) ^ Real.logb 2 ((ε : ℝ)⁻¹) := (Real.rpow_logb (by norm_num) (by norm_num)
            (by positivity)).symm
        _ ≤ (2 : ℝ) ^ (s : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
        _ = (2 : ℝ) ^ s := Real.rpow_natCast _ _
    exact_mod_cast hr
  unfold achievableM
  rw [← hs]
  by_cases hl : ℓ < 2 * s
  · rw [show ℓ - 2 * s = 0 by omega]
    simp; positivity
  · push_neg at hl
    have hsplit : (2 : ℚ) ^ ℓ = 2 ^ (ℓ - 2 * s) * (2 ^ s) ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hp : (0 : ℚ) < 2 ^ (ℓ - 2 * s) := by positivity
    have hq : (0 : ℚ) < 2 ^ s := by positivity
    push_cast
    rw [hsplit, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ ε * 2 ^ s := by
      rw [div_le_iff₀ hε0] at h2s; linarith
    have h2 : 1 ≤ ε ^ 2 * ((2 : ℚ) ^ s) ^ 2 := by nlinarith
    nlinarith

lemma achieve (ℓ : ℕ) (ε : ℚ) (hε0 : 0 < ε) (α : Type) [Fintype α] :
    ∃ D : ℕ, 0 < D ∧ ∃ f : α → Fin D → Fin (achievableM ℓ ε),
      ∀ S : Finset α, S.card = 2 ^ ℓ → tvd (joint f S) target ≤ ε := by
  classical
  set M := achievableM ℓ ε with hMdef
  have hM : 0 < M := by rw [hMdef]; unfold achievableM; positivity
  set D := Fintype.card (α → Fin M) with hDdef
  have hD : 0 < D := Fintype.card_pos_iff.2 ⟨fun _ => ⟨0, hM⟩⟩
  let e : Fin D ≃ (α → Fin M) := (Fintype.equivFin (α → Fin M)).symm
  refine ⟨D, hD, fun x r => e r x, ?_⟩
  intro S hS
  have hSpos : 0 < S.card := by rw [hS]; positivity
  set K : ℚ := (S.card : ℚ) with hKdef
  have hK0 : 0 < K := by rw [hKdef]; exact_mod_cast hSpos
  have hK2 : K = 2 ^ ℓ := by rw [hKdef, hS]; push_cast; ring
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  set P : Fin D → Fin M → ℚ := fun r y => (∑ x ∈ S, if e r x = y then (1 : ℚ) else 0) / K with hP
  set b : Fin M × Fin D → ℚ := fun p => P p.2 p.1 - 1 / M with hb
  -- tvd in terms of b
  have htvd : tvd (joint (fun x r => e r x) S) target = (∑ p, |b p|) / (2 * D) := by
    unfold tvd
    have : ∀ p : Fin M × Fin D, |joint (fun x r => e r x) S p - target p| = |b p| / D := by
      intro p
      rw [← abs_of_pos hDq, ← abs_div]
      congr 1
      simp only [joint, target, hb, hP, ← hKdef]
      field_simp
    rw [Finset.sum_congr rfl (fun p _ => this p), ← Finset.sum_div]
    field_simp
  -- row sums of P
  have hP1 : ∀ r, ∑ y, P r y = 1 := by
    intro r
    simp only [hP]
    rw [← Finset.sum_div, Finset.sum_comm]
    have : ∀ x ∈ S, (∑ y : Fin M, if e r x = y then (1 : ℚ) else 0) = 1 := by
      intro x _; simp [Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one, ← hKdef]
    exact div_self hK0.ne'
  -- collision counts
  have hcol : ∀ x x' : α, (∑ r : Fin D, if e r x = e r x' then (1 : ℚ) else 0) =
      if x = x' then (D : ℚ) else (D : ℚ) / M := by
    intro x x'
    rw [Equiv.sum_comp e (fun h => if h x = h x' then (1 : ℚ) else 0), Finset.sum_boole]
    split_ifs with hxx
    · subst hxx; simp [hDdef]
    · have := count_eq M x x' hxx
      rw [← hDdef] at this
      field_simp
      linarith
  have hP2 : ∑ r, ∑ y, P r y ^ 2 = (K * D + K * (K - 1) * D / M) / K ^ 2 := by
    have hsq : ∀ r y, P r y ^ 2 = (∑ x ∈ S, ∑ x' ∈ S,
        ((if e r x = y then (1 : ℚ) else 0) * (if e r x' = y then (1 : ℚ) else 0))) / K ^ 2 := by
      intro r y
      simp only [hP]
      rw [div_pow, sq, Finset.sum_mul_sum]
    simp_rw [hsq, ← Finset.sum_div]
    congr 1
    have hy : ∀ r x x', (∑ y : Fin M, ((if e r x = y then (1 : ℚ) else 0) *
        (if e r x' = y then (1 : ℚ) else 0))) = if e r x = e r x' then 1 else 0 := by
      intro r x x'
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp [eq_comm]
    calc ∑ r : Fin D, ∑ y : Fin M, ∑ x ∈ S, ∑ x' ∈ S, ((if e r x = y then (1 : ℚ) else 0) * (if e r x' = y then (1 : ℚ) else 0))
        = ∑ r : Fin D, ∑ x ∈ S, ∑ x' ∈ S, ∑ y : Fin M, ((if e r x = y then (1 : ℚ) else 0) * (if e r x' = y then (1 : ℚ) else 0)) := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_comm]
      _ = ∑ x ∈ S, ∑ r : Fin D, ∑ x' ∈ S, ∑ y : Fin M, ((if e r x = y then (1 : ℚ) else 0) * (if e r x' = y then (1 : ℚ) else 0)) := Finset.sum_comm
      _ = ∑ x ∈ S, ∑ x' ∈ S, ∑ r : Fin D, ∑ y : Fin M, ((if e r x = y then (1 : ℚ) else 0) * (if e r x' = y then (1 : ℚ) else 0)) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          exact Finset.sum_comm
      _ = ∑ x ∈ S, ∑ x' ∈ S, (if x = x' then (D : ℚ) else (D : ℚ) / M) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
          rw [← hcol]
          exact Finset.sum_congr rfl (fun r _ => hy r x x')
      _ = K * D + K * (K - 1) * D / M := by
          have : ∀ x ∈ S, (∑ x' ∈ S, (if x = x' then (D : ℚ) else (D : ℚ) / M)) =
              D + (K - 1) * D / M := by
            intro x hx
            have h1 : ∀ x', (if x = x' then (D : ℚ) else (D : ℚ) / M) =
                (D : ℚ) / M + (if x = x' then (D : ℚ) - D / M else 0) := by
              intro x'; split_ifs <;> ring
            simp_rw [h1]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hx, Finset.sum_const,
              nsmul_eq_mul, ← hKdef]
            ring
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, ← hKdef]
          ring
  have hb2 : ∑ p, b p ^ 2 = D * (M - 1) / (K * M) := by
    simp only [hb]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have : ∀ r : Fin D, ∑ y : Fin M, (P r y - 1 / M) ^ 2 = ∑ y, P r y ^ 2 - 1 / M := by
      intro r
      have e2 : ∀ y, (P r y - 1 / (M : ℚ)) ^ 2 = P r y ^ 2 - 2 / M * P r y + 1 / (M : ℚ) ^ 2 := by
        intro y; ring
      simp_rw [e2]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP1,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    rw [Finset.sum_congr rfl (fun r _ => this r), Finset.sum_sub_distrib, hP2,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hcs : (∑ p, |b p|) ^ 2 ≤ (D : ℚ) ^ 2 * (M - 1) / K := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M × Fin D)))
      (f := fun p => |b p|)
    simp only [sq_abs] at this
    rw [hb2, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    calc (∑ p, |b p|) ^ 2 ≤ ((M * D : ℕ) : ℚ) * (D * (M - 1) / (K * M)) := this
      _ = (D : ℚ) ^ 2 * (M - 1) / K := by push_cast; field_simp
  have hnum := numeric ℓ ε hε0
  rw [← hMdef, ← hK2] at hnum
  rw [htvd]
  have hnn : 0 ≤ (∑ p, |b p|) / (2 * D) := by positivity
  have hsq : ((∑ p, |b p|) / (2 * D)) ^ 2 ≤ ε ^ 2 := by
    rw [div_pow]
    rw [div_le_iff₀ (by positivity)]
    calc (∑ p, |b p|) ^ 2 ≤ (D : ℚ) ^ 2 * (M - 1) / K := hcs
      _ = ((M : ℚ) - 1) / (4 * K) * (2 * D) ^ 2 := by field_simp; ring
      _ ≤ ε ^ 2 * (2 * D) ^ 2 := by gcongr
  nlinarith [sq_nonneg ((∑ p, |b p|) / (2 * D) - ε), sq_nonneg ((∑ p, |b p|) / (2 * D) + ε)]

theorem solve : ∀ (ℓ : ℕ) (ε : ℚ), 0 < ε → ε < 1 →
      (∀ (α : Type) [Fintype α],
        ∃ (D : ℕ), 0 < D ∧ ∃ (f : α → Fin D → Fin (achievableM ℓ ε)),
          ∀ S : Finset α, S.card = 2 ^ ℓ →
            tvd (joint f S) target ≤ ε)
      ∧
      (∀ (M D : ℕ), 0 < M → 0 < D → ∀ (α : Type) (f : α → Fin D → Fin M),
        ∀ S : Finset α, S.card = 2 ^ ℓ →
          tvd (joint f S) target ≤ ε →
          (M : ℚ) ≤ (2 ^ ℓ : ℚ) / (1 - ε)) :=
  fun ℓ ε h0 h1 => ⟨fun α _ => achieve ℓ ε h0 α,
    fun M D hM hD α f S hS h => upper ℓ ε h1 M D hM hD α f S hS h⟩

end OMA.MO159365Proof

theorem OMA.solution : type_of% @OMA.S_mo_159365.main :=
  OMA.MO159365Proof.solve
