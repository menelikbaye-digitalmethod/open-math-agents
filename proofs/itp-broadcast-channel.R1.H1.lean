import OMAReductions.R_itp_broadcast_channel_R1

-- Step itp-broadcast-channel.R1.H1: hypothesis H1 of reduction itp-broadcast-channel.R1
-- Credit: @Balllvin
-- Proof of Marton's Coding Theorem (1979) via constant-composition random coding.

namespace OMA.MartonProof

open scoped BigOperators
open OMA.S_itp_broadcast_channel Filter Topology

/-! ### Section 1: Finite PMFs, Pushforwards, Entropy, Mutual Information -/

def IsPMF {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

lemma push_nonneg {α β : Type*} [Fintype α] (f : α → β) {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (b : β) : 0 ≤ push f p b := by
  classical
  unfold push
  exact Finset.sum_nonneg fun a _ => by split_ifs <;> [exact hp a; exact le_rfl]

lemma sum_push {α β : Type*} [Fintype α] [Fintype β] (f : α → β) (p : α → ℝ) :
    ∑ b : β, push f p b = ∑ a : α, p a := by
  classical
  unfold push
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp

lemma isPMF_push {α β : Type*} [Fintype α] [Fintype β] (f : α → β) {p : α → ℝ}
    (hp : IsPMF p) : IsPMF (push f p) :=
  ⟨push_nonneg f hp.1, (sum_push f p).trans hp.2⟩

lemma isPMF_le_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsPMF p) (a : α) :
    p a ≤ 1 := by
  calc p a ≤ ∑ a' : α, p a' := Finset.single_le_sum (fun a' _ => hp.1 a') (Finset.mem_univ a)
    _ = 1 := hp.2

lemma push_comp {α β γ : Type*} [Fintype α] [Fintype β] (g : β → γ) (f : α → β) (p : α → ℝ) :
    push g (push f p) = push (g ∘ f) p := by
  classical
  ext c
  unfold push
  have h0 : ∀ b : β, (if g b = c then ∑ a : α, if f a = b then p a else 0 else 0) =
      ∑ a : α, if g b = c then if f a = b then p a else 0 else 0 := fun b => by
    split_ifs <;> simp
  simp_rw [h0]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∀ b : β, (if g b = c then if f a = b then p a else 0 else 0) =
      if b = f a then if g (f a) = c then p a else 0 else 0 := by
    intro b
    by_cases hbf : b = f a
    · subst hbf; simp
    · have hfb : f a ≠ b := Ne.symm hbf
      rw [if_neg hbf, if_neg hfb]
      split_ifs <;> rfl
  simp_rw [h]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

lemma push_equiv_apply {α β : Type*} [Fintype α] (e : α ≃ β) (p : α → ℝ) (b : β) :
    push e p b = p (e.symm b) := by
  classical
  unfold push
  have h : ∀ a : α, (if e a = b then p a else 0) = if a = e.symm b then p a else 0 := by
    intro a
    simp [← e.eq_symm_apply]
  simp_rw [h]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

lemma ent_push_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : α → ℝ) :
    ent (push e p) = ent p := by
  unfold ent
  simp_rw [push_equiv_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

lemma ent_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsPMF p) : 0 ≤ ent p := by
  unfold ent
  refine Finset.sum_nonneg fun a _ => div_nonneg ?_ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact Real.negMulLog_nonneg (hp.1 a) (isPMF_le_one hp a)

lemma mi_pair_eq_add_cmi {Q U Y : Type*} [Fintype Q] [Fintype U] [Fintype Y]
    (p : (Q × U) × Y → ℝ) :
    mi p = mi (push (fun z => (z.1.1, z.2)) p) + cmi (push (fun z => (z.1.2, z.2, z.1.1)) p) := by
  unfold mi cmi
  simp only [push_comp]
  have h1 : ent (push (fun z : (Q × U) × Y => (z.1.2, z.1.1)) p) = ent (push Prod.fst p) := by
    have hcomp : (fun z : (Q × U) × Y => (z.1.2, z.1.1)) =
        (Equiv.prodComm Q U) ∘ Prod.fst := rfl
    rw [hcomp, ← push_comp, ent_push_equiv]
  have h2 : ent (push (fun z : (Q × U) × Y => (z.2, z.1.1)) p) =
      ent (push (fun z : (Q × U) × Y => (z.1.1, z.2)) p) := by
    have hcomp : (fun z : (Q × U) × Y => (z.2, z.1.1)) =
        (Equiv.prodComm Q Y) ∘ (fun z => (z.1.1, z.2)) := rfl
    rw [hcomp, ← push_comp, ent_push_equiv]
  have h3 : ent (push (fun z : (Q × U) × Y => (z.1.2, z.2, z.1.1)) p) = ent p := by
    let e : ((Q × U) × Y) ≃ (U × Y × Q) :=
      { toFun := fun z => (z.1.2, z.2, z.1.1)
        invFun := fun z => ((z.2.2, z.1), z.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    exact ent_push_equiv e p
  have h4 : (Prod.fst ∘ fun z : (Q × U) × Y => (z.1.1, z.2)) =
      ((fun t : U × Y × Q => t.2.2) ∘ fun z => (z.1.2, z.2, z.1.1)) := rfl
  have h5 : (Prod.snd ∘ fun z : (Q × U) × Y => (z.1.1, z.2)) = Prod.snd := rfl
  change ent (push Prod.fst p) + ent (push Prod.snd p) - ent p =
    ent (push (Prod.fst ∘ fun z => (z.1.1, z.2)) p) +
      ent (push (Prod.snd ∘ fun z => (z.1.1, z.2)) p) -
      ent (push (fun z => (z.1.1, z.2)) p) +
    (ent (push (fun z => (z.1.2, z.1.1)) p) +
      ent (push (fun z => (z.2, z.1.1)) p) -
      ent (push (fun z => (z.1.2, z.2, z.1.1)) p) -
      ent (push ((fun t : U × Y × Q => t.2.2) ∘ fun z => (z.1.2, z.2, z.1.1)) p))
  rw [h1, h2, h3, h4, h5]
  ring

lemma push_eq_zero_imp {α β : Type*} [Fintype α] (f : α → β) {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) {a : α} (h0 : push f p (f a) = 0) : p a = 0 := by
  classical
  have hle : p a ≤ push f p (f a) := by
    unfold push
    calc p a = (if f a = f a then p a else 0) := by simp
      _ ≤ ∑ a' : α, if f a' = f a then p a' else 0 :=
        Finset.single_le_sum (f := fun a' => if f a' = f a then p a' else 0)
          (fun a' _ => by split_ifs <;> [exact hp a'; exact le_rfl])
          (Finset.mem_univ a)
  linarith [hp a]

lemma sum_negMulLog_push {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (f : α → β) :
    ∑ b : β, Real.negMulLog (push f p b) =
      ∑ a : α, if 0 < p a then -(p a * Real.log (push f p (f a))) else 0 := by
  classical
  simp_rw [Real.negMulLog]
  have h1 : ∀ b : β, -push f p b * Real.log (push f p b) =
      ∑ a : α, if f a = b then -(p a * Real.log (push f p b)) else 0 := by
    intro b
    unfold push
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : (∑ b : β, if f a = b then -(p a * Real.log (push f p b)) else 0) =
      -(p a * Real.log (push f p (f a))) := by
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_univ _)]
  rw [h2]
  by_cases ha : 0 < p a
  · rw [if_pos ha]
  · have h0 : p a = 0 := le_antisymm (not_lt.mp ha) (hp a)
    rw [if_neg ha, h0]
    ring

lemma cmi_nonneg {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {p : A × B × C → ℝ} (hp : IsPMF p) : 0 ≤ cmi p := by
  classical
  unfold cmi ent
  let pAC := push (fun t : A × B × C => (t.1, t.2.2)) p
  let pBC := push (fun t : A × B × C => (t.2.1, t.2.2)) p
  let pC := push (fun t : A × B × C => t.2.2) p
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h_p : ∑ t : A × B × C, Real.negMulLog (p t) =
      ∑ t : A × B × C, if 0 < p t then -(p t * Real.log (p t)) else 0 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : 0 < p t
    · simp [ht, Real.negMulLog]
    · have h0 : p t = 0 := le_antisymm (not_lt.mp ht) (hp.1 t)
      rw [if_neg ht, h0, Real.negMulLog]
      ring
  have h_eq :
      (∑ x, Real.negMulLog (pAC x) / Real.log 2) +
      (∑ x, Real.negMulLog (pBC x) / Real.log 2) -
      (∑ x, Real.negMulLog (p x) / Real.log 2) -
      (∑ x, Real.negMulLog (pC x) / Real.log 2) =
      (∑ t : A × B × C,
        if 0 < p t then
          p t * Real.log (p t * pC t.2.2 / (pAC (t.1, t.2.2) * pBC (t.2.1, t.2.2)))
        else 0) / Real.log 2 := by
    rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div,
      ← add_div, ← sub_div, ← sub_div]
    congr 1
    rw [sum_negMulLog_push hp.1 (fun t : A × B × C => (t.1, t.2.2)),
      sum_negMulLog_push hp.1 (fun t : A × B × C => (t.2.1, t.2.2)),
      h_p, sum_negMulLog_push hp.1 (fun t : A × B × C => t.2.2)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : 0 < p t
    · simp only [ht, ↓reduceIte]
      have hpAC : 0 < pAC (t.1, t.2.2) := lt_of_le_of_ne
        (push_nonneg _ hp.1 _) (Ne.symm fun h0 => ne_of_gt ht (push_eq_zero_imp _ hp.1 h0))
      have hpBC : 0 < pBC (t.2.1, t.2.2) := lt_of_le_of_ne
        (push_nonneg _ hp.1 _) (Ne.symm fun h0 => ne_of_gt ht (push_eq_zero_imp _ hp.1 h0))
      have hpC : 0 < pC t.2.2 := lt_of_le_of_ne
        (push_nonneg _ hp.1 _) (Ne.symm fun h0 => ne_of_gt ht (push_eq_zero_imp _ hp.1 h0))
      rw [Real.log_div (mul_pos ht hpC).ne' (mul_pos hpAC hpBC).ne',
        Real.log_mul ht.ne' hpC.ne', Real.log_mul hpAC.ne' hpBC.ne']
      ring
    · simp [ht]
  change 0 ≤ (∑ x, Real.negMulLog (pAC x) / Real.log 2) +
    (∑ x, Real.negMulLog (pBC x) / Real.log 2) -
    (∑ x, Real.negMulLog (p x) / Real.log 2) -
    (∑ x, Real.negMulLog (pC x) / Real.log 2)
  rw [h_eq]
  refine div_nonneg ?_ hlog2.le
  have hgibbs : ∑ t : A × B × C,
      (if 0 < p t then
        p t * (pAC (t.1, t.2.2) * pBC (t.2.1, t.2.2) / (p t * pC t.2.2) - 1)
      else 0) ≤ 0 := by
    have hterm : ∀ t : A × B × C,
        (if 0 < p t then
          p t * (pAC (t.1, t.2.2) * pBC (t.2.1, t.2.2) / (p t * pC t.2.2) - 1)
        else 0) ≤
        (if 0 < pC t.2.2 then pAC (t.1, t.2.2) * pBC (t.2.1, t.2.2) / pC t.2.2 else 0) - p t := by
      intro t
      by_cases ht : 0 < p t
      · have hpC : 0 < pC t.2.2 := lt_of_le_of_ne
          (push_nonneg _ hp.1 _) (Ne.symm fun h0 => ne_of_gt ht (push_eq_zero_imp _ hp.1 h0))
        rw [if_pos ht, if_pos hpC]
        have hcalc : p t * (pAC (t.1, t.2.2) * pBC (t.2.1, t.2.2) / (p t * pC t.2.2) - 1) =
            pAC (t.1, t.2.2) * pBC (t.2.1, t.2.2) / pC t.2.2 - p t := by
          field_simp [ht.ne', hpC.ne']
        linarith
      · have h0 : p t = 0 := le_antisymm (not_lt.mp ht) (hp.1 t)
        rw [if_neg ht, h0, sub_zero]
        split_ifs with hpC
        · exact div_nonneg (mul_nonneg (push_nonneg _ hp.1 _) (push_nonneg _ hp.1 _)) hpC.le
        · exact le_rfl
    calc ∑ t : A × B × C, (if 0 < p t then
            p t * (pAC (t.1, t.2.2) * pBC (t.2.1, t.2.2) / (p t * pC t.2.2) - 1) else 0)
        ≤ ∑ t : A × B × C,
            ((if 0 < pC t.2.2 then pAC (t.1, t.2.2) * pBC (t.2.1, t.2.2) / pC t.2.2 else 0) - p t) :=
          Finset.sum_le_sum fun t _ => hterm t
      _ = (∑ t : A × B × C,
            if 0 < pC t.2.2 then pAC (t.1, t.2.2) * pBC (t.2.1, t.2.2) / pC t.2.2 else 0) -
          ∑ t : A × B × C, p t := Finset.sum_sub_distrib _ _
      _ = (∑ c : C, if 0 < pC c then
            ((∑ a : A, pAC (a, c)) * (∑ b : B, pBC (b, c))) / pC c else 0) - 1 := by
          rw [hp.2]
          congr 1
          simp_rw [Fintype.sum_prod_type]
          simp_rw [Finset.sum_comm (s := Finset.univ (α := B))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hc : 0 < pC c
          · simp only [hc, ↓reduceIte, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
          · simp [hc]
      _ = (∑ c : C, if 0 < pC c then pC c else 0) - 1 := by
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs with hc
          · have hA : ∑ a : A, pAC (a, c) = pC c := by
              have hcomp : pC = push Prod.snd pAC := by
                change push (fun t : A × B × C => t.2.2) p =
                  push Prod.snd (push (fun t : A × B × C => (t.1, t.2.2)) p)
                rw [push_comp]; rfl
              rw [hcomp]
              unfold push
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun a _ => ?_
              simp
            have hB : ∑ b : B, pBC (b, c) = pC c := by
              have hcomp : pC = push Prod.snd pBC := by
                change push (fun t : A × B × C => t.2.2) p =
                  push Prod.snd (push (fun t : A × B × C => (t.2.1, t.2.2)) p)
                rw [push_comp]; rfl
              rw [hcomp]
              unfold push
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp
            rw [hA, hB]
            field_simp [hc.ne']
          · rfl
      _ = (∑ c : C, pC c) - 1 := by
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs with hc
          · rfl
          · exact (le_antisymm (not_lt.mp hc) (push_nonneg _ hp.1 c)).symm
      _ = 0 := by rw [sum_push, hp.2, sub_self]
  have hneg : ∑ t : A × B × C,
      (if 0 < p t then
        p t * Real.log (pAC (t.1, t.2.2) * pBC (t.2.1, t.2.2) / (p t * pC t.2.2))
      else 0) ≤ 0 := by
    calc ∑ t : A × B × C,
          (if 0 < p t then
            p t * Real.log (pAC (t.1, t.2.2) * pBC (t.2.1, t.2.2) / (p t * pC t.2.2))
          else 0)
        ≤ ∑ t : A × B × C,
          (if 0 < p t then
            p t * (pAC (t.1, t.2.2) * pBC (t.2.1, t.2.2) / (p t * pC t.2.2) - 1)
          else 0) := by
          refine Finset.sum_le_sum fun t _ => ?_
          by_cases ht : 0 < p t
          · simp only [ht, ↓reduceIte]
            have hpAC : 0 < pAC (t.1, t.2.2) := lt_of_le_of_ne
              (push_nonneg _ hp.1 _) (Ne.symm fun h0 => ne_of_gt ht (push_eq_zero_imp _ hp.1 h0))
            have hpBC : 0 < pBC (t.2.1, t.2.2) := lt_of_le_of_ne
              (push_nonneg _ hp.1 _) (Ne.symm fun h0 => ne_of_gt ht (push_eq_zero_imp _ hp.1 h0))
            have hpC : 0 < pC t.2.2 := lt_of_le_of_ne
              (push_nonneg _ hp.1 _) (Ne.symm fun h0 => ne_of_gt ht (push_eq_zero_imp _ hp.1 h0))
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos (mul_pos hpAC hpBC) (mul_pos ht hpC))) ht.le
          · simp [ht]
      _ ≤ 0 := hgibbs
  have hflip : ∑ t : A × B × C,
      (if 0 < p t then
        p t * Real.log (p t * pC t.2.2 / (pAC (t.1, t.2.2) * pBC (t.2.1, t.2.2)))
      else 0) =
      -(∑ t : A × B × C,
        if 0 < p t then
          p t * Real.log (pAC (t.1, t.2.2) * pBC (t.2.1, t.2.2) / (p t * pC t.2.2))
        else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : 0 < p t
    · simp only [ht, ↓reduceIte]
      rw [← mul_neg, ← Real.log_inv, inv_div]
    · simp [ht]
  linarith

lemma mi_nonneg {A B : Type*} [Fintype A] [Fintype B] {p : A × B → ℝ} (hp : IsPMF p) :
    0 ≤ mi p := by
  classical
  let q : A × B × Unit → ℝ := fun t => p (t.1, t.2.1)
  have hq : IsPMF q := by
    refine ⟨fun t => hp.1 _, ?_⟩
    simp_rw [Fintype.sum_prod_type]
    simpa [q] using (Fintype.sum_prod_type p).symm.trans hp.2
  have hcmi := cmi_nonneg hq
  have heq : cmi q = mi p := by
    unfold cmi mi
    have h1 : ent (push (fun t : A × B × Unit => (t.1, t.2.2)) q) = ent (push Prod.fst p) := by
      let e1 : (A × Unit) ≃ A := Equiv.prodPUnit A
      rw [← ent_push_equiv e1, push_comp]
      congr 1
      ext a
      unfold push
      simp_rw [Fintype.sum_prod_type]
      simp only [q, e1, Equiv.prodPUnit_apply, Function.comp_apply, Fintype.sum_unique]
    have h2 : ent (push (fun t : A × B × Unit => (t.2.1, t.2.2)) q) = ent (push Prod.snd p) := by
      let e2 : (B × Unit) ≃ B := Equiv.prodPUnit B
      rw [← ent_push_equiv e2, push_comp]
      congr 1
      ext b
      unfold push
      simp_rw [Fintype.sum_prod_type]
      simp only [q, e2, Equiv.prodPUnit_apply, Function.comp_apply, Fintype.sum_unique]
    have h3 : ent q = ent p := by
      let e3 : (A × B × Unit) ≃ (A × B) :=
        { toFun := fun t => (t.1, t.2.1)
          invFun := fun t => (t.1, t.2, ())
          left_inv := fun ⟨_, _, ()⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← ent_push_equiv e3]
      congr 1
      ext x
      rw [push_equiv_apply]
      rfl
    have h4 : ent (push (fun t : A × B × Unit => t.2.2) q) = 0 := by
      have hval : push (fun t : A × B × Unit => t.2.2) q () = 1 := by
        have hs := sum_push (fun t : A × B × Unit => t.2.2) q
        simpa [hq.2] using hs
      unfold ent
      simp [hval, Real.negMulLog]
    rw [h1, h2, h3, h4]
    ring
  linarith

lemma continuous_ent {α : Type*} [Fintype α] : Continuous (ent (α := α)) := by
  unfold ent
  refine continuous_finsetSum _ fun a _ => ?_
  exact (Real.continuous_negMulLog.comp (continuous_apply a)).div_const _

lemma continuous_push {α β : Type*} [Fintype α] (f : α → β) :
    Continuous (push f : (α → ℝ) → β → ℝ) := by
  classical
  refine continuous_pi fun b => ?_
  unfold push
  refine continuous_finsetSum _ fun a _ => ?_
  split_ifs
  · exact continuous_apply a
  · exact continuous_const

lemma continuous_mi {α β : Type*} [Fintype α] [Fintype β] :
    Continuous (mi (α := α) (β := β)) := by
  unfold mi
  exact ((continuous_ent.comp (continuous_push Prod.fst)).add
    (continuous_ent.comp (continuous_push Prod.snd))).sub continuous_ent

lemma continuous_cmi {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] :
    Continuous (cmi (α := α) (β := β) (γ := γ)) := by
  unfold cmi
  exact (((continuous_ent.comp (continuous_push _)).add
    (continuous_ent.comp (continuous_push _))).sub continuous_ent).sub
    (continuous_ent.comp (continuous_push _))

lemma exists_approx_type {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℝ} (hp : IsPMF p) {n : ℕ} (hn : 0 < n) :
    ∃ c : α → ℕ, (∑ a, c a = n) ∧ (∀ a, p a = 0 → c a = 0) ∧
      ∀ a, |(c a : ℝ) / (n : ℝ) - p a| ≤ (Fintype.card α : ℝ) / (n : ℝ) := by
  have hex : ∃ a₀ : α, 0 < p a₀ := by
    by_contra h
    push Not at h
    have h0 : ∑ a : α, p a = 0 :=
      Finset.sum_eq_zero fun a _ => le_antisymm (h a) (hp.1 a)
    linarith [hp.2]
  obtain ⟨a₀, ha₀⟩ := hex
  let rest : α → ℕ := fun a => if a = a₀ then 0 else Nat.floor ((n : ℝ) * p a)
  have hrest_le : ∑ a : α, rest a ≤ n := by
    have hreal : ((∑ a : α, rest a : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Nat.cast_sum]
      calc ∑ a : α, (rest a : ℝ)
          ≤ ∑ a : α, (n : ℝ) * p a := by
            refine Finset.sum_le_sum fun a _ => ?_
            dsimp [rest]
            split_ifs
            · simp only [Nat.cast_zero]
              exact mul_nonneg (Nat.cast_nonneg n) (hp.1 a)
            · exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hp.1 a))
        _ = (n : ℝ) * ∑ a : α, p a := (Finset.mul_sum _ _ _).symm
        _ = (n : ℝ) := by rw [hp.2, mul_one]
    exact_mod_cast hreal
  let c : α → ℕ := fun a => if a = a₀ then n - ∑ b : α, rest b else rest a
  have hsum : ∑ a : α, c a = n := by
    have hsplit : ∑ a : α, c a = c a₀ + ∑ a ∈ Finset.univ.erase a₀, c a :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ a₀)).symm
    have hrest_split : ∑ a : α, rest a = rest a₀ + ∑ a ∈ Finset.univ.erase a₀, rest a :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ a₀)).symm
    have hrest0 : rest a₀ = 0 := by simp [rest]
    have herase : ∑ a ∈ Finset.univ.erase a₀, c a = ∑ a ∈ Finset.univ.erase a₀, rest a :=
      Finset.sum_congr rfl fun a ha => by simp [c, (Finset.mem_erase.mp ha).1]
    rw [hsplit, herase]
    simp only [c, ↓reduceIte]
    omega
  refine ⟨c, hsum, ?_, ?_⟩
  · intro a hpa
    have hne : a ≠ a₀ := fun h => by rw [h] at hpa; linarith
    simp [c, rest, hne, hpa]
  · intro a
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcard : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
      have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₀⟩
      exact_mod_cast this
    by_cases ha : a = a₀
    · rw [ha]
      have hdiff : (c a₀ : ℝ) - (n : ℝ) * p a₀ =
          ∑ b ∈ Finset.univ.erase a₀, ((n : ℝ) * p b - (c b : ℝ)) := by
        have h1 : (c a₀ : ℝ) + ∑ b ∈ Finset.univ.erase a₀, (c b : ℝ) = (n : ℝ) := by
          rw [← Nat.cast_sum, ← Nat.cast_add, Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
          exact_mod_cast hsum
        have h2 : (n : ℝ) * p a₀ + ∑ b ∈ Finset.univ.erase a₀, (n : ℝ) * p b = (n : ℝ) := by
          rw [Finset.add_sum_erase _ (fun b => (n : ℝ) * p b) (Finset.mem_univ a₀),
            ← Finset.mul_sum, hp.2, mul_one]
        rw [Finset.sum_sub_distrib]
        linarith
      have hnonneg : 0 ≤ (c a₀ : ℝ) - (n : ℝ) * p a₀ := by
        rw [hdiff]
        refine Finset.sum_nonneg fun b hb => ?_
        have hne : b ≠ a₀ := (Finset.mem_erase.mp hb).1
        have hcb : c b = Nat.floor ((n : ℝ) * p b) := by simp [c, rest, hne]
        rw [hcb]
        linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hp.1 b))]
      have hle : (c a₀ : ℝ) - (n : ℝ) * p a₀ ≤ (Fintype.card α : ℝ) := by
        rw [hdiff]
        calc ∑ b ∈ Finset.univ.erase a₀, ((n : ℝ) * p b - (c b : ℝ))
            ≤ ∑ _b ∈ Finset.univ.erase a₀, (1 : ℝ) := by
              refine Finset.sum_le_sum fun b hb => ?_
              have hne : b ≠ a₀ := (Finset.mem_erase.mp hb).1
              have hcb : c b = Nat.floor ((n : ℝ) * p b) := by simp [c, rest, hne]
              rw [hcb]
              linarith [Nat.lt_floor_add_one ((n : ℝ) * p b)]
          _ = ((Finset.univ.erase a₀).card : ℝ) := by simp
          _ ≤ (Fintype.card α : ℝ) := by
              exact_mod_cast (Finset.card_le_univ (Finset.univ.erase a₀))
      rw [show (c a₀ : ℝ) / (n : ℝ) - p a₀ = ((c a₀ : ℝ) - (n : ℝ) * p a₀) / (n : ℝ) by
        field_simp [hnR.ne']]
      rw [abs_of_nonneg (div_nonneg hnonneg hnR.le)]
      exact div_le_div_of_nonneg_right hle hnR.le
    · have hcb : c a = Nat.floor ((n : ℝ) * p a) := by simp [c, rest, ha]
      have hfl1 : (c a : ℝ) ≤ (n : ℝ) * p a := by
        rw [hcb]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hp.1 a))
      have hfl2 : (n : ℝ) * p a < (c a : ℝ) + 1 := by
        rw [hcb]; exact Nat.lt_floor_add_one ((n : ℝ) * p a)
      rw [show (c a : ℝ) / (n : ℝ) - p a = ((c a : ℝ) - (n : ℝ) * p a) / (n : ℝ) by
        field_simp [hnR.ne'], abs_div, abs_of_pos hnR]
      refine div_le_div_of_nonneg_right ?_ hnR.le
      rw [abs_le]
      constructor <;> linarith

/-! ### Section 2: Method of Types (Fiber Counting and Zero-Stirling Bounds) -/

def countOf {α : Type*} [DecidableEq α] {n : ℕ} (s : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => s i = a)).card

def typeClass {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (c : α → ℕ) :
    Finset (Fin n → α) :=
  Finset.univ.filter (fun s : Fin n → α => ∀ a, countOf s a = c a)

noncomputable def typePMF {α : Type*} (n : ℕ) (c : α → ℕ) (a : α) : ℝ :=
  (c a : ℝ) / (n : ℝ)

def pushCount {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (c : α → ℕ) (b : β) : ℕ :=
  ∑ a : α, if f a = b then c a else 0

lemma isPMF_typePMF {α : Type*} [Fintype α] {n : ℕ} (hn : 0 < n) {c : α → ℕ}
    (hc : ∑ a, c a = n) : IsPMF (typePMF n c) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨fun a => div_nonneg (Nat.cast_nonneg _) hnR.le, ?_⟩
  unfold typePMF
  rw [← Finset.sum_div, ← Nat.cast_sum, hc, div_self hnR.ne']

lemma push_typePMF {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (n : ℕ) (c : α → ℕ) :
    push f (typePMF n c) = typePMF n (pushCount f c) := by
  classical
  ext b
  unfold push typePMF pushCount
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

lemma sum_countOf {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (s : Fin n → α) :
    ∑ a : α, countOf s a = n := by
  unfold countOf
  have h := Finset.card_eq_sum_card_fiberwise
    (f := s) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

lemma countOf_comp {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] {n : ℕ}
    (f : α → β) (s : Fin n → α) (b : β) :
    countOf (f ∘ s) b = pushCount f (countOf s) b := by
  unfold countOf pushCount
  change (Finset.univ.filter (fun i : Fin n => f (s i) = b)).card = _
  have h := Finset.card_eq_sum_card_fiberwise
    (f := s) (s := Finset.univ.filter (fun i : Fin n => f (s i) = b))
    (t := Finset.univ.filter (fun a : α => f a = b))
    (fun i hi => by simpa using hi)
  rw [h, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hfa : f a = b := (Finset.mem_filter.mp ha).2
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro hs
  rw [hs, hfa]

lemma countOf_comp_perm {α : Type*} [DecidableEq α] {n : ℕ}
    (s : Fin n → α) (σ : Equiv.Perm (Fin n)) (a : α) :
    countOf (s ∘ σ) a = countOf s a := by
  unfold countOf
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    simpa using hj

lemma exists_perm_of_same_counts {α : Type*} [DecidableEq α] {n : ℕ}
    {s₁ s₂ : Fin n → α} (h : ∀ a, countOf s₁ a = countOf s₂ a) :
    ∃ σ : Equiv.Perm (Fin n), s₂ = s₁ ∘ σ := by
  have hcard : ∀ a : α, Fintype.card {i : Fin n // s₂ i = a} =
      Fintype.card {i : Fin n // s₁ i = a} := by
    intro a
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (h a).symm
  let e : ∀ a : α, {i : Fin n // s₂ i = a} ≃ {i : Fin n // s₁ i = a} :=
    fun a => Fintype.equivOfCardEq (hcard a)
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv s₂).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv s₁))
  refine ⟨σ, ?_⟩
  ext i
  change s₂ i = s₁ ((e (s₂ i) ⟨i, rfl⟩).1)
  exact ((e (s₂ i) ⟨i, rfl⟩).2).symm

lemma card_typeClass_eq_mul_fiber {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} (f : α → β) (c : α → ℕ)
    {t : Fin n → β} (ht : t ∈ typeClass (n := n) (pushCount f c)) :
    (typeClass (n := n) c).card =
      (typeClass (n := n) (pushCount f c)).card *
        ((typeClass (n := n) c).filter (fun s => f ∘ s = t)).card := by
  have hfiber_eq : ∀ t' ∈ typeClass (n := n) (pushCount f c),
      ((typeClass (n := n) c).filter (fun s => f ∘ s = t')).card =
      ((typeClass (n := n) c).filter (fun s => f ∘ s = t)).card := by
    intro t' ht'
    have hcnt : ∀ b, countOf t b = countOf t' b := by
      intro b
      rw [(Finset.mem_filter.mp ht).2 b, (Finset.mem_filter.mp ht').2 b]
    obtain ⟨σ, hσ⟩ := exists_perm_of_same_counts hcnt
    refine Finset.card_bij (fun s _ => s ∘ σ.symm) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, typeClass, Finset.mem_univ, true_and] at hs ⊢
      refine ⟨fun a => by rw [countOf_comp_perm, hs.1 a], ?_⟩
      ext i
      have h1 := congrFun hs.2 (σ.symm i)
      have h2 := congrFun hσ (σ.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h2 ⊢
      rw [h1, h2]
    · intro s₁ _ s₂ _ h
      ext i
      have := congrFun h (σ i)
      simpa using this
    · intro s hs
      refine ⟨s ∘ σ, ?_, by ext i; simp⟩
      simp only [Finset.mem_filter, typeClass, Finset.mem_univ, true_and] at hs ⊢
      refine ⟨fun a => by rw [countOf_comp_perm, hs.1 a], ?_⟩
      ext i
      have h1 := congrFun hs.2 (σ i)
      have h2 := congrFun hσ i
      simp only [Function.comp_apply] at h1 h2 ⊢
      rw [h1, h2]
  have hmaps : ∀ s ∈ typeClass (n := n) c, f ∘ s ∈ typeClass (n := n) (pushCount f c) := by
    intro s hs
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    intro b
    rw [countOf_comp]
    unfold pushCount
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hs a]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [Finset.sum_congr rfl hfiber_eq, Finset.sum_const, smul_eq_mul]

lemma exists_seq_with_counts_finset {α : Type*} [DecidableEq α] (S : Finset α) (c : α → ℕ) :
    ∃ s : Fin (∑ a ∈ S, c a) → α, ∀ a, countOf s a = if a ∈ S then c a else 0 := by
  induction S using Finset.induction with
  | empty =>
    refine ⟨Fin.elim0, fun a => ?_⟩
    simp only [countOf, Finset.notMem_empty, ↓reduceIte, Finset.card_eq_zero]
    ext i
    exact Fin.elim0 i
  | insert x S hx ih =>
    obtain ⟨s₀, hs₀⟩ := ih
    rw [Finset.sum_insert hx]
    let s : Fin (c x + ∑ a ∈ S, c a) → α := Fin.addCases (fun _ => x) s₀
    refine ⟨s, fun a => ?_⟩
    unfold countOf
    have hsplit : (Finset.univ.filter (fun i : Fin (c x + ∑ b ∈ S, c b) => s i = a)).card =
        (Finset.univ.filter (fun i : Fin (c x) => x = a)).card +
        (Finset.univ.filter (fun i : Fin (∑ b ∈ S, c b) => s₀ i = a)).card := by
      have heq : (Finset.univ.filter (fun i : Fin (c x + ∑ b ∈ S, c b) => s i = a)) =
          (Finset.univ.filter (fun i : Fin (c x) => x = a)).map (Fin.castAddEmb _) ∪
          (Finset.univ.filter (fun i : Fin (∑ b ∈ S, c b) => s₀ i = a)).map (Fin.natAddEmb _) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
        cases i using Fin.addCases with
        | left j =>
          simp only [s, Fin.addCases_left]
          constructor
          · intro h; left; exact ⟨j, h, rfl⟩
          · rintro (⟨j', h, hj⟩ | ⟨k, _, hk⟩)
            · exact h
            · exfalso; have := congrArg Fin.val hk; simp at this; omega
        | right k =>
          simp only [s, Fin.addCases_right]
          constructor
          · intro h; right; exact ⟨k, h, rfl⟩
          · rintro (⟨j, _, hj⟩ | ⟨k', h, hk⟩)
            · exfalso; have := congrArg Fin.val hj; simp at this; omega
            · have hk' : k' = k := Fin.ext (by have := congrArg Fin.val hk; simp at this; omega)
              rw [← hk']; exact h
      rw [heq, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castAddEmb_apply, Fin.natAddEmb_apply] at h1 h2
      obtain ⟨j, _, rfl⟩ := h1
      obtain ⟨k, _, hk⟩ := h2
      have := congrArg Fin.val hk
      simp at this
      omega
    rw [hsplit]
    have h2 : (Finset.univ.filter (fun i : Fin (∑ b ∈ S, c b) => s₀ i = a)).card =
        if a ∈ S then c a else 0 := hs₀ a
    rw [h2]
    by_cases hax : a = x
    · subst hax
      simp [hx]
    · have hxa : x ≠ a := Ne.symm hax
      simp [hax, hxa]

lemma typeClass_nonempty {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    {c : α → ℕ} (hc : ∑ a, c a = n) : (typeClass (n := n) c).Nonempty := by
  obtain ⟨s₀, hs₀⟩ := exists_seq_with_counts_finset Finset.univ c
  let s : Fin n → α := fun i => s₀ (i.cast hc.symm)
  refine ⟨s, ?_⟩
  simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
  intro a
  have hcnt : countOf s a = countOf s₀ a := by
    unfold countOf
    refine Finset.card_bij (fun i _ => i.cast hc.symm) ?_ ?_ ?_
    · intro i hi
      simpa [s] using hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      exact ⟨j.cast hc, by simpa [s] using hj, by ext; simp⟩
  rw [hcnt, hs₀ a]
  simp

lemma card_typeClass_mul_prod_factorial {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    {c : α → ℕ} (hc : ∑ a, c a = n) :
    (typeClass (n := n) c).card * ∏ a : α, (c a).factorial = n.factorial := by
  obtain ⟨s₀, hs₀⟩ := typeClass_nonempty hc
  have hs₀c : ∀ a, countOf s₀ a = c a := (Finset.mem_filter.mp hs₀).2
  let φ : Equiv.Perm (Fin n) → Fin n → α := fun σ => s₀ ∘ σ
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), φ σ ∈ typeClass c := by
    intro σ _
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and, φ]
    intro a
    rw [countOf_comp_perm, hs₀c a]
  have hstab_card : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => s₀ ∘ σ = s₀)).card =
      ∏ a : α, (c a).factorial := by
    let Stab := {σ : Equiv.Perm (Fin n) // s₀ ∘ σ = s₀}
    let Fam := ∀ a : α, Equiv.Perm {i : Fin n // s₀ i = a}
    let e : Stab ≃ Fam :=
      { toFun := fun ⟨σ, hσ⟩ a =>
          { toFun := fun ⟨i, hi⟩ => ⟨σ i, by simpa [hi] using congrFun hσ i⟩
            invFun := fun ⟨i, hi⟩ => ⟨σ.symm i, by
              have := congrFun hσ (σ.symm i)
              simpa [hi] using this.symm⟩
            left_inv := fun ⟨i, _⟩ => by ext; simp
            right_inv := fun ⟨i, _⟩ => by ext; simp }
        invFun := fun π =>
          ⟨(Equiv.sigmaFiberEquiv s₀).symm.trans
            ((Equiv.sigmaCongrRight π).trans (Equiv.sigmaFiberEquiv s₀)), by
            ext i
            exact ((π (s₀ i) ⟨i, rfl⟩).2)⟩
        left_inv := fun ⟨σ, hσ⟩ => by
          ext i
          rfl
        right_inv := fun π => by
          ext a ⟨i, hi⟩
          subst hi
          rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Fintype.card_perm, Fintype.card_subtype]
    exact congrArg Nat.factorial (hs₀c a)
  have hfiber_eq : ∀ t ∈ typeClass c,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => φ σ = t)).card =
      ∏ a : α, (c a).factorial := by
    intro t ht
    have hcnt : ∀ a, countOf s₀ a = countOf t a := by
      intro a
      rw [hs₀c a, (Finset.mem_filter.mp ht).2 a]
    obtain ⟨τ, hτ⟩ := exists_perm_of_same_counts hcnt
    rw [← hstab_card]
    refine Finset.card_bij (fun σ _ => τ.symm.trans σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at hσ ⊢
      ext i
      have h1 := congrFun hσ (τ.symm i)
      have h2 := congrFun hτ (τ.symm i)
      simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] at h1 h2 ⊢
      rw [h1, h2]
    · intro σ₁ _ σ₂ _ h
      ext i
      have h1 : σ₁ i = σ₂ i := by
        have := congrFun (congrArg DFunLike.coe h) (τ i)
        simpa using this
      exact congrArg Fin.val h1
    · intro σ hσ
      refine ⟨τ.trans σ, ?_, by ext i; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at hσ ⊢
      ext i
      have h1 := congrFun hσ (τ i)
      have h2 := congrFun hτ i
      simp only [Function.comp_apply, Equiv.trans_apply] at h1 h2 ⊢
      rw [h1, h2]
  have htot := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_congr rfl hfiber_eq, Finset.sum_const, smul_eq_mul] at htot
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at htot
  exact htot.symm

lemma factorial_mul_pow_le (c d : ℕ) : c.factorial * c ^ d ≤ d.factorial * c ^ c := by
  by_cases h : c ≤ d
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    induction k with
    | zero => simp
    | succ k ih =>
      calc c.factorial * c ^ (c + (k + 1))
          = (c.factorial * c ^ (c + k)) * c := by rw [← Nat.add_assoc, pow_succ]; ring
        _ ≤ ((c + k).factorial * c ^ c) * (c + k + 1) :=
            Nat.mul_le_mul (ih (Nat.le_add_right c k)) (by omega)
        _ = (c + (k + 1)).factorial * c ^ c := by
            rw [← Nat.add_assoc, Nat.factorial_succ]; ring
  · push Not at h
    have hle : d ≤ c := h.le
    have haux : ∀ k : ℕ, k ≤ c → c.factorial ≤ (c - k).factorial * c ^ k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hstep : (c - k).factorial = (c - k) * (c - (k + 1)).factorial := by
          have : c - k = (c - (k + 1)) + 1 := by omega
          rw [this, Nat.factorial_succ]
        calc c.factorial
            ≤ (c - k).factorial * c ^ k := ih (by omega)
          _ = (c - (k + 1)).factorial * ((c - k) * c ^ k) := by rw [hstep]; ring
          _ ≤ (c - (k + 1)).factorial * (c * c ^ k) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le c k))
          _ = (c - (k + 1)).factorial * c ^ (k + 1) := by rw [pow_succ]; ring
    have h1 := haux (c - d) (Nat.sub_le c d)
    have hsub : c - (c - d) = d := Nat.sub_sub_self hle
    rw [hsub] at h1
    calc c.factorial * c ^ d
        ≤ (d.factorial * c ^ (c - d)) * c ^ d := Nat.mul_le_mul_right _ h1
      _ = d.factorial * c ^ ((c - d) + d) := by rw [mul_assoc, ← pow_add]
      _ = d.factorial * c ^ c := by rw [Nat.sub_add_cancel hle]

lemma prod_typePMF_on_seq {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (p : α → ℝ) (s : Fin n → α) :
    ∏ i : Fin n, p (s i) = ∏ a : α, (p a) ^ (countOf s a) := by
  have h := Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := s) (f := fun i => p (s i)) (fun _ _ => Finset.mem_univ _)
  rw [← h]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hcongr : ∏ i ∈ Finset.univ.filter (fun i : Fin n => s i = a), p (s i) =
      ∏ _i ∈ Finset.univ.filter (fun i : Fin n => s i = a), p a :=
    Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [hcongr, Finset.prod_const]
  rfl

lemma prod_typePMF_eq_two_pow_neg_ent {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 0 < n) (c : α → ℕ) :
    ∏ a : α, (typePMF n c a) ^ (c a) = (2 : ℝ) ^ (-(n : ℝ) * ent (typePMF n c)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold ent
  rw [Finset.mul_sum, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases hca : c a = 0
  · simp [typePMF, hca, Real.negMulLog]
  · have hpos : (0 : ℝ) < typePMF n c a :=
      div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hca)) hnR
    have hexp : -(n : ℝ) * (Real.negMulLog (typePMF n c a) / Real.log 2) =
        (c a : ℝ) * (Real.log (typePMF n c a) / Real.log 2) := by
      unfold Real.negMulLog typePMF
      field_simp [hnR.ne', hlog2.ne']
    rw [hexp, mul_comm (c a : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    congr 1
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [mul_div_cancel₀ _ hlog2.ne', Real.exp_log hpos]

lemma card_typeClass_le_two_pow_ent {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 0 < n) {c : α → ℕ} (hc : ∑ a, c a = n) :
    ((typeClass (n := n) c).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n c)) := by
  have hpmf := isPMF_typePMF hn hc
  have hsum1 : ∑ s : Fin n → α, ∏ i : Fin n, typePMF n c (s i) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hpmf.2]
  have hle : ∑ s ∈ typeClass (n := n) c, ∏ i : Fin n, typePMF n c (s i) ≤ 1 := by
    calc ∑ s ∈ typeClass (n := n) c, ∏ i : Fin n, typePMF n c (s i)
        ≤ ∑ s : Fin n → α, ∏ i : Fin n, typePMF n c (s i) :=
          Finset.sum_le_univ_sum_of_nonneg fun s => Finset.prod_nonneg fun i _ => hpmf.1 _
      _ = 1 := hsum1
  have hconst : ∑ s ∈ typeClass (n := n) c, ∏ i : Fin n, typePMF n c (s i) =
      ((typeClass (n := n) c).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ent (typePMF n c)) := by
    have hterm : ∀ s ∈ typeClass (n := n) c,
        ∏ i : Fin n, typePMF n c (s i) = (2 : ℝ) ^ (-(n : ℝ) * ent (typePMF n c)) := by
      intro s hs
      rw [prod_typePMF_on_seq]
      have hce : ∀ a, countOf s a = c a := (Finset.mem_filter.mp hs).2
      simp_rw [hce]
      exact prod_typePMF_eq_two_pow_neg_ent hn c
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hconst] at hle
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n c)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hmul : ((typeClass (n := n) c).card : ℝ) =
      (((typeClass (n := n) c).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ent (typePMF n c))) *
      (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n c)) := by
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  rw [hmul]
  nlinarith

lemma card_typeClass_ge_poly_two_pow_ent {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 0 < n) {c : α → ℕ} (hc : ∑ a, c a = n) :
    (((n + 1 : ℝ) ^ (Fintype.card α))⁻¹) * (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n c)) ≤
      ((typeClass (n := n) c).card : ℝ) := by
  have hpmf := isPMF_typePMF hn hc
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let allTypes : Finset (α → Fin (n + 1)) :=
    Finset.univ.filter (fun d : α → Fin (n + 1) => ∑ a : α, (d a).val = n)
  let seqType : (Fin n → α) → (α → Fin (n + 1)) :=
    fun s a => ⟨countOf s a, Nat.lt_succ_of_le (by
      calc countOf s a ≤ ∑ b, countOf s b :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        _ = n := sum_countOf s)⟩
  have hsum_all : ∑ d ∈ allTypes, ∑ s ∈ typeClass (n := n) (fun a => (d a).val),
      ∏ i : Fin n, typePMF n c (s i) = 1 := by
    have hmap : ∀ s ∈ (Finset.univ : Finset (Fin n → α)), seqType s ∈ allTypes := by
      intro s _
      simp [allTypes, seqType, sum_countOf]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := allTypes)
      (g := seqType) (f := fun s => ∏ i : Fin n, typePMF n c (s i)) hmap
    have hcongr : ∑ d ∈ allTypes, ∑ s ∈ typeClass (n := n) (fun a => (d a).val),
          ∏ i : Fin n, typePMF n c (s i) =
        ∑ d ∈ allTypes, ∑ s ∈ Finset.univ.filter (fun s : Fin n → α => seqType s = d),
          ∏ i : Fin n, typePMF n c (s i) := by
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext s
      simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and, seqType]
      constructor
      · intro h; ext a; exact h a
      · intro h a; exact congrArg Fin.val (congrFun h a)
    rw [hcongr, hfib, ← Fintype.prod_sum]
    simp [hpmf.2]
  have hmode : ∀ d ∈ allTypes,
      ∑ s ∈ typeClass (n := n) (fun a => (d a).val), ∏ i : Fin n, typePMF n c (s i) ≤
      ∑ s ∈ typeClass (n := n) c, ∏ i : Fin n, typePMF n c (s i) := by
    intro d hd
    have hds : ∑ a : α, (d a).val = n := (Finset.mem_filter.mp hd).2
    have h1 : ∑ s ∈ typeClass (n := n) (fun a => (d a).val), ∏ i : Fin n, typePMF n c (s i) =
        ((typeClass (n := n) (fun a => (d a).val)).card : ℝ) *
        ∏ a : α, (typePMF n c a) ^ ((d a).val) := by
      have ht : ∀ s ∈ typeClass (n := n) (fun a => (d a).val),
          ∏ i : Fin n, typePMF n c (s i) = ∏ a : α, (typePMF n c a) ^ ((d a).val) := by
        intro s hs
        rw [prod_typePMF_on_seq]
        exact Finset.prod_congr rfl fun a _ => by rw [(Finset.mem_filter.mp hs).2 a]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ s ∈ typeClass (n := n) c, ∏ i : Fin n, typePMF n c (s i) =
        ((typeClass (n := n) c).card : ℝ) * ∏ a : α, (typePMF n c a) ^ (c a) := by
      have ht : ∀ s ∈ typeClass (n := n) c,
          ∏ i : Fin n, typePMF n c (s i) = ∏ a : α, (typePMF n c a) ^ (c a) := by
        intro s hs
        rw [prod_typePMF_on_seq]
        exact Finset.prod_congr rfl fun a _ => by rw [(Finset.mem_filter.mp hs).2 a]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2]
    have hcard_d : ((typeClass (n := n) (fun a => (d a).val)).card : ℝ) *
        ∏ a : α, ((d a).val.factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast card_typeClass_mul_prod_factorial hds
    have hcard_c : ((typeClass (n := n) c).card : ℝ) *
        ∏ a : α, ((c a).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast card_typeClass_mul_prod_factorial hc
    have hprod_d_pos : (0 : ℝ) < ∏ a : α, ((d a).val.factorial : ℝ) :=
      Finset.prod_pos fun a _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hprod_c_pos : (0 : ℝ) < ∏ a : α, ((c a).factorial : ℝ) :=
      Finset.prod_pos fun a _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpow_d : ∏ a : α, (typePMF n c a) ^ ((d a).val) =
        (∏ a : α, (c a : ℝ) ^ ((d a).val)) / (n : ℝ) ^ n := by
      unfold typePMF
      simp_rw [div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hds]
    have hpow_c : ∏ a : α, (typePMF n c a) ^ (c a) =
        (∏ a : α, (c a : ℝ) ^ (c a)) / (n : ℝ) ^ n := by
      unfold typePMF
      simp_rw [div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hc]
    rw [hpow_d, hpow_c]
    have hnat : ∏ a : α, (c a).factorial * (c a) ^ ((d a).val) ≤
        ∏ a : α, (d a).val.factorial * (c a) ^ (c a) :=
      Finset.prod_le_prod' fun a _ => factorial_mul_pow_le (c a) (d a).val
    have hreal : (∏ a : α, ((c a).factorial : ℝ)) * (∏ a : α, (c a : ℝ) ^ ((d a).val)) ≤
        (∏ a : α, ((d a).val.factorial : ℝ)) * (∏ a : α, (c a : ℝ) ^ (c a)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact_mod_cast hnat
    have hTc : ((typeClass (n := n) c).card : ℝ) =
        (n.factorial : ℝ) / ∏ a : α, ((c a).factorial : ℝ) :=
      eq_div_of_mul_eq hprod_c_pos.ne' hcard_c
    have hTd : ((typeClass (n := n) (fun a => (d a).val)).card : ℝ) =
        (n.factorial : ℝ) / ∏ a : α, ((d a).val.factorial : ℝ) :=
      eq_div_of_mul_eq hprod_d_pos.ne' hcard_d
    rw [hTc, hTd]
    have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hnR n
    have hfac_nonneg : (0 : ℝ) ≤ (n.factorial : ℝ) := Nat.cast_nonneg _
    rw [div_mul_div_comm, div_mul_div_comm]
    rw [div_le_div_iff₀ (mul_pos hprod_d_pos hn_pow_pos) (mul_pos hprod_c_pos hn_pow_pos)]
    have hkey : ((n.factorial : ℝ) * (n : ℝ) ^ n) *
        ((∏ a : α, ((c a).factorial : ℝ)) * (∏ a : α, (c a : ℝ) ^ ((d a).val))) ≤
        ((n.factorial : ℝ) * (n : ℝ) ^ n) *
        ((∏ a : α, ((d a).val.factorial : ℝ)) * (∏ a : α, (c a : ℝ) ^ (c a))) :=
      mul_le_mul_of_nonneg_left hreal (mul_nonneg hfac_nonneg hn_pow_pos.le)
    linarith
  have h1le : (1 : ℝ) ≤ ((allTypes.card : ℝ)) *
      ∑ s ∈ typeClass (n := n) c, ∏ i : Fin n, typePMF n c (s i) := by
    calc (1 : ℝ)
        = ∑ d ∈ allTypes, ∑ s ∈ typeClass (n := n) (fun a => (d a).val),
            ∏ i : Fin n, typePMF n c (s i) := hsum_all.symm
      _ ≤ ∑ _d ∈ allTypes, ∑ s ∈ typeClass (n := n) c,
            ∏ i : Fin n, typePMF n c (s i) := Finset.sum_le_sum hmode
      _ = (allTypes.card : ℝ) * ∑ s ∈ typeClass (n := n) c,
            ∏ i : Fin n, typePMF n c (s i) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hconst : ∑ s ∈ typeClass (n := n) c, ∏ i : Fin n, typePMF n c (s i) =
      ((typeClass (n := n) c).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ent (typePMF n c)) := by
    have ht : ∀ s ∈ typeClass (n := n) c,
        ∏ i : Fin n, typePMF n c (s i) = (2 : ℝ) ^ (-(n : ℝ) * ent (typePMF n c)) := by
      intro s hs
      rw [prod_typePMF_on_seq]
      have hce : ∀ a, countOf s a = c a := (Finset.mem_filter.mp hs).2
      simp_rw [hce]
      exact prod_typePMF_eq_two_pow_neg_ent hn c
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
  rw [hconst] at h1le
  have hall_le : (allTypes.card : ℝ) ≤ (n + 1 : ℝ) ^ (Fintype.card α) := by
    have hnat : allTypes.card ≤ (n + 1) ^ (Fintype.card α) := by
      calc allTypes.card
          ≤ Fintype.card (α → Fin (n + 1)) := Finset.card_le_univ allTypes
        _ = (n + 1) ^ (Fintype.card α) := by rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast hnat
  have hterm_nonneg : 0 ≤ ((typeClass (n := n) c).card : ℝ) *
      (2 : ℝ) ^ (-(n : ℝ) * ent (typePMF n c)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  have h1le2 : (1 : ℝ) ≤ ((n + 1 : ℝ) ^ (Fintype.card α)) *
      (((typeClass (n := n) c).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ent (typePMF n c))) :=
    h1le.trans (mul_le_mul_of_nonneg_right hall_le hterm_nonneg)
  have hpow_pos : (0 : ℝ) < (n + 1 : ℝ) ^ (Fintype.card α) := pow_pos (by positivity) _
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n c)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hmul : (((n + 1 : ℝ) ^ (Fintype.card α))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n c))) *
      ((n + 1 : ℝ) ^ (Fintype.card α) * (2 : ℝ) ^ (-(n : ℝ) * ent (typePMF n c))) = 1 := by
    have h1 : ((n + 1 : ℝ) ^ (Fintype.card α))⁻¹ * (n + 1 : ℝ) ^ (Fintype.card α) = 1 :=
      inv_mul_cancel₀ hpow_pos.ne'
    have h2 : (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n c)) *
        (2 : ℝ) ^ (-(n : ℝ) * ent (typePMF n c)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
    calc (((n + 1 : ℝ) ^ (Fintype.card α))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n c))) *
          ((n + 1 : ℝ) ^ (Fintype.card α) * (2 : ℝ) ^ (-(n : ℝ) * ent (typePMF n c)))
        = (((n + 1 : ℝ) ^ (Fintype.card α))⁻¹ * (n + 1 : ℝ) ^ (Fintype.card α)) *
          ((2 : ℝ) ^ ((n : ℝ) * ent (typePMF n c)) *
            (2 : ℝ) ^ (-(n : ℝ) * ent (typePMF n c))) := by ring
      _ = 1 := by rw [h1, h2, mul_one]
  have hpos_fac : 0 < (n + 1 : ℝ) ^ (Fintype.card α) *
      (2 : ℝ) ^ (-(n : ℝ) * ent (typePMF n c)) :=
    mul_pos hpow_pos (Real.rpow_pos_of_pos (by norm_num) _)
  nlinarith

/-! ### Section 3: Pairwise-Independent Mutual Covering Lemma -/

lemma sum_prod_weight_eq_one {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (μ : ι → α → ℝ) (hsum : ∀ i, ∑ a, μ i a = 1) :
    ∑ u : ι → α, ∏ i : ι, μ i (u i) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hsum]

lemma sum_prod_mul_one {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (μ : ι → α → ℝ) (hsum : ∀ i, ∑ a, μ i a = 1) (i₀ : ι) (f : α → ℝ) :
    ∑ u : ι → α, (∏ i : ι, μ i (u i)) * f (u i₀) = ∑ a : α, μ i₀ a * f a := by
  have hterm : ∀ u : ι → α, (∏ i : ι, μ i (u i)) * f (u i₀) =
      ∏ i : ι, (if i = i₀ then μ i (u i) * f (u i) else μ i (u i)) := by
    intro u
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    rw [mul_assoc, mul_comm (∏ x ∈ Finset.univ.erase i₀, μ x (u x)) (f (u i₀)), ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [if_neg (Finset.mem_erase.mp hi).1]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i a => if i = i₀ then μ i a * f a else μ i a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  simp only [↓reduceIte]
  have herase : ∏ i ∈ Finset.univ.erase i₀, ∑ a : α, (if i = i₀ then μ i a * f a else μ i a) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    rw [Finset.sum_congr rfl fun a _ => if_neg (Finset.mem_erase.mp hi).1]
    exact hsum i
  rw [herase, mul_one]

lemma sum_prod_mul_two {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (μ : ι → α → ℝ) (hsum : ∀ i, ∑ a, μ i a = 1) {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    (f g : α → ℝ) :
    ∑ u : ι → α, (∏ i : ι, μ i (u i)) * (f (u i₁) * g (u i₂)) =
      (∑ a : α, μ i₁ a * f a) * (∑ b : α, μ i₂ b * g b) := by
  have hterm : ∀ u : ι → α, (∏ i : ι, μ i (u i)) * (f (u i₁) * g (u i₂)) =
      ∏ i : ι, (if i = i₁ then μ i (u i) * f (u i)
        else if i = i₂ then μ i (u i) * g (u i) else μ i (u i)) := by
    intro u
    have hmem2 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase _ _ hmem2]
    conv_rhs =>
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase _ _ hmem2]
    simp only [↓reduceIte, hne.symm]
    have hrest : ∏ x ∈ (Finset.univ.erase i₁).erase i₂,
          (if x = i₁ then μ x (u x) * f (u x)
            else if x = i₂ then μ x (u x) * g (u x) else μ x (u x)) =
        ∏ x ∈ (Finset.univ.erase i₁).erase i₂, μ x (u x) := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hx2 : x ≠ i₂ := (Finset.mem_erase.mp hx).1
      have hx1 : x ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      rw [if_neg hx1, if_neg hx2]
    rw [hrest]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i a =>
    if i = i₁ then μ i a * f a else if i = i₂ then μ i a * g a else μ i a)]
  have hmem2 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase _ _ hmem2]
  simp only [↓reduceIte, hne.symm]
  have hrest : ∏ i ∈ (Finset.univ.erase i₁).erase i₂,
      ∑ a : α, (if i = i₁ then μ i a * f a else if i = i₂ then μ i a * g a else μ i a) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [Finset.sum_congr rfl fun a _ => by rw [if_neg hi1, if_neg hi2]]
    exact hsum i
  rw [hrest, mul_one]

lemma biregular_covering_bound {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (hA : A.Nonempty) (hB : B.Nonempty)
    (R : α → β → Prop) [DecidableRel R]
    (KA KB : ℕ)
    (hKA : ∀ a ∈ A, (B.filter (fun b => R a b)).card = KA)
    (hKB : ∀ b ∈ B, (A.filter (fun a => R a b)).card = KB)
    (hKA_pos : 0 < KA) {L₁ L₂ : ℕ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    let μA : α → ℝ := fun a => if a ∈ A then (A.card : ℝ)⁻¹ else 0
    let μB : β → ℝ := fun b => if b ∈ B then (B.card : ℝ)⁻¹ else 0
    let p₁ : ℝ := (KA : ℝ) / (B.card : ℝ)
    ∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
      (∏ l₁ : Fin L₁, μA (u l₁)) * (∏ l₂ : Fin L₂, μB (v l₂)) *
        (if ∃ l₁ l₂, R (u l₁) (v l₂) then (0 : ℝ) else 1) ≤
      1 / ((L₁ : ℝ) * (L₂ : ℝ) * p₁) := by
  intro μA μB p₁
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hp₁_pos : 0 < p₁ := div_pos (Nat.cast_pos.mpr hKA_pos) hBpos
  have hsumA : ∑ a : α, μA a = 1 := by
    dsimp [μA]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hApos.ne']
  have hsumB : ∑ b : β, μB b = 1 := by
    dsimp [μB]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hBpos.ne']
  have hμA_nonneg : ∀ a, 0 ≤ μA a := fun a => by
    dsimp [μA]; split_ifs <;> [exact inv_nonneg.mpr hApos.le; exact le_rfl]
  have hμB_nonneg : ∀ b, 0 ≤ μB b := fun b => by
    dsimp [μB]; split_ifs <;> [exact inv_nonneg.mpr hBpos.le; exact le_rfl]
  -- Double counting: |A| * KA = |B| * KB, hence KB / |A| = KA / |B| = p₁
  have hdouble : (A.card : ℝ) * (KA : ℝ) = (B.card : ℝ) * (KB : ℝ) := by
    have hnat : A.card * KA = B.card * KB := by
      have h1 : ∑ a ∈ A, (B.filter (fun b => R a b)).card = A.card * KA := by
        rw [Finset.sum_congr rfl hKA, Finset.sum_const, smul_eq_mul]
      have h2 : ∑ b ∈ B, (A.filter (fun a => R a b)).card = B.card * KB := by
        rw [Finset.sum_congr rfl hKB, Finset.sum_const, smul_eq_mul]
      rw [← h1, ← h2]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    exact_mod_cast hnat
  have hKB_div : (KB : ℝ) / (A.card : ℝ) = p₁ := by
    dsimp [p₁]
    rw [div_eq_div_iff hApos.ne' hBpos.ne']
    linarith
  have hrowB : ∀ a ∈ A, ∑ b : β, μB b * (if R a b then (1 : ℝ) else 0) = p₁ := by
    intro a ha
    have h1 : ∀ b : β, μB b * (if R a b then (1 : ℝ) else 0) =
        if b ∈ B.filter (fun b => R a b) then (B.card : ℝ)⁻¹ else 0 := by
      intro b
      dsimp [μB]
      by_cases hb : b ∈ B <;> by_cases hr : R a b <;> simp [hb, hr]
    simp_rw [h1]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, hKA a ha, ← div_eq_mul_inv]
  have hrowA : ∀ b ∈ B, ∑ a : α, μA a * (if R a b then (1 : ℝ) else 0) = p₁ := by
    intro b hb
    have h1 : ∀ a : α, μA a * (if R a b then (1 : ℝ) else 0) =
        if a ∈ A.filter (fun a => R a b) then (A.card : ℝ)⁻¹ else 0 := by
      intro a
      dsimp [μA]
      by_cases ha : a ∈ A <;> by_cases hr : R a b <;> simp [ha, hr]
    simp_rw [h1]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, hKB b hb, ← div_eq_mul_inv, hKB_div]
  have hpair_single : ∑ a : α, μA a * ∑ b : β, μB b * (if R a b then (1 : ℝ) else 0) = p₁ := by
    have h1 : ∀ a : α, μA a * (∑ b : β, μB b * (if R a b then (1 : ℝ) else 0)) = μA a * p₁ := by
      intro a
      by_cases ha : a ∈ A
      · rw [hrowB a ha]
      · simp [μA, ha]
    simp_rw [h1, ← Finset.sum_mul, hsumA, one_mul]
  let S : (Fin L₁ → α) → (Fin L₂ → β) → ℝ :=
    fun u v => ∑ l₁ : Fin L₁, ∑ l₂ : Fin L₂, if R (u l₁) (v l₂) then (1 : ℝ) else 0
  let m : ℝ := (L₁ : ℝ) * (L₂ : ℝ) * p₁
  have hm_pos : 0 < m := mul_pos (mul_pos (Nat.cast_pos.mpr hL₁) (Nat.cast_pos.mpr hL₂)) hp₁_pos
  -- First moment E[S] = m
  have hES : ∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
      (∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂)) * S u v = m := by
    dsimp only [S]
    simp_rw [Finset.mul_sum]
    have hinner : ∀ (l₁ : Fin L₁) (l₂ : Fin L₂),
        ∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
          (∏ i, μA (u i)) * (∏ j, μB (v j)) * (if R (u l₁) (v l₂) then (1 : ℝ) else 0) = p₁ := by
      intro l₁ l₂
      have hfactor : ∀ u : Fin L₁ → α,
          ∑ v : Fin L₂ → β,
            (∏ i, μA (u i)) * (∏ j, μB (v j)) * (if R (u l₁) (v l₂) then (1 : ℝ) else 0) =
          (∏ i, μA (u i)) * ∑ b : β, μB b * (if R (u l₁) b then (1 : ℝ) else 0) := by
        intro u
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        exact sum_prod_mul_one (fun _ => μB) (fun _ => hsumB) l₂ (fun b => if R (u l₁) b then 1 else 0)
      simp_rw [hfactor]
      rw [sum_prod_mul_one (fun _ => μA) (fun _ => hsumA) l₁
        (fun a => ∑ b : β, μB b * (if R a b then (1 : ℝ) else 0))]
      exact hpair_single
    have hswap : ∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β, ∑ l₁ : Fin L₁, ∑ l₂ : Fin L₂,
          (∏ i, μA (u i)) * (∏ j, μB (v j)) * (if R (u l₁) (v l₂) then (1 : ℝ) else 0) =
        ∑ l₁ : Fin L₁, ∑ l₂ : Fin L₂, ∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
          (∏ i, μA (u i)) * (∏ j, μB (v j)) * (if R (u l₁) (v l₂) then (1 : ℝ) else 0) := by
      calc ∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β, ∑ l₁ : Fin L₁, ∑ l₂ : Fin L₂,
              (∏ i, μA (u i)) * (∏ j, μB (v j)) * (if R (u l₁) (v l₂) then (1 : ℝ) else 0)
          = ∑ u : Fin L₁ → α, ∑ l₁ : Fin L₁, ∑ v : Fin L₂ → β, ∑ l₂ : Fin L₂,
              (∏ i, μA (u i)) * (∏ j, μB (v j)) * (if R (u l₁) (v l₂) then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l₁ : Fin L₁, ∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β, ∑ l₂ : Fin L₂,
              (∏ i, μA (u i)) * (∏ j, μB (v j)) * (if R (u l₁) (v l₂) then (1 : ℝ) else 0) :=
            Finset.sum_comm
        _ = ∑ l₁ : Fin L₁, ∑ u : Fin L₁ → α, ∑ l₂ : Fin L₂, ∑ v : Fin L₂ → β,
              (∏ i, μA (u i)) * (∏ j, μB (v j)) * (if R (u l₁) (v l₂) then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l₁ : Fin L₁, ∑ l₂ : Fin L₂, ∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
              (∏ i, μA (u i)) * (∏ j, μB (v j)) * (if R (u l₁) (v l₂) then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [m]; ring
  -- Pairwise expectation for E[S^2]
  have hEpair : ∀ (l₁ l₁' : Fin L₁) (l₂ l₂' : Fin L₂),
      ∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
        (∏ i, μA (u i)) * (∏ j, μB (v j)) *
          ((if R (u l₁) (v l₂) then (1 : ℝ) else 0) * (if R (u l₁') (v l₂') then (1 : ℝ) else 0)) =
      if l₁ = l₁' ∧ l₂ = l₂' then p₁ else p₁ ^ 2 := by
    intro l₁ l₁' l₂ l₂'
    by_cases h1 : l₁ = l₁' <;> by_cases h2 : l₂ = l₂'
    · subst h1; subst h2
      simp only [and_self, ↓reduceIte]
      have hsq : ∀ (u : Fin L₁ → α) (v : Fin L₂ → β),
          (if R (u l₁) (v l₂) then (1 : ℝ) else 0) *
          (if R (u l₁) (v l₂) then (1 : ℝ) else 0) = if R (u l₁) (v l₂) then (1 : ℝ) else 0 := by
        intro u v; split_ifs <;> ring
      simp_rw [hsq]
      have hfactor : ∀ u : Fin L₁ → α,
          ∑ v : Fin L₂ → β,
            (∏ i, μA (u i)) * (∏ j, μB (v j)) * (if R (u l₁) (v l₂) then (1 : ℝ) else 0) =
          (∏ i, μA (u i)) * ∑ b : β, μB b * (if R (u l₁) b then (1 : ℝ) else 0) := by
        intro u
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        exact sum_prod_mul_one (fun _ => μB) (fun _ => hsumB) l₂ (fun b => if R (u l₁) b then 1 else 0)
      simp_rw [hfactor]
      rw [sum_prod_mul_one (fun _ => μA) (fun _ => hsumA) l₁
        (fun a => ∑ b : β, μB b * (if R a b then (1 : ℝ) else 0))]
      exact hpair_single
    · subst h1
      simp only [h2, and_false, ↓reduceIte]
      have hfactor : ∀ u : Fin L₁ → α,
          ∑ v : Fin L₂ → β,
            (∏ i, μA (u i)) * (∏ j, μB (v j)) *
              ((if R (u l₁) (v l₂) then (1 : ℝ) else 0) * (if R (u l₁) (v l₂') then (1 : ℝ) else 0)) =
          (∏ i, μA (u i)) * ((∑ b : β, μB b * (if R (u l₁) b then (1 : ℝ) else 0)) *
            (∑ b : β, μB b * (if R (u l₁) b then (1 : ℝ) else 0))) := by
        intro u
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        exact sum_prod_mul_two (fun _ => μB) (fun _ => hsumB) h2
          (fun b => if R (u l₁) b then 1 else 0) (fun b => if R (u l₁) b then 1 else 0)
      simp_rw [hfactor]
      rw [sum_prod_mul_one (fun _ => μA) (fun _ => hsumA) l₁
        (fun a => (∑ b : β, μB b * (if R a b then (1 : ℝ) else 0)) *
          (∑ b : β, μB b * (if R a b then (1 : ℝ) else 0)))]
      have ha_eq : ∀ a : α, μA a * ((∑ b : β, μB b * (if R a b then (1 : ℝ) else 0)) *
          (∑ b : β, μB b * (if R a b then (1 : ℝ) else 0))) = μA a * p₁ ^ 2 := by
        intro a
        by_cases ha : a ∈ A
        · rw [hrowB a ha, sq]
        · simp [μA, ha]
      simp_rw [ha_eq, ← Finset.sum_mul, hsumA, one_mul]
    · subst h2
      simp only [h1, false_and, ↓reduceIte]
      rw [Finset.sum_comm]
      have hfactor : ∀ v : Fin L₂ → β,
          ∑ u : Fin L₁ → α,
            (∏ i, μA (u i)) * (∏ j, μB (v j)) *
              ((if R (u l₁) (v l₂) then (1 : ℝ) else 0) * (if R (u l₁') (v l₂) then (1 : ℝ) else 0)) =
          (∏ j, μB (v j)) * ((∑ a : α, μA a * (if R a (v l₂) then (1 : ℝ) else 0)) *
            (∑ a : α, μA a * (if R a (v l₂) then (1 : ℝ) else 0))) := by
        intro v
        have hswap : ∀ u : Fin L₁ → α,
            (∏ i, μA (u i)) * (∏ j, μB (v j)) *
              ((if R (u l₁) (v l₂) then (1 : ℝ) else 0) * (if R (u l₁') (v l₂) then (1 : ℝ) else 0)) =
            (∏ j, μB (v j)) * ((∏ i, μA (u i)) *
              ((if R (u l₁) (v l₂) then (1 : ℝ) else 0) * (if R (u l₁') (v l₂) then (1 : ℝ) else 0))) := by
          intro u; ring
        simp_rw [hswap, ← Finset.mul_sum]
        congr 1
        exact sum_prod_mul_two (fun _ => μA) (fun _ => hsumA) h1
          (fun a => if R a (v l₂) then 1 else 0) (fun a => if R a (v l₂) then 1 else 0)
      simp_rw [hfactor]
      rw [sum_prod_mul_one (fun _ => μB) (fun _ => hsumB) l₂
        (fun b => (∑ a : α, μA a * (if R a b then (1 : ℝ) else 0)) *
          (∑ a : α, μA a * (if R a b then (1 : ℝ) else 0)))]
      have hb_eq : ∀ b : β, μB b * ((∑ a : α, μA a * (if R a b then (1 : ℝ) else 0)) *
          (∑ a : α, μA a * (if R a b then (1 : ℝ) else 0))) = μB b * p₁ ^ 2 := by
        intro b
        by_cases hb : b ∈ B
        · rw [hrowA b hb, sq]
        · simp [μB, hb]
      simp_rw [hb_eq, ← Finset.sum_mul, hsumB, one_mul]
    · simp only [h1, h2, and_self, ↓reduceIte]
      have hfactor : ∀ u : Fin L₁ → α,
          ∑ v : Fin L₂ → β,
            (∏ i, μA (u i)) * (∏ j, μB (v j)) *
              ((if R (u l₁) (v l₂) then (1 : ℝ) else 0) * (if R (u l₁') (v l₂') then (1 : ℝ) else 0)) =
          (∏ i, μA (u i)) * ((∑ b : β, μB b * (if R (u l₁) b then (1 : ℝ) else 0)) *
            (∑ b : β, μB b * (if R (u l₁') b then (1 : ℝ) else 0))) := by
        intro u
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        exact sum_prod_mul_two (fun _ => μB) (fun _ => hsumB) h2
          (fun b => if R (u l₁) b then 1 else 0) (fun b => if R (u l₁') b then 1 else 0)
      simp_rw [hfactor]
      rw [sum_prod_mul_two (fun _ => μA) (fun _ => hsumA) h1
        (fun a => ∑ b : β, μB b * (if R a b then (1 : ℝ) else 0))
        (fun a => ∑ b : β, μB b * (if R a b then (1 : ℝ) else 0)), hpair_single, sq]
  -- Second moment E[S^2] ≤ m + m^2
  have hES2 : ∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
      (∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂)) * (S u v) ^ 2 ≤ m + m ^ 2 := by
    have hexpand : ∀ u v,
        (∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂)) * (S u v) ^ 2 =
        ∑ l₁ : Fin L₁, ∑ l₂ : Fin L₂, ∑ l₁' : Fin L₁, ∑ l₂' : Fin L₂,
          (∏ i, μA (u i)) * (∏ j, μB (v j)) *
            ((if R (u l₁) (v l₂) then (1 : ℝ) else 0) * (if R (u l₁') (v l₂') then (1 : ℝ) else 0)) := by
      intro u v
      rw [sq]
      dsimp only [S]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    simp_rw [hexpand]
    -- Swap sums over (u, v) inside the 4 index sums
    have hswap4 :
        ∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
          ∑ l₁ : Fin L₁, ∑ l₂ : Fin L₂, ∑ l₁' : Fin L₁, ∑ l₂' : Fin L₂,
            (∏ i, μA (u i)) * (∏ j, μB (v j)) *
              ((if R (u l₁) (v l₂) then (1 : ℝ) else 0) * (if R (u l₁') (v l₂') then (1 : ℝ) else 0)) =
        ∑ l₁ : Fin L₁, ∑ l₂ : Fin L₂, ∑ l₁' : Fin L₁, ∑ l₂' : Fin L₂,
          ∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
            (∏ i, μA (u i)) * (∏ j, μB (v j)) *
              ((if R (u l₁) (v l₂) then (1 : ℝ) else 0) * (if R (u l₁') (v l₂') then (1 : ℝ) else 0)) := by
      have h1 : ∀ (f : (Fin L₁ → α) → (Fin L₂ → β) → Fin L₁ → ℝ),
          ∑ u, ∑ v, ∑ l₁, f u v l₁ = ∑ l₁, ∑ u, ∑ v, f u v l₁ := by
        intro f
        trans (∑ u, ∑ l₁, ∑ v, f u v l₁)
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · exact Finset.sum_comm
      have h2 : ∀ (f : (Fin L₁ → α) → (Fin L₂ → β) → Fin L₂ → ℝ),
          ∑ u, ∑ v, ∑ l₂, f u v l₂ = ∑ l₂, ∑ u, ∑ v, f u v l₂ := by
        intro f
        trans (∑ u, ∑ l₂, ∑ v, f u v l₂)
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [h1]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [h2]
      refine Finset.sum_congr rfl fun l₂ _ => ?_
      rw [h1]
      refine Finset.sum_congr rfl fun l₁' _ => ?_
      rw [h2]
    rw [hswap4]
    simp_rw [hEpair]
    have hle_term : ∀ (l₁ : Fin L₁) (l₂ : Fin L₂) (l₁' : Fin L₁) (l₂' : Fin L₂),
        (if l₁ = l₁' ∧ l₂ = l₂' then p₁ else p₁ ^ 2) ≤
        (if l₁ = l₁' ∧ l₂ = l₂' then p₁ else 0) + p₁ ^ 2 := by
      intro l₁ l₂ l₁' l₂'
      split_ifs <;> nlinarith [sq_nonneg p₁]
    calc ∑ l₁ : Fin L₁, ∑ l₂ : Fin L₂, ∑ l₁' : Fin L₁, ∑ l₂' : Fin L₂,
            (if l₁ = l₁' ∧ l₂ = l₂' then p₁ else p₁ ^ 2)
        ≤ ∑ l₁ : Fin L₁, ∑ l₂ : Fin L₂, ∑ l₁' : Fin L₁, ∑ l₂' : Fin L₂,
            ((if l₁ = l₁' ∧ l₂ = l₂' then p₁ else 0) + p₁ ^ 2) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hle_term _ _ _ _
      _ = (∑ l₁ : Fin L₁, ∑ l₂ : Fin L₂, ∑ l₁' : Fin L₁, ∑ l₂' : Fin L₂,
            if l₁ = l₁' ∧ l₂ = l₂' then p₁ else 0) +
          (∑ _l₁ : Fin L₁, ∑ _l₂ : Fin L₂, ∑ _l₁' : Fin L₁, ∑ _l₂' : Fin L₂, p₁ ^ 2) := by
          simp_rw [Finset.sum_add_distrib]
      _ = m + m ^ 2 := by
          have hdiag : ∑ l₁ : Fin L₁, ∑ l₂ : Fin L₂, ∑ l₁' : Fin L₁, ∑ l₂' : Fin L₂,
              (if l₁ = l₁' ∧ l₂ = l₂' then p₁ else 0) = m := by
            have h1 : ∀ (l₁ : Fin L₁) (l₂ : Fin L₂) (l₁' : Fin L₁),
                ∑ l₂' : Fin L₂, (if l₁ = l₁' ∧ l₂ = l₂' then p₁ else 0) =
                if l₁ = l₁' then p₁ else 0 := by
              intro l₁ l₂ l₁'
              by_cases h : l₁ = l₁'
              · simp [h, Finset.sum_ite_eq]
              · simp [h]
            simp_rw [h1, Finset.sum_ite_eq]
            simp [m]
            ring
          have hconst : ∑ _l₁ : Fin L₁, ∑ _l₂ : Fin L₂, ∑ _l₁' : Fin L₁, ∑ _l₂' : Fin L₂, p₁ ^ 2 =
              m ^ 2 := by
            simp [m]; ring
          rw [hdiag, hconst]
  -- Chebyshev bound
  have hWsum : ∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
      (∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂)) = 1 := by
    simp_rw [← Finset.mul_sum, sum_prod_weight_eq_one (fun _ => μB) (fun _ => hsumB), mul_one]
    exact sum_prod_weight_eq_one (fun _ => μA) (fun _ => hsumA)
  have hcheb : (∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
      (∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂)) *
        (if ∃ l₁ l₂, R (u l₁) (v l₂) then (0 : ℝ) else 1)) * m ^ 2 ≤ m := by
    calc (∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
            (∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂)) *
              (if ∃ l₁ l₂, R (u l₁) (v l₂) then (0 : ℝ) else 1)) * m ^ 2
        = ∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
            (∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂)) *
              ((if ∃ l₁ l₂, R (u l₁) (v l₂) then (0 : ℝ) else 1) * m ^ 2) := by
          simp_rw [Finset.sum_mul, mul_assoc]
      _ ≤ ∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
            (∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂)) * (S u v - m) ^ 2 := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (Finset.prod_nonneg fun _ _ => hμA_nonneg _)
              (Finset.prod_nonneg fun _ _ => hμB_nonneg _))
          by_cases hex : ∃ l₁ l₂, R (u l₁) (v l₂)
          · rw [if_pos hex, zero_mul]; exact sq_nonneg _
          · rw [if_neg hex, one_mul]
            have hS0 : S u v = 0 := by
              dsimp only [S]
              refine Finset.sum_eq_zero fun l₁ _ => Finset.sum_eq_zero fun l₂ _ => ?_
              rw [if_neg (fun hr => hex ⟨l₁, l₂, hr⟩)]
            rw [hS0]; ring_nf; exact le_rfl
      _ = (∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
            (∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂)) * (S u v) ^ 2) -
          2 * m * (∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
            (∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂)) * S u v) +
          m ^ 2 * (∑ u : Fin L₁ → α, ∑ v : Fin L₂ → β,
            (∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂))) := by
          have hexp : ∀ u v,
              (∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂)) * (S u v - m) ^ 2 =
              (∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂)) * (S u v) ^ 2 -
              2 * m * ((∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂)) * S u v) +
              m ^ 2 * ((∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂))) := fun u v => by ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ ≤ (m + m ^ 2) - 2 * m * m + m ^ 2 * 1 := by
          rw [hES, hWsum]; linarith [hES2]
      _ = m := by ring
  rw [le_div_iff₀ hm_pos]
  nlinarith [hm_pos]

/-! ### Section 4: Chebyshev Missed-Detection and Fiber-Counting Packing Lemmas -/

lemma chebyshev_bernoulli_sum {X Y : Type*} [Fintype Y] [DecidableEq Y] {n : ℕ}
    (W : X → Y → ℝ) (hW0 : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
    (x : Fin n → X) (S : Finset (Fin n)) (c : Y) :
    let N : (Fin n → Y) → ℝ := fun y => ∑ i ∈ S, if y i = c then (1 : ℝ) else 0
    let μ : ℝ := ∑ i ∈ S, W (x i) c
    ∑ y : Fin n → Y, (∏ i : Fin n, W (x i) (y i)) * (N y - μ) ^ 2 ≤ (n : ℝ) / 4 := by
  intro N μ
  let Z : Fin n → Y → ℝ := fun i b => (if b = c then (1 : ℝ) else 0) - W (x i) c
  have hEZ : ∀ i : Fin n, ∑ b : Y, W (x i) b * Z i b = 0 := by
    intro i
    dsimp only [Z]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ b : Y, W (x i) b * (if b = c then (1 : ℝ) else 0) = W (x i) c := by
      have : ∀ b : Y, W (x i) b * (if b = c then (1 : ℝ) else 0) =
          if b = c then W (x i) c else 0 := by
        intro b; by_cases hb : b = c <;> simp [hb]
      simp_rw [this, Finset.sum_ite_eq']
      simp
    have h2 : ∑ b : Y, W (x i) b * W (x i) c = W (x i) c := by
      rw [← Finset.sum_mul, hW1 (x i), one_mul]
    rw [h1, h2, sub_self]
  have hEZ2 : ∀ i : Fin n, ∑ b : Y, W (x i) b * (Z i b) ^ 2 ≤ (1 : ℝ) / 4 := by
    intro i
    have hp0 : 0 ≤ W (x i) c := hW0 (x i) c
    have hp1 : W (x i) c ≤ 1 := by
      calc W (x i) c ≤ ∑ b : Y, W (x i) b :=
            Finset.single_le_sum (fun b _ => hW0 (x i) b) (Finset.mem_univ c)
        _ = 1 := hW1 (x i)
    have hval : ∑ b : Y, W (x i) b * (Z i b) ^ 2 = W (x i) c * (1 - W (x i) c) := by
      dsimp only [Z]
      have hsq : ∀ b : Y, W (x i) b * ((if b = c then (1 : ℝ) else 0) - W (x i) c) ^ 2 =
          W (x i) b * (if b = c then (1 : ℝ) else 0) -
          2 * W (x i) c * (W (x i) b * (if b = c then (1 : ℝ) else 0)) +
          (W (x i) c) ^ 2 * W (x i) b := by
        intro b; by_cases hb : b = c <;> simp [hb] <;> ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ b : Y, W (x i) b * (if b = c then (1 : ℝ) else 0) = W (x i) c := by
        have : ∀ b : Y, W (x i) b * (if b = c then (1 : ℝ) else 0) =
            if b = c then W (x i) c else 0 := by
          intro b; by_cases hb : b = c <;> simp [hb]
        simp_rw [this, Finset.sum_ite_eq']
        simp
      rw [h1, hW1 (x i)]
      ring
    rw [hval]
    nlinarith [sq_nonneg (W (x i) c - 1 / 2)]
  have hdiff : ∀ y : Fin n → Y, N y - μ = ∑ i ∈ S, Z i (y i) := by
    intro y
    dsimp only [N, μ, Z]
    rw [Finset.sum_sub_distrib]
  simp_rw [hdiff]
  have hexp : ∀ y : Fin n → Y,
      (∏ i : Fin n, W (x i) (y i)) * (∑ i ∈ S, Z i (y i)) ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, (∏ k : Fin n, W (x k) (y k)) * (Z i (y i) * Z j (y j)) := by
    intro y
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∑ i ∈ S, ∑ y : Fin n → Y, ∑ j ∈ S,
      (∏ k : Fin n, W (x k) (y k)) * (Z i (y i) * Z j (y j)) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ y : Fin n → Y,
        (∏ k : Fin n, W (x k) (y k)) * (Z i (y i) * Z j (y j)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  have hterm : ∀ i ∈ S, ∀ j ∈ S,
      ∑ y : Fin n → Y, (∏ k : Fin n, W (x k) (y k)) * (Z i (y i) * Z j (y j)) =
      if i = j then ∑ b : Y, W (x i) b * (Z i b) ^ 2 else 0 := by
    intro i _ j _
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      simp_rw [← sq]
      exact sum_prod_mul_one (fun k => W (x k)) (fun k => hW1 (x k)) i (fun b => (Z i b) ^ 2)
    · rw [if_neg hij]
      rw [sum_prod_mul_two (fun k => W (x k)) (fun k => hW1 (x k)) hij (Z i) (Z j),
        hEZ i, zero_mul]
  calc ∑ i ∈ S, ∑ j ∈ S, ∑ y : Fin n → Y,
          (∏ k : Fin n, W (x k) (y k)) * (Z i (y i) * Z j (y j))
      = ∑ i ∈ S, ∑ j ∈ S, if i = j then ∑ b : Y, W (x i) b * (Z i b) ^ 2 else 0 :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
    _ = ∑ i ∈ S, ∑ b : Y, W (x i) b * (Z i b) ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_ite_eq, if_pos hi]
    _ ≤ ∑ _i ∈ S, ((1 : ℝ) / 4) := Finset.sum_le_sum fun i _ => hEZ2 i
    _ = (S.card : ℝ) * (1 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) / 4 := by
        have hS : (S.card : ℝ) ≤ (n : ℝ) := by
          have : S.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S
          simpa using (Nat.cast_le (α := ℝ)).mpr this
        linarith

lemma missed_detection_bound {Q U X Y : Type*} [Fintype Q] [Fintype U] [Fintype X] [Fintype Y]
    [DecidableEq Q] [DecidableEq U] [DecidableEq X] [DecidableEq Y] {n : ℕ} (hn : 0 < n)
    (W : X → Y → ℝ) (hW0 : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
    (c : Q × U × X → ℕ) (q : Fin n → Q) (u : Fin n → U) (x : Fin n → X)
    (hmem : (fun i => (q i, u i, x i)) ∈ typeClass (n := n) c)
    {δ : ℝ} (hδ : 0 < δ) :
    let J : Q × U × Y → ℝ := fun t => ∑ x₀ : X, typePMF n c (t.1, t.2.1, x₀) * W x₀ t.2.2
    ∑ y : Fin n → Y, (∏ i : Fin n, W (x i) (y i)) *
      (if ∀ t : Q × U × Y, |typePMF n (countOf (fun i => (q i, u i, y i))) t - J t| ≤ δ
       then (0 : ℝ) else 1) ≤
      (Fintype.card (Q × U × Y) : ℝ) / (4 * (n : ℝ) * δ ^ 2) := by
  intro J
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsingle : ∀ t : Q × U × Y,
      ∑ y : Fin n → Y, (∏ i : Fin n, W (x i) (y i)) *
        (if |typePMF n (countOf (fun i => (q i, u i, y i))) t - J t| ≤ δ then (0 : ℝ) else 1) ≤
      1 / (4 * (n : ℝ) * δ ^ 2) := by
    intro ⟨a, b, c_y⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => q i = a ∧ u i = b)
    have hN : ∀ y : Fin n → Y,
        (countOf (fun i => (q i, u i, y i)) (a, b, c_y) : ℝ) =
        ∑ i ∈ S, if y i = c_y then (1 : ℝ) else 0 := by
      intro y
      unfold countOf
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun i : Fin n => (q i, u i, y i) = (a, b, c_y))).card =
          (S.filter (fun i : Fin n => y i = c_y)).card := by
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Prod.mk.injEq, and_assoc]
      exact_mod_cast hcard
    have hμ : (n : ℝ) * J (a, b, c_y) = ∑ i ∈ S, W (x i) c_y := by
      dsimp only [J, typePMF]
      rw [Finset.mul_sum]
      have h1 : ∀ x₀ : X, (n : ℝ) * ((c (a, b, x₀) : ℝ) / (n : ℝ) * W x₀ c_y) =
          (c (a, b, x₀) : ℝ) * W x₀ c_y := fun x₀ => by field_simp [hnR.ne']
      simp_rw [h1]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset X))
        (g := x) (f := fun i => W (x i) c_y) (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun x₀ _ => ?_
      have hcongr : ∑ i ∈ S.filter (fun i => x i = x₀), W (x i) c_y =
          ((S.filter (fun i => x i = x₀)).card : ℝ) * W x₀ c_y := by
        rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
          Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      congr 1
      have hcnt : (S.filter (fun i => x i = x₀)).card = c (a, b, x₀) := by
        have hm := (Finset.mem_filter.mp hmem).2 (a, b, x₀)
        rw [← hm]
        unfold countOf
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Prod.mk.injEq, and_assoc]
      exact_mod_cast hcnt.symm
    have hcheb := chebyshev_bernoulli_sum W hW0 hW1 x S c_y
    have hmarkov : (∑ y : Fin n → Y, (∏ i : Fin n, W (x i) (y i)) *
        (if |typePMF n (countOf (fun i => (q i, u i, y i))) (a, b, c_y) - J (a, b, c_y)| ≤ δ
         then (0 : ℝ) else 1)) * ((n : ℝ) * δ) ^ 2 ≤ (n : ℝ) / 4 := by
      calc (∑ y : Fin n → Y, (∏ i : Fin n, W (x i) (y i)) *
              (if |typePMF n (countOf (fun i => (q i, u i, y i))) (a, b, c_y) - J (a, b, c_y)| ≤ δ
               then (0 : ℝ) else 1)) * ((n : ℝ) * δ) ^ 2
          = ∑ y : Fin n → Y, (∏ i : Fin n, W (x i) (y i)) *
              ((if |typePMF n (countOf (fun i => (q i, u i, y i))) (a, b, c_y) - J (a, b, c_y)| ≤ δ
                then (0 : ℝ) else 1) * ((n : ℝ) * δ) ^ 2) := by
            simp_rw [Finset.sum_mul, mul_assoc]
        _ ≤ ∑ y : Fin n → Y, (∏ i : Fin n, W (x i) (y i)) *
              ((∑ i ∈ S, if y i = c_y then (1 : ℝ) else 0) - ∑ i ∈ S, W (x i) c_y) ^ 2 := by
            refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_
              (Finset.prod_nonneg fun i _ => hW0 _ _)
            by_cases hle : |typePMF n (countOf (fun i => (q i, u i, y i))) (a, b, c_y) - J (a, b, c_y)| ≤ δ
            · rw [if_pos hle, zero_mul]; exact sq_nonneg _
            · rw [if_neg hle, one_mul]
              push Not at hle
              rw [← hN y, ← hμ]
              have heq : (countOf (fun i => (q i, u i, y i)) (a, b, c_y) : ℝ) - (n : ℝ) * J (a, b, c_y) =
                  (n : ℝ) * (typePMF n (countOf (fun i => (q i, u i, y i))) (a, b, c_y) - J (a, b, c_y)) := by
                unfold typePMF; field_simp [hnR.ne']
              rw [heq, mul_pow]
              have hsq : δ ^ 2 ≤ (typePMF n (countOf (fun i => (q i, u i, y i))) (a, b, c_y) - J (a, b, c_y)) ^ 2 := by
                rw [← sq_abs (typePMF n _ _ - J _)]
                exact pow_le_pow_left₀ hδ.le hle.le 2
              have hmul : (n : ℝ) ^ 2 * δ ^ 2 ≤ (n : ℝ) ^ 2 *
                  (typePMF n (countOf (fun i => (q i, u i, y i))) (a, b, c_y) - J (a, b, c_y)) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
              linarith [mul_pow (n : ℝ) δ 2]
        _ ≤ (n : ℝ) / 4 := hcheb
    have hden : 0 < 4 * (n : ℝ) * δ ^ 2 := by positivity
    rw [le_div_iff₀ hden]
    have hkey : ((n : ℝ) * δ) ^ 2 * 4 = (n : ℝ) * (4 * (n : ℝ) * δ ^ 2) := by ring
    nlinarith [hnR, hmarkov]
  calc ∑ y : Fin n → Y, (∏ i : Fin n, W (x i) (y i)) *
          (if ∀ t : Q × U × Y, |typePMF n (countOf (fun i => (q i, u i, y i))) t - J t| ≤ δ
           then (0 : ℝ) else 1)
      ≤ ∑ y : Fin n → Y, (∏ i : Fin n, W (x i) (y i)) *
          ∑ t : Q × U × Y,
            (if |typePMF n (countOf (fun i => (q i, u i, y i))) t - J t| ≤ δ then (0 : ℝ) else 1) := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun i _ => hW0 _ _)
        by_cases hall : ∀ t : Q × U × Y, |typePMF n (countOf (fun i => (q i, u i, y i))) t - J t| ≤ δ
        · rw [if_pos hall]
          exact Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num
        · rw [if_neg hall]
          push Not at hall
          obtain ⟨t₀, ht₀⟩ := hall
          have hle : (if |typePMF n (countOf (fun i => (q i, u i, y i))) t₀ - J t₀| ≤ δ then (0 : ℝ) else 1) ≤
              ∑ t : Q × U × Y,
                if |typePMF n (countOf (fun i => (q i, u i, y i))) t - J t| ≤ δ then (0 : ℝ) else 1 :=
            Finset.single_le_sum
              (f := fun t => if |typePMF n (countOf (fun i => (q i, u i, y i))) t - J t| ≤ δ then (0 : ℝ) else 1)
              (fun t _ => by split_ifs <;> norm_num) (Finset.mem_univ t₀)
          rw [if_neg (not_le.mpr ht₀)] at hle
          exact hle
    _ = ∑ t : Q × U × Y, ∑ y : Fin n → Y, (∏ i : Fin n, W (x i) (y i)) *
          (if |typePMF n (countOf (fun i => (q i, u i, y i))) t - J t| ≤ δ then (0 : ℝ) else 1) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ _t : Q × U × Y, (1 / (4 * (n : ℝ) * δ ^ 2)) := Finset.sum_le_sum fun t _ => hsingle t
    _ = (Fintype.card (Q × U × Y) : ℝ) / (4 * (n : ℝ) * δ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

lemma packing_uncond_bound {Q U Y : Type*} [Fintype Q] [Fintype U] [Fintype Y]
    [DecidableEq Q] [DecidableEq U] [DecidableEq Y] {n : ℕ} (hn : 0 < n)
    (cQU : Q × U → ℕ) (hcQU : ∑ p, cQU p = n)
    (J : Q × U × Y → ℝ) (δ I₀ : ℝ)
    (hI : ∀ R : Q × U × Y → ℝ, IsPMF R → (∀ t, |R t - J t| ≤ δ) →
      I₀ ≤ mi (push (fun t => ((t.1, t.2.1), t.2.2)) R))
    (y : Fin n → Y) :
    (((typeClass (n := n) cQU).filter (fun s =>
      ∀ t : Q × U × Y, |typePMF n (countOf (fun i => ((s i).1, (s i).2, y i))) t - J t| ≤ δ)).card : ℝ) /
      ((typeClass (n := n) cQU).card : ℝ) ≤
      ((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y) + Fintype.card Y + Fintype.card (Q × U))) *
        (2 : ℝ) ^ (-(n : ℝ) * I₀) := by
  have hTQU_pos : (0 : ℝ) < ((typeClass (n := n) cQU).card : ℝ) :=
    Nat.cast_pos.mpr (typeClass_nonempty hcQU).card_pos
  let goodTypes : Finset ((Q × U × Y) → Fin (n + 1)) :=
    Finset.univ.filter (fun d =>
      (∑ t, (d t).val = n) ∧
      (pushCount (fun t : Q × U × Y => (t.1, t.2.1)) (fun t => (d t).val) = cQU) ∧
      (pushCount (fun t : Q × U × Y => t.2.2) (fun t => (d t).val) = countOf y) ∧
      (∀ t, |typePMF n (fun t => (d t).val) t - J t| ≤ δ))
  let goodSeqs := (typeClass (n := n) cQU).filter (fun s =>
    ∀ t : Q × U × Y, |typePMF n (countOf (fun i => ((s i).1, (s i).2, y i))) t - J t| ≤ δ)
  let seqType : (Fin n → Q × U) → ((Q × U × Y) → Fin (n + 1)) :=
    fun s t => ⟨countOf (fun i => ((s i).1, (s i).2, y i)) t, Nat.lt_succ_of_le (by
      calc countOf (fun i => ((s i).1, (s i).2, y i)) t
          ≤ ∑ t', countOf (fun i => ((s i).1, (s i).2, y i)) t' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
        _ = n := sum_countOf _)⟩
  have hmaps : ∀ s ∈ goodSeqs, seqType s ∈ goodTypes := by
    intro s hs
    obtain ⟨hsQU, hsδ⟩ := Finset.mem_filter.mp hs
    have hsQUc := (Finset.mem_filter.mp hsQU).2
    simp only [goodTypes, Finset.mem_filter, Finset.mem_univ, true_and, seqType]
    refine ⟨sum_countOf _, ?_, ?_, hsδ⟩
    · ext ⟨a, b⟩
      have h1 := countOf_comp (fun t : Q × U × Y => (t.1, t.2.1))
        (fun i => ((s i).1, (s i).2, y i)) (a, b)
      rw [← h1]
      exact hsQUc (a, b)
    · ext c_y
      have h1 := countOf_comp (fun t : Q × U × Y => t.2.2)
        (fun i => ((s i).1, (s i).2, y i)) c_y
      rw [← h1]
      rfl
  have hcard_sum : (goodSeqs.card : ℝ) =
      ∑ d ∈ goodTypes, ((goodSeqs.filter (fun s => seqType s = d)).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
  have hper_type : ∀ d ∈ goodTypes,
      ((goodSeqs.filter (fun s => seqType s = d)).card : ℝ) / ((typeClass (n := n) cQU).card : ℝ) ≤
      ((n + 1 : ℝ) ^ (Fintype.card Y + Fintype.card (Q × U))) * (2 : ℝ) ^ (-(n : ℝ) * I₀) := by
    intro d hd
    obtain ⟨hds, hdQU, hdY, hdδ⟩ := (Finset.mem_filter.mp hd).2
    let dc : Q × U × Y → ℕ := fun t => (d t).val
    -- Inject goodSeqs.filter (seqType = d) into the y-fiber of typeClass dc
    have hfib_le : (goodSeqs.filter (fun s => seqType s = d)).card ≤
        ((typeClass (n := n) dc).filter (fun z => (fun t : Q × U × Y => t.2.2) ∘ z = y)).card := by
      refine Finset.card_le_card_of_injOn (fun s i => ((s i).1, (s i).2, y i)) ?_ ?_
      · intro s hs
        have hsd := (Finset.mem_filter.mp hs).2
        simp only [Finset.mem_filter, typeClass, Finset.mem_univ, true_and, Finset.mem_coe]
        refine ⟨fun t => ?_, by ext i; rfl⟩
        exact congrArg Fin.val (congrFun hsd t)
      · intro s₁ _ s₂ _ h
        ext i
        · exact congrArg (fun f => (f i).1) h
        · exact congrArg (fun f => (f i).2.1) h
    have hy_mem : y ∈ typeClass (n := n) (pushCount (fun t : Q × U × Y => t.2.2) dc) := by
      simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
      intro c_y
      exact (congrFun hdY c_y).symm
    have hfib_eq := card_typeClass_eq_mul_fiber (fun t : Q × U × Y => t.2.2) dc hy_mem
    have hTY_pos : (0 : ℝ) < ((typeClass (n := n) (pushCount (fun t : Q × U × Y => t.2.2) dc)).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨y, hy_mem⟩)
    have hfib_real : (((typeClass (n := n) dc).filter (fun z => (fun t : Q × U × Y => t.2.2) ∘ z = y)).card : ℝ) =
        ((typeClass (n := n) dc).card : ℝ) /
        ((typeClass (n := n) (pushCount (fun t : Q × U × Y => t.2.2) dc)).card : ℝ) := by
      rw [eq_div_iff hTY_pos.ne']
      have hnat : ((typeClass (n := n) dc).filter (fun z => (fun t : Q × U × Y => t.2.2) ∘ z = y)).card *
          (typeClass (n := n) (pushCount (fun t : Q × U × Y => t.2.2) dc)).card =
          (typeClass (n := n) dc).card := by
        rw [mul_comm]; exact hfib_eq.symm
      exact_mod_cast hnat
    have hup_d := card_typeClass_le_two_pow_ent hn hds
    have hsumY : ∑ c_y : Y, pushCount (fun t : Q × U × Y => t.2.2) dc c_y = n := by
      have : ∑ c_y : Y, countOf y c_y = n := sum_countOf y
      rwa [hdY]
    have hlo_Y := card_typeClass_ge_poly_two_pow_ent hn hsumY
    have hlo_QU := card_typeClass_ge_poly_two_pow_ent hn hcQU
    have hRpmf := isPMF_typePMF hn hds
    have hmi_ge : I₀ ≤ ent (typePMF n cQU) +
        ent (typePMF n (pushCount (fun t : Q × U × Y => t.2.2) dc)) - ent (typePMF n dc) := by
      have hmi := hI (typePMF n dc) hRpmf hdδ
      unfold mi at hmi
      rw [push_comp, push_comp] at hmi
      have h1 : push (Prod.fst ∘ fun t : Q × U × Y => ((t.1, t.2.1), t.2.2)) (typePMF n dc) =
          typePMF n cQU := by
        change push (fun t : Q × U × Y => (t.1, t.2.1)) (typePMF n dc) = typePMF n cQU
        rw [push_typePMF, hdQU]
      have h2 : push (Prod.snd ∘ fun t : Q × U × Y => ((t.1, t.2.1), t.2.2)) (typePMF n dc) =
          typePMF n (pushCount (fun t : Q × U × Y => t.2.2) dc) := by
        change push (fun t : Q × U × Y => t.2.2) (typePMF n dc) = _
        rw [push_typePMF]
      have h3 : ent (push (fun t : Q × U × Y => ((t.1, t.2.1), t.2.2)) (typePMF n dc)) =
          ent (typePMF n dc) := by
        let e : (Q × U × Y) ≃ ((Q × U) × Y) :=
          { toFun := fun t => ((t.1, t.2.1), t.2.2)
            invFun := fun t => (t.1.1, t.1.2, t.2)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        exact ent_push_equiv e _
      rw [h1, h2, h3] at hmi
      exact hmi
    have hpY_pos : (0 : ℝ) < (n + 1 : ℝ) ^ (Fintype.card Y) := pow_pos (by positivity) _
    have hpQU_pos : (0 : ℝ) < (n + 1 : ℝ) ^ (Fintype.card (Q × U)) := pow_pos (by positivity) _
    have h2Y_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n (pushCount (fun t : Q × U × Y => t.2.2) dc))) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have h2QU_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQU)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hden_ge : (((n + 1 : ℝ) ^ (Fintype.card Y))⁻¹ *
          (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n (pushCount (fun t : Q × U × Y => t.2.2) dc)))) *
        (((n + 1 : ℝ) ^ (Fintype.card (Q × U)))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQU))) ≤
        ((typeClass (n := n) (pushCount (fun t : Q × U × Y => t.2.2) dc)).card : ℝ) *
        ((typeClass (n := n) cQU).card : ℝ) :=
      mul_le_mul hlo_Y hlo_QU (by positivity) hTY_pos.le
    calc ((goodSeqs.filter (fun s => seqType s = d)).card : ℝ) / ((typeClass (n := n) cQU).card : ℝ)
        ≤ (((typeClass (n := n) dc).filter (fun z => (fun t : Q × U × Y => t.2.2) ∘ z = y)).card : ℝ) /
            ((typeClass (n := n) cQU).card : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hfib_le) hTQU_pos.le
      _ = ((typeClass (n := n) dc).card : ℝ) /
            (((typeClass (n := n) (pushCount (fun t : Q × U × Y => t.2.2) dc)).card : ℝ) *
              ((typeClass (n := n) cQU).card : ℝ)) := by
          rw [hfib_real, div_div]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n dc)) /
            ((((n + 1 : ℝ) ^ (Fintype.card Y))⁻¹ *
              (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n (pushCount (fun t : Q × U × Y => t.2.2) dc)))) *
            (((n + 1 : ℝ) ^ (Fintype.card (Q × U)))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQU)))) := by
          refine div_le_div₀ (Real.rpow_nonneg (by norm_num) _) hup_d (by positivity) hden_ge
      _ = ((n + 1 : ℝ) ^ (Fintype.card Y + Fintype.card (Q × U))) *
            (2 : ℝ) ^ (-(n : ℝ) * (ent (typePMF n cQU) +
              ent (typePMF n (pushCount (fun t : Q × U × Y => t.2.2) dc)) - ent (typePMF n dc))) := by
          rw [pow_add]
          have hpow : (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n dc)) /
              ((2 : ℝ) ^ ((n : ℝ) * ent (typePMF n (pushCount (fun t : Q × U × Y => t.2.2) dc))) *
               (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQU))) =
              (2 : ℝ) ^ (-(n : ℝ) * (ent (typePMF n cQU) +
                ent (typePMF n (pushCount (fun t : Q × U × Y => t.2.2) dc)) - ent (typePMF n dc))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          rw [← hpow]
          field_simp [hpY_pos.ne', hpQU_pos.ne', h2Y_pos.ne', h2QU_pos.ne']
      _ ≤ ((n + 1 : ℝ) ^ (Fintype.card Y + Fintype.card (Q × U))) * (2 : ℝ) ^ (-(n : ℝ) * I₀) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hgood_card : (goodTypes.card : ℝ) ≤ (n + 1 : ℝ) ^ (Fintype.card (Q × U × Y)) := by
    have hnat : goodTypes.card ≤ (n + 1) ^ (Fintype.card (Q × U × Y)) := by
      calc goodTypes.card
          ≤ Fintype.card ((Q × U × Y) → Fin (n + 1)) := Finset.card_le_univ goodTypes
        _ = (n + 1) ^ (Fintype.card (Q × U × Y)) := by rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast hnat
  calc (goodSeqs.card : ℝ) / ((typeClass (n := n) cQU).card : ℝ)
      = ∑ d ∈ goodTypes,
          ((goodSeqs.filter (fun s => seqType s = d)).card : ℝ) / ((typeClass (n := n) cQU).card : ℝ) := by
        rw [hcard_sum, Finset.sum_div]
    _ ≤ ∑ _d ∈ goodTypes,
          ((n + 1 : ℝ) ^ (Fintype.card Y + Fintype.card (Q × U))) * (2 : ℝ) ^ (-(n : ℝ) * I₀) :=
        Finset.sum_le_sum hper_type
    _ = (goodTypes.card : ℝ) *
          (((n + 1 : ℝ) ^ (Fintype.card Y + Fintype.card (Q × U))) * (2 : ℝ) ^ (-(n : ℝ) * I₀)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y))) *
          (((n + 1 : ℝ) ^ (Fintype.card Y + Fintype.card (Q × U))) * (2 : ℝ) ^ (-(n : ℝ) * I₀)) :=
        mul_le_mul_of_nonneg_right hgood_card (by positivity)
    _ = ((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y) + Fintype.card Y + Fintype.card (Q × U))) *
          (2 : ℝ) ^ (-(n : ℝ) * I₀) := by
        rw [← mul_assoc, ← pow_add, add_assoc]

lemma packing_cond_bound {Q U Y : Type*} [Fintype Q] [Fintype U] [Fintype Y]
    [DecidableEq Q] [DecidableEq U] [DecidableEq Y] {n : ℕ} (hn : 0 < n)
    (cQU : Q × U → ℕ) (hcQU : ∑ p, cQU p = n)
    (J : Q × U × Y → ℝ) (δ B₀ : ℝ)
    (hB : ∀ R : Q × U × Y → ℝ, IsPMF R → (∀ t, |R t - J t| ≤ δ) →
      B₀ ≤ cmi (push (fun t => (t.2.1, t.2.2, t.1)) R))
    (q : Fin n → Q) (hq : q ∈ typeClass (n := n) (pushCount Prod.fst cQU))
    (y : Fin n → Y) :
    let fiber := (typeClass (n := n) cQU).filter (fun s => Prod.fst ∘ s = q)
    ((fiber.filter (fun s =>
      ∀ t : Q × U × Y, |typePMF n (countOf (fun i => ((s i).1, (s i).2, y i))) t - J t| ≤ δ)).card : ℝ) /
      (fiber.card : ℝ) ≤
      ((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y) + Fintype.card (Q × Y) + Fintype.card (Q × U))) *
        (2 : ℝ) ^ (-(n : ℝ) * B₀) := by
  intro fiber
  have hfib_eq0 := card_typeClass_eq_mul_fiber Prod.fst cQU hq
  have hTQ_pos : (0 : ℝ) < ((typeClass (n := n) (pushCount Prod.fst cQU)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨q, hq⟩)
  have hTQU_pos : (0 : ℝ) < ((typeClass (n := n) cQU).card : ℝ) :=
    Nat.cast_pos.mpr (typeClass_nonempty hcQU).card_pos
  have hfib_pos : (0 : ℝ) < (fiber.card : ℝ) := by
    have hnat : (typeClass (n := n) cQU).card =
        (typeClass (n := n) (pushCount Prod.fst cQU)).card * fiber.card := hfib_eq0
    have hpos : 0 < fiber.card := by
      by_contra h0
      have h0' : fiber.card = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', mul_zero] at hnat
      have := (typeClass_nonempty hcQU).card_pos
      omega
    exact Nat.cast_pos.mpr hpos
  have hfib_val : (fiber.card : ℝ) =
      ((typeClass (n := n) cQU).card : ℝ) /
      ((typeClass (n := n) (pushCount Prod.fst cQU)).card : ℝ) := by
    rw [eq_div_iff hTQ_pos.ne']
    have hnat : fiber.card * (typeClass (n := n) (pushCount Prod.fst cQU)).card =
        (typeClass (n := n) cQU).card := by rw [mul_comm]; exact hfib_eq0.symm
    exact_mod_cast hnat
  let goodTypes : Finset ((Q × U × Y) → Fin (n + 1)) :=
    Finset.univ.filter (fun d =>
      (∑ t, (d t).val = n) ∧
      (pushCount (fun t : Q × U × Y => (t.1, t.2.1)) (fun t => (d t).val) = cQU) ∧
      (pushCount (fun t : Q × U × Y => (t.1, t.2.2)) (fun t => (d t).val) = countOf (fun i => (q i, y i))) ∧
      (∀ t, |typePMF n (fun t => (d t).val) t - J t| ≤ δ))
  let goodSeqs := fiber.filter (fun s =>
    ∀ t : Q × U × Y, |typePMF n (countOf (fun i => ((s i).1, (s i).2, y i))) t - J t| ≤ δ)
  let seqType : (Fin n → Q × U) → ((Q × U × Y) → Fin (n + 1)) :=
    fun s t => ⟨countOf (fun i => ((s i).1, (s i).2, y i)) t, Nat.lt_succ_of_le (by
      calc countOf (fun i => ((s i).1, (s i).2, y i)) t
          ≤ ∑ t', countOf (fun i => ((s i).1, (s i).2, y i)) t' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
        _ = n := sum_countOf _)⟩
  have hmaps : ∀ s ∈ goodSeqs, seqType s ∈ goodTypes := by
    intro s hs
    obtain ⟨hsfib, hsδ⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsQU, hsq⟩ := Finset.mem_filter.mp hsfib
    have hsQUc := (Finset.mem_filter.mp hsQU).2
    simp only [goodTypes, Finset.mem_filter, Finset.mem_univ, true_and, seqType]
    refine ⟨sum_countOf _, ?_, ?_, hsδ⟩
    · ext ⟨a, b⟩
      have h1 := countOf_comp (fun t : Q × U × Y => (t.1, t.2.1))
        (fun i => ((s i).1, (s i).2, y i)) (a, b)
      rw [← h1]
      exact hsQUc (a, b)
    · ext ⟨a, c_y⟩
      have h1 := countOf_comp (fun t : Q × U × Y => (t.1, t.2.2))
        (fun i => ((s i).1, (s i).2, y i)) (a, c_y)
      rw [← h1]
      have hcomp : ((fun t : Q × U × Y => (t.1, t.2.2)) ∘ fun i => ((s i).1, (s i).2, y i)) =
          fun i => (q i, y i) := by
        ext i
        · exact congrFun hsq i
        · rfl
      rw [hcomp]
  have hcard_sum : (goodSeqs.card : ℝ) =
      ∑ d ∈ goodTypes, ((goodSeqs.filter (fun s => seqType s = d)).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
  have hper_type : ∀ d ∈ goodTypes,
      ((goodSeqs.filter (fun s => seqType s = d)).card : ℝ) / (fiber.card : ℝ) ≤
      ((n + 1 : ℝ) ^ (Fintype.card (Q × Y) + Fintype.card (Q × U))) * (2 : ℝ) ^ (-(n : ℝ) * B₀) := by
    intro d hd
    obtain ⟨hds, hdQU, hdQY, hdδ⟩ := (Finset.mem_filter.mp hd).2
    let dc : Q × U × Y → ℕ := fun t => (d t).val
    have hfib_le : (goodSeqs.filter (fun s => seqType s = d)).card ≤
        ((typeClass (n := n) dc).filter
          (fun z => (fun t : Q × U × Y => (t.1, t.2.2)) ∘ z = fun i => (q i, y i))).card := by
      refine Finset.card_le_card_of_injOn (fun s i => ((s i).1, (s i).2, y i)) ?_ ?_
      · intro s hs
        obtain ⟨hs1, hsd⟩ := Finset.mem_filter.mp hs
        have hsq := (Finset.mem_filter.mp (Finset.mem_filter.mp hs1).1).2
        simp only [Finset.mem_filter, typeClass, Finset.mem_univ, true_and, Finset.mem_coe]
        refine ⟨fun t => congrArg Fin.val (congrFun hsd t), ?_⟩
        ext i
        · exact congrFun hsq i
        · rfl
      · intro s₁ _ s₂ _ h
        ext i
        · exact congrArg (fun f => (f i).1) h
        · exact congrArg (fun f => (f i).2.1) h
    have hqy_mem : (fun i => (q i, y i)) ∈
        typeClass (n := n) (pushCount (fun t : Q × U × Y => (t.1, t.2.2)) dc) := by
      simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
      intro p
      exact (congrFun hdQY p).symm
    have hfib_eq := card_typeClass_eq_mul_fiber (fun t : Q × U × Y => (t.1, t.2.2)) dc hqy_mem
    have hTQY_pos : (0 : ℝ) <
        ((typeClass (n := n) (pushCount (fun t : Q × U × Y => (t.1, t.2.2)) dc)).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fun i => (q i, y i), hqy_mem⟩)
    have hfib_real :
        (((typeClass (n := n) dc).filter
          (fun z => (fun t : Q × U × Y => (t.1, t.2.2)) ∘ z = fun i => (q i, y i))).card : ℝ) =
        ((typeClass (n := n) dc).card : ℝ) /
        ((typeClass (n := n) (pushCount (fun t : Q × U × Y => (t.1, t.2.2)) dc)).card : ℝ) := by
      rw [eq_div_iff hTQY_pos.ne']
      have hnat : ((typeClass (n := n) dc).filter
            (fun z => (fun t : Q × U × Y => (t.1, t.2.2)) ∘ z = fun i => (q i, y i))).card *
          (typeClass (n := n) (pushCount (fun t : Q × U × Y => (t.1, t.2.2)) dc)).card =
          (typeClass (n := n) dc).card := by rw [mul_comm]; exact hfib_eq.symm
      exact_mod_cast hnat
    have hsumQ : ∑ a : Q, pushCount Prod.fst cQU a = n := by
      have : ∑ a : Q, countOf q a = n := sum_countOf q
      have hqe := (Finset.mem_filter.mp hq).2
      simpa [hqe] using this
    have hsumQY : ∑ p : Q × Y, pushCount (fun t : Q × U × Y => (t.1, t.2.2)) dc p = n := by
      have : ∑ p : Q × Y, countOf (fun i => (q i, y i)) p = n := sum_countOf _
      rwa [hdQY]
    have hup_d := card_typeClass_le_two_pow_ent hn hds
    have hup_Q := card_typeClass_le_two_pow_ent hn hsumQ
    have hlo_QY := card_typeClass_ge_poly_two_pow_ent hn hsumQY
    have hlo_QU := card_typeClass_ge_poly_two_pow_ent hn hcQU
    have hRpmf := isPMF_typePMF hn hds
    have hcmi_ge : B₀ ≤ ent (typePMF n cQU) +
        ent (typePMF n (pushCount (fun t : Q × U × Y => (t.1, t.2.2)) dc)) -
        ent (typePMF n dc) - ent (typePMF n (pushCount Prod.fst cQU)) := by
      have hcmi := hB (typePMF n dc) hRpmf hdδ
      unfold cmi at hcmi
      simp only [push_comp] at hcmi
      have h1 : ent (push (fun t : Q × U × Y => (t.2.1, t.1)) (typePMF n dc)) =
          ent (typePMF n cQU) := by
        have hcomp : (fun t : Q × U × Y => (t.2.1, t.1)) =
            (Equiv.prodComm Q U) ∘ (fun t : Q × U × Y => (t.1, t.2.1)) := rfl
        rw [hcomp, ← push_comp, ent_push_equiv, push_typePMF, hdQU]
      have h2 : ent (push (fun t : Q × U × Y => (t.2.2, t.1)) (typePMF n dc)) =
          ent (typePMF n (pushCount (fun t : Q × U × Y => (t.1, t.2.2)) dc)) := by
        have hcomp : (fun t : Q × U × Y => (t.2.2, t.1)) =
            (Equiv.prodComm Q Y) ∘ (fun t : Q × U × Y => (t.1, t.2.2)) := rfl
        rw [hcomp, ← push_comp, ent_push_equiv, push_typePMF]
      have h3 : ent (push (fun t : Q × U × Y => (t.2.1, t.2.2, t.1)) (typePMF n dc)) =
          ent (typePMF n dc) := by
        let e : (Q × U × Y) ≃ (U × Y × Q) :=
          { toFun := fun t => (t.2.1, t.2.2, t.1)
            invFun := fun t => (t.2.2, t.1, t.2.1)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        exact ent_push_equiv e _
      have h4 : push (fun t : Q × U × Y => t.1) (typePMF n dc) =
          typePMF n (pushCount Prod.fst cQU) := by
        have hcomp : (fun t : Q × U × Y => t.1) =
            Prod.fst ∘ (fun t : Q × U × Y => (t.1, t.2.1)) := rfl
        rw [hcomp, ← push_comp, push_typePMF, hdQU, push_typePMF]
      change B₀ ≤ ent (push (fun t : Q × U × Y => (t.2.1, t.1)) (typePMF n dc)) +
        ent (push (fun t : Q × U × Y => (t.2.2, t.1)) (typePMF n dc)) -
        ent (push (fun t : Q × U × Y => (t.2.1, t.2.2, t.1)) (typePMF n dc)) -
        ent (push (fun t : Q × U × Y => t.1) (typePMF n dc)) at hcmi
      rw [h1, h2, h3, h4] at hcmi
      exact hcmi
    have hpQY_pos : (0 : ℝ) < (n + 1 : ℝ) ^ (Fintype.card (Q × Y)) := pow_pos (by positivity) _
    have hpQU_pos : (0 : ℝ) < (n + 1 : ℝ) ^ (Fintype.card (Q × U)) := pow_pos (by positivity) _
    have h2QY_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n (pushCount (fun t : Q × U × Y => (t.1, t.2.2)) dc))) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have h2QU_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQU)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hnum_le : ((typeClass (n := n) dc).card : ℝ) *
        ((typeClass (n := n) (pushCount Prod.fst cQU)).card : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n dc)) *
        (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n (pushCount Prod.fst cQU))) :=
      mul_le_mul hup_d hup_Q (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    have hden_ge : (((n + 1 : ℝ) ^ (Fintype.card (Q × Y)))⁻¹ *
          (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n (pushCount (fun t : Q × U × Y => (t.1, t.2.2)) dc)))) *
        (((n + 1 : ℝ) ^ (Fintype.card (Q × U)))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQU))) ≤
        ((typeClass (n := n) (pushCount (fun t : Q × U × Y => (t.1, t.2.2)) dc)).card : ℝ) *
        ((typeClass (n := n) cQU).card : ℝ) :=
      mul_le_mul hlo_QY hlo_QU (by positivity) hTQY_pos.le
    calc ((goodSeqs.filter (fun s => seqType s = d)).card : ℝ) / (fiber.card : ℝ)
        ≤ (((typeClass (n := n) dc).filter
            (fun z => (fun t : Q × U × Y => (t.1, t.2.2)) ∘ z = fun i => (q i, y i))).card : ℝ) /
            (fiber.card : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hfib_le) hfib_pos.le
      _ = (((typeClass (n := n) dc).card : ℝ) *
            ((typeClass (n := n) (pushCount Prod.fst cQU)).card : ℝ)) /
          (((typeClass (n := n) (pushCount (fun t : Q × U × Y => (t.1, t.2.2)) dc)).card : ℝ) *
            ((typeClass (n := n) cQU).card : ℝ)) := by
          rw [hfib_real, hfib_val]; field_simp [hTQY_pos.ne', hTQ_pos.ne', hTQU_pos.ne']
      _ ≤ ((2 : ℝ) ^ ((n : ℝ) * ent (typePMF n dc)) *
            (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n (pushCount Prod.fst cQU)))) /
          ((((n + 1 : ℝ) ^ (Fintype.card (Q × Y)))⁻¹ *
            (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n (pushCount (fun t : Q × U × Y => (t.1, t.2.2)) dc)))) *
           (((n + 1 : ℝ) ^ (Fintype.card (Q × U)))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQU)))) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = ((n + 1 : ℝ) ^ (Fintype.card (Q × Y) + Fintype.card (Q × U))) *
          (2 : ℝ) ^ (-(n : ℝ) * (ent (typePMF n cQU) +
            ent (typePMF n (pushCount (fun t : Q × U × Y => (t.1, t.2.2)) dc)) -
            ent (typePMF n dc) - ent (typePMF n (pushCount Prod.fst cQU)))) := by
          rw [pow_add]
          have hpow : ((2 : ℝ) ^ ((n : ℝ) * ent (typePMF n dc)) *
                (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n (pushCount Prod.fst cQU)))) /
              ((2 : ℝ) ^ ((n : ℝ) * ent (typePMF n (pushCount (fun t : Q × U × Y => (t.1, t.2.2)) dc))) *
               (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQU))) =
              (2 : ℝ) ^ (-(n : ℝ) * (ent (typePMF n cQU) +
                ent (typePMF n (pushCount (fun t : Q × U × Y => (t.1, t.2.2)) dc)) -
                ent (typePMF n dc) - ent (typePMF n (pushCount Prod.fst cQU)))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          rw [← hpow]
          field_simp [hpQY_pos.ne', hpQU_pos.ne', h2QY_pos.ne', h2QU_pos.ne']
      _ ≤ ((n + 1 : ℝ) ^ (Fintype.card (Q × Y) + Fintype.card (Q × U))) * (2 : ℝ) ^ (-(n : ℝ) * B₀) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hgood_card : (goodTypes.card : ℝ) ≤ (n + 1 : ℝ) ^ (Fintype.card (Q × U × Y)) := by
    have hnat : goodTypes.card ≤ (n + 1) ^ (Fintype.card (Q × U × Y)) := by
      calc goodTypes.card
          ≤ Fintype.card ((Q × U × Y) → Fin (n + 1)) := Finset.card_le_univ goodTypes
        _ = (n + 1) ^ (Fintype.card (Q × U × Y)) := by rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast hnat
  calc (goodSeqs.card : ℝ) / (fiber.card : ℝ)
      = ∑ d ∈ goodTypes,
          ((goodSeqs.filter (fun s => seqType s = d)).card : ℝ) / (fiber.card : ℝ) := by
        rw [hcard_sum, Finset.sum_div]
    _ ≤ ∑ _d ∈ goodTypes,
          ((n + 1 : ℝ) ^ (Fintype.card (Q × Y) + Fintype.card (Q × U))) * (2 : ℝ) ^ (-(n : ℝ) * B₀) :=
        Finset.sum_le_sum hper_type
    _ = (goodTypes.card : ℝ) *
          (((n + 1 : ℝ) ^ (Fintype.card (Q × Y) + Fintype.card (Q × U))) * (2 : ℝ) ^ (-(n : ℝ) * B₀)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y))) *
          (((n + 1 : ℝ) ^ (Fintype.card (Q × Y) + Fintype.card (Q × U))) * (2 : ℝ) ^ (-(n : ℝ) * B₀)) :=
        mul_le_mul_of_nonneg_right hgood_card (by positivity)
    _ = ((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y) + Fintype.card (Q × Y) + Fintype.card (Q × U))) *
          (2 : ℝ) ^ (-(n : ℝ) * B₀) := by
        rw [← mul_assoc, ← pow_add, add_assoc]


/-! ### Section 5A: Generic Codebook Marginalization and Type-Covering Helpers -/

lemma ite_sum_zero {α : Type*} [Fintype α] (P : Prop) [Decidable P] (f : α → ℝ) :
    (if P then ∑ a : α, f a else 0) = ∑ a : α, if P then f a else 0 := by
  split_ifs <;> simp

lemma ite_sum_zero_nat {α : Type*} [Fintype α] (P : Prop) [Decidable P] (f : α → ℕ) :
    (if P then ∑ a : α, f a else 0) = ∑ a : α, if P then f a else 0 := by
  split_ifs <;> simp

lemma tendsto_poly_mul_two_pow_neg (C : ℝ) (K : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => C * (n + 1 : ℝ) ^ K * (2 : ℝ) ^ (-(n : ℝ) * γ)) atTop (𝓝 0) := by
  let r : ℝ := (2 : ℝ) ^ (-γ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hrpos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := by
    dsimp [r]
    rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by simp]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hbase : Tendsto (fun m : ℕ => (m : ℝ) ^ K * r ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one K hr0 hr1
  have hshift : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ K * r ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hbase
  have hmul : Tendsto (fun n : ℕ => (C * r⁻¹) * (((n + 1 : ℕ) : ℝ) ^ K * r ^ (n + 1))) atTop (𝓝 0) := by
    simpa using hshift.const_mul (C * r⁻¹)
  refine hmul.congr fun n => ?_
  have hpow : (2 : ℝ) ^ (-(n : ℝ) * γ) = r ^ n := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rw [hpow, pow_succ, Nat.cast_add, Nat.cast_one]
  field_simp [hrpos.ne']

def arrowProdEquiv {ι α β : Type*} : (ι → α × β) ≃ (ι → α) × (ι → β) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv f := by ext i <;> rfl
  right_inv p := by ext i <;> rfl

lemma sum_channel_fst {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂] {n : ℕ}
    (W : X → Y₁ × Y₂ → ℝ) (x : Fin n → X) (f : (Fin n → Y₁) → ℝ) :
    ∑ y : Fin n → Y₁ × Y₂, (∏ i : Fin n, W (x i) (y i)) * f (fun i => (y i).1) =
      ∑ y₁ : Fin n → Y₁, (∏ i : Fin n, ∑ b : Y₂, W (x i) (y₁ i, b)) * f y₁ := by
  let e : (Fin n → Y₁ × Y₂) ≃ (Fin n → Y₁) × (Fin n → Y₂) := arrowProdEquiv
  trans (∑ p : (Fin n → Y₁) × (Fin n → Y₂), (∏ i : Fin n, W (x i) (p.1 i, p.2 i)) * f p.1)
  · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    dsimp only
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun i b => W (x i) (y₁ i, b))]

lemma sum_channel_snd {X Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂] {n : ℕ}
    (W : X → Y₁ × Y₂ → ℝ) (x : Fin n → X) (f : (Fin n → Y₂) → ℝ) :
    ∑ y : Fin n → Y₁ × Y₂, (∏ i : Fin n, W (x i) (y i)) * f (fun i => (y i).2) =
      ∑ y₂ : Fin n → Y₂, (∏ i : Fin n, ∑ a : Y₁, W (x i) (a, y₂ i)) * f y₂ := by
  let e : (Fin n → Y₁ × Y₂) ≃ (Fin n → Y₁) × (Fin n → Y₂) := arrowProdEquiv
  trans (∑ p : (Fin n → Y₁) × (Fin n → Y₂), (∏ i : Fin n, W (x i) (p.1 i, p.2 i)) * f p.2)
  · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    dsimp only
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun i a => W (x i) (a, y₂ i))]

def singleSplitEquiv {ι α : Type*} [DecidableEq ι] (i₀ : ι) :
    (ι → α) ≃ α × ({i : ι // i ≠ i₀} → α) where
  toFun f := (f i₀, fun i => f i.1)
  invFun p i := if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
  left_inv f := by
    ext i
    dsimp only
    split_ifs with h
    · exact congrArg f h.symm
    · rfl
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp
    · ext x
      dsimp only
      simp [x.2]

lemma sum_pi_single_split {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (i₀ : ι) (μ : ι → α → ℝ) (F : (ι → α) → ℝ) :
    ∑ u : ι → α, (∏ i : ι, μ i (u i)) * F u =
      ∑ u₁ : α, ∑ u₂ : {i : ι // i ≠ i₀} → α,
        μ i₀ u₁ * (∏ i : {i : ι // i ≠ i₀}, μ i.1 (u₂ i)) *
          F ((singleSplitEquiv i₀).symm (u₁, u₂)) := by
  let e := singleSplitEquiv (α := α) i₀
  trans (∑ p : α × ({i : ι // i ≠ i₀} → α),
    μ i₀ p.1 * (∏ i : {i : ι // i ≠ i₀}, μ i.1 (p.2 i)) * F (e.symm p))
  · refine Fintype.sum_equiv e _ _ fun u => ?_
    have hsymm : e.symm (e u) = u := e.symm_apply_apply u
    rw [hsymm]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    congr 1
    refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩
    · intro _ _; rfl
  · exact Fintype.sum_prod_type _

lemma sum_pi_subtype_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : ι → Prop) [DecidablePred P] (μ : ι → α → ℝ) (F : (ι → α) → ℝ) :
    ∑ u : ι → α, (∏ i : ι, μ i (u i)) * F u =
      ∑ u₁ : {i : ι // P i} → α, ∑ u₂ : {i : ι // ¬ P i} → α,
        (∏ i : {i : ι // P i}, μ i.1 (u₁ i)) * (∏ i : {i : ι // ¬ P i}, μ i.1 (u₂ i)) *
          F ((Equiv.piEquivPiSubtypeProd P (fun _ => α)).symm (u₁, u₂)) := by
  let e := Equiv.piEquivPiSubtypeProd P (fun _ => α)
  trans (∑ p : ({i : ι // P i} → α) × ({i : ι // ¬ P i} → α),
    (∏ i : {i : ι // P i}, μ i.1 (p.1 i)) * (∏ i : {i : ι // ¬ P i}, μ i.1 (p.2 i)) *
      F (e.symm p))
  · refine Fintype.sum_equiv e _ _ fun u => ?_
    have hsymm : e.symm (e u) = u := e.symm_apply_apply u
    rw [hsymm]
    congr 1
    rw [← Fintype.prod_subtype_mul_prod_subtype P (fun i => μ i (u i))]
    rfl
  · exact Fintype.sum_prod_type _

lemma exists_le_of_weighted_sum_le {α : Type*} [Fintype α] {w f : α → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) {ε : ℝ}
    (hsum : ∑ a, w a * f a ≤ ε) : ∃ a : α, f a ≤ ε := by
  by_contra h
  push Not at h
  have hlt : ε < ∑ a, w a * f a := by
    have hex : ∃ a₀ : α, 0 < w a₀ := by
      by_contra h0
      push Not at h0
      have : ∑ a, w a = 0 := Finset.sum_eq_zero fun a _ => le_antisymm (h0 a) (hw0 a)
      linarith
    obtain ⟨a₀, ha₀⟩ := hex
    calc ε = ∑ a, w a * ε := by rw [← Finset.sum_mul, hw1, one_mul]
      _ < ∑ a, w a * f a := by
          refine Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (h a).le (hw0 a)) ?_
          exact ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (h a₀) ha₀⟩
  linarith

lemma card_fiber_of_prod {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} (c : α × β → ℕ) (q : Fin n → α) :
    ((Finset.univ : Finset (Fin n → β)).filter
      (fun u => (fun i => (q i, u i)) ∈ typeClass (n := n) c)).card =
    ((typeClass (n := n) c).filter (fun s => Prod.fst ∘ s = q)).card := by
  refine Finset.card_bij (fun u _ => fun i => (q i, u i)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu, by ext i; rfl⟩
  · intro u₁ _ u₂ _ h
    ext i
    exact congrArg (fun f => (f i).2) h
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    refine ⟨fun i => (s i).2, ?_, ?_⟩
    · have heq : (fun i => (q i, (s i).2)) = s := by
        ext i
        · exact (congrFun hs.2 i).symm
        · rfl
      rw [heq]; exact hs.1
    · ext i
      · exact (congrFun hs.2 i).symm
      · rfl

lemma card_typeClass_prod_eq_mul_fiber {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} (c : α × β → ℕ)
    {q : Fin n → α} (hq : q ∈ typeClass (n := n) (pushCount Prod.fst c)) :
    (typeClass (n := n) c).card =
      (typeClass (n := n) (pushCount Prod.fst c)).card *
        ((Finset.univ : Finset (Fin n → β)).filter
          (fun u => (fun i => (q i, u i)) ∈ typeClass (n := n) c)).card := by
  rw [card_fiber_of_prod]
  exact card_typeClass_eq_mul_fiber Prod.fst c hq

lemma cov_marg_generic {Qseq Aseq Bseq : Type*} [Fintype Qseq] [Fintype Aseq] [Fintype Bseq]
    {M₀ M_A L_A M_B L_B : ℕ}
    (μQ : Qseq → ℝ) (hμQ1 : ∑ q, μQ q = 1)
    (μA : Qseq → Aseq → ℝ) (hμA1 : ∀ q, ∑ a, μA q a = 1)
    (μB : Qseq → Bseq → ℝ) (hμB1 : ∀ q, ∑ b, μB q b = 1)
    (m₀ : Fin M₀) (mA : Fin M_A) (mB : Fin M_B)
    (F : Qseq → (Fin L_A → Aseq) → (Fin L_B → Bseq) → ℝ) :
    ∑ q : Fin M₀ → Qseq, ∑ a : (Fin M₀ × Fin M_A × Fin L_A) → Aseq,
      ∑ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq,
        ((∏ j, μQ (q j)) * (∏ idx, μA (q idx.1) (a idx)) * (∏ idx, μB (q idx.1) (b idx))) *
          F (q m₀) (fun lA => a (m₀, mA, lA)) (fun lB => b (m₀, mB, lB)) =
    ∑ q₀ : Qseq, μQ q₀ * ∑ a₀ : Fin L_A → Aseq, ∑ b₀ : Fin L_B → Bseq,
      (∏ lA, μA q₀ (a₀ lA)) * (∏ lB, μB q₀ (b₀ lB)) * F q₀ a₀ b₀ := by
  let PA : Fin M₀ × Fin M_A × Fin L_A → Prop := fun idx => idx.1 = m₀ ∧ idx.2.1 = mA
  let PB : Fin M₀ × Fin M_B × Fin L_B → Prop := fun idx => idx.1 = m₀ ∧ idx.2.1 = mB
  let eA : {idx : Fin M₀ × Fin M_A × Fin L_A // PA idx} ≃ Fin L_A :=
    { toFun := fun x => x.1.2.2
      invFun := fun lA => ⟨(m₀, mA, lA), ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨⟨x, y, l⟩, ⟨hx, hy⟩⟩ => by subst hx; subst hy; rfl
      right_inv := fun _ => rfl }
  let eB : {idx : Fin M₀ × Fin M_B × Fin L_B // PB idx} ≃ Fin L_B :=
    { toFun := fun x => x.1.2.2
      invFun := fun lB => ⟨(m₀, mB, lB), ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨⟨x, y, l⟩, ⟨hx, hy⟩⟩ => by subst hx; subst hy; rfl
      right_inv := fun _ => rfl }
  have hq_step : ∀ q : Fin M₀ → Qseq,
      ∑ a : (Fin M₀ × Fin M_A × Fin L_A) → Aseq, ∑ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq,
        ((∏ j, μQ (q j)) * (∏ idx, μA (q idx.1) (a idx)) * (∏ idx, μB (q idx.1) (b idx))) *
          F (q m₀) (fun lA => a (m₀, mA, lA)) (fun lB => b (m₀, mB, lB)) =
      (∏ j, μQ (q j)) * ∑ a₀ : Fin L_A → Aseq, ∑ b₀ : Fin L_B → Bseq,
        (∏ lA, μA (q m₀) (a₀ lA)) * (∏ lB, μB (q m₀) (b₀ lB)) * F (q m₀) a₀ b₀ := by
    intro q
    have hb_step : ∀ a : (Fin M₀ × Fin M_A × Fin L_A) → Aseq,
        ∑ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq,
          ((∏ j, μQ (q j)) * (∏ idx, μA (q idx.1) (a idx)) * (∏ idx, μB (q idx.1) (b idx))) *
            F (q m₀) (fun lA => a (m₀, mA, lA)) (fun lB => b (m₀, mB, lB)) =
        ((∏ j, μQ (q j)) * (∏ idx, μA (q idx.1) (a idx))) *
          ∑ b₀ : Fin L_B → Bseq, (∏ lB, μB (q m₀) (b₀ lB)) * F (q m₀) (fun lA => a (m₀, mA, lA)) b₀ := by
      intro a
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [sum_pi_subtype_prod PB (fun idx => μB (q idx.1)) _]
      have hvalB : ∀ (b₁ : {idx // PB idx} → Bseq) (b₂ : {idx // ¬ PB idx} → Bseq),
          (fun lB => (Equiv.piEquivPiSubtypeProd PB (fun _ => Bseq)).symm (b₁, b₂) (m₀, mB, lB)) =
          fun lB => b₁ (eB.symm lB) := by
        intro b₁ b₂; ext lB; simp [Equiv.piEquivPiSubtypeProd_symm_apply, PB, eB]
      simp_rw [hvalB]
      have hmargB : ∀ b₁ : {idx // PB idx} → Bseq,
          ∑ b₂ : {idx // ¬ PB idx} → Bseq,
            (∏ i, μB (q i.1.1) (b₁ i)) * (∏ i, μB (q i.1.1) (b₂ i)) *
              F (q m₀) (fun lA => a (m₀, mA, lA)) (fun lB => b₁ (eB.symm lB)) =
          (∏ i, μB (q i.1.1) (b₁ i)) *
            F (q m₀) (fun lA => a (m₀, mA, lA)) (fun lB => b₁ (eB.symm lB)) := by
        intro b₁
        have hs : ∀ b₂ : {idx // ¬ PB idx} → Bseq,
            (∏ i, μB (q i.1.1) (b₁ i)) * (∏ i, μB (q i.1.1) (b₂ i)) *
              F (q m₀) (fun lA => a (m₀, mA, lA)) (fun lB => b₁ (eB.symm lB)) =
            (∏ i, μB (q i.1.1) (b₂ i)) *
              ((∏ i, μB (q i.1.1) (b₁ i)) *
                F (q m₀) (fun lA => a (m₀, mA, lA)) (fun lB => b₁ (eB.symm lB))) := fun _ => by ring
        simp_rw [hs, ← Finset.sum_mul,
          sum_prod_weight_eq_one (fun i : {idx // ¬ PB idx} => μB (q i.1.1)) (fun _ => hμB1 _), one_mul]
      simp_rw [hmargB]
      congr 1
      refine Fintype.sum_equiv (Equiv.arrowCongr eB (Equiv.refl Bseq))
        (fun b₁ => (∏ i : {idx // PB idx}, μB (q i.1.1) (b₁ i)) *
          F (q m₀) (fun lA => a (m₀, mA, lA)) (fun lB => b₁ (eB.symm lB)))
        (fun b₀ => (∏ lB : Fin L_B, μB (q m₀) (b₀ lB)) * F (q m₀) (fun lA => a (m₀, mA, lA)) b₀)
        fun b₁ => ?_
      congr 1
      refine Fintype.prod_equiv eB _ _ fun x => ?_
      have hx1 : x.1.1 = m₀ := x.2.1
      rw [hx1]
      simp [Equiv.arrowCongr_apply]
    simp_rw [hb_step, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [sum_pi_subtype_prod PA (fun idx => μA (q idx.1)) _]
    have hvalA : ∀ (a₁ : {idx // PA idx} → Aseq) (a₂ : {idx // ¬ PA idx} → Aseq),
        (fun lA => (Equiv.piEquivPiSubtypeProd PA (fun _ => Aseq)).symm (a₁, a₂) (m₀, mA, lA)) =
        fun lA => a₁ (eA.symm lA) := by
      intro a₁ a₂; ext lA; simp [Equiv.piEquivPiSubtypeProd_symm_apply, PA, eA]
    simp_rw [hvalA]
    have hmargA : ∀ a₁ : {idx // PA idx} → Aseq,
        ∑ a₂ : {idx // ¬ PA idx} → Aseq,
          (∏ i, μA (q i.1.1) (a₁ i)) * (∏ i, μA (q i.1.1) (a₂ i)) *
            ∑ b₀ : Fin L_B → Bseq, (∏ lB, μB (q m₀) (b₀ lB)) * F (q m₀) (fun lA => a₁ (eA.symm lA)) b₀ =
        (∏ i, μA (q i.1.1) (a₁ i)) *
          ∑ b₀ : Fin L_B → Bseq, (∏ lB, μB (q m₀) (b₀ lB)) * F (q m₀) (fun lA => a₁ (eA.symm lA)) b₀ := by
      intro a₁
      have hs : ∀ a₂ : {idx // ¬ PA idx} → Aseq,
          (∏ i, μA (q i.1.1) (a₁ i)) * (∏ i, μA (q i.1.1) (a₂ i)) *
            ∑ b₀ : Fin L_B → Bseq, (∏ lB, μB (q m₀) (b₀ lB)) * F (q m₀) (fun lA => a₁ (eA.symm lA)) b₀ =
          (∏ i, μA (q i.1.1) (a₂ i)) *
            ((∏ i, μA (q i.1.1) (a₁ i)) *
              ∑ b₀ : Fin L_B → Bseq, (∏ lB, μB (q m₀) (b₀ lB)) * F (q m₀) (fun lA => a₁ (eA.symm lA)) b₀) :=
        fun _ => by ring
      simp_rw [hs, ← Finset.sum_mul,
        sum_prod_weight_eq_one (fun i : {idx // ¬ PA idx} => μA (q i.1.1)) (fun _ => hμA1 _), one_mul]
    simp_rw [hmargA]
    refine Fintype.sum_equiv (Equiv.arrowCongr eA (Equiv.refl Aseq))
      (fun a₁ => (∏ i : {idx // PA idx}, μA (q i.1.1) (a₁ i)) *
        ∑ b₀ : Fin L_B → Bseq, (∏ lB, μB (q m₀) (b₀ lB)) * F (q m₀) (fun lA => a₁ (eA.symm lA)) b₀)
      (fun a₀ => (∏ lA : Fin L_A, μA (q m₀) (a₀ lA)) *
        ∑ b₀ : Fin L_B → Bseq, (∏ lB, μB (q m₀) (b₀ lB)) * F (q m₀) a₀ b₀)
      fun a₁ => ?_
    congr 1
    refine Fintype.prod_equiv eA _ _ fun x => ?_
    have hx1 : x.1.1 = m₀ := x.2.1
    rw [hx1]
    simp [Equiv.arrowCongr_apply]
  simp_rw [hq_step]
  exact sum_prod_mul_one (fun _ => μQ) (fun _ => hμQ1) m₀
    (fun q₀ => ∑ a₀ : Fin L_A → Aseq, ∑ b₀ : Fin L_B → Bseq,
      (∏ lA, μA q₀ (a₀ lA)) * (∏ lB, μB q₀ (b₀ lB)) * F q₀ a₀ b₀)

lemma fa_wrong_m0_generic {Qseq Aseq Bseq Xseq Yseq : Type*}
    [Fintype Qseq] [Fintype Aseq] [Fintype Bseq] [Fintype Yseq]
    (q_def : Qseq) (a_def : Aseq) (b_def : Bseq)
    {M₀ M_A L_A M_B L_B : ℕ}
    (μQ : Qseq → ℝ) (hμQ0 : ∀ q, 0 ≤ μQ q) (hμQ1 : ∑ q, μQ q = 1)
    (μA : Qseq → Aseq → ℝ) (hμA0 : ∀ q a, 0 ≤ μA q a) (hμA1 : ∀ q, ∑ a, μA q a = 1)
    (μB : Qseq → Bseq → ℝ) (hμB0 : ∀ q b, 0 ≤ μB q b) (hμB1 : ∀ q, ∑ b, μB q b = 1)
    (W_marg : Xseq → Yseq → ℝ) (hW0 : ∀ x y, 0 ≤ W_marg x y) (hW1 : ∀ x, ∑ y, W_marg x y = 1)
    (m₀ m₀' : Fin M₀) (hm₀' : m₀' ≠ m₀) (mA' : Fin M_A) (lA' : Fin L_A)
    (encFn : (Fin M₀ → Qseq) → ((Fin M₀ × Fin M_A × Fin L_A) → Aseq) →
      ((Fin M₀ × Fin M_B × Fin L_B) → Bseq) → Xseq)
    (henc : ∀ q₁ q₂ a₁ a₂ b₁ b₂, q₁ m₀ = q₂ m₀ →
      (∀ mA lA, a₁ (m₀, mA, lA) = a₂ (m₀, mA, lA)) →
      (∀ mB lB, b₁ (m₀, mB, lB) = b₂ (m₀, mB, lB)) →
      encFn q₁ a₁ b₁ = encFn q₂ a₂ b₂)
    (g : Qseq → Aseq → Yseq → ℝ) (bound : ℝ)
    (hbd : ∀ y : Yseq, ∑ q' : Qseq, μQ q' * ∑ a' : Aseq, μA q' a' * g q' a' y ≤ bound) :
    ∑ q : Fin M₀ → Qseq, ∑ a : (Fin M₀ × Fin M_A × Fin L_A) → Aseq,
      ∑ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq,
        ((∏ j, μQ (q j)) * (∏ idx, μA (q idx.1) (a idx)) * (∏ idx, μB (q idx.1) (b idx))) *
          ∑ y : Yseq, W_marg (encFn q a b) y * g (q m₀') (a (m₀', mA', lA')) y ≤ bound := by
  let PA : Fin M₀ × Fin M_A × Fin L_A → Prop := fun idx => idx.1 = m₀'
  let PB : Fin M₀ × Fin M_B × Fin L_B → Prop := fun idx => idx.1 = m₀'
  let eQ := singleSplitEquiv (α := Qseq) m₀'
  let eA := Equiv.piEquivPiSubtypeProd PA (fun _ => Aseq)
  let eB := Equiv.piEquivPiSubtypeProd PB (fun _ => Bseq)
  have hinner_q : ∀ q : Fin M₀ → Qseq,
      ∑ a : (Fin M₀ × Fin M_A × Fin L_A) → Aseq, ∑ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq,
        ((∏ j, μQ (q j)) * (∏ idx, μA (q idx.1) (a idx)) * (∏ idx, μB (q idx.1) (b idx))) *
          ∑ y : Yseq, W_marg (encFn q a b) y * g (q m₀') (a (m₀', mA', lA')) y =
      (∏ j, μQ (q j)) * ∑ a₂ : {idx // ¬ PA idx} → Aseq,
        (∏ i : {idx // ¬ PA idx}, μA (q i.1.1) (a₂ i)) *
        ∑ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq, (∏ idx, μB (q idx.1) (b idx)) *
          ∑ y : Yseq, W_marg (encFn q (eA.symm (fun _ => a_def, a₂)) b) y *
            (∑ a' : Aseq, μA (q m₀') a' * g (q m₀') a' y) := by
    intro q
    have h1 : ∀ a, ∑ b, ((∏ j, μQ (q j)) * (∏ idx, μA (q idx.1) (a idx)) * (∏ idx, μB (q idx.1) (b idx))) *
          ∑ y, W_marg (encFn q a b) y * g (q m₀') (a (m₀', mA', lA')) y =
        (∏ j, μQ (q j)) * ((∏ idx, μA (q idx.1) (a idx)) * ∑ b, (∏ idx, μB (q idx.1) (b idx)) *
          ∑ y, W_marg (encFn q a b) y * g (q m₀') (a (m₀', mA', lA')) y) := by
      intro a; simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [sum_pi_subtype_prod PA (fun idx => μA (q idx.1)) _]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    have henc_a : ∀ (a₁ : {idx // PA idx} → Aseq) b,
        encFn q ((Equiv.piEquivPiSubtypeProd PA (fun _ => Aseq)).symm (a₁, a₂)) b =
        encFn q (eA.symm (fun _ => a_def, a₂)) b := by
      intro a₁ b
      refine henc q q _ _ b b rfl ?_ (fun _ _ => rfl)
      intro mA lA
      have hnot : ¬ PA (m₀, mA, lA) := Ne.symm hm₀'
      simp [eA, Equiv.piEquivPiSubtypeProd_symm_apply, hnot]
    have ha1_at : ∀ a₁ : {idx // PA idx} → Aseq,
        (Equiv.piEquivPiSubtypeProd PA (fun _ => Aseq)).symm (a₁, a₂) (m₀', mA', lA') =
        a₁ ⟨(m₀', mA', lA'), rfl⟩ := fun a₁ => by
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, PA]
    simp_rw [henc_a, ha1_at]
    have hpull : ∀ a₁ : {idx // PA idx} → Aseq,
        (∏ i : {idx // PA idx}, μA (q i.1.1) (a₁ i)) *
          (∏ i : {idx // ¬ PA idx}, μA (q i.1.1) (a₂ i)) *
          ∑ b, (∏ idx, μB (q idx.1) (b idx)) *
            ∑ y, W_marg (encFn q (eA.symm (fun _ => a_def, a₂)) b) y * g (q m₀') (a₁ ⟨(m₀', mA', lA'), rfl⟩) y =
        (∏ i : {idx // ¬ PA idx}, μA (q i.1.1) (a₂ i)) *
          ∑ b, (∏ idx, μB (q idx.1) (b idx)) *
            ∑ y, W_marg (encFn q (eA.symm (fun _ => a_def, a₂)) b) y *
              ((∏ i : {idx // PA idx}, μA (q i.1.1) (a₁ i)) * g (q m₀') (a₁ ⟨(m₀', mA', lA'), rfl⟩) y) := by
      intro a₁; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact sum_prod_mul_one (fun i : {idx // PA idx} => μA (q i.1.1)) (fun _ => hμA1 _)
      ⟨(m₀', mA', lA'), rfl⟩ (fun a' => g (q m₀') a' y)
  simp_rw [hinner_q]
  rw [sum_pi_single_split m₀' (fun _ => μQ) _]
  rw [Finset.sum_comm]
  have houter : ∀ q₂ : {j : Fin M₀ // j ≠ m₀'} → Qseq,
      ∑ q₁ : Qseq,
        μQ q₁ * (∏ j : {j // j ≠ m₀'}, μQ (q₂ j)) *
        ∑ a₂ : {idx // ¬ PA idx} → Aseq,
          (∏ i : {idx // ¬ PA idx}, μA (eQ.symm (q₁, q₂) i.1.1) (a₂ i)) *
          ∑ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq, (∏ idx, μB (eQ.symm (q₁, q₂) idx.1) (b idx)) *
            ∑ y : Yseq, W_marg (encFn (eQ.symm (q₁, q₂)) (eA.symm (fun _ => a_def, a₂)) b) y *
              (∑ a' : Aseq, μA (eQ.symm (q₁, q₂) m₀') a' * g (eQ.symm (q₁, q₂) m₀') a' y) ≤
      (∏ j : {j // j ≠ m₀'}, μQ (q₂ j)) * bound := by
    intro q₂
    have hb_marg : ∀ (q₁ : Qseq) (a₂ : {idx // ¬ PA idx} → Aseq),
        ∑ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq, (∏ idx, μB (eQ.symm (q₁, q₂) idx.1) (b idx)) *
          ∑ y : Yseq, W_marg (encFn (eQ.symm (q₁, q₂)) (eA.symm (fun _ => a_def, a₂)) b) y *
            (∑ a' : Aseq, μA (eQ.symm (q₁, q₂) m₀') a' * g (eQ.symm (q₁, q₂) m₀') a' y) =
        ∑ b₂ : {idx // ¬ PB idx} → Bseq,
          (∏ i : {idx // ¬ PB idx}, μB (q₂ ⟨i.1.1, i.2⟩) (b₂ i)) *
          ∑ y : Yseq, W_marg (encFn (eQ.symm (q_def, q₂)) (eA.symm (fun _ => a_def, a₂))
            (eB.symm (fun _ => b_def, b₂))) y *
            (∑ a' : Aseq, μA q₁ a' * g q₁ a' y) := by
      intro q₁ a₂
      rw [sum_pi_subtype_prod PB (fun idx => μB (eQ.symm (q₁, q₂) idx.1)) _]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      have hq1_at : eQ.symm (q₁, q₂) m₀' = q₁ := by simp [eQ, singleSplitEquiv]
      have hq_not : ∀ i : {idx // ¬ PB idx}, eQ.symm (q₁, q₂) i.1.1 = q₂ ⟨i.1.1, i.2⟩ := fun i => by
        simp [eQ, singleSplitEquiv, show i.1.1 ≠ m₀' from i.2]
      have henc_qb : ∀ b₁ : {idx // PB idx} → Bseq,
          encFn (eQ.symm (q₁, q₂)) (eA.symm (fun _ => a_def, a₂))
            ((Equiv.piEquivPiSubtypeProd PB (fun _ => Bseq)).symm (b₁, b₂)) =
          encFn (eQ.symm (q_def, q₂)) (eA.symm (fun _ => a_def, a₂))
            (eB.symm (fun _ => b_def, b₂)) := by
        intro b₁
        refine henc _ _ _ _ _ _ ?_ (fun _ _ => rfl) ?_
        · simp [eQ, singleSplitEquiv, Ne.symm hm₀']
        · intro mB lB
          have hnot : ¬ PB (m₀, mB, lB) := Ne.symm hm₀'
          simp [eB, Equiv.piEquivPiSubtypeProd_symm_apply, hnot]
      simp_rw [hq1_at, hq_not, henc_qb]
      have hswap : ∀ b₁ : {idx // PB idx} → Bseq,
          (∏ i : {idx // PB idx}, μB (eQ.symm (q₁, q₂) i.1.1) (b₁ i)) *
            (∏ i : {idx // ¬ PB idx}, μB (q₂ ⟨i.1.1, i.2⟩) (b₂ i)) *
            ∑ y, W_marg (encFn (eQ.symm (q_def, q₂)) (eA.symm (fun _ => a_def, a₂))
              (eB.symm (fun _ => b_def, b₂))) y *
              (∑ a', μA q₁ a' * g q₁ a' y) =
          (∏ i : {idx // PB idx}, μB (eQ.symm (q₁, q₂) i.1.1) (b₁ i)) *
            ((∏ i : {idx // ¬ PB idx}, μB (q₂ ⟨i.1.1, i.2⟩) (b₂ i)) *
              ∑ y, W_marg (encFn (eQ.symm (q_def, q₂)) (eA.symm (fun _ => a_def, a₂))
                (eB.symm (fun _ => b_def, b₂))) y *
                (∑ a', μA q₁ a' * g q₁ a' y)) := fun _ => by ring
      simp_rw [hswap, ← Finset.sum_mul,
        sum_prod_weight_eq_one (fun i : {idx // PB idx} => μB (eQ.symm (q₁, q₂) i.1.1))
          (fun _ => hμB1 _), one_mul]
    simp_rw [hb_marg]
    have hq_not_A : ∀ (q₁ : Qseq) (i : {idx // ¬ PA idx}),
        eQ.symm (q₁, q₂) i.1.1 = q₂ ⟨i.1.1, i.2⟩ := fun q₁ i => by
      simp [eQ, singleSplitEquiv, show i.1.1 ≠ m₀' from i.2]
    simp_rw [hq_not_A]
    have hpush : ∀ q₁ : Qseq,
        μQ q₁ * (∏ j : {j // j ≠ m₀'}, μQ (q₂ j)) *
          ∑ a₂ : {idx // ¬ PA idx} → Aseq,
            (∏ i : {idx // ¬ PA idx}, μA (q₂ ⟨i.1.1, i.2⟩) (a₂ i)) *
            ∑ b₂ : {idx // ¬ PB idx} → Bseq,
              (∏ i : {idx // ¬ PB idx}, μB (q₂ ⟨i.1.1, i.2⟩) (b₂ i)) *
              ∑ y : Yseq, W_marg (encFn (eQ.symm (q_def, q₂)) (eA.symm (fun _ => a_def, a₂))
                (eB.symm (fun _ => b_def, b₂))) y *
                (∑ a', μA q₁ a' * g q₁ a' y) =
        (∏ j : {j // j ≠ m₀'}, μQ (q₂ j)) *
          ∑ a₂ : {idx // ¬ PA idx} → Aseq,
            (∏ i : {idx // ¬ PA idx}, μA (q₂ ⟨i.1.1, i.2⟩) (a₂ i)) *
            ∑ b₂ : {idx // ¬ PB idx} → Bseq,
              (∏ i : {idx // ¬ PB idx}, μB (q₂ ⟨i.1.1, i.2⟩) (b₂ i)) *
              ∑ y : Yseq, W_marg (encFn (eQ.symm (q_def, q₂)) (eA.symm (fun _ => a_def, a₂))
                (eB.symm (fun _ => b_def, b₂))) y *
                (μQ q₁ * (∑ a', μA q₁ a' * g q₁ a' y)) := by
      intro q₁; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ =>
        Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hpush, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => hμQ0 _)
    rw [Finset.sum_comm]
    have hstep_a2 : ∀ a₂ : {idx // ¬ PA idx} → Aseq,
        ∑ q₁ : Qseq,
          (∏ i : {idx // ¬ PA idx}, μA (q₂ ⟨i.1.1, i.2⟩) (a₂ i)) *
          ∑ b₂ : {idx // ¬ PB idx} → Bseq,
            (∏ i : {idx // ¬ PB idx}, μB (q₂ ⟨i.1.1, i.2⟩) (b₂ i)) *
            ∑ y : Yseq, W_marg (encFn (eQ.symm (q_def, q₂)) (eA.symm (fun _ => a_def, a₂))
              (eB.symm (fun _ => b_def, b₂))) y *
              (μQ q₁ * (∑ a', μA q₁ a' * g q₁ a' y)) ≤
        (∏ i : {idx // ¬ PA idx}, μA (q₂ ⟨i.1.1, i.2⟩) (a₂ i)) * bound := by
      intro a₂
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => hμA0 _ _)
      rw [Finset.sum_comm]
      have hstep_b2 : ∀ b₂ : {idx // ¬ PB idx} → Bseq,
          ∑ q₁ : Qseq,
            (∏ i : {idx // ¬ PB idx}, μB (q₂ ⟨i.1.1, i.2⟩) (b₂ i)) *
            ∑ y : Yseq, W_marg (encFn (eQ.symm (q_def, q₂)) (eA.symm (fun _ => a_def, a₂))
              (eB.symm (fun _ => b_def, b₂))) y *
              (μQ q₁ * (∑ a', μA q₁ a' * g q₁ a' y)) ≤
          (∏ i : {idx // ¬ PB idx}, μB (q₂ ⟨i.1.1, i.2⟩) (b₂ i)) * bound := by
        intro b₂
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => hμB0 _ _)
        rw [Finset.sum_comm]
        calc ∑ y : Yseq, ∑ q₁ : Qseq,
                W_marg (encFn (eQ.symm (q_def, q₂)) (eA.symm (fun _ => a_def, a₂))
                  (eB.symm (fun _ => b_def, b₂))) y *
                (μQ q₁ * (∑ a', μA q₁ a' * g q₁ a' y))
            = ∑ y : Yseq, W_marg (encFn (eQ.symm (q_def, q₂)) (eA.symm (fun _ => a_def, a₂))
                (eB.symm (fun _ => b_def, b₂))) y *
                (∑ q' : Qseq, μQ q' * ∑ a' : Aseq, μA q' a' * g q' a' y) := by
              refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ y : Yseq, W_marg (encFn (eQ.symm (q_def, q₂)) (eA.symm (fun _ => a_def, a₂))
                (eB.symm (fun _ => b_def, b₂))) y * bound :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hbd y) (hW0 _ _)
          _ = bound := by rw [← Finset.sum_mul, hW1, one_mul]
      calc ∑ b₂ : {idx // ¬ PB idx} → Bseq, _
          ≤ ∑ b₂ : {idx // ¬ PB idx} → Bseq, (∏ i, μB (q₂ ⟨i.1.1, i.2⟩) (b₂ i)) * bound :=
            Finset.sum_le_sum fun b₂ _ => hstep_b2 b₂
        _ = bound := by
            rw [← Finset.sum_mul,
              sum_prod_weight_eq_one (fun i : {idx // ¬ PB idx} => μB (q₂ ⟨i.1.1, i.2⟩))
                (fun _ => hμB1 _), one_mul]
    calc ∑ a₂ : {idx // ¬ PA idx} → Aseq, _
        ≤ ∑ a₂ : {idx // ¬ PA idx} → Aseq, (∏ i, μA (q₂ ⟨i.1.1, i.2⟩) (a₂ i)) * bound :=
          Finset.sum_le_sum fun a₂ _ => hstep_a2 a₂
      _ = bound := by
          rw [← Finset.sum_mul,
            sum_prod_weight_eq_one (fun i : {idx // ¬ PA idx} => μA (q₂ ⟨i.1.1, i.2⟩))
              (fun _ => hμA1 _), one_mul]
  calc ∑ q₂ : {j : Fin M₀ // j ≠ m₀'} → Qseq, _
      ≤ ∑ q₂ : {j : Fin M₀ // j ≠ m₀'} → Qseq, (∏ j, μQ (q₂ j)) * bound :=
        Finset.sum_le_sum fun q₂ _ => houter q₂
    _ = bound := by
        rw [← Finset.sum_mul, sum_prod_weight_eq_one (fun _ : {j : Fin M₀ // j ≠ m₀'} => μQ) (fun _ => hμQ1), one_mul]

lemma fa_same_m0_generic {Qseq Aseq Bseq Xseq Yseq : Type*}
    [Fintype Qseq] [Fintype Aseq] [Fintype Bseq] [Fintype Yseq]
    (a_def : Aseq)
    {M₀ M_A L_A M_B L_B : ℕ}
    (TQ : Finset Qseq)
    (μQ : Qseq → ℝ) (hμQ0 : ∀ q, 0 ≤ μQ q) (hμQ1 : ∑ q, μQ q = 1) (hμQ_supp : ∀ q, q ∉ TQ → μQ q = 0)
    (μA : Qseq → Aseq → ℝ) (hμA0 : ∀ q a, 0 ≤ μA q a) (hμA1 : ∀ q, ∑ a, μA q a = 1)
    (μB : Qseq → Bseq → ℝ) (hμB0 : ∀ q b, 0 ≤ μB q b) (hμB1 : ∀ q, ∑ b, μB q b = 1)
    (W_marg : Xseq → Yseq → ℝ) (hW0 : ∀ x y, 0 ≤ W_marg x y) (hW1 : ∀ x, ∑ y, W_marg x y = 1)
    (m₀ : Fin M₀) (mA mA' : Fin M_A) (hmA' : mA' ≠ mA) (lA' : Fin L_A)
    (encFn : (Fin M₀ → Qseq) → ((Fin M₀ × Fin M_A × Fin L_A) → Aseq) →
      ((Fin M₀ × Fin M_B × Fin L_B) → Bseq) → Xseq)
    (henc : ∀ q a₁ a₂ b, (∀ lA, a₁ (m₀, mA, lA) = a₂ (m₀, mA, lA)) →
      encFn q a₁ b = encFn q a₂ b)
    (g : Qseq → Aseq → Yseq → ℝ) (bound : ℝ)
    (hbd : ∀ q₀ ∈ TQ, ∀ y : Yseq, ∑ a' : Aseq, μA q₀ a' * g q₀ a' y ≤ bound) :
    ∑ q : Fin M₀ → Qseq, ∑ a : (Fin M₀ × Fin M_A × Fin L_A) → Aseq,
      ∑ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq,
        ((∏ j, μQ (q j)) * (∏ idx, μA (q idx.1) (a idx)) * (∏ idx, μB (q idx.1) (b idx))) *
          ∑ y : Yseq, W_marg (encFn q a b) y * g (q m₀) (a (m₀, mA', lA')) y ≤ bound := by
  let idx₀ : Fin M₀ × Fin M_A × Fin L_A := (m₀, mA', lA')
  let eA := singleSplitEquiv (α := Aseq) idx₀
  have hper_q : ∀ q : Fin M₀ → Qseq,
      ∑ a : (Fin M₀ × Fin M_A × Fin L_A) → Aseq, ∑ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq,
        ((∏ j, μQ (q j)) * (∏ idx, μA (q idx.1) (a idx)) * (∏ idx, μB (q idx.1) (b idx))) *
          ∑ y : Yseq, W_marg (encFn q a b) y * g (q m₀) (a idx₀) y ≤
      (∏ j, μQ (q j)) * bound := by
    intro q
    by_cases hqm0 : q m₀ ∈ TQ
    · have h1 : ∀ a, ∑ b, ((∏ j, μQ (q j)) * (∏ idx, μA (q idx.1) (a idx)) * (∏ idx, μB (q idx.1) (b idx))) *
            ∑ y, W_marg (encFn q a b) y * g (q m₀) (a idx₀) y =
          (∏ j, μQ (q j)) * ((∏ idx, μA (q idx.1) (a idx)) * ∑ b, (∏ idx, μB (q idx.1) (b idx)) *
            ∑ y, W_marg (encFn q a b) y * g (q m₀) (a idx₀) y) := by
        intro a; simp_rw [mul_assoc, ← Finset.mul_sum]
      simp_rw [h1, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => hμQ0 _)
      rw [sum_pi_single_split idx₀ (fun idx => μA (q idx.1)) _]
      rw [Finset.sum_comm]
      have hstep_a2 : ∀ a₂ : {idx : Fin M₀ × Fin M_A × Fin L_A // idx ≠ idx₀} → Aseq,
          ∑ a₁ : Aseq,
            μA (q m₀) a₁ * (∏ i : {idx // idx ≠ idx₀}, μA (q i.1.1) (a₂ i)) *
            ∑ b, (∏ idx, μB (q idx.1) (b idx)) *
              ∑ y, W_marg (encFn q (eA.symm (a₁, a₂)) b) y * g (q m₀) (eA.symm (a₁, a₂) idx₀) y ≤
          (∏ i : {idx // idx ≠ idx₀}, μA (q i.1.1) (a₂ i)) * bound := by
        intro a₂
        have henc_a : ∀ (a₁ : Aseq) b,
            encFn q (eA.symm (a₁, a₂)) b = encFn q (eA.symm (a_def, a₂)) b := by
          intro a₁ b
          refine henc q _ _ b fun lA => ?_
          have hne : (m₀, mA, lA) ≠ idx₀ := fun h => hmA' (congrArg (fun p => p.2.1) h).symm
          simp [eA, singleSplitEquiv, hne]
        have ha1_at : ∀ a₁ : Aseq, eA.symm (a₁, a₂) idx₀ = a₁ := fun a₁ => by
          simp [eA, singleSplitEquiv]
        simp_rw [henc_a, ha1_at]
        have hpull : ∀ a₁ : Aseq,
            μA (q m₀) a₁ * (∏ i : {idx // idx ≠ idx₀}, μA (q i.1.1) (a₂ i)) *
              ∑ b, (∏ idx, μB (q idx.1) (b idx)) *
                ∑ y, W_marg (encFn q (eA.symm (a_def, a₂)) b) y * g (q m₀) a₁ y =
            (∏ i : {idx // idx ≠ idx₀}, μA (q i.1.1) (a₂ i)) *
              ∑ b, (∏ idx, μB (q idx.1) (b idx)) *
                ∑ y, W_marg (encFn q (eA.symm (a_def, a₂)) b) y * (μA (q m₀) a₁ * g (q m₀) a₁ y) := by
          intro a₁; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => by ring
        simp_rw [hpull, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => hμA0 _ _)
        rw [Finset.sum_comm]
        calc ∑ b, ∑ a₁ : Aseq,
                (∏ idx, μB (q idx.1) (b idx)) *
                ∑ y, W_marg (encFn q (eA.symm (a_def, a₂)) b) y * (μA (q m₀) a₁ * g (q m₀) a₁ y)
            = ∑ b, (∏ idx, μB (q idx.1) (b idx)) *
                ∑ y, W_marg (encFn q (eA.symm (a_def, a₂)) b) y *
                  (∑ a' : Aseq, μA (q m₀) a' * g (q m₀) a' y) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ b, (∏ idx, μB (q idx.1) (b idx)) *
                ∑ y, W_marg (encFn q (eA.symm (a_def, a₂)) b) y * bound :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hbd (q m₀) hqm0 y) (hW0 _ _))
                (Finset.prod_nonneg fun _ _ => hμB0 _ _)
          _ = bound := by
              have hWs : ∀ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq,
                  ∑ y, W_marg (encFn q (eA.symm (a_def, a₂)) b) y * bound = bound :=
                fun b => by rw [← Finset.sum_mul, hW1, one_mul]
              simp_rw [hWs, ← Finset.sum_mul,
                sum_prod_weight_eq_one (fun idx : Fin M₀ × Fin M_B × Fin L_B => μB (q idx.1))
                  (fun _ => hμB1 _), one_mul]
      calc ∑ a₂ : {idx // idx ≠ idx₀} → Aseq, _
          ≤ ∑ a₂ : {idx // idx ≠ idx₀} → Aseq, (∏ i, μA (q i.1.1) (a₂ i)) * bound :=
            Finset.sum_le_sum fun a₂ _ => hstep_a2 a₂
        _ = bound := by
            rw [← Finset.sum_mul,
              sum_prod_weight_eq_one (fun i : {idx // idx ≠ idx₀} => μA (q i.1.1)) (fun _ => hμA1 _),
              one_mul]
    · have hw0 : (∏ j : Fin M₀, μQ (q j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ m₀) (hμQ_supp (q m₀) hqm0)
      simp [hw0]
  calc ∑ q : Fin M₀ → Qseq, _
      ≤ ∑ q : Fin M₀ → Qseq, (∏ j, μQ (q j)) * bound := Finset.sum_le_sum fun q _ => hper_q q
    _ = bound := by
        rw [← Finset.sum_mul, sum_prod_weight_eq_one (fun _ => μQ) (fun _ => hμQ1), one_mul]

/-! ### Section 5B: Strict Marton Achievability -/

lemma sum_pushCount {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (c : α → ℕ) : ∑ b : β, pushCount f c b = ∑ a : α, c a := by
  unfold pushCount
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Finset.sum_ite_eq]

lemma exists_ext_of_mem_typeClass_pushCount {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} {c : α × β → ℕ}
    (hc : ∑ p, c p = n) {a : Fin n → α}
    (ha : a ∈ typeClass (n := n) (pushCount Prod.fst c)) :
    ∃ b : Fin n → β, (fun i => (a i, b i)) ∈ typeClass (n := n) c := by
  obtain ⟨s, hs⟩ := typeClass_nonempty hc
  have hsc := (Finset.mem_filter.mp hs).2
  have hac := (Finset.mem_filter.mp ha).2
  have hsame : ∀ x : α, countOf (Prod.fst ∘ s) x = countOf a x := by
    intro x
    rw [countOf_comp, hac x]
    unfold pushCount
    exact Finset.sum_congr rfl fun p _ => by split_ifs <;> [exact hsc p; rfl]
  obtain ⟨σ, hσ⟩ := exists_perm_of_same_counts hsame
  refine ⟨fun i => (s (σ i)).2, ?_⟩
  simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
  have heq : (fun i => (a i, (s (σ i)).2)) = s ∘ σ := by
    ext i
    · exact congrFun hσ i
    · rfl
  rw [heq]
  intro p
  rw [countOf_comp_perm, hsc p]

lemma type_covering_prob_zero_of_subsingleton {Q U V : Type*}
    [Fintype Q] [Fintype U] [Fintype V] [DecidableEq Q] [DecidableEq U] [DecidableEq V]
    {n L₁ L₂ : ℕ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hsub : Subsingleton U ∨ Subsingleton V)
    (cQUV : Q × U × V → ℕ)
    (q₀ : Fin n → Q) :
    let cQU : Q × U → ℕ := pushCount (fun t : Q × U × V => (t.1, t.2.1)) cQUV
    let cQV : Q × V → ℕ := pushCount (fun t : Q × U × V => (t.1, t.2.2)) cQUV
    let A : Finset (Fin n → U) := Finset.univ.filter (fun u => (fun i => (q₀ i, u i)) ∈ typeClass (n := n) cQU)
    let B : Finset (Fin n → V) := Finset.univ.filter (fun v => (fun i => (q₀ i, v i)) ∈ typeClass (n := n) cQV)
    let μA : (Fin n → U) → ℝ := fun u => if u ∈ A then (A.card : ℝ)⁻¹ else 0
    let μB : (Fin n → V) → ℝ := fun v => if v ∈ B then (B.card : ℝ)⁻¹ else 0
    ∑ u : Fin L₁ → Fin n → U, ∑ v : Fin L₂ → Fin n → V,
      (∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂)) *
        (if ∃ l₁ l₂, (fun i => (q₀ i, u l₁ i, v l₂ i)) ∈ typeClass (n := n) cQUV then (0 : ℝ) else 1) = 0 := by
  intro cQU cQV A B μA μB
  have hrel : ∀ u ∈ A, ∀ v ∈ B, (fun i => (q₀ i, u i, v i)) ∈ typeClass (n := n) cQUV := by
    intro u hu v hv
    have hu' := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2).2
    have hv' := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
    intro ⟨a, b, c⟩
    rcases hsub with hU | hV
    · have h1 : countOf (fun i => (q₀ i, u i, v i)) (a, b, c) = countOf (fun i => (q₀ i, v i)) (a, c) := by
        unfold countOf
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, Subsingleton.elim _ _, h3⟩⟩
      have h2 : cQV (a, c) = cQUV (a, b, c) := by
        dsimp [cQV, pushCount]
        rw [Finset.sum_eq_single (a, b, c)]
        · simp
        · intro ⟨a', b', c'⟩ _ hne
          split_ifs with heq
          · exfalso
            have ha' : a' = a := congrArg Prod.fst heq
            have hc' : c' = c := congrArg Prod.snd heq
            exact hne (by rw [ha', hc', Subsingleton.elim b' b])
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, hv' (a, c), h2]
    · have h1 : countOf (fun i => (q₀ i, u i, v i)) (a, b, c) = countOf (fun i => (q₀ i, u i)) (a, b) := by
        unfold countOf
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, Subsingleton.elim _ _⟩⟩
      have h2 : cQU (a, b) = cQUV (a, b, c) := by
        dsimp [cQU, pushCount]
        rw [Finset.sum_eq_single (a, b, c)]
        · simp
        · intro ⟨a', b', c'⟩ _ hne
          split_ifs with heq
          · exfalso
            have ha' : a' = a := congrArg Prod.fst heq
            have hb' : b' = b := congrArg Prod.snd heq
            exact hne (by rw [ha', hb', Subsingleton.elim c' c])
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, hu' (a, b), h2]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  by_cases hu : u ⟨0, hL₁⟩ ∈ A
  · by_cases hv : v ⟨0, hL₂⟩ ∈ B
    · have hex : ∃ l₁ l₂, (fun i => (q₀ i, u l₁ i, v l₂ i)) ∈ typeClass (n := n) cQUV :=
        ⟨⟨0, hL₁⟩, ⟨0, hL₂⟩, hrel _ hu _ hv⟩
      rw [if_pos hex, mul_zero]
    · have h0 : ∏ l₂ : Fin L₂, μB (v l₂) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨0, hL₂⟩) (by simp [μB, hv])
      rw [h0, mul_zero, zero_mul]
  · have h0 : ∏ l₁ : Fin L₁, μA (u l₁) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, hL₁⟩) (by simp [μA, hu])
    rw [h0, zero_mul, zero_mul]

lemma type_covering_prob_bound {Q U V : Type*}
    [Fintype Q] [Fintype U] [Fintype V] [DecidableEq Q] [DecidableEq U] [DecidableEq V]
    {n L₁ L₂ : ℕ} (hn : 0 < n) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (cQUV : Q × U × V → ℕ) (hcQUV : ∑ t, cQUV t = n)
    {C₀ : ℝ} (hC : cmi (push (fun t : Q × U × V => (t.2.1, t.2.2, t.1)) (typePMF n cQUV)) ≤ C₀)
    (q₀ : Fin n → Q)
    (hq₀ : q₀ ∈ typeClass (n := n) (pushCount Prod.fst (pushCount (fun t : Q × U × V => (t.1, t.2.1)) cQUV))) :
    let cQU : Q × U → ℕ := pushCount (fun t : Q × U × V => (t.1, t.2.1)) cQUV
    let cQV : Q × V → ℕ := pushCount (fun t : Q × U × V => (t.1, t.2.2)) cQUV
    let A : Finset (Fin n → U) := Finset.univ.filter (fun u => (fun i => (q₀ i, u i)) ∈ typeClass (n := n) cQU)
    let B : Finset (Fin n → V) := Finset.univ.filter (fun v => (fun i => (q₀ i, v i)) ∈ typeClass (n := n) cQV)
    let μA : (Fin n → U) → ℝ := fun u => if u ∈ A then (A.card : ℝ)⁻¹ else 0
    let μB : (Fin n → V) → ℝ := fun v => if v ∈ B then (B.card : ℝ)⁻¹ else 0
    ∑ u : Fin L₁ → Fin n → U, ∑ v : Fin L₂ → Fin n → V,
      (∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂)) *
        (if ∃ l₁ l₂, (fun i => (q₀ i, u l₁ i, v l₂ i)) ∈ typeClass (n := n) cQUV then (0 : ℝ) else 1) ≤
      ((n + 1 : ℝ) ^ (Fintype.card (Q × U × V) + Fintype.card Q)) * (2 : ℝ) ^ ((n : ℝ) * C₀) /
        ((L₁ : ℝ) * (L₂ : ℝ)) := by
  intro cQU cQV A B μA μB
  let cQ : Q → ℕ := pushCount Prod.fst cQU
  have hcQ_eq : pushCount Prod.fst cQV = cQ := by
    ext q
    dsimp only [cQ, cQU, cQV, pushCount]
    have h1 : ∀ f : Q × U × V → Q × U, (∀ t, (f t).1 = t.1) →
        ∑ p : Q × U, (if p.1 = q then ∑ t : Q × U × V, if f t = p then cQUV t else 0 else 0) =
        ∑ t : Q × U × V, if t.1 = q then cQUV t else 0 := by
      intro f hf
      simp_rw [ite_sum_zero_nat]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      have : ∀ p : Q × U, (if p.1 = q then if f t = p then cQUV t else 0 else 0) =
          if f t = p then (if t.1 = q then cQUV t else 0) else 0 := by
        intro p
        by_cases hfp : f t = p
        · rw [← hfp, hf t]; simp
        · simp [hfp]
      simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h2 : ∑ p : Q × V, (if p.1 = q then ∑ t : Q × U × V, if (t.1, t.2.2) = p then cQUV t else 0 else 0) =
        ∑ t : Q × U × V, if t.1 = q then cQUV t else 0 := by
      simp_rw [ite_sum_zero_nat]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      have : ∀ p : Q × V, (if p.1 = q then if (t.1, t.2.2) = p then cQUV t else 0 else 0) =
          if (t.1, t.2.2) = p then (if t.1 = q then cQUV t else 0) else 0 := by
        intro p
        by_cases hfp : (t.1, t.2.2) = p
        · rw [← hfp]; simp
        · simp [hfp]
      simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h2, h1 (fun t => (t.1, t.2.1)) (fun _ => rfl)]
  have hcQU : ∑ p, cQU p = n := (sum_pushCount _ cQUV).trans hcQUV
  have hcQV : ∑ p, cQV p = n := (sum_pushCount _ cQUV).trans hcQUV
  have hcQ : ∑ q, cQ q = n := (sum_pushCount _ cQU).trans hcQU
  have hq₀_V : q₀ ∈ typeClass (n := n) (pushCount Prod.fst cQV) := by rwa [hcQ_eq]
  have hcard_QU := card_typeClass_prod_eq_mul_fiber cQU hq₀
  have hcard_QV := card_typeClass_prod_eq_mul_fiber cQV hq₀_V
  have hTQUV_pos : 0 < (typeClass (n := n) cQUV).card := (typeClass_nonempty hcQUV).card_pos
  have hTQU_pos : 0 < (typeClass (n := n) cQU).card := (typeClass_nonempty hcQU).card_pos
  have hTQV_pos : 0 < (typeClass (n := n) cQV).card := (typeClass_nonempty hcQV).card_pos
  have hTQ_pos : 0 < (typeClass (n := n) cQ).card := Finset.card_pos.mpr ⟨q₀, hq₀⟩
  have hA_pos : 0 < A.card := by
    by_contra h0
    have h0' : A.card = 0 := Nat.eq_zero_of_not_pos h0
    change (typeClass (n := n) cQU).card = (typeClass (n := n) cQ).card * A.card at hcard_QU
    rw [h0', mul_zero] at hcard_QU
    omega
  have hB_pos : 0 < B.card := by
    by_contra h0
    have h0' : B.card = 0 := Nat.eq_zero_of_not_pos h0
    have hcard_QV' : (typeClass (n := n) cQV).card = (typeClass (n := n) cQ).card * B.card := by
      simpa [hcQ_eq, B] using hcard_QV
    rw [h0', mul_zero] at hcard_QV'
    omega
  have hA_ne : A.Nonempty := Finset.card_pos.mp hA_pos
  have hB_ne : B.Nonempty := Finset.card_pos.mp hB_pos
  -- Biregularity constants KA and KB
  let KA : ℕ := (typeClass (n := n) cQUV).card / (typeClass (n := n) cQU).card
  let KB : ℕ := (typeClass (n := n) cQUV).card / (typeClass (n := n) cQV).card
  have hKA_deg : ∀ u ∈ A,
      (B.filter (fun v => (fun i => (q₀ i, u i, v i)) ∈ typeClass (n := n) cQUV)).card = KA := by
    intro u hu
    have hu_mem : (fun i => (q₀ i, u i)) ∈ typeClass (n := n) cQU := (Finset.mem_filter.mp hu).2
    have hfib_eq := card_typeClass_eq_mul_fiber (fun t : Q × U × V => (t.1, t.2.1)) cQUV hu_mem
    have hbij : (B.filter (fun v => (fun i => (q₀ i, u i, v i)) ∈ typeClass (n := n) cQUV)).card =
        ((typeClass (n := n) cQUV).filter
          (fun s => (fun t : Q × U × V => (t.1, t.2.1)) ∘ s = fun i => (q₀ i, u i))).card := by
      refine Finset.card_bij (fun v _ => fun i => (q₀ i, u i, v i)) ?_ ?_ ?_
      · intro v hv
        obtain ⟨_, hv_mem⟩ := Finset.mem_filter.mp hv
        simp only [Finset.mem_filter]
        exact ⟨hv_mem, by ext i <;> rfl⟩
      · intro v₁ _ v₂ _ h
        ext i; exact congrArg (fun f => (f i).2.2) h
      · intro s hs
        obtain ⟨hs_mem, hs_eq⟩ := Finset.mem_filter.mp hs
        have hs_c := (Finset.mem_filter.mp hs_mem).2
        refine ⟨fun i => (s i).2.2, ?_, ?_⟩
        · have heq : (fun i => (q₀ i, u i, (s i).2.2)) = s := by
            ext i
            · exact (congrArg Prod.fst (congrFun hs_eq i)).symm
            · exact (congrArg Prod.snd (congrFun hs_eq i)).symm
            · rfl
          simp only [Finset.mem_filter, B, Finset.mem_univ, true_and]
          refine ⟨?_, by rw [heq]; exact hs_mem⟩
          simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
          intro p
          have hcomp : (fun i => (q₀ i, (s i).2.2)) = (fun t : Q × U × V => (t.1, t.2.2)) ∘ s := by
            ext i
            · exact (congrArg Prod.fst (congrFun hs_eq i)).symm
            · rfl
          rw [hcomp, countOf_comp]
          dsimp only [cQV, pushCount]
          exact Finset.sum_congr rfl fun t _ => by split_ifs <;> [exact hs_c t; rfl]
        · ext i
          · exact (congrArg Prod.fst (congrFun hs_eq i)).symm
          · exact (congrArg Prod.snd (congrFun hs_eq i)).symm
          · rfl
    rw [hbij]
    dsimp only [KA]
    rw [hfib_eq, Nat.mul_div_right _ hTQU_pos]
  have hKB_deg : ∀ v ∈ B,
      (A.filter (fun u => (fun i => (q₀ i, u i, v i)) ∈ typeClass (n := n) cQUV)).card = KB := by
    intro v hv
    have hv_mem : (fun i => (q₀ i, v i)) ∈ typeClass (n := n) cQV := (Finset.mem_filter.mp hv).2
    have hfib_eq := card_typeClass_eq_mul_fiber (fun t : Q × U × V => (t.1, t.2.2)) cQUV hv_mem
    have hbij : (A.filter (fun u => (fun i => (q₀ i, u i, v i)) ∈ typeClass (n := n) cQUV)).card =
        ((typeClass (n := n) cQUV).filter
          (fun s => (fun t : Q × U × V => (t.1, t.2.2)) ∘ s = fun i => (q₀ i, v i))).card := by
      refine Finset.card_bij (fun u _ => fun i => (q₀ i, u i, v i)) ?_ ?_ ?_
      · intro u hu
        obtain ⟨_, hu_mem⟩ := Finset.mem_filter.mp hu
        simp only [Finset.mem_filter]
        exact ⟨hu_mem, by ext i <;> rfl⟩
      · intro u₁ _ u₂ _ h
        ext i; exact congrArg (fun f => (f i).2.1) h
      · intro s hs
        obtain ⟨hs_mem, hs_eq⟩ := Finset.mem_filter.mp hs
        have hs_c := (Finset.mem_filter.mp hs_mem).2
        refine ⟨fun i => (s i).2.1, ?_, ?_⟩
        · have heq : (fun i => (q₀ i, (s i).2.1, v i)) = s := by
            ext i
            · exact (congrArg Prod.fst (congrFun hs_eq i)).symm
            · rfl
            · exact (congrArg Prod.snd (congrFun hs_eq i)).symm
          simp only [Finset.mem_filter, A, Finset.mem_univ, true_and]
          refine ⟨?_, by rw [heq]; exact hs_mem⟩
          simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
          intro p
          have hcomp : (fun i => (q₀ i, (s i).2.1)) = (fun t : Q × U × V => (t.1, t.2.1)) ∘ s := by
            ext i
            · exact (congrArg Prod.fst (congrFun hs_eq i)).symm
            · rfl
          rw [hcomp, countOf_comp]
          dsimp only [cQU, pushCount]
          exact Finset.sum_congr rfl fun t _ => by split_ifs <;> [exact hs_c t; rfl]
        · ext i
          · exact (congrArg Prod.fst (congrFun hs_eq i)).symm
          · rfl
          · exact (congrArg Prod.snd (congrFun hs_eq i)).symm
    rw [hbij]
    dsimp only [KB]
    rw [hfib_eq, Nat.mul_div_right _ hTQV_pos]
  have hKA_mul : (typeClass (n := n) cQU).card * KA = (typeClass (n := n) cQUV).card := by
    obtain ⟨u₀, hu₀⟩ := hA_ne
    have hfib_eq := card_typeClass_eq_mul_fiber (fun t : Q × U × V => (t.1, t.2.1)) cQUV
      (Finset.mem_filter.mp hu₀).2
    dsimp only [KA]
    rw [hfib_eq, Nat.mul_div_right _ hTQU_pos]
  have hKA_pos : 0 < KA := by
    by_contra h0
    have h0' : KA = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', mul_zero] at hKA_mul
    omega
  have hcov := biregular_covering_bound A B hA_ne hB_ne
    (fun u v => (fun i => (q₀ i, u i, v i)) ∈ typeClass (n := n) cQUV)
    KA KB hKA_deg hKB_deg hKA_pos hL₁ hL₂
  -- Bound 1 / p₁ using type-class cardinality bounds
  have hTQUV_R : (0 : ℝ) < ((typeClass (n := n) cQUV).card : ℝ) := Nat.cast_pos.mpr hTQUV_pos
  have hTQU_R : (0 : ℝ) < ((typeClass (n := n) cQU).card : ℝ) := Nat.cast_pos.mpr hTQU_pos
  have hTQV_R : (0 : ℝ) < ((typeClass (n := n) cQV).card : ℝ) := Nat.cast_pos.mpr hTQV_pos
  have hTQ_R : (0 : ℝ) < ((typeClass (n := n) cQ).card : ℝ) := Nat.cast_pos.mpr hTQ_pos
  have hB_R : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_pos
  have hKA_R : (0 : ℝ) < (KA : ℝ) := Nat.cast_pos.mpr hKA_pos
  have hL1_R : (0 : ℝ) < (L₁ : ℝ) := Nat.cast_pos.mpr hL₁
  have hL2_R : (0 : ℝ) < (L₂ : ℝ) := Nat.cast_pos.mpr hL₂
  have hB_eq : (B.card : ℝ) = ((typeClass (n := n) cQV).card : ℝ) / ((typeClass (n := n) cQ).card : ℝ) := by
    rw [eq_div_iff hTQ_R.ne']
    have hnat : B.card * (typeClass (n := n) cQ).card = (typeClass (n := n) cQV).card := by
      have hqv : (typeClass (n := n) cQV).card = (typeClass (n := n) cQ).card * B.card := by
        simpa [hcQ_eq, B] using hcard_QV
      rw [mul_comm, ← hqv]
    exact_mod_cast hnat
  have hKA_eq : (KA : ℝ) = ((typeClass (n := n) cQUV).card : ℝ) / ((typeClass (n := n) cQU).card : ℝ) := by
    rw [eq_div_iff hTQU_R.ne']
    have hnat : KA * (typeClass (n := n) cQU).card = (typeClass (n := n) cQUV).card := by
      rw [mul_comm]; exact hKA_mul
    exact_mod_cast hnat
  have hp1_inv : (B.card : ℝ) / (KA : ℝ) =
      (((typeClass (n := n) cQU).card : ℝ) * ((typeClass (n := n) cQV).card : ℝ)) /
      (((typeClass (n := n) cQUV).card : ℝ) * ((typeClass (n := n) cQ).card : ℝ)) := by
    rw [hB_eq, hKA_eq]
    field_simp [hTQ_R.ne', hTQU_R.ne', hTQUV_R.ne']
  have hup_QU := card_typeClass_le_two_pow_ent hn hcQU
  have hup_QV := card_typeClass_le_two_pow_ent hn hcQV
  have hlo_QUV := card_typeClass_ge_poly_two_pow_ent hn hcQUV
  have hlo_Q := card_typeClass_ge_poly_two_pow_ent hn hcQ
  have hcmi_le : ent (typePMF n cQU) + ent (typePMF n cQV) - ent (typePMF n cQUV) - ent (typePMF n cQ) ≤ C₀ := by
    unfold cmi at hC
    simp only [push_comp] at hC
    have h1 : ent (push (fun t : Q × U × V => (t.2.1, t.1)) (typePMF n cQUV)) = ent (typePMF n cQU) := by
      have hcomp : (fun t : Q × U × V => (t.2.1, t.1)) =
          (Equiv.prodComm Q U) ∘ (fun t : Q × U × V => (t.1, t.2.1)) := rfl
      rw [hcomp, ← push_comp, ent_push_equiv, push_typePMF]
    have h2 : ent (push (fun t : Q × U × V => (t.2.2, t.1)) (typePMF n cQUV)) = ent (typePMF n cQV) := by
      have hcomp : (fun t : Q × U × V => (t.2.2, t.1)) =
          (Equiv.prodComm Q V) ∘ (fun t : Q × U × V => (t.1, t.2.2)) := rfl
      rw [hcomp, ← push_comp, ent_push_equiv, push_typePMF]
    have h3 : ent (push (fun t : Q × U × V => (t.2.1, t.2.2, t.1)) (typePMF n cQUV)) = ent (typePMF n cQUV) := by
      let e : (Q × U × V) ≃ (U × V × Q) :=
        { toFun := fun t => (t.2.1, t.2.2, t.1)
          invFun := fun t => (t.2.2, t.1, t.2.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      exact ent_push_equiv e _
    have h4 : push (fun t : Q × U × V => t.1) (typePMF n cQUV) = typePMF n cQ := by
      have hcomp : (fun t : Q × U × V => t.1) = Prod.fst ∘ (fun t : Q × U × V => (t.1, t.2.1)) := rfl
      rw [hcomp, ← push_comp, push_typePMF, push_typePMF]
    change ent (push (fun t : Q × U × V => (t.2.1, t.1)) (typePMF n cQUV)) +
      ent (push (fun t : Q × U × V => (t.2.2, t.1)) (typePMF n cQUV)) -
      ent (push (fun t : Q × U × V => (t.2.1, t.2.2, t.1)) (typePMF n cQUV)) -
      ent (push (fun t : Q × U × V => t.1) (typePMF n cQUV)) ≤ C₀ at hC
    rw [h1, h2, h3, h4] at hC
    exact hC
  have hpQUV_pos : (0 : ℝ) < (n + 1 : ℝ) ^ (Fintype.card (Q × U × V)) := pow_pos (by positivity) _
  have hpQ_pos : (0 : ℝ) < (n + 1 : ℝ) ^ (Fintype.card Q) := pow_pos (by positivity) _
  have h2QUV_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQUV)) := Real.rpow_pos_of_pos (by norm_num) _
  have h2Q_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hinv_le : (B.card : ℝ) / (KA : ℝ) ≤
      ((n + 1 : ℝ) ^ (Fintype.card (Q × U × V) + Fintype.card Q)) * (2 : ℝ) ^ ((n : ℝ) * C₀) := by
    rw [hp1_inv]
    have hnum : ((typeClass (n := n) cQU).card : ℝ) * ((typeClass (n := n) cQV).card : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQU)) * (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQV)) :=
      mul_le_mul hup_QU hup_QV (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    have hden : (((n + 1 : ℝ) ^ (Fintype.card (Q × U × V)))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQUV))) *
        (((n + 1 : ℝ) ^ (Fintype.card Q))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQ))) ≤
        ((typeClass (n := n) cQUV).card : ℝ) * ((typeClass (n := n) cQ).card : ℝ) :=
      mul_le_mul hlo_QUV hlo_Q (by positivity) hTQUV_R.le
    calc (((typeClass (n := n) cQU).card : ℝ) * ((typeClass (n := n) cQV).card : ℝ)) /
          (((typeClass (n := n) cQUV).card : ℝ) * ((typeClass (n := n) cQ).card : ℝ))
        ≤ ((2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQU)) * (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQV))) /
          ((((n + 1 : ℝ) ^ (Fintype.card (Q × U × V)))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQUV))) *
           (((n + 1 : ℝ) ^ (Fintype.card Q))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQ)))) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = ((n + 1 : ℝ) ^ (Fintype.card (Q × U × V) + Fintype.card Q)) *
          (2 : ℝ) ^ ((n : ℝ) * (ent (typePMF n cQU) + ent (typePMF n cQV) -
            ent (typePMF n cQUV) - ent (typePMF n cQ))) := by
          rw [pow_add]
          have hpow : ((2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQU)) *
                (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQV))) /
              ((2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQUV)) *
               (2 : ℝ) ^ ((n : ℝ) * ent (typePMF n cQ))) =
              (2 : ℝ) ^ ((n : ℝ) * (ent (typePMF n cQU) + ent (typePMF n cQV) -
                ent (typePMF n cQUV) - ent (typePMF n cQ))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          rw [← hpow]
          field_simp [hpQUV_pos.ne', hpQ_pos.ne', h2QUV_pos.ne', h2Q_pos.ne']
      _ ≤ ((n + 1 : ℝ) ^ (Fintype.card (Q × U × V) + Fintype.card Q)) * (2 : ℝ) ^ ((n : ℝ) * C₀) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc ∑ u : Fin L₁ → Fin n → U, ∑ v : Fin L₂ → Fin n → V,
        (∏ l₁, μA (u l₁)) * (∏ l₂, μB (v l₂)) *
          (if ∃ l₁ l₂, (fun i => (q₀ i, u l₁ i, v l₂ i)) ∈ typeClass (n := n) cQUV then (0 : ℝ) else 1)
      ≤ 1 / ((L₁ : ℝ) * (L₂ : ℝ) * ((KA : ℝ) / (B.card : ℝ))) := hcov
    _ = ((B.card : ℝ) / (KA : ℝ)) / ((L₁ : ℝ) * (L₂ : ℝ)) := by
        field_simp [hL1_R.ne', hL2_R.ne', hKA_R.ne', hB_R.ne']
    _ ≤ ((n + 1 : ℝ) ^ (Fintype.card (Q × U × V) + Fintype.card Q)) * (2 : ℝ) ^ ((n : ℝ) * C₀) /
        ((L₁ : ℝ) * (L₂ : ℝ)) :=
        div_le_div_of_nonneg_right hinv_le (mul_nonneg hL1_R.le hL2_R.le)

lemma pair_packing_uncond_sum {Q A : Type*} [Fintype Q] [Fintype A] [DecidableEq Q] [DecidableEq A]
    {n : ℕ} (cQA : Q × A → ℕ) (a_def : Fin n → A)
    (P_good : (Fin n → Q) → (Fin n → A) → Prop) [∀ q a, Decidable (P_good q a)] :
    let cQ : Q → ℕ := pushCount Prod.fst cQA
    let TQ : Finset (Fin n → Q) := typeClass (n := n) cQ
    let Afib : (Fin n → Q) → Finset (Fin n → A) := fun q =>
      Finset.univ.filter (fun a => (fun i => (q i, a i)) ∈ typeClass (n := n) cQA)
    let μQ : (Fin n → Q) → ℝ := fun q => if q ∈ TQ then (TQ.card : ℝ)⁻¹ else 0
    let μA : (Fin n → Q) → (Fin n → A) → ℝ := fun q a =>
      if q ∈ TQ then (if a ∈ Afib q then ((Afib q).card : ℝ)⁻¹ else 0) else (if a = a_def then 1 else 0)
    ∑ q' : Fin n → Q, μQ q' * ∑ a' : Fin n → A, μA q' a' * (if P_good q' a' then (1 : ℝ) else 0) =
      (((typeClass (n := n) cQA).filter (fun s => P_good (fun i => (s i).1) (fun i => (s i).2))).card : ℝ) /
        ((typeClass (n := n) cQA).card : ℝ) := by
  intro cQ TQ Afib μQ μA
  have hterm : ∀ q' : Fin n → Q,
      μQ q' * ∑ a' : Fin n → A, μA q' a' * (if P_good q' a' then (1 : ℝ) else 0) =
      ((typeClass (n := n) cQA).card : ℝ)⁻¹ *
        ∑ a' : Fin n → A, if q' ∈ TQ ∧ a' ∈ Afib q' ∧ P_good q' a' then (1 : ℝ) else 0 := by
    intro q'
    by_cases hq' : q' ∈ TQ
    · have hfib := card_typeClass_prod_eq_mul_fiber cQA hq'
      have hcard_mul : ((typeClass (n := n) cQA).card : ℝ) = (TQ.card : ℝ) * ((Afib q').card : ℝ) := by
        exact_mod_cast hfib
      have hinv : (TQ.card : ℝ)⁻¹ * ((Afib q').card : ℝ)⁻¹ = ((typeClass (n := n) cQA).card : ℝ)⁻¹ := by
        rw [hcard_mul, mul_inv]
      simp only [μQ, μA, hq', ↓reduceIte, true_and]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      by_cases ha' : a' ∈ Afib q' <;> by_cases hp : P_good q' a' <;> simp [ha', hp, hinv]
    · simp [μQ, hq']
  simp_rw [hterm, ← Finset.mul_sum]
  rw [div_eq_inv_mul]
  congr 1
  have hsum_nat : ∑ q' : Fin n → Q, ∑ a' : Fin n → A,
      (if q' ∈ TQ ∧ a' ∈ Afib q' ∧ P_good q' a' then (1 : ℝ) else 0) =
      (((typeClass (n := n) cQA).filter (fun s => P_good (fun i => (s i).1) (fun i => (s i).2))).card : ℝ) := by
    rw [← Fintype.sum_prod_type' (fun q' a' => if q' ∈ TQ ∧ a' ∈ Afib q' ∧ P_good q' a' then (1 : ℝ) else 0)]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun p _ => fun i => (p.1 i, p.2 i)) ?_ ?_ ?_
    · intro ⟨q', a'⟩ hp
      obtain ⟨_, ha', hgood⟩ := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_filter]
      exact ⟨(Finset.mem_filter.mp ha').2, hgood⟩
    · intro ⟨q₁, a₁⟩ _ ⟨q₂, a₂⟩ _ h
      exact Prod.ext (funext fun i => congrArg (fun f => (f i).1) h)
        (funext fun i => congrArg (fun f => (f i).2) h)
    · intro s hs
      obtain ⟨hs_mem, hs_good⟩ := Finset.mem_filter.mp hs
      have hs_c := (Finset.mem_filter.mp hs_mem).2
      refine ⟨(fun i => (s i).1, fun i => (s i).2), ?_, by ext i <;> rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, TQ, Afib]
      refine ⟨?_, hs_mem, hs_good⟩
      simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
      intro q
      have hcomp : (fun i => (s i).1) = Prod.fst ∘ s := rfl
      rw [hcomp, countOf_comp]
      dsimp only [cQ, pushCount]
      exact Finset.sum_congr rfl fun p _ => by split_ifs <;> [exact hs_c p; rfl]
  exact hsum_nat

lemma pair_packing_cond_sum {Q A : Type*} [Fintype Q] [Fintype A] [DecidableEq Q] [DecidableEq A]
    {n : ℕ} (cQA : Q × A → ℕ) (a_def : Fin n → A)
    {q₀ : Fin n → Q} (hq₀ : q₀ ∈ typeClass (n := n) (pushCount Prod.fst cQA))
    (P_good : (Fin n → Q) → (Fin n → A) → Prop) [∀ q a, Decidable (P_good q a)] :
    let cQ : Q → ℕ := pushCount Prod.fst cQA
    let TQ : Finset (Fin n → Q) := typeClass (n := n) cQ
    let Afib : (Fin n → Q) → Finset (Fin n → A) := fun q =>
      Finset.univ.filter (fun a => (fun i => (q i, a i)) ∈ typeClass (n := n) cQA)
    let μA : (Fin n → Q) → (Fin n → A) → ℝ := fun q a =>
      if q ∈ TQ then (if a ∈ Afib q then ((Afib q).card : ℝ)⁻¹ else 0) else (if a = a_def then 1 else 0)
    let fiber := (typeClass (n := n) cQA).filter (fun s => Prod.fst ∘ s = q₀)
    ∑ a' : Fin n → A, μA q₀ a' * (if P_good q₀ a' then (1 : ℝ) else 0) =
      ((fiber.filter (fun s => P_good (fun i => (s i).1) (fun i => (s i).2))).card : ℝ) /
        (fiber.card : ℝ) := by
  intro cQ TQ Afib μA fiber
  have hq₀' : q₀ ∈ TQ := hq₀
  have hfib_card : (Afib q₀).card = fiber.card := card_fiber_of_prod cQA q₀
  have hterm : ∀ a' : Fin n → A,
      μA q₀ a' * (if P_good q₀ a' then (1 : ℝ) else 0) =
      (fiber.card : ℝ)⁻¹ * (if a' ∈ Afib q₀ ∧ P_good q₀ a' then (1 : ℝ) else 0) := by
    intro a'
    simp only [μA, hq₀', ↓reduceIte, hfib_card]
    by_cases ha' : a' ∈ Afib q₀ <;> by_cases hp : P_good q₀ a' <;> simp [ha', hp]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [div_eq_inv_mul]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.card_bij (fun a' _ => fun i => (q₀ i, a' i)) ?_ ?_ ?_
  · intro a' ha'
    obtain ⟨ha_mem, ha_good⟩ := (Finset.mem_filter.mp ha').2
    simp only [Finset.mem_filter, fiber]
    exact ⟨⟨(Finset.mem_filter.mp ha_mem).2, by ext i; rfl⟩, ha_good⟩
  · intro a₁ _ a₂ _ h
    ext i; exact congrArg (fun f => (f i).2) h
  · intro s hs
    obtain ⟨hs_fib, hs_good⟩ := Finset.mem_filter.mp hs
    obtain ⟨hs_mem, hs_q⟩ := Finset.mem_filter.mp hs_fib
    have heq : (fun i => (q₀ i, (s i).2)) = s := by
      ext i
      · exact (congrFun hs_q i).symm
      · rfl
    refine ⟨fun i => (s i).2, ?_, heq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Afib]
    refine ⟨by rw [heq]; exact hs_mem, ?_⟩
    have hq_eq : (fun i => (s i).1) = q₀ := hs_q
    rwa [hq_eq] at hs_good

lemma sum_three_comm {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Finset ι) (f : α → β → γ → ℝ) (g : α → β → γ → ι → ℝ)
    (hfg : ∀ a b c, f a b c = ∑ k ∈ s, g a b c k) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ k ∈ s, ∑ a, ∑ b, ∑ c, g a b c k := by
  simp_rw [hfg]
  trans (∑ a, ∑ b, ∑ k ∈ s, ∑ c, g a b c k)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · trans (∑ a, ∑ k ∈ s, ∑ b, ∑ c, g a b c k)
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · exact Finset.sum_comm

noncomputable def martonDec {M M₀ M_c1 M_c2 M_p L : ℕ} (hM : 0 < M)
    (ι : Fin M → Fin M_c1 × Fin M_p) (pairM₀ : Fin M_c1 → Fin M_c2 → Fin M₀)
    (T : Fin M₀ → Fin M_p → Fin L → Prop) : Fin M := by
  classical
  exact if h : ∃ m : Fin M, ∃ m_c2 : Fin M_c2,
      let m₀ := pairM₀ (ι m).1 m_c2
      (∃ l : Fin L, T m₀ (ι m).2 l) ∧
      (∀ m₀' m_p' l', T m₀' m_p' l' → m₀' = m₀ ∧ m_p' = (ι m).2)
    then Classical.choose h
    else ⟨0, hM⟩

lemma martonDec_err_le {M M₀ M_c1 M_c2 M_p L : ℕ} (hM : 0 < M)
    (ι : Fin M → Fin M_c1 × Fin M_p) (hι : Function.Injective ι)
    (pairM₀ : Fin M_c1 → Fin M_c2 → Fin M₀)
    (hpair_fst : ∀ a₁ a₂ b₁ b₂, pairM₀ a₁ b₁ = pairM₀ a₂ b₂ → a₁ = a₂)
    (T : Fin M₀ → Fin M_p → Fin L → Prop) [∀ a b c, Decidable (T a b c)]
    (m : Fin M) (m_c2 : Fin M_c2) (l_s : Fin L) :
    let m₀ := pairM₀ (ι m).1 m_c2
    let m_p := (ι m).2
    (if martonDec hM ι pairM₀ T ≠ m then (1 : ℝ) else 0) ≤
      (if T m₀ m_p l_s then (0 : ℝ) else 1) +
      (∑ m₀' ∈ Finset.univ.erase m₀, ∑ m_p' : Fin M_p, ∑ l' : Fin L,
        if T m₀' m_p' l' then (1 : ℝ) else 0) +
      (∑ m_p' ∈ Finset.univ.erase m_p, ∑ l' : Fin L,
        if T m₀ m_p' l' then (1 : ℝ) else 0) := by
  classical
  intro m₀ m_p
  have hnn_w : 0 ≤ ∑ m₀' ∈ Finset.univ.erase m₀, ∑ m_p' : Fin M_p, ∑ l' : Fin L,
      if T m₀' m_p' l' then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> norm_num
  have hnn_s : 0 ≤ ∑ m_p' ∈ Finset.univ.erase m_p, ∑ l' : Fin L,
      if T m₀ m_p' l' then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hnn_m : 0 ≤ if T m₀ m_p l_s then (0 : ℝ) else 1 := by split_ifs <;> norm_num
  by_cases herr : martonDec hM ι pairM₀ T ≠ m
  · rw [if_pos herr]
    by_cases hmd : T m₀ m_p l_s
    · by_cases hw : ∃ m₀' ∈ Finset.univ.erase m₀, ∃ m_p' : Fin M_p, ∃ l' : Fin L, T m₀' m_p' l'
      · obtain ⟨m₀', hm₀', m_p', l', htyp⟩ := hw
        have h1 : (1 : ℝ) ≤ ∑ m₀'' ∈ Finset.univ.erase m₀, ∑ m_p'' : Fin M_p, ∑ l'' : Fin L,
            if T m₀'' m_p'' l'' then (1 : ℝ) else 0 := by
          calc (1 : ℝ) = if T m₀' m_p' l' then (1 : ℝ) else 0 := by rw [if_pos htyp]
            _ ≤ ∑ l'' : Fin L, if T m₀' m_p' l'' then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun l'' => if T m₀' m_p' l'' then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ l')
            _ ≤ ∑ m_p'' : Fin M_p, ∑ l'' : Fin L, if T m₀' m_p'' l'' then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun m_p'' => ∑ l'' : Fin L, if T m₀' m_p'' l'' then (1 : ℝ) else 0)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ m_p')
            _ ≤ _ :=
                Finset.single_le_sum (f := fun m₀'' => ∑ m_p'' : Fin M_p, ∑ l'' : Fin L,
                  if T m₀'' m_p'' l'' then (1 : ℝ) else 0)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
                    split_ifs <;> norm_num) hm₀'
        linarith
      · by_cases hs : ∃ m_p' ∈ Finset.univ.erase m_p, ∃ l' : Fin L, T m₀ m_p' l'
        · obtain ⟨m_p', hm_p', l', htyp⟩ := hs
          have h1 : (1 : ℝ) ≤ ∑ m_p'' ∈ Finset.univ.erase m_p, ∑ l'' : Fin L,
              if T m₀ m_p'' l'' then (1 : ℝ) else 0 := by
            calc (1 : ℝ) = if T m₀ m_p' l' then (1 : ℝ) else 0 := by rw [if_pos htyp]
              _ ≤ ∑ l'' : Fin L, if T m₀ m_p' l'' then (1 : ℝ) else 0 :=
                  Finset.single_le_sum (f := fun l'' => if T m₀ m_p' l'' then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ l')
              _ ≤ _ :=
                  Finset.single_le_sum (f := fun m_p'' => ∑ l'' : Fin L, if T m₀ m_p'' l'' then (1 : ℝ) else 0)
                    (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hm_p'
          linarith
        · exfalso
          push Not at hw hs
          have huniq : ∀ m₀' m_p' l', T m₀' m_p' l' → m₀' = m₀ ∧ m_p' = m_p := by
            intro m₀' m_p' l' htyp
            have hm₀_eq : m₀' = m₀ := by
              by_contra hne
              exact hw m₀' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) m_p' l' htyp
            subst hm₀_eq
            refine ⟨rfl, ?_⟩
            by_contra hne
            exact hs m_p' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) l' htyp
          have hex : ∃ m' : Fin M, ∃ m_c2' : Fin M_c2,
              let m₀' := pairM₀ (ι m').1 m_c2'
              (∃ l : Fin L, T m₀' (ι m').2 l) ∧
              (∀ m₀'' m_p'' l'', T m₀'' m_p'' l'' → m₀'' = m₀' ∧ m_p'' = (ι m').2) :=
            ⟨m, m_c2, ⟨l_s, hmd⟩, huniq⟩
          have hdec_eq : martonDec hM ι pairM₀ T = Classical.choose hex := by
            unfold martonDec; rw [dif_pos hex]
          obtain ⟨m_c2', ⟨l', htyp'⟩, _⟩ := Classical.choose_spec hex
          have ⟨hm₀_eq, hm_p_eq⟩ := huniq _ _ _ htyp'
          have hm_c1_eq : (ι (Classical.choose hex)).1 = (ι m).1 :=
            hpair_fst _ _ _ _ hm₀_eq
          have hι_eq : ι (Classical.choose hex) = ι m := Prod.ext hm_c1_eq hm_p_eq
          exact herr (hdec_eq.trans (hι hι_eq))
    · rw [if_neg hmd]; linarith
  · rw [if_neg herr]; linarith

lemma channel_dec_err_le {Yseq : Type*} [Fintype Yseq] {M M₀ M_c1 M_c2 M_p L : ℕ}
    (hM : 0 < M) (ι : Fin M → Fin M_c1 × Fin M_p) (hι : Function.Injective ι)
    (pairM₀ : Fin M_c1 → Fin M_c2 → Fin M₀)
    (hpair_fst : ∀ a₁ a₂ b₁ b₂, pairM₀ a₁ b₁ = pairM₀ a₂ b₂ → a₁ = a₂)
    (w : Yseq → ℝ) (hw : ∀ y, 0 ≤ w y)
    (T : Yseq → Fin M₀ → Fin M_p → Fin L → Prop) [∀ y a b c, Decidable (T y a b c)]
    (m : Fin M) (m_c2 : Fin M_c2) (l_s : Fin L) (md_bd : ℝ)
    (hmd : ∑ y : Yseq, w y * (if T y (pairM₀ (ι m).1 m_c2) (ι m).2 l_s then (0 : ℝ) else 1) ≤ md_bd) :
    let m₀ := pairM₀ (ι m).1 m_c2
    let m_p := (ι m).2
    ∑ y : Yseq, w y * (if martonDec hM ι pairM₀ (T y) ≠ m then (1 : ℝ) else 0) ≤
      md_bd +
      (∑ m₀' ∈ Finset.univ.erase m₀, ∑ m_p' : Fin M_p, ∑ l' : Fin L,
        ∑ y : Yseq, w y * (if T y m₀' m_p' l' then (1 : ℝ) else 0)) +
      (∑ m_p' ∈ Finset.univ.erase m_p, ∑ l' : Fin L,
        ∑ y : Yseq, w y * (if T y m₀ m_p' l' then (1 : ℝ) else 0)) := by
  classical
  intro m₀ m_p
  have hstep : ∑ y : Yseq, w y * (if martonDec hM ι pairM₀ (T y) ≠ m then (1 : ℝ) else 0) ≤
      (∑ y : Yseq, w y * (if T y m₀ m_p l_s then (0 : ℝ) else 1)) +
      (∑ m₀' ∈ Finset.univ.erase m₀, ∑ m_p' : Fin M_p, ∑ l' : Fin L,
        ∑ y : Yseq, w y * (if T y m₀' m_p' l' then (1 : ℝ) else 0)) +
      (∑ m_p' ∈ Finset.univ.erase m_p, ∑ l' : Fin L,
        ∑ y : Yseq, w y * (if T y m₀ m_p' l' then (1 : ℝ) else 0)) := by
    calc ∑ y : Yseq, w y * (if martonDec hM ι pairM₀ (T y) ≠ m then (1 : ℝ) else 0)
        ≤ ∑ y : Yseq, w y *
            ((if T y m₀ m_p l_s then (0 : ℝ) else 1) +
            (∑ m₀' ∈ Finset.univ.erase m₀, ∑ m_p' : Fin M_p, ∑ l' : Fin L,
              if T y m₀' m_p' l' then (1 : ℝ) else 0) +
            (∑ m_p' ∈ Finset.univ.erase m_p, ∑ l' : Fin L,
              if T y m₀ m_p' l' then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (martonDec_err_le hM ι hι pairM₀ hpair_fst (T y) m m_c2 l_s) (hw y)
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m₀' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m_p' _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m_p' _ => Finset.sum_comm
  linarith

lemma exists_ext_quvx {Q U V X : Type*} [Fintype Q] [Fintype U] [Fintype V] [Fintype X]
    [DecidableEq Q] [DecidableEq U] [DecidableEq V] [DecidableEq X]
    {n : ℕ} (c : Q × U × V × X → ℕ) (hc : ∑ t, c t = n)
    (q₀ : Fin n → Q) (u₀ : Fin n → U) (v₀ : Fin n → V)
    (hmem : (fun i => (q₀ i, u₀ i, v₀ i)) ∈
      typeClass (n := n) (pushCount (fun t : Q × U × V × X => (t.1, t.2.1, t.2.2.1)) c)) :
    ∃ x : Fin n → X, (fun i => (q₀ i, u₀ i, v₀ i, x i)) ∈ typeClass (n := n) c := by
  let e : (Q × U × V × X) ≃ ((Q × U × V) × X) :=
    { toFun := fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2)
      invFun := fun t => (t.1.1, t.1.2.1, t.1.2.2, t.2)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
  let c' : (Q × U × V) × X → ℕ := fun p => c (e.symm p)
  have hc' : ∑ p, c' p = n := by
    have : ∑ p, c' p = ∑ t, c t := Fintype.sum_equiv e.symm c' c (fun _ => rfl)
    rw [this, hc]
  have hpush_eq : pushCount Prod.fst c' = pushCount (fun t : Q × U × V × X => (t.1, t.2.1, t.2.2.1)) c := by
    ext t
    dsimp only [pushCount, c']
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  have hmem' : (fun i => (q₀ i, u₀ i, v₀ i)) ∈ typeClass (n := n) (pushCount Prod.fst c') := by
    rwa [hpush_eq]
  obtain ⟨x, hx⟩ := exists_ext_of_mem_typeClass_pushCount hc' hmem'
  refine ⟨x, ?_⟩
  simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro ⟨a, b, d, x₀⟩
  have h1 := hx ((a, b, d), x₀)
  have hcnt : countOf (fun i => ((q₀ i, u₀ i, v₀ i), x i)) ((a, b, d), x₀) =
      countOf (fun i => (q₀ i, u₀ i, v₀ i, x i)) (a, b, d, x₀) := by
    unfold countOf
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, and_assoc]
  rw [← hcnt, h1]
  rfl

lemma fa_wrong_m0_sum_generic {Qseq Aseq Bseq Xseq Yseq : Type*}
    [Fintype Qseq] [Fintype Aseq] [Fintype Bseq] [Fintype Yseq]
    (q_def : Qseq) (a_def : Aseq) (b_def : Bseq)
    {M₀ M_A L_A M_B L_B : ℕ}
    (μQ : Qseq → ℝ) (hμQ0 : ∀ q, 0 ≤ μQ q) (hμQ1 : ∑ q, μQ q = 1)
    (μA : Qseq → Aseq → ℝ) (hμA0 : ∀ q a, 0 ≤ μA q a) (hμA1 : ∀ q, ∑ a, μA q a = 1)
    (μB : Qseq → Bseq → ℝ) (hμB0 : ∀ q b, 0 ≤ μB q b) (hμB1 : ∀ q, ∑ b, μB q b = 1)
    (W_marg : Xseq → Yseq → ℝ) (hW0 : ∀ x y, 0 ≤ W_marg x y) (hW1 : ∀ x, ∑ y, W_marg x y = 1)
    (m₀ : Fin M₀)
    (encFn : (Fin M₀ → Qseq) → ((Fin M₀ × Fin M_A × Fin L_A) → Aseq) →
      ((Fin M₀ × Fin M_B × Fin L_B) → Bseq) → Xseq)
    (henc : ∀ q₁ q₂ a₁ a₂ b₁ b₂, q₁ m₀ = q₂ m₀ →
      (∀ mA lA, a₁ (m₀, mA, lA) = a₂ (m₀, mA, lA)) →
      (∀ mB lB, b₁ (m₀, mB, lB) = b₂ (m₀, mB, lB)) →
      encFn q₁ a₁ b₁ = encFn q₂ a₂ b₂)
    (g : Qseq → Aseq → Yseq → ℝ) (bound : ℝ) (hbd_nn : 0 ≤ bound)
    (hbd : ∀ y : Yseq, ∑ q' : Qseq, μQ q' * ∑ a' : Aseq, μA q' a' * g q' a' y ≤ bound) :
    ∑ q : Fin M₀ → Qseq, ∑ a : (Fin M₀ × Fin M_A × Fin L_A) → Aseq,
      ∑ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq,
        ((∏ j, μQ (q j)) * (∏ idx, μA (q idx.1) (a idx)) * (∏ idx, μB (q idx.1) (b idx))) *
          (∑ m₀' ∈ Finset.univ.erase m₀, ∑ mA' : Fin M_A, ∑ lA' : Fin L_A,
            ∑ y : Yseq, W_marg (encFn q a b) y * g (q m₀') (a (m₀', mA', lA')) y) ≤
      if M₀ = 1 then (0 : ℝ) else (M₀ : ℝ) * (M_A : ℝ) * (L_A : ℝ) * bound := by
  have hswap : ∑ q : Fin M₀ → Qseq, ∑ a : (Fin M₀ × Fin M_A × Fin L_A) → Aseq,
      ∑ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq,
        ((∏ j, μQ (q j)) * (∏ idx, μA (q idx.1) (a idx)) * (∏ idx, μB (q idx.1) (b idx))) *
          (∑ m₀' ∈ Finset.univ.erase m₀, ∑ mA' : Fin M_A, ∑ lA' : Fin L_A,
            ∑ y : Yseq, W_marg (encFn q a b) y * g (q m₀') (a (m₀', mA', lA')) y) =
      ∑ m₀' ∈ Finset.univ.erase m₀, ∑ mA' : Fin M_A, ∑ lA' : Fin L_A,
        ∑ q : Fin M₀ → Qseq, ∑ a : (Fin M₀ × Fin M_A × Fin L_A) → Aseq,
          ∑ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq,
            ((∏ j, μQ (q j)) * (∏ idx, μA (q idx.1) (a idx)) * (∏ idx, μB (q idx.1) (b idx))) *
              ∑ y : Yseq, W_marg (encFn q a b) y * g (q m₀') (a (m₀', mA', lA')) y := by
    rw [sum_three_comm (Finset.univ.erase m₀) _ _ (fun q a b => Finset.mul_sum _ _ _)]
    refine Finset.sum_congr rfl fun m₀' _ => ?_
    rw [sum_three_comm Finset.univ _ _ (fun q a b => Finset.mul_sum _ _ _)]
    refine Finset.sum_congr rfl fun mA' _ => ?_
    rw [sum_three_comm Finset.univ _ _ (fun q a b => Finset.mul_sum _ _ _)]
  rw [hswap]
  by_cases hM0 : M₀ = 1
  · rw [if_pos hM0]
    have hemp : Finset.univ.erase m₀ = ∅ := by
      ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false, not_not]
      exact Fin.ext (by omega)
    rw [hemp, Finset.sum_empty]
  · rw [if_neg hM0]
    calc ∑ m₀' ∈ Finset.univ.erase m₀, ∑ mA' : Fin M_A, ∑ lA' : Fin L_A, _
        ≤ ∑ _m₀' ∈ Finset.univ.erase m₀, ∑ _mA' : Fin M_A, ∑ _lA' : Fin L_A, bound :=
          Finset.sum_le_sum fun m₀' hm₀' => Finset.sum_le_sum fun mA' _ => Finset.sum_le_sum fun lA' _ =>
            fa_wrong_m0_generic q_def a_def b_def μQ hμQ0 hμQ1 μA hμA0 hμA1 μB hμB0 hμB1
              W_marg hW0 hW1 m₀ m₀' (Finset.mem_erase.mp hm₀').1 mA' lA' encFn henc g bound hbd
      _ = ((Finset.univ.erase m₀).card : ℝ) * (M_A : ℝ) * (L_A : ℝ) * bound := by simp [mul_assoc]
      _ ≤ (M₀ : ℝ) * (M_A : ℝ) * (L_A : ℝ) * bound := by
          have hcard : ((Finset.univ.erase m₀).card : ℝ) ≤ (M₀ : ℝ) := by
            have : (Finset.univ.erase m₀).card ≤ Fintype.card (Fin M₀) := Finset.card_le_univ _
            simp only [Fintype.card_fin] at this
            exact_mod_cast this
          nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) M_A) (Nat.cast_nonneg (α := ℝ) L_A)) hbd_nn]

lemma fa_same_m0_sum_generic {Qseq Aseq Bseq Xseq Yseq : Type*}
    [Fintype Qseq] [Fintype Aseq] [Fintype Bseq] [Fintype Yseq]
    (a_def : Aseq)
    {M₀ M_A L_A M_B L_B : ℕ}
    (TQ : Finset Qseq)
    (μQ : Qseq → ℝ) (hμQ0 : ∀ q, 0 ≤ μQ q) (hμQ1 : ∑ q, μQ q = 1) (hμQ_supp : ∀ q, q ∉ TQ → μQ q = 0)
    (μA : Qseq → Aseq → ℝ) (hμA0 : ∀ q a, 0 ≤ μA q a) (hμA1 : ∀ q, ∑ a, μA q a = 1)
    (μB : Qseq → Bseq → ℝ) (hμB0 : ∀ q b, 0 ≤ μB q b) (hμB1 : ∀ q, ∑ b, μB q b = 1)
    (W_marg : Xseq → Yseq → ℝ) (hW0 : ∀ x y, 0 ≤ W_marg x y) (hW1 : ∀ x, ∑ y, W_marg x y = 1)
    (m₀ : Fin M₀) (mA : Fin M_A)
    (encFn : (Fin M₀ → Qseq) → ((Fin M₀ × Fin M_A × Fin L_A) → Aseq) →
      ((Fin M₀ × Fin M_B × Fin L_B) → Bseq) → Xseq)
    (henc : ∀ q a₁ a₂ b, (∀ lA, a₁ (m₀, mA, lA) = a₂ (m₀, mA, lA)) →
      encFn q a₁ b = encFn q a₂ b)
    (g : Qseq → Aseq → Yseq → ℝ) (bound : ℝ) (hbd_nn : 0 ≤ bound)
    (hbd : ∀ q₀ ∈ TQ, ∀ y : Yseq, ∑ a' : Aseq, μA q₀ a' * g q₀ a' y ≤ bound) :
    ∑ q : Fin M₀ → Qseq, ∑ a : (Fin M₀ × Fin M_A × Fin L_A) → Aseq,
      ∑ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq,
        ((∏ j, μQ (q j)) * (∏ idx, μA (q idx.1) (a idx)) * (∏ idx, μB (q idx.1) (b idx))) *
          (∑ mA' ∈ Finset.univ.erase mA, ∑ lA' : Fin L_A,
            ∑ y : Yseq, W_marg (encFn q a b) y * g (q m₀) (a (m₀, mA', lA')) y) ≤
      if M_A = 1 then (0 : ℝ) else (M_A : ℝ) * (L_A : ℝ) * bound := by
  have hswap : ∑ q : Fin M₀ → Qseq, ∑ a : (Fin M₀ × Fin M_A × Fin L_A) → Aseq,
      ∑ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq,
        ((∏ j, μQ (q j)) * (∏ idx, μA (q idx.1) (a idx)) * (∏ idx, μB (q idx.1) (b idx))) *
          (∑ mA' ∈ Finset.univ.erase mA, ∑ lA' : Fin L_A,
            ∑ y : Yseq, W_marg (encFn q a b) y * g (q m₀) (a (m₀, mA', lA')) y) =
      ∑ mA' ∈ Finset.univ.erase mA, ∑ lA' : Fin L_A,
        ∑ q : Fin M₀ → Qseq, ∑ a : (Fin M₀ × Fin M_A × Fin L_A) → Aseq,
          ∑ b : (Fin M₀ × Fin M_B × Fin L_B) → Bseq,
            ((∏ j, μQ (q j)) * (∏ idx, μA (q idx.1) (a idx)) * (∏ idx, μB (q idx.1) (b idx))) *
              ∑ y : Yseq, W_marg (encFn q a b) y * g (q m₀) (a (m₀, mA', lA')) y := by
    rw [sum_three_comm (Finset.univ.erase mA) _ _ (fun q a b => Finset.mul_sum _ _ _)]
    refine Finset.sum_congr rfl fun mA' _ => ?_
    rw [sum_three_comm Finset.univ _ _ (fun q a b => Finset.mul_sum _ _ _)]
  rw [hswap]
  by_cases hMA : M_A = 1
  · rw [if_pos hMA]
    have hemp : Finset.univ.erase mA = ∅ := by
      ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false, not_not]
      exact Fin.ext (by omega)
    rw [hemp, Finset.sum_empty]
  · rw [if_neg hMA]
    calc ∑ mA' ∈ Finset.univ.erase mA, ∑ lA' : Fin L_A, _
        ≤ ∑ _mA' ∈ Finset.univ.erase mA, ∑ _lA' : Fin L_A, bound :=
          Finset.sum_le_sum fun mA' hmA' => Finset.sum_le_sum fun lA' _ =>
            fa_same_m0_generic a_def TQ μQ hμQ0 hμQ1 hμQ_supp μA hμA0 hμA1 μB hμB0 hμB1
              W_marg hW0 hW1 m₀ mA mA' (Finset.mem_erase.mp hmA').1 lA' encFn henc g bound hbd
      _ = ((Finset.univ.erase mA).card : ℝ) * (L_A : ℝ) * bound := by simp [mul_assoc]
      _ ≤ (M_A : ℝ) * (L_A : ℝ) * bound := by
          have hcard : ((Finset.univ.erase mA).card : ℝ) ≤ (M_A : ℝ) := by
            have : (Finset.univ.erase mA).card ≤ Fintype.card (Fin M_A) := Finset.card_le_univ _
            simp only [Fintype.card_fin] at this
            exact_mod_cast this
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L_A) hbd_nn]

set_option maxHeartbeats 600000 in
lemma marton_random_code_bound {Q U V X Y₁ Y₂ : Type*}
    [Fintype Q] [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq Q] [DecidableEq U] [DecidableEq V] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    [Nonempty Q] [Nonempty U] [Nonempty V] [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]
    (W : X → Y₁ × Y₂ → ℝ) (hW : IsBC W)
    {n : ℕ} (hn : 0 < n)
    (c : Q × U × V × X → ℕ) (hc : ∑ t, c t = n)
    {δ : ℝ} (hδ : 0 < δ)
    {M₁ M₂ M₁₀ M₁₁ M₂₀ M₂₂ L₁ L₂ : ℕ}
    (hM1_pos : 0 < M₁) (hM2_pos : 0 < M₂)
    (_hM10_pos : 0 < M₁₀) (_hM11_pos : 0 < M₁₁)
    (_hM20_pos : 0 < M₂₀) (_hM22_pos : 0 < M₂₂)
    (hL1_pos : 0 < L₁) (hL2_pos : 0 < L₂)
    (hM1_le : M₁ ≤ M₁₀ * M₁₁) (hM2_le : M₂ ≤ M₂₀ * M₂₂)
    (I₁_lo B₁_lo I₂_lo B₂_lo C_hi cov_bd : ℝ)
    (hcov : ((Subsingleton U ∨ Subsingleton V) ∧ cov_bd = 0) ∨
      (cmi (push (fun t : Q × U × V => (t.2.1, t.2.2, t.1))
        (typePMF n (pushCount (fun t : Q × U × V × X => (t.1, t.2.1, t.2.2.1)) c))) ≤ C_hi ∧
       cov_bd = ((n + 1 : ℝ) ^ (Fintype.card (Q × U × V) + Fintype.card Q)) * (2 : ℝ) ^ ((n : ℝ) * C_hi) /
        ((L₁ : ℝ) * (L₂ : ℝ))))
    (hI₁ : ∀ R : Q × U × Y₁ → ℝ, IsPMF R →
      (∀ t, |R t - ∑ x : X, typePMF n (pushCount (fun z : Q × U × V × X => (z.1, z.2.1, z.2.2.2)) c)
        (t.1, t.2.1, x) * (∑ y₂ : Y₂, W x (t.2.2, y₂))| ≤ δ) →
      I₁_lo ≤ mi (push (fun t => ((t.1, t.2.1), t.2.2)) R))
    (hB₁ : ∀ R : Q × U × Y₁ → ℝ, IsPMF R →
      (∀ t, |R t - ∑ x : X, typePMF n (pushCount (fun z : Q × U × V × X => (z.1, z.2.1, z.2.2.2)) c)
        (t.1, t.2.1, x) * (∑ y₂ : Y₂, W x (t.2.2, y₂))| ≤ δ) →
      B₁_lo ≤ cmi (push (fun t => (t.2.1, t.2.2, t.1)) R))
    (hI₂ : ∀ R : Q × V × Y₂ → ℝ, IsPMF R →
      (∀ t, |R t - ∑ x : X, typePMF n (pushCount (fun z : Q × U × V × X => (z.1, z.2.2.1, z.2.2.2)) c)
        (t.1, t.2.1, x) * (∑ y₁ : Y₁, W x (y₁, t.2.2))| ≤ δ) →
      I₂_lo ≤ mi (push (fun t => ((t.1, t.2.1), t.2.2)) R))
    (hB₂ : ∀ R : Q × V × Y₂ → ℝ, IsPMF R →
      (∀ t, |R t - ∑ x : X, typePMF n (pushCount (fun z : Q × U × V × X => (z.1, z.2.2.1, z.2.2.2)) c)
        (t.1, t.2.1, x) * (∑ y₁ : Y₁, W x (y₁, t.2.2))| ≤ δ) →
      B₂_lo ≤ cmi (push (fun t => (t.2.1, t.2.2, t.1)) R)) :
    ∃ (enc : Fin M₁ → Fin M₂ → Fin n → X)
      (dec₁ : (Fin n → Y₁) → Fin M₁)
      (dec₂ : (Fin n → Y₂) → Fin M₂),
      ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
          (if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
           then ∏ i : Fin n, W (enc m₁ m₂ i) (y i) else 0) ≤
        cov_bd +
        (Fintype.card (Q × U × Y₁) : ℝ) / (4 * (n : ℝ) * δ ^ 2) +
        (Fintype.card (Q × V × Y₂) : ℝ) / (4 * (n : ℝ) * δ ^ 2) +
        ((if M₁₀ * M₂₀ = 1 then (0 : ℝ) else
          ((M₁₀ * M₂₀ : ℕ) : ℝ) * (M₁₁ : ℝ) * (L₁ : ℝ) *
            ((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card Y₁ + Fintype.card (Q × U))) *
            (2 : ℝ) ^ (-(n : ℝ) * I₁_lo)) +
         (if M₁₁ = 1 then (0 : ℝ) else
          (M₁₁ : ℝ) * (L₁ : ℝ) *
            ((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card (Q × Y₁) + Fintype.card (Q × U))) *
            (2 : ℝ) ^ (-(n : ℝ) * B₁_lo))) +
        ((if M₁₀ * M₂₀ = 1 then (0 : ℝ) else
          ((M₁₀ * M₂₀ : ℕ) : ℝ) * (M₂₂ : ℝ) * (L₂ : ℝ) *
            ((n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card Y₂ + Fintype.card (Q × V))) *
            (2 : ℝ) ^ (-(n : ℝ) * I₂_lo)) +
         (if M₂₂ = 1 then (0 : ℝ) else
          (M₂₂ : ℝ) * (L₂ : ℝ) *
            ((n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card (Q × Y₂) + Fintype.card (Q × V))) *
            (2 : ℝ) ^ (-(n : ℝ) * B₂_lo))) := by
  -- Marginal counts and channels
  let W₁ : X → Y₁ → ℝ := fun x y₁ => ∑ y₂ : Y₂, W x (y₁, y₂)
  let W₂ : X → Y₂ → ℝ := fun x y₂ => ∑ y₁ : Y₁, W x (y₁, y₂)
  have hW₁0 : ∀ x y₁, 0 ≤ W₁ x y₁ := fun x y₁ => Finset.sum_nonneg fun y₂ _ => hW.1 x (y₁, y₂)
  have hW₁1 : ∀ x, ∑ y₁ : Y₁, W₁ x y₁ = 1 := fun x => by
    dsimp only [W₁]; rw [← Fintype.sum_prod_type']; exact hW.2 x
  have hW₂0 : ∀ x y₂, 0 ≤ W₂ x y₂ := fun x y₂ => Finset.sum_nonneg fun y₁ _ => hW.1 x (y₁, y₂)
  have hW₂1 : ∀ x, ∑ y₂ : Y₂, W₂ x y₂ = 1 := fun x => by
    dsimp only [W₂]; rw [Finset.sum_comm, ← Fintype.sum_prod_type']; exact hW.2 x
  let cQUV : Q × U × V → ℕ := pushCount (fun t : Q × U × V × X => (t.1, t.2.1, t.2.2.1)) c
  let cQUX : Q × U × X → ℕ := pushCount (fun t : Q × U × V × X => (t.1, t.2.1, t.2.2.2)) c
  let cQVX : Q × V × X → ℕ := pushCount (fun t : Q × U × V × X => (t.1, t.2.2.1, t.2.2.2)) c
  let cQU : Q × U → ℕ := pushCount (fun t : Q × U × V => (t.1, t.2.1)) cQUV
  let cQV : Q × V → ℕ := pushCount (fun t : Q × U × V => (t.1, t.2.2)) cQUV
  let cQ : Q → ℕ := pushCount Prod.fst cQU
  have hcQUV : ∑ t, cQUV t = n := (sum_pushCount _ c).trans hc
  have hcQU : ∑ p, cQU p = n := (sum_pushCount _ cQUV).trans hcQUV
  have hcQV : ∑ p, cQV p = n := (sum_pushCount _ cQUV).trans hcQUV
  have hcQ : ∑ q, cQ q = n := (sum_pushCount _ cQU).trans hcQU
  have hcQ_eqV : pushCount Prod.fst cQV = cQ := by
    ext q
    dsimp only [cQ, cQU, cQV, pushCount]
    have h1 : ∀ f : Q × U × V → Q × U, (∀ t, (f t).1 = t.1) →
        ∑ p : Q × U, (if p.1 = q then ∑ t : Q × U × V, if f t = p then cQUV t else 0 else 0) =
        ∑ t : Q × U × V, if t.1 = q then cQUV t else 0 := by
      intro f hf
      simp_rw [ite_sum_zero_nat]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      have : ∀ p : Q × U, (if p.1 = q then if f t = p then cQUV t else 0 else 0) =
          if f t = p then (if t.1 = q then cQUV t else 0) else 0 := by
        intro p
        by_cases hfp : f t = p
        · rw [← hfp, hf t]; simp
        · simp [hfp]
      simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h2 : ∑ p : Q × V, (if p.1 = q then ∑ t : Q × U × V, if (t.1, t.2.2) = p then cQUV t else 0 else 0) =
        ∑ t : Q × U × V, if t.1 = q then cQUV t else 0 := by
      simp_rw [ite_sum_zero_nat]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      have : ∀ p : Q × V, (if p.1 = q then if (t.1, t.2.2) = p then cQUV t else 0 else 0) =
          if (t.1, t.2.2) = p then (if t.1 = q then cQUV t else 0) else 0 := by
        intro p
        by_cases hfp : (t.1, t.2.2) = p
        · rw [← hfp]; simp
        · simp [hfp]
      simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h2, h1 (fun t => (t.1, t.2.1)) (fun _ => rfl)]
  -- Default sequences
  let q_def : Fin n → Q := fun _ => Classical.arbitrary Q
  let u_def : Fin n → U := fun _ => Classical.arbitrary U
  let v_def : Fin n → V := fun _ => Classical.arbitrary V
  let x_def : Fin n → X := fun _ => Classical.arbitrary X
  -- Type classes and uniform fiber distributions
  let TQ : Finset (Fin n → Q) := typeClass (n := n) cQ
  let Ufib : (Fin n → Q) → Finset (Fin n → U) := fun q =>
    Finset.univ.filter (fun u => (fun i => (q i, u i)) ∈ typeClass (n := n) cQU)
  let Vfib : (Fin n → Q) → Finset (Fin n → V) := fun q =>
    Finset.univ.filter (fun v => (fun i => (q i, v i)) ∈ typeClass (n := n) cQV)
  let μQ : (Fin n → Q) → ℝ := fun q => if q ∈ TQ then (TQ.card : ℝ)⁻¹ else 0
  let μU : (Fin n → Q) → (Fin n → U) → ℝ := fun q u =>
    if q ∈ TQ then (if u ∈ Ufib q then ((Ufib q).card : ℝ)⁻¹ else 0) else (if u = u_def then 1 else 0)
  let μV : (Fin n → Q) → (Fin n → V) → ℝ := fun q v =>
    if q ∈ TQ then (if v ∈ Vfib q then ((Vfib q).card : ℝ)⁻¹ else 0) else (if v = v_def then 1 else 0)
  have hTQ_pos : 0 < TQ.card := (typeClass_nonempty hcQ).card_pos
  have hTQU_pos : 0 < (typeClass (n := n) cQU).card := (typeClass_nonempty hcQU).card_pos
  have hTQV_pos : 0 < (typeClass (n := n) cQV).card := (typeClass_nonempty hcQV).card_pos
  have hUfib_pos : ∀ q ∈ TQ, 0 < (Ufib q).card := by
    intro q hq
    have hmul := card_typeClass_prod_eq_mul_fiber cQU hq
    by_contra h0
    have h0' : (Ufib q).card = 0 := Nat.eq_zero_of_not_pos h0
    change (typeClass (n := n) cQU).card = TQ.card * (Ufib q).card at hmul
    rw [h0', mul_zero] at hmul
    omega
  have hVfib_pos : ∀ q ∈ TQ, 0 < (Vfib q).card := by
    intro q hq
    have hqV : q ∈ typeClass (n := n) (pushCount Prod.fst cQV) := by rwa [hcQ_eqV]
    have hmul := card_typeClass_prod_eq_mul_fiber cQV hqV
    by_contra h0
    have h0' : (Vfib q).card = 0 := Nat.eq_zero_of_not_pos h0
    have hmul' : (typeClass (n := n) cQV).card = TQ.card * (Vfib q).card := by
      simpa [hcQ_eqV, TQ, Vfib] using hmul
    rw [h0', mul_zero] at hmul'
    omega
  have hμQ0 : ∀ q, 0 ≤ μQ q := fun q => by dsimp only [μQ]; split_ifs <;> positivity
  have hμQ1 : ∑ q, μQ q = 1 := by
    dsimp only [μQ]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_pos.mpr hTQ_pos).ne']
  have hμQ_supp : ∀ q, q ∉ TQ → μQ q = 0 := fun q hq => by simp [μQ, hq]
  have hμU0 : ∀ q u, 0 ≤ μU q u := fun q u => by dsimp only [μU]; split_ifs <;> positivity
  have hμU1 : ∀ q, ∑ u, μU q u = 1 := fun q => by
    dsimp only [μU]
    by_cases hq : q ∈ TQ
    · simp only [hq, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_pos.mpr (hUfib_pos q hq)).ne']
    · simp [hq]
  have hμV0 : ∀ q v, 0 ≤ μV q v := fun q v => by dsimp only [μV]; split_ifs <;> positivity
  have hμV1 : ∀ q, ∑ v, μV q v = 1 := fun q => by
    dsimp only [μV]
    by_cases hq : q ∈ TQ
    · simp only [hq, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_pos.mpr (hVfib_pos q hq)).ne']
    · simp [hq]
  -- Message splitting indices
  let M₀ : ℕ := M₁₀ * M₂₀
  let ι₁ : Fin M₁ → Fin M₁₀ × Fin M₁₁ := fun m₁ => finProdFinEquiv.symm (Fin.castLE hM1_le m₁)
  let ι₂ : Fin M₂ → Fin M₂₀ × Fin M₂₂ := fun m₂ => finProdFinEquiv.symm (Fin.castLE hM2_le m₂)
  have hι₁_inj : Function.Injective ι₁ := fun _ _ h =>
    Fin.castLE_injective hM1_le (finProdFinEquiv.symm.injective h)
  have hι₂_inj : Function.Injective ι₂ := fun _ _ h =>
    Fin.castLE_injective hM2_le (finProdFinEquiv.symm.injective h)
  -- Joint target distributions J₁ and J₂
  let J₁ : Q × U × Y₁ → ℝ := fun t => ∑ x : X, typePMF n cQUX (t.1, t.2.1, x) * W₁ x t.2.2
  let J₂ : Q × V × Y₂ → ℝ := fun t => ∑ x : X, typePMF n cQVX (t.1, t.2.1, x) * W₂ x t.2.2
  let IsTyp₁ : (Fin n → Q) → (Fin n → U) → (Fin n → Y₁) → Prop := fun q' u' y₁ =>
    ∀ t : Q × U × Y₁, |typePMF n (countOf (fun i => (q' i, u' i, y₁ i))) t - J₁ t| ≤ δ
  let IsTyp₂ : (Fin n → Q) → (Fin n → V) → (Fin n → Y₂) → Prop := fun q' v' y₂ =>
    ∀ t : Q × V × Y₂, |typePMF n (countOf (fun i => (q' i, v' i, y₂ i))) t - J₂ t| ≤ δ
  -- Codebook-parameterized encoder and decoders
  let encPair : (Fin n → Q) → (Fin L₁ → Fin n → U) → (Fin L₂ → Fin n → V) → Fin n → X :=
    fun q₀ u₀ v₀ =>
      if h : ∃ l₁ : Fin L₁, ∃ l₂ : Fin L₂,
          (fun i => (q₀ i, u₀ l₁ i, v₀ l₂ i)) ∈ typeClass (n := n) cQUV
      then Classical.choose (exists_ext_quvx c hc q₀ (u₀ (Classical.choose h))
        (v₀ (Classical.choose (Classical.choose_spec h)))
        (Classical.choose_spec (Classical.choose_spec h)))
      else x_def
  let encCB : (Fin M₀ → Fin n → Q) → ((Fin M₀ × Fin M₁₁ × Fin L₁) → Fin n → U) →
      ((Fin M₀ × Fin M₂₂ × Fin L₂) → Fin n → V) → Fin M₁ → Fin M₂ → Fin n → X :=
    fun q u v m₁ m₂ =>
      let m₀ := finProdFinEquiv ((ι₁ m₁).1, (ι₂ m₂).1)
      encPair (q m₀) (fun l₁ => u (m₀, (ι₁ m₁).2, l₁)) (fun l₂ => v (m₀, (ι₂ m₂).2, l₂))
  let pair1 : Fin M₁₀ → Fin M₂₀ → Fin M₀ := fun a b => finProdFinEquiv (a, b)
  let pair2 : Fin M₂₀ → Fin M₁₀ → Fin M₀ := fun b a => finProdFinEquiv (a, b)
  let dec₁CB : (Fin M₀ → Fin n → Q) → ((Fin M₀ × Fin M₁₁ × Fin L₁) → Fin n → U) →
      (Fin n → Y₁) → Fin M₁ := fun q u y₁ =>
    martonDec hM1_pos ι₁ pair1 (fun m₀' m₁₁' l₁' => IsTyp₁ (q m₀') (u (m₀', m₁₁', l₁')) y₁)
  let dec₂CB : (Fin M₀ → Fin n → Q) → ((Fin M₀ × Fin M₂₂ × Fin L₂) → Fin n → V) →
      (Fin n → Y₂) → Fin M₂ := fun q v y₂ =>
    martonDec hM2_pos ι₂ pair2 (fun m₀' m₂₂' l₂' => IsTyp₂ (q m₀') (v (m₀', m₂₂', l₂')) y₂)
  -- Packing bounds for Receiver 1 and Receiver 2
  let fa1_w_term : ℝ :=
    ((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card Y₁ + Fintype.card (Q × U))) *
      (2 : ℝ) ^ (-(n : ℝ) * I₁_lo)
  let fa1_s_term : ℝ :=
    ((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card (Q × Y₁) + Fintype.card (Q × U))) *
      (2 : ℝ) ^ (-(n : ℝ) * B₁_lo)
  let fa2_w_term : ℝ :=
    ((n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card Y₂ + Fintype.card (Q × V))) *
      (2 : ℝ) ^ (-(n : ℝ) * I₂_lo)
  let fa2_s_term : ℝ :=
    ((n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card (Q × Y₂) + Fintype.card (Q × V))) *
      (2 : ℝ) ^ (-(n : ℝ) * B₂_lo)
  have hpack1_w : ∀ y₁ : Fin n → Y₁,
      ∑ q' : Fin n → Q, μQ q' * ∑ u' : Fin n → U, μU q' u' * (if IsTyp₁ q' u' y₁ then (1 : ℝ) else 0) ≤
        fa1_w_term := fun y₁ => by
    rw [pair_packing_uncond_sum cQU u_def (fun q' u' => IsTyp₁ q' u' y₁)]
    exact packing_uncond_bound hn cQU hcQU J₁ δ I₁_lo hI₁ y₁
  have hpack1_s : ∀ q₀ ∈ TQ, ∀ y₁ : Fin n → Y₁,
      ∑ u' : Fin n → U, μU q₀ u' * (if IsTyp₁ q₀ u' y₁ then (1 : ℝ) else 0) ≤ fa1_s_term := fun q₀ hq₀ y₁ => by
    rw [pair_packing_cond_sum cQU u_def hq₀ (fun q' u' => IsTyp₁ q' u' y₁)]
    exact packing_cond_bound hn cQU hcQU J₁ δ B₁_lo hB₁ q₀ hq₀ y₁
  have hpack2_w : ∀ y₂ : Fin n → Y₂,
      ∑ q' : Fin n → Q, μQ q' * ∑ v' : Fin n → V, μV q' v' * (if IsTyp₂ q' v' y₂ then (1 : ℝ) else 0) ≤
        fa2_w_term := fun y₂ => by
    have hsum_eq : ∑ q' : Fin n → Q, μQ q' * ∑ v' : Fin n → V, μV q' v' * (if IsTyp₂ q' v' y₂ then (1 : ℝ) else 0) =
        (((typeClass (n := n) cQV).filter (fun s => IsTyp₂ (fun i => (s i).1) (fun i => (s i).2) y₂)).card : ℝ) /
          ((typeClass (n := n) cQV).card : ℝ) := by
      simpa [hcQ_eqV, TQ, Vfib, μQ, μV] using
        pair_packing_uncond_sum cQV v_def (fun q' v' => IsTyp₂ q' v' y₂)
    rw [hsum_eq]
    exact packing_uncond_bound hn cQV hcQV J₂ δ I₂_lo hI₂ y₂
  have hpack2_s : ∀ q₀ ∈ TQ, ∀ y₂ : Fin n → Y₂,
      ∑ v' : Fin n → V, μV q₀ v' * (if IsTyp₂ q₀ v' y₂ then (1 : ℝ) else 0) ≤ fa2_s_term := fun q₀ hq₀ y₂ => by
    have hq₀V : q₀ ∈ typeClass (n := n) (pushCount Prod.fst cQV) := by rwa [hcQ_eqV]
    have hsum_eq : ∑ v' : Fin n → V, μV q₀ v' * (if IsTyp₂ q₀ v' y₂ then (1 : ℝ) else 0) =
        ((((typeClass (n := n) cQV).filter (fun s => Prod.fst ∘ s = q₀)).filter
          (fun s => IsTyp₂ (fun i => (s i).1) (fun i => (s i).2) y₂)).card : ℝ) /
          (((typeClass (n := n) cQV).filter (fun s => Prod.fst ∘ s = q₀)).card : ℝ) := by
      simpa [hcQ_eqV, TQ, Vfib, μV] using
        pair_packing_cond_sum cQV v_def hq₀V (fun q' v' => IsTyp₂ q' v' y₂)
    rw [hsum_eq]
    exact packing_cond_bound hn cQV hcQV J₂ δ B₂_lo hB₂ q₀ hq₀V y₂
  -- Expected error bound for any fixed message pair (m₁, m₂)
  let total_bd : ℝ :=
    cov_bd +
    (Fintype.card (Q × U × Y₁) : ℝ) / (4 * (n : ℝ) * δ ^ 2) +
    (Fintype.card (Q × V × Y₂) : ℝ) / (4 * (n : ℝ) * δ ^ 2) +
    ((if M₀ = 1 then (0 : ℝ) else (M₀ : ℝ) * (M₁₁ : ℝ) * (L₁ : ℝ) * fa1_w_term) +
     (if M₁₁ = 1 then (0 : ℝ) else (M₁₁ : ℝ) * (L₁ : ℝ) * fa1_s_term)) +
    ((if M₀ = 1 then (0 : ℝ) else (M₀ : ℝ) * (M₂₂ : ℝ) * (L₂ : ℝ) * fa2_w_term) +
     (if M₂₂ = 1 then (0 : ℝ) else (M₂₂ : ℝ) * (L₂ : ℝ) * fa2_s_term))
  have hper_msg : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂),
      ∑ q : Fin M₀ → Fin n → Q, ∑ u : (Fin M₀ × Fin M₁₁ × Fin L₁) → Fin n → U,
        ∑ v : (Fin M₀ × Fin M₂₂ × Fin L₂) → Fin n → V,
          ((∏ j, μQ (q j)) * (∏ idx, μU (q idx.1) (u idx)) * (∏ idx, μV (q idx.1) (v idx))) *
            ∑ y : Fin n → Y₁ × Y₂,
              (if dec₁CB q u (fun i => (y i).1) ≠ m₁ ∨ dec₂CB q v (fun i => (y i).2) ≠ m₂
               then ∏ i : Fin n, W (encCB q u v m₁ m₂ i) (y i) else 0) ≤ total_bd := by
    intro m₁ m₂
    let m₁₀ := (ι₁ m₁).1
    let m₁₁ := (ι₁ m₁).2
    let m₂₀ := (ι₂ m₂).1
    let m₂₂ := (ι₂ m₂).2
    let m₀ : Fin M₀ := finProdFinEquiv (m₁₀, m₂₀)
    let md1_bd : ℝ := (Fintype.card (Q × U × Y₁) : ℝ) / (4 * (n : ℝ) * δ ^ 2)
    let md2_bd : ℝ := (Fintype.card (Q × V × Y₂) : ℝ) / (4 * (n : ℝ) * δ ^ 2)
    -- Pointwise error bound per codebook
    have hpt : ∀ (q : Fin M₀ → Fin n → Q) (u : (Fin M₀ × Fin M₁₁ × Fin L₁) → Fin n → U)
        (v : (Fin M₀ × Fin M₂₂ × Fin L₂) → Fin n → V),
        ∑ y : Fin n → Y₁ × Y₂,
          (if dec₁CB q u (fun i => (y i).1) ≠ m₁ ∨ dec₂CB q v (fun i => (y i).2) ≠ m₂
           then ∏ i : Fin n, W (encCB q u v m₁ m₂ i) (y i) else 0) ≤
        (if ∃ l₁ l₂, (fun i => (q m₀ i, u (m₀, m₁₁, l₁) i, v (m₀, m₂₂, l₂) i)) ∈ typeClass (n := n) cQUV
         then (0 : ℝ) else 1) + md1_bd + md2_bd +
        ((∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₁₁' : Fin M₁₁, ∑ l₁' : Fin L₁,
            ∑ y₁ : Fin n → Y₁, (∏ i, W₁ (encCB q u v m₁ m₂ i) (y₁ i)) *
              (if IsTyp₁ (q m₀') (u (m₀', m₁₁', l₁')) y₁ then (1 : ℝ) else 0)) +
         (∑ m₁₁' ∈ Finset.univ.erase m₁₁, ∑ l₁' : Fin L₁,
            ∑ y₁ : Fin n → Y₁, (∏ i, W₁ (encCB q u v m₁ m₂ i) (y₁ i)) *
              (if IsTyp₁ (q m₀) (u (m₀, m₁₁', l₁')) y₁ then (1 : ℝ) else 0))) +
        ((∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₂₂' : Fin M₂₂, ∑ l₂' : Fin L₂,
            ∑ y₂ : Fin n → Y₂, (∏ i, W₂ (encCB q u v m₁ m₂ i) (y₂ i)) *
              (if IsTyp₂ (q m₀') (v (m₀', m₂₂', l₂')) y₂ then (1 : ℝ) else 0)) +
         (∑ m₂₂' ∈ Finset.univ.erase m₂₂, ∑ l₂' : Fin L₂,
            ∑ y₂ : Fin n → Y₂, (∏ i, W₂ (encCB q u v m₁ m₂ i) (y₂ i)) *
              (if IsTyp₂ (q m₀) (v (m₀, m₂₂', l₂')) y₂ then (1 : ℝ) else 0))) := by
      intro q u v
      have hmd1_nn : 0 ≤ md1_bd := by dsimp [md1_bd]; positivity
      have hmd2_nn : 0 ≤ md2_bd := by dsimp [md2_bd]; positivity
      have hfa_nn1 : 0 ≤ ∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₁₁' : Fin M₁₁, ∑ l₁' : Fin L₁,
          ∑ y₁ : Fin n → Y₁, (∏ i, W₁ (encCB q u v m₁ m₂ i) (y₁ i)) *
            (if IsTyp₁ (q m₀') (u (m₀', m₁₁', l₁')) y₁ then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hW₁0 _ _)
            (by split_ifs <;> norm_num)
      have hfa_nn2 : 0 ≤ ∑ m₁₁' ∈ Finset.univ.erase m₁₁, ∑ l₁' : Fin L₁,
          ∑ y₁ : Fin n → Y₁, (∏ i, W₁ (encCB q u v m₁ m₂ i) (y₁ i)) *
            (if IsTyp₁ (q m₀) (u (m₀, m₁₁', l₁')) y₁ then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hW₁0 _ _)
            (by split_ifs <;> norm_num)
      have hfa_nn3 : 0 ≤ ∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₂₂' : Fin M₂₂, ∑ l₂' : Fin L₂,
          ∑ y₂ : Fin n → Y₂, (∏ i, W₂ (encCB q u v m₁ m₂ i) (y₂ i)) *
            (if IsTyp₂ (q m₀') (v (m₀', m₂₂', l₂')) y₂ then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hW₂0 _ _)
            (by split_ifs <;> norm_num)
      have hfa_nn4 : 0 ≤ ∑ m₂₂' ∈ Finset.univ.erase m₂₂, ∑ l₂' : Fin L₂,
          ∑ y₂ : Fin n → Y₂, (∏ i, W₂ (encCB q u v m₁ m₂ i) (y₂ i)) *
            (if IsTyp₂ (q m₀) (v (m₀, m₂₂', l₂')) y₂ then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hW₂0 _ _)
            (by split_ifs <;> norm_num)
      by_cases hcov_cb : ∃ l₁ l₂, (fun i => (q m₀ i, u (m₀, m₁₁, l₁) i, v (m₀, m₂₂, l₂) i)) ∈
          typeClass (n := n) cQUV
      · rw [if_pos hcov_cb, zero_add]
        let l₁s := Classical.choose hcov_cb
        let l₂s := Classical.choose (Classical.choose_spec hcov_cb)
        have hx_mem : (fun i => (q m₀ i, u (m₀, m₁₁, l₁s) i, v (m₀, m₂₂, l₂s) i,
            encCB q u v m₁ m₂ i)) ∈ typeClass (n := n) c := by
          dsimp only [encCB, encPair, m₀, m₁₀, m₁₁, m₂₀, m₂₂]
          rw [dif_pos hcov_cb]
          exact Classical.choose_spec (exists_ext_quvx c hc (q m₀) (u (m₀, m₁₁, l₁s)) (v (m₀, m₂₂, l₂s))
            (Classical.choose_spec (Classical.choose_spec hcov_cb)))
        have hx_mem1 : (fun i => (q m₀ i, u (m₀, m₁₁, l₁s) i, encCB q u v m₁ m₂ i)) ∈
            typeClass (n := n) cQUX := by
          have hsc := (Finset.mem_filter.mp hx_mem).2
          simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
          intro t
          have hcomp : (fun i => (q m₀ i, u (m₀, m₁₁, l₁s) i, encCB q u v m₁ m₂ i)) =
              (fun z : Q × U × V × X => (z.1, z.2.1, z.2.2.2)) ∘
                fun i => (q m₀ i, u (m₀, m₁₁, l₁s) i, v (m₀, m₂₂, l₂s) i, encCB q u v m₁ m₂ i) := rfl
          rw [hcomp, countOf_comp]
          dsimp only [cQUX, pushCount]
          exact Finset.sum_congr rfl fun z _ => by split_ifs <;> [exact hsc z; rfl]
        have hx_mem2 : (fun i => (q m₀ i, v (m₀, m₂₂, l₂s) i, encCB q u v m₁ m₂ i)) ∈
            typeClass (n := n) cQVX := by
          have hsc := (Finset.mem_filter.mp hx_mem).2
          simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
          intro t
          have hcomp : (fun i => (q m₀ i, v (m₀, m₂₂, l₂s) i, encCB q u v m₁ m₂ i)) =
              (fun z : Q × U × V × X => (z.1, z.2.2.1, z.2.2.2)) ∘
                fun i => (q m₀ i, u (m₀, m₁₁, l₁s) i, v (m₀, m₂₂, l₂s) i, encCB q u v m₁ m₂ i) := rfl
          rw [hcomp, countOf_comp]
          dsimp only [cQVX, pushCount]
          exact Finset.sum_congr rfl fun z _ => by split_ifs <;> [exact hsc z; rfl]
        -- Split union bound into Receiver 1 and Receiver 2 channel marginals
        have hsplit : ∑ y : Fin n → Y₁ × Y₂,
            (if dec₁CB q u (fun i => (y i).1) ≠ m₁ ∨ dec₂CB q v (fun i => (y i).2) ≠ m₂
             then ∏ i : Fin n, W (encCB q u v m₁ m₂ i) (y i) else 0) ≤
            (∑ y₁ : Fin n → Y₁, (∏ i, W₁ (encCB q u v m₁ m₂ i) (y₁ i)) *
              (if dec₁CB q u y₁ ≠ m₁ then (1 : ℝ) else 0)) +
            (∑ y₂ : Fin n → Y₂, (∏ i, W₂ (encCB q u v m₁ m₂ i) (y₂ i)) *
              (if dec₂CB q v y₂ ≠ m₂ then (1 : ℝ) else 0)) := by
          rw [← sum_channel_fst W (encCB q u v m₁ m₂) (fun y₁ => if dec₁CB q u y₁ ≠ m₁ then 1 else 0),
            ← sum_channel_snd W (encCB q u v m₁ m₂) (fun y₂ => if dec₂CB q v y₂ ≠ m₂ then 1 else 0),
            ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun y _ => ?_
          have hnn : 0 ≤ ∏ i : Fin n, W (encCB q u v m₁ m₂ i) (y i) :=
            Finset.prod_nonneg fun i _ => hW.1 _ _
          by_cases h1 : dec₁CB q u (fun i => (y i).1) ≠ m₁ <;>
            by_cases h2 : dec₂CB q v (fun i => (y i).2) ≠ m₂ <;> (simp [h1, h2]; try linarith)
        have hR1_le := channel_dec_err_le hM1_pos ι₁ hι₁_inj pair1
          (fun _ _ _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h))
          (fun y₁ : Fin n → Y₁ => ∏ i, W₁ (encCB q u v m₁ m₂ i) (y₁ i))
          (fun _ => Finset.prod_nonneg fun _ _ => hW₁0 _ _)
          (fun y₁ m₀' m₁₁' l₁' => IsTyp₁ (q m₀') (u (m₀', m₁₁', l₁')) y₁)
          m₁ m₂₀ l₁s md1_bd
          (missed_detection_bound hn W₁ hW₁0 hW₁1 cQUX (q m₀) (u (m₀, m₁₁, l₁s)) (encCB q u v m₁ m₂) hx_mem1 hδ)
        have hR2_le := channel_dec_err_le hM2_pos ι₂ hι₂_inj pair2
          (fun _ _ _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h))
          (fun y₂ : Fin n → Y₂ => ∏ i, W₂ (encCB q u v m₁ m₂ i) (y₂ i))
          (fun _ => Finset.prod_nonneg fun _ _ => hW₂0 _ _)
          (fun y₂ m₀' m₂₂' l₂' => IsTyp₂ (q m₀') (v (m₀', m₂₂', l₂')) y₂)
          m₂ m₁₀ l₂s md2_bd
          (missed_detection_bound hn W₂ hW₂0 hW₂1 cQVX (q m₀) (v (m₀, m₂₂, l₂s)) (encCB q u v m₁ m₂) hx_mem2 hδ)
        dsimp only [dec₁CB, dec₂CB, pair1, pair2, m₀, m₁₀, m₁₁, m₂₀, m₂₂] at hsplit hR1_le hR2_le ⊢
        linarith
      · rw [if_neg hcov_cb]
        have hle1 : ∑ y : Fin n → Y₁ × Y₂,
            (if dec₁CB q u (fun i => (y i).1) ≠ m₁ ∨ dec₂CB q v (fun i => (y i).2) ≠ m₂
             then ∏ i : Fin n, W (encCB q u v m₁ m₂ i) (y i) else 0) ≤ 1 := by
          calc _ ≤ ∑ y : Fin n → Y₁ × Y₂, ∏ i : Fin n, W (encCB q u v m₁ m₂ i) (y i) :=
                Finset.sum_le_sum fun y _ => by
                  split_ifs
                  · exact le_rfl
                  · exact Finset.prod_nonneg fun i _ => hW.1 _ _
            _ = 1 := sum_prod_weight_eq_one (fun i => W (encCB q u v m₁ m₂ i)) (fun i => hW.2 _)
        linarith
    -- Take expectation over codebook (q, u, v)
    let wCB : (Fin M₀ → Fin n → Q) → ((Fin M₀ × Fin M₁₁ × Fin L₁) → Fin n → U) →
        ((Fin M₀ × Fin M₂₂ × Fin L₂) → Fin n → V) → ℝ :=
      fun q u v => (∏ j, μQ (q j)) * (∏ idx, μU (q idx.1) (u idx)) * (∏ idx, μV (q idx.1) (v idx))
    have hwCB0 : ∀ q u v, 0 ≤ wCB q u v := fun q u v =>
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => hμQ0 _)
        (Finset.prod_nonneg fun _ _ => hμU0 _ _))
        (Finset.prod_nonneg fun _ _ => hμV0 _ _)
    have hwCB1 : ∑ q, ∑ u, ∑ v, wCB q u v = 1 := by
      have h1 : ∀ (q : Fin M₀ → Fin n → Q) (u : (Fin M₀ × Fin M₁₁ × Fin L₁) → Fin n → U),
          ∑ v : (Fin M₀ × Fin M₂₂ × Fin L₂) → Fin n → V, wCB q u v =
          (∏ j, μQ (q j)) * (∏ idx, μU (q idx.1) (u idx)) := fun q u => by
        dsimp only [wCB]
        rw [← Finset.mul_sum,
          sum_prod_weight_eq_one (fun idx : Fin M₀ × Fin M₂₂ × Fin L₂ => μV (q idx.1)) (fun _ => hμV1 _), mul_one]
      have h2 : ∀ (q : Fin M₀ → Fin n → Q),
          ∑ u : (Fin M₀ × Fin M₁₁ × Fin L₁) → Fin n → U,
            (∏ j, μQ (q j)) * (∏ idx, μU (q idx.1) (u idx)) = ∏ j, μQ (q j) := fun q => by
        rw [← Finset.mul_sum,
          sum_prod_weight_eq_one (fun idx : Fin M₀ × Fin M₁₁ × Fin L₁ => μU (q idx.1)) (fun _ => hμU1 _), mul_one]
      simp_rw [h1, h2]
      exact sum_prod_weight_eq_one (fun _ : Fin M₀ => μQ) (fun _ => hμQ1)
    -- Bound each of the 5 expectation pieces
    have hE_cov : ∑ q, ∑ u, ∑ v, wCB q u v *
        (if ∃ l₁ l₂, (fun i => (q m₀ i, u (m₀, m₁₁, l₁) i, v (m₀, m₂₂, l₂) i)) ∈ typeClass (n := n) cQUV
         then (0 : ℝ) else 1) ≤ cov_bd := by
      rw [cov_marg_generic μQ hμQ1 μU hμU1 μV hμV1 m₀ m₁₁ m₂₂
        (fun q₀ u₀ v₀ => if ∃ l₁ l₂, (fun i => (q₀ i, u₀ l₁ i, v₀ l₂ i)) ∈ typeClass (n := n) cQUV
          then (0 : ℝ) else 1)]
      calc ∑ q₀ : Fin n → Q, μQ q₀ * ∑ u₀ : Fin L₁ → Fin n → U, ∑ v₀ : Fin L₂ → Fin n → V,
              (∏ l₁, μU q₀ (u₀ l₁)) * (∏ l₂, μV q₀ (v₀ l₂)) *
                (if ∃ l₁ l₂, (fun i => (q₀ i, u₀ l₁ i, v₀ l₂ i)) ∈ typeClass (n := n) cQUV then (0 : ℝ) else 1)
          ≤ ∑ q₀ : Fin n → Q, μQ q₀ * cov_bd := by
            refine Finset.sum_le_sum fun q₀ _ => ?_
            by_cases hq₀ : q₀ ∈ TQ
            · refine mul_le_mul_of_nonneg_left ?_ (hμQ0 q₀)
              have hμU_eq : ∀ u', μU q₀ u' = if u' ∈ Ufib q₀ then ((Ufib q₀).card : ℝ)⁻¹ else 0 := fun u' => by
                simp [μU, hq₀]
              have hμV_eq : ∀ v', μV q₀ v' = if v' ∈ Vfib q₀ then ((Vfib q₀).card : ℝ)⁻¹ else 0 := fun v' => by
                simp [μV, hq₀]
              simp_rw [hμU_eq, hμV_eq]
              rcases hcov with ⟨hsub, hcov_eq⟩ | ⟨hC, hcov_eq⟩
              · rw [hcov_eq]
                exact (type_covering_prob_zero_of_subsingleton hL1_pos hL2_pos hsub cQUV q₀).le
              · rw [hcov_eq]
                exact type_covering_prob_bound hn hL1_pos hL2_pos cQUV hcQUV hC q₀ hq₀
            · simp [hμQ_supp q₀ hq₀]
        _ = cov_bd := by rw [← Finset.sum_mul, hμQ1, one_mul]
    have hW1n_0 : ∀ (x : Fin n → X) (y₁ : Fin n → Y₁), 0 ≤ ∏ i : Fin n, W₁ (x i) (y₁ i) :=
      fun _ _ => Finset.prod_nonneg fun _ _ => hW₁0 _ _
    have hW1n_1 : ∀ (x : Fin n → X), ∑ y₁ : Fin n → Y₁, ∏ i : Fin n, W₁ (x i) (y₁ i) = 1 :=
      fun x => sum_prod_weight_eq_one (fun i : Fin n => W₁ (x i)) (fun i => hW₁1 (x i))
    have hW2n_0 : ∀ (x : Fin n → X) (y₂ : Fin n → Y₂), 0 ≤ ∏ i : Fin n, W₂ (x i) (y₂ i) :=
      fun _ _ => Finset.prod_nonneg fun _ _ => hW₂0 _ _
    have hW2n_1 : ∀ (x : Fin n → X), ∑ y₂ : Fin n → Y₂, ∏ i : Fin n, W₂ (x i) (y₂ i) = 1 :=
      fun x => sum_prod_weight_eq_one (fun i : Fin n => W₂ (x i)) (fun i => hW₂1 (x i))
    have hE_fa1_w : ∑ q, ∑ u, ∑ v, wCB q u v *
        (∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₁₁' : Fin M₁₁, ∑ l₁' : Fin L₁,
          ∑ y₁ : Fin n → Y₁, (∏ i, W₁ (encCB q u v m₁ m₂ i) (y₁ i)) *
            (if IsTyp₁ (q m₀') (u (m₀', m₁₁', l₁')) y₁ then (1 : ℝ) else 0)) ≤
        if M₀ = 1 then (0 : ℝ) else (M₀ : ℝ) * (M₁₁ : ℝ) * (L₁ : ℝ) * fa1_w_term := by
      dsimp only [wCB]
      have hres := fa_wrong_m0_sum_generic q_def u_def v_def μQ hμQ0 hμQ1 μU hμU0 hμU1 μV hμV0 hμV1
        (fun (x : Fin n → X) (y₁ : Fin n → Y₁) => ∏ i : Fin n, W₁ (x i) (y₁ i)) hW1n_0 hW1n_1 m₀
        (fun q u v => encCB q u v m₁ m₂)
        (fun q₁ q₂ u₁ u₂ v₁ v₂ hq hu hv => by
          have hu' : (fun l₁ => u₁ (m₀, (ι₁ m₁).2, l₁)) = (fun l₁ => u₂ (m₀, (ι₁ m₁).2, l₁)) :=
            funext fun l₁ => hu _ l₁
          have hv' : (fun l₂ => v₁ (m₀, (ι₂ m₂).2, l₂)) = (fun l₂ => v₂ (m₀, (ι₂ m₂).2, l₂)) :=
            funext fun l₂ => hv _ l₂
          change encPair (q₁ m₀) (fun l₁ => u₁ (m₀, (ι₁ m₁).2, l₁)) (fun l₂ => v₁ (m₀, (ι₂ m₂).2, l₂)) =
            encPair (q₂ m₀) (fun l₁ => u₂ (m₀, (ι₁ m₁).2, l₁)) (fun l₂ => v₂ (m₀, (ι₂ m₂).2, l₂))
          rw [hq, hu', hv'])
        (fun q' u' y₁ => if IsTyp₁ q' u' y₁ then (1 : ℝ) else 0) fa1_w_term (by dsimp [fa1_w_term]; positivity) hpack1_w
      exact hres
    have hE_fa1_s : ∑ q, ∑ u, ∑ v, wCB q u v *
        (∑ m₁₁' ∈ Finset.univ.erase m₁₁, ∑ l₁' : Fin L₁,
          ∑ y₁ : Fin n → Y₁, (∏ i, W₁ (encCB q u v m₁ m₂ i) (y₁ i)) *
            (if IsTyp₁ (q m₀) (u (m₀, m₁₁', l₁')) y₁ then (1 : ℝ) else 0)) ≤
        if M₁₁ = 1 then (0 : ℝ) else (M₁₁ : ℝ) * (L₁ : ℝ) * fa1_s_term := by
      dsimp only [wCB]
      have hres := fa_same_m0_sum_generic u_def TQ μQ hμQ0 hμQ1 hμQ_supp μU hμU0 hμU1 μV hμV0 hμV1
        (fun (x : Fin n → X) (y₁ : Fin n → Y₁) => ∏ i : Fin n, W₁ (x i) (y₁ i)) hW1n_0 hW1n_1 m₀ m₁₁
        (fun q u v => encCB q u v m₁ m₂)
        (fun q u₁ u₂ v hu => by
          have hu' : (fun l₁ => u₁ (m₀, m₁₁, l₁)) = (fun l₁ => u₂ (m₀, m₁₁, l₁)) := funext hu
          change encPair (q m₀) (fun l₁ => u₁ (m₀, m₁₁, l₁)) (fun l₂ => v (m₀, (ι₂ m₂).2, l₂)) =
            encPair (q m₀) (fun l₁ => u₂ (m₀, m₁₁, l₁)) (fun l₂ => v (m₀, (ι₂ m₂).2, l₂))
          rw [hu'])
        (fun q' u' y₁ => if IsTyp₁ q' u' y₁ then (1 : ℝ) else 0) fa1_s_term (by dsimp [fa1_s_term]; positivity) hpack1_s
      exact hres
    have hE_fa2_w : ∑ q, ∑ u, ∑ v, wCB q u v *
        (∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₂₂' : Fin M₂₂, ∑ l₂' : Fin L₂,
          ∑ y₂ : Fin n → Y₂, (∏ i, W₂ (encCB q u v m₁ m₂ i) (y₂ i)) *
            (if IsTyp₂ (q m₀') (v (m₀', m₂₂', l₂')) y₂ then (1 : ℝ) else 0)) ≤
        if M₀ = 1 then (0 : ℝ) else (M₀ : ℝ) * (M₂₂ : ℝ) * (L₂ : ℝ) * fa2_w_term := by
      have hcomm : ∑ q, ∑ u, ∑ v, wCB q u v *
          (∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₂₂' : Fin M₂₂, ∑ l₂' : Fin L₂,
            ∑ y₂ : Fin n → Y₂, (∏ i, W₂ (encCB q u v m₁ m₂ i) (y₂ i)) *
              (if IsTyp₂ (q m₀') (v (m₀', m₂₂', l₂')) y₂ then (1 : ℝ) else 0)) =
          ∑ q, ∑ v, ∑ u,
            ((∏ j, μQ (q j)) * (∏ idx, μV (q idx.1) (v idx)) * (∏ idx, μU (q idx.1) (u idx))) *
            (∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₂₂' : Fin M₂₂, ∑ l₂' : Fin L₂,
              ∑ y₂ : Fin n → Y₂, (∏ i, W₂ (encCB q u v m₁ m₂ i) (y₂ i)) *
                (if IsTyp₂ (q m₀') (v (m₀', m₂₂', l₂')) y₂ then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by dsimp only [wCB]; ring
      rw [hcomm]
      have hres := fa_wrong_m0_sum_generic q_def v_def u_def μQ hμQ0 hμQ1 μV hμV0 hμV1 μU hμU0 hμU1
        (fun (x : Fin n → X) (y₂ : Fin n → Y₂) => ∏ i : Fin n, W₂ (x i) (y₂ i)) hW2n_0 hW2n_1 m₀
        (fun q v u => encCB q u v m₁ m₂)
        (fun q₁ q₂ v₁ v₂ u₁ u₂ hq hv hu => by
          have hu' : (fun l₁ => u₁ (m₀, (ι₁ m₁).2, l₁)) = (fun l₁ => u₂ (m₀, (ι₁ m₁).2, l₁)) :=
            funext fun l₁ => hu _ l₁
          have hv' : (fun l₂ => v₁ (m₀, (ι₂ m₂).2, l₂)) = (fun l₂ => v₂ (m₀, (ι₂ m₂).2, l₂)) :=
            funext fun l₂ => hv _ l₂
          change encPair (q₁ m₀) (fun l₁ => u₁ (m₀, (ι₁ m₁).2, l₁)) (fun l₂ => v₁ (m₀, (ι₂ m₂).2, l₂)) =
            encPair (q₂ m₀) (fun l₁ => u₂ (m₀, (ι₁ m₁).2, l₁)) (fun l₂ => v₂ (m₀, (ι₂ m₂).2, l₂))
          rw [hq, hu', hv'])
        (fun q' v' y₂ => if IsTyp₂ q' v' y₂ then (1 : ℝ) else 0) fa2_w_term (by dsimp [fa2_w_term]; positivity) hpack2_w
      exact hres
    have hE_fa2_s : ∑ q, ∑ u, ∑ v, wCB q u v *
        (∑ m₂₂' ∈ Finset.univ.erase m₂₂, ∑ l₂' : Fin L₂,
          ∑ y₂ : Fin n → Y₂, (∏ i, W₂ (encCB q u v m₁ m₂ i) (y₂ i)) *
            (if IsTyp₂ (q m₀) (v (m₀, m₂₂', l₂')) y₂ then (1 : ℝ) else 0)) ≤
        if M₂₂ = 1 then (0 : ℝ) else (M₂₂ : ℝ) * (L₂ : ℝ) * fa2_s_term := by
      have hcomm : ∑ q, ∑ u, ∑ v, wCB q u v *
          (∑ m₂₂' ∈ Finset.univ.erase m₂₂, ∑ l₂' : Fin L₂,
            ∑ y₂ : Fin n → Y₂, (∏ i, W₂ (encCB q u v m₁ m₂ i) (y₂ i)) *
              (if IsTyp₂ (q m₀) (v (m₀, m₂₂', l₂')) y₂ then (1 : ℝ) else 0)) =
          ∑ q, ∑ v, ∑ u,
            ((∏ j, μQ (q j)) * (∏ idx, μV (q idx.1) (v idx)) * (∏ idx, μU (q idx.1) (u idx))) *
            (∑ m₂₂' ∈ Finset.univ.erase m₂₂, ∑ l₂' : Fin L₂,
              ∑ y₂ : Fin n → Y₂, (∏ i, W₂ (encCB q u v m₁ m₂ i) (y₂ i)) *
                (if IsTyp₂ (q m₀) (v (m₀, m₂₂', l₂')) y₂ then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by dsimp only [wCB]; ring
      rw [hcomm]
      have hres := fa_same_m0_sum_generic v_def TQ μQ hμQ0 hμQ1 hμQ_supp μV hμV0 hμV1 μU hμU0 hμU1
        (fun (x : Fin n → X) (y₂ : Fin n → Y₂) => ∏ i : Fin n, W₂ (x i) (y₂ i)) hW2n_0 hW2n_1 m₀ m₂₂
        (fun q v u => encCB q u v m₁ m₂)
        (fun q v₁ v₂ u hv => by
          have hv' : (fun l₂ => v₁ (m₀, m₂₂, l₂)) = (fun l₂ => v₂ (m₀, m₂₂, l₂)) := funext hv
          change encPair (q m₀) (fun l₁ => u (m₀, (ι₁ m₁).2, l₁)) (fun l₂ => v₁ (m₀, m₂₂, l₂)) =
            encPair (q m₀) (fun l₁ => u (m₀, (ι₁ m₁).2, l₁)) (fun l₂ => v₂ (m₀, m₂₂, l₂))
          rw [hv'])
        (fun q' v' y₂ => if IsTyp₂ q' v' y₂ then (1 : ℝ) else 0) fa2_s_term (by dsimp [fa2_s_term]; positivity) hpack2_s
      exact hres
    -- Combine all 5 expectations
    have hE_md1 : ∑ q, ∑ u, ∑ v, wCB q u v * md1_bd = md1_bd := by
      simp_rw [← Finset.sum_mul, hwCB1, one_mul]
    have hE_md2 : ∑ q, ∑ u, ∑ v, wCB q u v * md2_bd = md2_bd := by
      simp_rw [← Finset.sum_mul, hwCB1, one_mul]
    calc ∑ q, ∑ u, ∑ v, wCB q u v *
            ∑ y : Fin n → Y₁ × Y₂,
              (if dec₁CB q u (fun i => (y i).1) ≠ m₁ ∨ dec₂CB q v (fun i => (y i).2) ≠ m₂
               then ∏ i : Fin n, W (encCB q u v m₁ m₂ i) (y i) else 0)
        ≤ ∑ q, ∑ u, ∑ v, wCB q u v *
            ((if ∃ l₁ l₂, (fun i => (q m₀ i, u (m₀, m₁₁, l₁) i, v (m₀, m₂₂, l₂) i)) ∈ typeClass (n := n) cQUV
              then (0 : ℝ) else 1) + md1_bd + md2_bd +
             ((∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₁₁' : Fin M₁₁, ∑ l₁' : Fin L₁,
                ∑ y₁ : Fin n → Y₁, (∏ i, W₁ (encCB q u v m₁ m₂ i) (y₁ i)) *
                  (if IsTyp₁ (q m₀') (u (m₀', m₁₁', l₁')) y₁ then (1 : ℝ) else 0)) +
              (∑ m₁₁' ∈ Finset.univ.erase m₁₁, ∑ l₁' : Fin L₁,
                ∑ y₁ : Fin n → Y₁, (∏ i, W₁ (encCB q u v m₁ m₂ i) (y₁ i)) *
                  (if IsTyp₁ (q m₀) (u (m₀, m₁₁', l₁')) y₁ then (1 : ℝ) else 0))) +
             ((∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₂₂' : Fin M₂₂, ∑ l₂' : Fin L₂,
                ∑ y₂ : Fin n → Y₂, (∏ i, W₂ (encCB q u v m₁ m₂ i) (y₂ i)) *
                  (if IsTyp₂ (q m₀') (v (m₀', m₂₂', l₂')) y₂ then (1 : ℝ) else 0)) +
              (∑ m₂₂' ∈ Finset.univ.erase m₂₂, ∑ l₂' : Fin L₂,
                ∑ y₂ : Fin n → Y₂, (∏ i, W₂ (encCB q u v m₁ m₂ i) (y₂ i)) *
                  (if IsTyp₂ (q m₀) (v (m₀, m₂₂', l₂')) y₂ then (1 : ℝ) else 0)))) :=
          Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (hpt q u v) (hwCB0 q u v)
      _ = (∑ q, ∑ u, ∑ v, wCB q u v *
            (if ∃ l₁ l₂, (fun i => (q m₀ i, u (m₀, m₁₁, l₁) i, v (m₀, m₂₂, l₂) i)) ∈ typeClass (n := n) cQUV
             then (0 : ℝ) else 1)) +
          (∑ q, ∑ u, ∑ v, wCB q u v * md1_bd) +
          (∑ q, ∑ u, ∑ v, wCB q u v * md2_bd) +
          ((∑ q, ∑ u, ∑ v, wCB q u v *
              (∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₁₁' : Fin M₁₁, ∑ l₁' : Fin L₁,
                ∑ y₁ : Fin n → Y₁, (∏ i, W₁ (encCB q u v m₁ m₂ i) (y₁ i)) *
                  (if IsTyp₁ (q m₀') (u (m₀', m₁₁', l₁')) y₁ then (1 : ℝ) else 0))) +
           (∑ q, ∑ u, ∑ v, wCB q u v *
              (∑ m₁₁' ∈ Finset.univ.erase m₁₁, ∑ l₁' : Fin L₁,
                ∑ y₁ : Fin n → Y₁, (∏ i, W₁ (encCB q u v m₁ m₂ i) (y₁ i)) *
                  (if IsTyp₁ (q m₀) (u (m₀, m₁₁', l₁')) y₁ then (1 : ℝ) else 0)))) +
          ((∑ q, ∑ u, ∑ v, wCB q u v *
              (∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₂₂' : Fin M₂₂, ∑ l₂' : Fin L₂,
                ∑ y₂ : Fin n → Y₂, (∏ i, W₂ (encCB q u v m₁ m₂ i) (y₂ i)) *
                  (if IsTyp₂ (q m₀') (v (m₀', m₂₂', l₂')) y₂ then (1 : ℝ) else 0))) +
           (∑ q, ∑ u, ∑ v, wCB q u v *
              (∑ m₂₂' ∈ Finset.univ.erase m₂₂, ∑ l₂' : Fin L₂,
                ∑ y₂ : Fin n → Y₂, (∏ i, W₂ (encCB q u v m₁ m₂ i) (y₂ i)) *
                  (if IsTyp₂ (q m₀) (v (m₀, m₂₂', l₂')) y₂ then (1 : ℝ) else 0)))) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ total_bd := by dsimp only [total_bd]; linarith [hE_cov, hE_md1, hE_md2, hE_fa1_w, hE_fa1_s, hE_fa2_w, hE_fa2_s]
  -- Average over all message pairs (m₁, m₂) and apply first-moment existence
  let CB := (Fin M₀ → Fin n → Q) × ((Fin M₀ × Fin M₁₁ × Fin L₁) → Fin n → U) ×
    ((Fin M₀ × Fin M₂₂ × Fin L₂) → Fin n → V)
  let w : CB → ℝ := fun cb =>
    (∏ j, μQ (cb.1 j)) * (∏ idx, μU (cb.1 idx.1) (cb.2.1 idx)) * (∏ idx, μV (cb.1 idx.1) (cb.2.2 idx))
  let avgErr : CB → ℝ := fun cb =>
    ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
      ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
        (if dec₁CB cb.1 cb.2.1 (fun i => (y i).1) ≠ m₁ ∨ dec₂CB cb.1 cb.2.2 (fun i => (y i).2) ≠ m₂
         then ∏ i : Fin n, W (encCB cb.1 cb.2.1 cb.2.2 m₁ m₂ i) (y i) else 0)
  have hw0 : ∀ cb : CB, 0 ≤ w cb := fun cb =>
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => hμQ0 _)
      (Finset.prod_nonneg fun _ _ => hμU0 _ _))
      (Finset.prod_nonneg fun _ _ => hμV0 _ _)
  have hw1 : ∑ cb : CB, w cb = 1 := by
    dsimp only [w]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have h1 : ∀ (q : Fin M₀ → Fin n → Q) (u : (Fin M₀ × Fin M₁₁ × Fin L₁) → Fin n → U),
        ∑ v : (Fin M₀ × Fin M₂₂ × Fin L₂) → Fin n → V,
          (∏ j, μQ (q j)) * (∏ idx, μU (q idx.1) (u idx)) * (∏ idx, μV (q idx.1) (v idx)) =
        (∏ j, μQ (q j)) * (∏ idx, μU (q idx.1) (u idx)) := fun q u => by
      rw [← Finset.mul_sum,
        sum_prod_weight_eq_one (fun idx : Fin M₀ × Fin M₂₂ × Fin L₂ => μV (q idx.1)) (fun _ => hμV1 _), mul_one]
    have h2 : ∀ (q : Fin M₀ → Fin n → Q),
        ∑ u : (Fin M₀ × Fin M₁₁ × Fin L₁) → Fin n → U,
          (∏ j, μQ (q j)) * (∏ idx, μU (q idx.1) (u idx)) = ∏ j, μQ (q j) := fun q => by
      rw [← Finset.mul_sum,
        sum_prod_weight_eq_one (fun idx : Fin M₀ × Fin M₁₁ × Fin L₁ => μU (q idx.1)) (fun _ => hμU1 _), mul_one]
    simp_rw [h1, h2]
    exact sum_prod_weight_eq_one (fun _ : Fin M₀ => μQ) (fun _ => hμQ1)
  have hE_avg : ∑ cb : CB, w cb * avgErr cb ≤ total_bd := by
    have hM12_pos : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hM1_pos hM2_pos)
    have hrew : ∑ cb : CB, w cb * avgErr cb =
        ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
          ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ cb : CB, w cb *
            ∑ y : Fin n → Y₁ × Y₂,
              (if dec₁CB cb.1 cb.2.1 (fun i => (y i).1) ≠ m₁ ∨ dec₂CB cb.1 cb.2.2 (fun i => (y i).2) ≠ m₂
               then ∏ i : Fin n, W (encCB cb.1 cb.2.1 cb.2.2 m₁ m₂ i) (y i) else 0) := by
      dsimp only [avgErr]
      simp_rw [← mul_assoc, mul_comm (w _) ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)), mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
    rw [hrew]
    calc ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
            ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ cb : CB, w cb *
              ∑ y : Fin n → Y₁ × Y₂,
                (if dec₁CB cb.1 cb.2.1 (fun i => (y i).1) ≠ m₁ ∨ dec₂CB cb.1 cb.2.2 (fun i => (y i).2) ≠ m₂
                 then ∏ i : Fin n, W (encCB cb.1 cb.2.1 cb.2.2 m₁ m₂ i) (y i) else 0)
        ≤ ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ _m₁ : Fin M₁, ∑ _m₂ : Fin M₂, total_bd := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => ?_
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          exact hper_msg m₁ m₂
      _ = total_bd := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
          field_simp [hM12_pos.ne']
  obtain ⟨cb, hcb⟩ := exists_le_of_weighted_sum_le hw0 hw1 hE_avg
  refine ⟨encCB cb.1 cb.2.1 cb.2.2, dec₁CB cb.1 cb.2.1, dec₂CB cb.1 cb.2.2, ?_⟩
  simpa only [avgErr, total_bd, fa1_w_term, fa1_s_term, fa2_w_term, fa2_s_term, M₀, mul_assoc] using hcb

lemma abs_push_sub_le {α β : Type*} [Fintype α] (f : α → β) (p q : α → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a, |p a - q a| ≤ M) (b : β) :
    |push f p b - push f q b| ≤ (Fintype.card α : ℝ) * M := by
  classical
  unfold push
  rw [← Finset.sum_sub_distrib]
  calc |∑ a : α, ((if f a = b then p a else 0) - (if f a = b then q a else 0))|
      ≤ ∑ a : α, |(if f a = b then p a else 0) - (if f a = b then q a else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : α, M := Finset.sum_le_sum fun a _ => by
        split_ifs
        · exact h a
        · simpa using hM
    _ = (Fintype.card α : ℝ) * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma nat_ceil_two_pow_pos {R : ℝ} (n : ℕ) : 0 < Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)

lemma nat_ceil_two_pow_le {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) := by
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR)
  have hlt : (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  linarith

lemma le_nat_ceil_two_pow (R : ℝ) (n : ℕ) :
    (2 : ℝ) ^ ((n : ℝ) * R) ≤ (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) :=
  Nat.le_ceil _

lemma nat_ceil_two_pow_zero (n : ℕ) : Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))) = 1 := by
  simp

set_option maxHeartbeats 600000 in
lemma marton_achievable_of_strict {Q U V X Y₁ Y₂ : Type*}
    [Fintype Q] [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq Q] [DecidableEq U] [DecidableEq V] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    (W : X → Y₁ × Y₂ → ℝ) (hW : IsBC W)
    (P : Q × U × V × X → ℝ) (hP : IsPMF P)
    (R₁₀ R₁₁ R₂₀ R₂₂ R₁' R₂' : ℝ)
    (hR10 : 0 ≤ R₁₀) (hR11 : 0 ≤ R₁₁) (hR20 : 0 ≤ R₂₀) (hR22 : 0 ≤ R₂₂)
    (hR1' : 0 ≤ R₁') (hR2' : 0 ≤ R₂')
    (hcov : (Subsingleton U ∨ Subsingleton V) ∨
      cmi (push (fun t : Q × U × V × X => (t.2.1, t.2.2.1, t.1)) P) < R₁' + R₂')
    (hA1 : (R₁₀ = 0 ∧ R₂₀ = 0) ∨
      R₁₀ + R₂₀ + R₁₁ + R₁' <
        mi (push (fun z : (Q × U × V × X) × (Y₁ × Y₂) => ((z.1.1, z.1.2.1), z.2.1))
          (fun z => P z.1 * W z.1.2.2.2 z.2)))
    (hB1 : R₁₁ = 0 ∨
      R₁₁ + R₁' <
        cmi (push (fun z : (Q × U × V × X) × (Y₁ × Y₂) => (z.1.2.1, z.2.1, z.1.1))
          (fun z => P z.1 * W z.1.2.2.2 z.2)))
    (hA2 : (R₁₀ = 0 ∧ R₂₀ = 0) ∨
      R₁₀ + R₂₀ + R₂₂ + R₂' <
        mi (push (fun z : (Q × U × V × X) × (Y₁ × Y₂) => ((z.1.1, z.1.2.2.1), z.2.2))
          (fun z => P z.1 * W z.1.2.2.2 z.2)))
    (hB2 : R₂₂ = 0 ∨
      R₂₂ + R₂' <
        cmi (push (fun z : (Q × U × V × X) × (Y₁ × Y₂) => (z.1.2.2.1, z.2.2, z.1.1))
          (fun z => P z.1 * W z.1.2.2.2 z.2))) :
    IsBCAchievable W (R₁₀ + R₁₁) (R₂₀ + R₂₂) := by
  -- Deduce Nonempty instances from IsPMF P and IsBC W
  have hne_P : ∃ t : Q × U × V × X, 0 < P t := by
    by_contra h; push Not at h
    have : ∑ t, P t = 0 := Finset.sum_eq_zero fun t _ => le_antisymm (h t) (hP.1 t)
    linarith [hP.2]
  obtain ⟨⟨q₀_ne, u₀_ne, v₀_ne, x₀_ne⟩, _⟩ := hne_P
  have : Nonempty Q := ⟨q₀_ne⟩
  have : Nonempty U := ⟨u₀_ne⟩
  have : Nonempty V := ⟨v₀_ne⟩
  have : Nonempty X := ⟨x₀_ne⟩
  have hne_Y : ∃ y : Y₁ × Y₂, 0 < W x₀_ne y := by
    by_contra h; push Not at h
    have : ∑ y, W x₀_ne y = 0 := Finset.sum_eq_zero fun y _ => le_antisymm (h y) (hW.1 x₀_ne y)
    linarith [hW.2 x₀_ne]
  obtain ⟨⟨y₁_ne, y₂_ne⟩, _⟩ := hne_Y
  have : Nonempty Y₁ := ⟨y₁_ne⟩
  have : Nonempty Y₂ := ⟨y₂_ne⟩
  -- Define true marginals and information quantities
  let W₁ : X → Y₁ → ℝ := fun x y₁ => ∑ y₂ : Y₂, W x (y₁, y₂)
  let W₂ : X → Y₂ → ℝ := fun x y₂ => ∑ y₁ : Y₁, W x (y₁, y₂)
  have hW₁_01 : ∀ x y₁, 0 ≤ W₁ x y₁ ∧ W₁ x y₁ ≤ 1 := fun x y₁ =>
    ⟨Finset.sum_nonneg fun y₂ _ => hW.1 x (y₁, y₂), by
      calc W₁ x y₁ ≤ ∑ y₁' : Y₁, W₁ x y₁' :=
            Finset.single_le_sum (f := fun y₁' => W₁ x y₁')
              (fun _ _ => Finset.sum_nonneg fun _ _ => hW.1 _ _) (Finset.mem_univ y₁)
        _ = ∑ y : Y₁ × Y₂, W x y := (Fintype.sum_prod_type' _).symm
        _ = 1 := hW.2 x⟩
  have hW₂_01 : ∀ x y₂, 0 ≤ W₂ x y₂ ∧ W₂ x y₂ ≤ 1 := fun x y₂ =>
    ⟨Finset.sum_nonneg fun y₁ _ => hW.1 x (y₁, y₂), by
      calc W₂ x y₂ ≤ ∑ y₂' : Y₂, W₂ x y₂' :=
            Finset.single_le_sum (f := fun y₂' => W₂ x y₂')
              (fun _ _ => Finset.sum_nonneg fun _ _ => hW.1 _ _) (Finset.mem_univ y₂)
        _ = ∑ y : Y₁ × Y₂, W x y := by dsimp only [W₂]; rw [Finset.sum_comm, ← Fintype.sum_prod_type']
        _ = 1 := hW.2 x⟩
  let joint : (Q × U × V × X) × (Y₁ × Y₂) → ℝ := fun z => P z.1 * W z.1.2.2.2 z.2
  let P_QUV : Q × U × V → ℝ := push (fun t : Q × U × V × X => (t.1, t.2.1, t.2.2.1)) P
  let P_QUX : Q × U × X → ℝ := push (fun t : Q × U × V × X => (t.1, t.2.1, t.2.2.2)) P
  let P_QVX : Q × V × X → ℝ := push (fun t : Q × U × V × X => (t.1, t.2.2.1, t.2.2.2)) P
  let J₁_true : Q × U × Y₁ → ℝ := fun t => ∑ x : X, P_QUX (t.1, t.2.1, x) * W₁ x t.2.2
  let J₂_true : Q × V × Y₂ → ℝ := fun t => ∑ x : X, P_QVX (t.1, t.2.1, x) * W₂ x t.2.2
  have hJ₁_push : J₁_true = push (fun z : (Q × U × V × X) × (Y₁ × Y₂) => (z.1.1, z.1.2.1, z.2.1)) joint := by
    ext ⟨q, u, y₁⟩
    classical
    dsimp only [J₁_true, P_QUX, W₁, push, joint]
    rw [Fintype.sum_prod_type]
    dsimp only
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hL : ∑ x : X, (if (t.1, t.2.1, t.2.2.2) = (q, u, x) then P t else 0) * ∑ y₂ : Y₂, W x (y₁, y₂) =
        if t.1 = q ∧ t.2.1 = u then P t * ∑ y₂ : Y₂, W t.2.2.2 (y₁, y₂) else 0 := by
      have h2 : ∀ x : X, (if (t.1, t.2.1, t.2.2.2) = (q, u, x) then P t else 0) * ∑ y₂ : Y₂, W x (y₁, y₂) =
          if t.2.2.2 = x then (if t.1 = q ∧ t.2.1 = u then P t * ∑ y₂ : Y₂, W t.2.2.2 (y₁, y₂) else 0) else 0 := by
        intro x
        by_cases hx : t.2.2.2 = x
        · subst hx; by_cases hqu : t.1 = q ∧ t.2.1 = u <;> simp [hqu, Prod.mk.injEq]
        · have hne : (t.1, t.2.1, t.2.2.2) ≠ (q, u, x) := fun h => hx (congrArg (fun p => p.2.2) h)
          simp [hx, hne]
      rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    have hR : ∑ y : Y₁ × Y₂, (if (t.1, t.2.1, y.1) = (q, u, y₁) then P t * W t.2.2.2 y else 0) =
        if t.1 = q ∧ t.2.1 = u then P t * ∑ y₂ : Y₂, W t.2.2.2 (y₁, y₂) else 0 := by
      rw [Fintype.sum_prod_type]
      dsimp only
      by_cases hqu : t.1 = q ∧ t.2.1 = u
      · rw [if_pos hqu]
        have : ∀ y₁' : Y₁, ∑ y₂ : Y₂, (if (t.1, t.2.1, y₁') = (q, u, y₁) then P t * W t.2.2.2 (y₁', y₂) else 0) =
            if y₁' = y₁ then P t * ∑ y₂ : Y₂, W t.2.2.2 (y₁, y₂) else 0 := by
          intro y₁'
          by_cases hy : y₁' = y₁
          · subst hy; simp [hqu, Finset.mul_sum]
          · simp [hy]
        rw [Finset.sum_congr rfl fun y₁' _ => this y₁', Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      · rw [if_neg hqu]
        refine Finset.sum_eq_zero fun y₁' _ => Finset.sum_eq_zero fun y₂ _ => ?_
        have hne : (t.1, t.2.1, y₁') ≠ (q, u, y₁) := fun h =>
          hqu ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩
        rw [if_neg hne]
    convert hL.trans hR.symm
  have hJ₂_push : J₂_true = push (fun z : (Q × U × V × X) × (Y₁ × Y₂) => (z.1.1, z.1.2.2.1, z.2.2)) joint := by
    ext ⟨q, v, y₂⟩
    classical
    dsimp only [J₂_true, P_QVX, W₂, push, joint]
    rw [Fintype.sum_prod_type]
    dsimp only
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hL : ∑ x : X, (if (t.1, t.2.2.1, t.2.2.2) = (q, v, x) then P t else 0) * ∑ y₁ : Y₁, W x (y₁, y₂) =
        if t.1 = q ∧ t.2.2.1 = v then P t * ∑ y₁ : Y₁, W t.2.2.2 (y₁, y₂) else 0 := by
      have h2 : ∀ x : X, (if (t.1, t.2.2.1, t.2.2.2) = (q, v, x) then P t else 0) * ∑ y₁ : Y₁, W x (y₁, y₂) =
          if t.2.2.2 = x then (if t.1 = q ∧ t.2.2.1 = v then P t * ∑ y₁ : Y₁, W t.2.2.2 (y₁, y₂) else 0) else 0 := by
        intro x
        by_cases hx : t.2.2.2 = x
        · subst hx
          by_cases hqv : t.1 = q ∧ t.2.2.1 = v
          · simp [hqv]
          · have hne : (t.1, t.2.2.1, t.2.2.2) ≠ (q, v, t.2.2.2) := fun h =>
              hqv ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩
            simp [hqv, hne]
        · have hne : (t.1, t.2.2.1, t.2.2.2) ≠ (q, v, x) := fun h => hx (congrArg (fun p => p.2.2) h)
          simp [hx, hne]
      rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    have hR : ∑ y : Y₁ × Y₂, (if (t.1, t.2.2.1, y.2) = (q, v, y₂) then P t * W t.2.2.2 y else 0) =
        if t.1 = q ∧ t.2.2.1 = v then P t * ∑ y₁ : Y₁, W t.2.2.2 (y₁, y₂) else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      dsimp only
      by_cases hqv : t.1 = q ∧ t.2.2.1 = v
      · rw [if_pos hqv]
        have : ∀ y₂' : Y₂, ∑ y₁ : Y₁, (if (t.1, t.2.2.1, y₂') = (q, v, y₂) then P t * W t.2.2.2 (y₁, y₂') else 0) =
            if y₂' = y₂ then P t * ∑ y₁ : Y₁, W t.2.2.2 (y₁, y₂) else 0 := by
          intro y₂'
          by_cases hy : y₂' = y₂
          · subst hy; simp [hqv, Finset.mul_sum]
          · simp [hy]
        rw [Finset.sum_congr rfl fun y₂' _ => this y₂', Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      · rw [if_neg hqv]
        refine Finset.sum_eq_zero fun y₂' _ => Finset.sum_eq_zero fun y₁ _ => ?_
        have hne : (t.1, t.2.2.1, y₂') ≠ (q, v, y₂) := fun h =>
          hqv ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩
        rw [if_neg hne]
    convert hL.trans hR.symm
  -- Express information quantities via P_QUV, J₁_true, J₂_true
  let IUV_Q := cmi (push (fun t : Q × U × V => (t.2.1, t.2.2, t.1)) P_QUV)
  let IQU_Y1 := mi (push (fun t : Q × U × Y₁ => ((t.1, t.2.1), t.2.2)) J₁_true)
  let IU_Y1_Q := cmi (push (fun t : Q × U × Y₁ => (t.2.1, t.2.2, t.1)) J₁_true)
  let IQV_Y2 := mi (push (fun t : Q × V × Y₂ => ((t.1, t.2.1), t.2.2)) J₂_true)
  let IV_Y2_Q := cmi (push (fun t : Q × V × Y₂ => (t.2.1, t.2.2, t.1)) J₂_true)
  have hIUV_eq : IUV_Q = cmi (push (fun t : Q × U × V × X => (t.2.1, t.2.2.1, t.1)) P) := by
    dsimp only [IUV_Q, P_QUV]; rw [push_comp]; rfl
  have hIQU_eq : IQU_Y1 = mi (push (fun z : (Q × U × V × X) × (Y₁ × Y₂) => ((z.1.1, z.1.2.1), z.2.1)) joint) := by
    dsimp only [IQU_Y1]; rw [hJ₁_push, push_comp]; rfl
  have hIU_eq : IU_Y1_Q = cmi (push (fun z : (Q × U × V × X) × (Y₁ × Y₂) => (z.1.2.1, z.2.1, z.1.1)) joint) := by
    dsimp only [IU_Y1_Q]; rw [hJ₁_push, push_comp]; rfl
  have hIQV_eq : IQV_Y2 = mi (push (fun z : (Q × U × V × X) × (Y₁ × Y₂) => ((z.1.1, z.1.2.2.1), z.2.2)) joint) := by
    dsimp only [IQV_Y2]; rw [hJ₂_push, push_comp]; rfl
  have hIV_eq : IV_Y2_Q = cmi (push (fun z : (Q × U × V × X) × (Y₁ × Y₂) => (z.1.2.2.1, z.2.2, z.1.1)) joint) := by
    dsimp only [IV_Y2_Q]; rw [hJ₂_push, push_comp]; rfl
  rw [← hIUV_eq] at hcov
  rw [← hIQU_eq] at hA1
  rw [← hIU_eq] at hB1
  rw [← hIQV_eq] at hA2
  rw [← hIV_eq] at hB2
  -- Choose positive gap η and continuity radius δ
  let g_cov : ℝ := if IUV_Q < R₁' + R₂' then R₁' + R₂' - IUV_Q else 1
  let g_A1 : ℝ := if R₁₀ + R₂₀ + R₁₁ + R₁' < IQU_Y1 then IQU_Y1 - (R₁₀ + R₂₀ + R₁₁ + R₁') else 1
  let g_B1 : ℝ := if R₁₁ + R₁' < IU_Y1_Q then IU_Y1_Q - (R₁₁ + R₁') else 1
  let g_A2 : ℝ := if R₁₀ + R₂₀ + R₂₂ + R₂' < IQV_Y2 then IQV_Y2 - (R₁₀ + R₂₀ + R₂₂ + R₂') else 1
  let g_B2 : ℝ := if R₂₂ + R₂' < IV_Y2_Q then IV_Y2_Q - (R₂₂ + R₂') else 1
  have hg_pos : 0 < g_cov ∧ 0 < g_A1 ∧ 0 < g_B1 ∧ 0 < g_A2 ∧ 0 < g_B2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [g_cov, g_A1, g_B1, g_A2, g_B2] <;> split_ifs <;> linarith
  let η : ℝ := min g_cov (min g_A1 (min g_B1 (min g_A2 g_B2))) / 2
  have hη_pos : 0 < η := by
    dsimp only [η]
    have : 0 < min g_cov (min g_A1 (min g_B1 (min g_A2 g_B2))) :=
      lt_min hg_pos.1 (lt_min hg_pos.2.1 (lt_min hg_pos.2.2.1 (lt_min hg_pos.2.2.2.1 hg_pos.2.2.2.2)))
    linarith
  have hc_cov : Continuous (fun R : Q × U × V → ℝ => cmi (push (fun t => (t.2.1, t.2.2, t.1)) R)) :=
    continuous_cmi.comp (continuous_push _)
  have hc_A1 : Continuous (fun R : Q × U × Y₁ → ℝ => mi (push (fun t => ((t.1, t.2.1), t.2.2)) R)) :=
    continuous_mi.comp (continuous_push _)
  have hc_B1 : Continuous (fun R : Q × U × Y₁ → ℝ => cmi (push (fun t => (t.2.1, t.2.2, t.1)) R)) :=
    continuous_cmi.comp (continuous_push _)
  have hc_A2 : Continuous (fun R : Q × V × Y₂ → ℝ => mi (push (fun t => ((t.1, t.2.1), t.2.2)) R)) :=
    continuous_mi.comp (continuous_push _)
  have hc_B2 : Continuous (fun R : Q × V × Y₂ → ℝ => cmi (push (fun t => (t.2.1, t.2.2, t.1)) R)) :=
    continuous_cmi.comp (continuous_push _)
  obtain ⟨δ_cov, hδ_cov_pos, hδ_cov⟩ := Metric.continuousAt_iff.mp (hc_cov.continuousAt (x := P_QUV)) η hη_pos
  obtain ⟨δ_A1, hδ_A1_pos, hδ_A1⟩ := Metric.continuousAt_iff.mp (hc_A1.continuousAt (x := J₁_true)) η hη_pos
  obtain ⟨δ_B1, hδ_B1_pos, hδ_B1⟩ := Metric.continuousAt_iff.mp (hc_B1.continuousAt (x := J₁_true)) η hη_pos
  obtain ⟨δ_A2, hδ_A2_pos, hδ_A2⟩ := Metric.continuousAt_iff.mp (hc_A2.continuousAt (x := J₂_true)) η hη_pos
  obtain ⟨δ_B2, hδ_B2_pos, hδ_B2⟩ := Metric.continuousAt_iff.mp (hc_B2.continuousAt (x := J₂_true)) η hη_pos
  let δ : ℝ := min δ_cov (min δ_A1 (min δ_B1 (min δ_A2 δ_B2))) / 4
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have : 0 < min δ_cov (min δ_A1 (min δ_B1 (min δ_A2 δ_B2))) :=
      lt_min hδ_cov_pos (lt_min hδ_A1_pos (lt_min hδ_B1_pos (lt_min hδ_A2_pos hδ_B2_pos)))
    linarith
  have h2δ_lt : 2 * δ < δ_cov ∧ 2 * δ < δ_A1 ∧ 2 * δ < δ_B1 ∧ 2 * δ < δ_A2 ∧ 2 * δ < δ_B2 := by
    have h1 : 4 * δ ≤ δ_cov := by dsimp only [δ]; linarith [min_le_left δ_cov (min δ_A1 (min δ_B1 (min δ_A2 δ_B2)))]
    have hm1 : 4 * δ ≤ min δ_A1 (min δ_B1 (min δ_A2 δ_B2)) := by
      dsimp only [δ]; linarith [min_le_right δ_cov (min δ_A1 (min δ_B1 (min δ_A2 δ_B2)))]
    have h2 : 4 * δ ≤ δ_A1 := hm1.trans (min_le_left _ _)
    have hm2 : 4 * δ ≤ min δ_B1 (min δ_A2 δ_B2) := hm1.trans (min_le_right _ _)
    have h3 : 4 * δ ≤ δ_B1 := hm2.trans (min_le_left _ _)
    have hm3 : 4 * δ ≤ min δ_A2 δ_B2 := hm2.trans (min_le_right _ _)
    have h4 : 4 * δ ≤ δ_A2 := hm3.trans (min_le_left _ _)
    have h5 : 4 * δ ≤ δ_B2 := hm3.trans (min_le_right _ _)
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  -- Prove IsBCAchievable
  refine ⟨add_nonneg hR10 hR11, add_nonneg hR20 hR22, fun ε hε => ?_⟩
  -- Define 7 vanishing upper-bound sequences
  let γ_cov : ℝ := g_cov - η
  let γ_A1 : ℝ := g_A1 - η
  let γ_B1 : ℝ := g_B1 - η
  let γ_A2 : ℝ := g_A2 - η
  let γ_B2 : ℝ := g_B2 - η
  have hγ_pos : 0 < γ_cov ∧ 0 < γ_A1 ∧ 0 < γ_B1 ∧ 0 < γ_A2 ∧ 0 < γ_B2 := by
    have h1 : 2 * η ≤ g_cov := by dsimp only [η]; linarith [min_le_left g_cov (min g_A1 (min g_B1 (min g_A2 g_B2)))]
    have hm1 : 2 * η ≤ min g_A1 (min g_B1 (min g_A2 g_B2)) := by
      dsimp only [η]; linarith [min_le_right g_cov (min g_A1 (min g_B1 (min g_A2 g_B2)))]
    have h2 : 2 * η ≤ g_A1 := hm1.trans (min_le_left _ _)
    have hm2 : 2 * η ≤ min g_B1 (min g_A2 g_B2) := hm1.trans (min_le_right _ _)
    have h3 : 2 * η ≤ g_B1 := hm2.trans (min_le_left _ _)
    have hm3 : 2 * η ≤ min g_A2 g_B2 := hm2.trans (min_le_right _ _)
    have h4 : 2 * η ≤ g_A2 := hm3.trans (min_le_left _ _)
    have h5 : 2 * η ≤ g_B2 := hm3.trans (min_le_right _ _)
    exact ⟨by linarith [hg_pos.1], by linarith [hg_pos.2.1], by linarith [hg_pos.2.2.1],
      by linarith [hg_pos.2.2.2.1], by linarith [hg_pos.2.2.2.2]⟩
  let b_cov : ℕ → ℝ := fun n =>
    1 * (n + 1 : ℝ) ^ (Fintype.card (Q × U × V) + Fintype.card Q) * (2 : ℝ) ^ (-(n : ℝ) * γ_cov)
  let b_md1 : ℕ → ℝ := fun n => (Fintype.card (Q × U × Y₁) : ℝ) / (4 * δ ^ 2) / (n : ℝ)
  let b_md2 : ℕ → ℝ := fun n => (Fintype.card (Q × V × Y₂) : ℝ) / (4 * δ ^ 2) / (n : ℝ)
  let b_A1 : ℕ → ℝ := fun n =>
    16 * (n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card Y₁ + Fintype.card (Q × U)) * (2 : ℝ) ^ (-(n : ℝ) * γ_A1)
  let b_B1 : ℕ → ℝ := fun n =>
    4 * (n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card (Q × Y₁) + Fintype.card (Q × U)) * (2 : ℝ) ^ (-(n : ℝ) * γ_B1)
  let b_A2 : ℕ → ℝ := fun n =>
    16 * (n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card Y₂ + Fintype.card (Q × V)) * (2 : ℝ) ^ (-(n : ℝ) * γ_A2)
  let b_B2 : ℕ → ℝ := fun n =>
    4 * (n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card (Q × Y₂) + Fintype.card (Q × V)) * (2 : ℝ) ^ (-(n : ℝ) * γ_B2)
  have ht_cov : Tendsto b_cov atTop (𝓝 0) := tendsto_poly_mul_two_pow_neg 1 _ hγ_pos.1
  have ht_md1 : Tendsto b_md1 atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have ht_md2 : Tendsto b_md2 atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have ht_A1 : Tendsto b_A1 atTop (𝓝 0) := tendsto_poly_mul_two_pow_neg 16 _ hγ_pos.2.1
  have ht_B1 : Tendsto b_B1 atTop (𝓝 0) := tendsto_poly_mul_two_pow_neg 4 _ hγ_pos.2.2.1
  have ht_A2 : Tendsto b_A2 atTop (𝓝 0) := tendsto_poly_mul_two_pow_neg 16 _ hγ_pos.2.2.2.1
  have ht_B2 : Tendsto b_B2 atTop (𝓝 0) := tendsto_poly_mul_two_pow_neg 4 _ hγ_pos.2.2.2.2
  have ht_sum : Tendsto (fun n => b_cov n + b_md1 n + b_md2 n + (b_A1 n + b_B1 n) + (b_A2 n + b_B2 n)) atTop (𝓝 0) := by
    have h := ((((ht_cov.add ht_md1).add ht_md2).add (ht_A1.add ht_B1)).add (ht_A2.add ht_B2))
    simpa only [add_zero] using h
  obtain ⟨N_err, hN_err⟩ := (Metric.tendsto_atTop.mp ht_sum) ε hε
  let C_app : ℝ := ((Fintype.card X : ℝ) + 1) * (Fintype.card (Q × U × V × X) : ℝ) ^ 2
  obtain ⟨N_app, hN_app⟩ := exists_nat_gt (C_app / δ)
  refine ⟨max 1 (max N_err N_app), fun n hn => ?_⟩
  have hn_pos : 0 < n := by omega
  have hn_err : N_err ≤ n := by omega
  have hn_app : N_app ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hCapp_le : C_app / (n : ℝ) ≤ δ := by
    have h1 : C_app / δ < (n : ℝ) := lt_of_lt_of_le hN_app (Nat.cast_le.mpr hn_app)
    rw [div_le_iff₀ hnR]
    have := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  -- Construct n-type approximating P
  obtain ⟨c, hc_sum, _, hc_app⟩ := exists_approx_type hP hn_pos
  let cQUV : Q × U × V → ℕ := pushCount (fun t : Q × U × V × X => (t.1, t.2.1, t.2.2.1)) c
  let cQUX : Q × U × X → ℕ := pushCount (fun t : Q × U × V × X => (t.1, t.2.1, t.2.2.2)) c
  let cQVX : Q × V × X → ℕ := pushCount (fun t : Q × U × V × X => (t.1, t.2.2.1, t.2.2.2)) c
  have hQUV_app : ∀ t, |typePMF n cQUV t - P_QUV t| ≤ δ := by
    intro t
    have h1 : typePMF n cQUV = push (fun z : Q × U × V × X => (z.1, z.2.1, z.2.2.1)) (typePMF n c) :=
      (push_typePMF _ n c).symm
    rw [h1]
    have h2 := abs_push_sub_le (fun z : Q × U × V × X => (z.1, z.2.1, z.2.2.1)) (typePMF n c) P
      (by positivity) (fun z => hc_app z) t
    have h3 : (Fintype.card (Q × U × V × X) : ℝ) * ((Fintype.card (Q × U × V × X) : ℝ) / (n : ℝ)) ≤ C_app / (n : ℝ) := by
      dsimp only [C_app]
      rw [← mul_div_assoc, ← sq]
      refine div_le_div_of_nonneg_right ?_ hnR.le
      nlinarith [sq_nonneg (Fintype.card (Q × U × V × X) : ℝ), Nat.cast_nonneg (α := ℝ) (Fintype.card X)]
    linarith
  have hJ1_app : ∀ t : Q × U × Y₁,
      |(∑ x : X, typePMF n cQUX (t.1, t.2.1, x) * W₁ x t.2.2) - J₁_true t| ≤ δ := by
    intro ⟨q, u, y₁⟩
    dsimp only [J₁_true]
    rw [← Finset.sum_sub_distrib]
    have h1 : typePMF n cQUX = push (fun z : Q × U × V × X => (z.1, z.2.1, z.2.2.2)) (typePMF n c) :=
      (push_typePMF _ n c).symm
    calc |∑ x : X, (typePMF n cQUX (q, u, x) * W₁ x y₁ - P_QUX (q, u, x) * W₁ x y₁)|
        ≤ ∑ x : X, |typePMF n cQUX (q, u, x) * W₁ x y₁ - P_QUX (q, u, x) * W₁ x y₁| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : X, (Fintype.card (Q × U × V × X) : ℝ) * ((Fintype.card (Q × U × V × X) : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← sub_mul, abs_mul, abs_of_nonneg (hW₁_01 x y₁).1]
          calc |typePMF n cQUX (q, u, x) - P_QUX (q, u, x)| * W₁ x y₁
              ≤ |typePMF n cQUX (q, u, x) - P_QUX (q, u, x)| * 1 :=
                mul_le_mul_of_nonneg_left (hW₁_01 x y₁).2 (abs_nonneg _)
            _ = |push (fun z : Q × U × V × X => (z.1, z.2.1, z.2.2.2)) (typePMF n c) (q, u, x) - P_QUX (q, u, x)| := by
                rw [mul_one, h1]
            _ ≤ _ := abs_push_sub_le _ (typePMF n c) P (by positivity) (fun z => hc_app z) (q, u, x)
      _ = (Fintype.card X : ℝ) * ((Fintype.card (Q × U × V × X) : ℝ) ^ 2 / (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, ← sq]
      _ ≤ C_app / (n : ℝ) := by
          dsimp only [C_app]; rw [← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ hnR.le
          nlinarith [sq_nonneg (Fintype.card (Q × U × V × X) : ℝ)]
      _ ≤ δ := hCapp_le
  have hJ2_app : ∀ t : Q × V × Y₂,
      |(∑ x : X, typePMF n cQVX (t.1, t.2.1, x) * W₂ x t.2.2) - J₂_true t| ≤ δ := by
    intro ⟨q, v, y₂⟩
    dsimp only [J₂_true]
    rw [← Finset.sum_sub_distrib]
    have h1 : typePMF n cQVX = push (fun z : Q × U × V × X => (z.1, z.2.2.1, z.2.2.2)) (typePMF n c) :=
      (push_typePMF _ n c).symm
    calc |∑ x : X, (typePMF n cQVX (q, v, x) * W₂ x y₂ - P_QVX (q, v, x) * W₂ x y₂)|
        ≤ ∑ x : X, |typePMF n cQVX (q, v, x) * W₂ x y₂ - P_QVX (q, v, x) * W₂ x y₂| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : X, (Fintype.card (Q × U × V × X) : ℝ) * ((Fintype.card (Q × U × V × X) : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← sub_mul, abs_mul, abs_of_nonneg (hW₂_01 x y₂).1]
          calc |typePMF n cQVX (q, v, x) - P_QVX (q, v, x)| * W₂ x y₂
              ≤ |typePMF n cQVX (q, v, x) - P_QVX (q, v, x)| * 1 :=
                mul_le_mul_of_nonneg_left (hW₂_01 x y₂).2 (abs_nonneg _)
            _ = |push (fun z : Q × U × V × X => (z.1, z.2.2.1, z.2.2.2)) (typePMF n c) (q, v, x) - P_QVX (q, v, x)| := by
                rw [mul_one, h1]
            _ ≤ _ := abs_push_sub_le _ (typePMF n c) P (by positivity) (fun z => hc_app z) (q, v, x)
      _ = (Fintype.card X : ℝ) * ((Fintype.card (Q × U × V × X) : ℝ) ^ 2 / (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, ← sq]
      _ ≤ C_app / (n : ℝ) := by
          dsimp only [C_app]; rw [← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ hnR.le
          nlinarith [sq_nonneg (Fintype.card (Q × U × V × X) : ℝ)]
      _ ≤ δ := hCapp_le
  -- Continuity consequences for this n
  have hC_hi : cmi (push (fun t : Q × U × V => (t.2.1, t.2.2, t.1)) (typePMF n cQUV)) ≤ IUV_Q + η := by
    have hdist : dist (typePMF n cQUV) P_QUV < δ_cov := by
      rw [dist_pi_lt_iff hδ_cov_pos]
      intro t; rw [Real.dist_eq]; linarith [hQUV_app t, h2δ_lt.1]
    have hlt := hδ_cov hdist
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).2]
  have hI₁_n : ∀ R : Q × U × Y₁ → ℝ, IsPMF R →
      (∀ t, |R t - ∑ x : X, typePMF n cQUX (t.1, t.2.1, x) * W₁ x t.2.2| ≤ δ) →
      IQU_Y1 - η ≤ mi (push (fun t => ((t.1, t.2.1), t.2.2)) R) := by
    intro R _ hR
    have hdist : dist R J₁_true < δ_A1 := by
      rw [dist_pi_lt_iff hδ_A1_pos]
      intro t; rw [Real.dist_eq]
      have htri := abs_sub_le (R t) (∑ x : X, typePMF n cQUX (t.1, t.2.1, x) * W₁ x t.2.2) (J₁_true t)
      linarith [hR t, hJ1_app t, h2δ_lt.2.1]
    have hlt := hδ_A1 hdist
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1]
  have hB₁_n : ∀ R : Q × U × Y₁ → ℝ, IsPMF R →
      (∀ t, |R t - ∑ x : X, typePMF n cQUX (t.1, t.2.1, x) * W₁ x t.2.2| ≤ δ) →
      IU_Y1_Q - η ≤ cmi (push (fun t => (t.2.1, t.2.2, t.1)) R) := by
    intro R _ hR
    have hdist : dist R J₁_true < δ_B1 := by
      rw [dist_pi_lt_iff hδ_B1_pos]
      intro t; rw [Real.dist_eq]
      have htri := abs_sub_le (R t) (∑ x : X, typePMF n cQUX (t.1, t.2.1, x) * W₁ x t.2.2) (J₁_true t)
      linarith [hR t, hJ1_app t, h2δ_lt.2.2.1]
    have hlt := hδ_B1 hdist
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1]
  have hI₂_n : ∀ R : Q × V × Y₂ → ℝ, IsPMF R →
      (∀ t, |R t - ∑ x : X, typePMF n cQVX (t.1, t.2.1, x) * W₂ x t.2.2| ≤ δ) →
      IQV_Y2 - η ≤ mi (push (fun t => ((t.1, t.2.1), t.2.2)) R) := by
    intro R _ hR
    have hdist : dist R J₂_true < δ_A2 := by
      rw [dist_pi_lt_iff hδ_A2_pos]
      intro t; rw [Real.dist_eq]
      have htri := abs_sub_le (R t) (∑ x : X, typePMF n cQVX (t.1, t.2.1, x) * W₂ x t.2.2) (J₂_true t)
      linarith [hR t, hJ2_app t, h2δ_lt.2.2.2.1]
    have hlt := hδ_A2 hdist
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1]
  have hB₂_n : ∀ R : Q × V × Y₂ → ℝ, IsPMF R →
      (∀ t, |R t - ∑ x : X, typePMF n cQVX (t.1, t.2.1, x) * W₂ x t.2.2| ≤ δ) →
      IV_Y2_Q - η ≤ cmi (push (fun t => (t.2.1, t.2.2, t.1)) R) := by
    intro R _ hR
    have hdist : dist R J₂_true < δ_B2 := by
      rw [dist_pi_lt_iff hδ_B2_pos]
      intro t; rw [Real.dist_eq]
      have htri := abs_sub_le (R t) (∑ x : X, typePMF n cQVX (t.1, t.2.1, x) * W₂ x t.2.2) (J₂_true t)
      linarith [hR t, hJ2_app t, h2δ_lt.2.2.2.2]
    have hlt := hδ_B2 hdist
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1]
  -- Message and bin sizes
  let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₁₀ + R₁₁))))
  let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₂₀ + R₂₂))))
  let M₁₀ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₁₀))
  let M₁₁ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₁₁))
  let M₂₀ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₂₀))
  let M₂₂ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₂₂))
  let L₁ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₁'))
  let L₂ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₂'))
  have hM10_pos : 0 < M₁₀ := nat_ceil_two_pow_pos n
  have hM11_pos : 0 < M₁₁ := nat_ceil_two_pow_pos n
  have hM20_pos : 0 < M₂₀ := nat_ceil_two_pow_pos n
  have hM22_pos : 0 < M₂₂ := nat_ceil_two_pow_pos n
  have hL1_pos : 0 < L₁ := nat_ceil_two_pow_pos n
  have hL2_pos : 0 < L₂ := nat_ceil_two_pow_pos n
  have hM1_le : M₁ ≤ M₁₀ * M₁₁ := by
    refine max_le (Nat.mul_pos hM10_pos hM11_pos) ?_
    have hR : ((Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₁₀ + R₁₁))) : ℕ) : ℝ) ≤ ((M₁₀ * M₁₁ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      calc ((Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₁₀ + R₁₁))) : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ ((n : ℝ) * (R₁₀ + R₁₁)) := Nat.floor_le (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ ((n : ℝ) * R₁₀) * (2 : ℝ) ^ ((n : ℝ) * R₁₁) := by
            rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (M₁₀ : ℝ) * (M₁₁ : ℝ) :=
            mul_le_mul (le_nat_ceil_two_pow R₁₀ n) (le_nat_ceil_two_pow R₁₁ n)
              (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
    exact_mod_cast hR
  have hM2_le : M₂ ≤ M₂₀ * M₂₂ := by
    refine max_le (Nat.mul_pos hM20_pos hM22_pos) ?_
    have hR : ((Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₂₀ + R₂₂))) : ℕ) : ℝ) ≤ ((M₂₀ * M₂₂ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      calc ((Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₂₀ + R₂₂))) : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ ((n : ℝ) * (R₂₀ + R₂₂)) := Nat.floor_le (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ ((n : ℝ) * R₂₀) * (2 : ℝ) ^ ((n : ℝ) * R₂₂) := by
            rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (M₂₀ : ℝ) * (M₂₂ : ℝ) :=
            mul_le_mul (le_nat_ceil_two_pow R₂₀ n) (le_nat_ceil_two_pow R₂₂ n)
              (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
    exact_mod_cast hR
  -- Pick cov_bd and invoke marton_random_code_bound
  have hcov_exists : ∃ cov_bd : ℝ, cov_bd ≤ b_cov n ∧
      (((Subsingleton U ∨ Subsingleton V) ∧ cov_bd = 0) ∨
       (cmi (push (fun t : Q × U × V => (t.2.1, t.2.2, t.1)) (typePMF n cQUV)) ≤ IUV_Q + η ∧
        cov_bd = ((n + 1 : ℝ) ^ (Fintype.card (Q × U × V) + Fintype.card Q)) *
          (2 : ℝ) ^ ((n : ℝ) * (IUV_Q + η)) / ((L₁ : ℝ) * (L₂ : ℝ)))) := by
    rcases hcov with hsub | hlt
    · refine ⟨0, by dsimp [b_cov]; positivity, Or.inl ⟨hsub, rfl⟩⟩
    · refine ⟨_, ?_, Or.inr ⟨hC_hi, rfl⟩⟩
      have hL12_ge : (2 : ℝ) ^ ((n : ℝ) * (R₁' + R₂')) ≤ (L₁ : ℝ) * (L₂ : ℝ) := by
        rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul (le_nat_ceil_two_pow R₁' n) (le_nat_ceil_two_pow R₂' n)
          (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
      have hg_eq : γ_cov = (R₁' + R₂') - (IUV_Q + η) := by
        dsimp only [γ_cov, g_cov]; rw [if_pos hlt]; ring
      dsimp only [b_cov]
      rw [one_mul, hg_eq]
      calc ((n + 1 : ℝ) ^ (Fintype.card (Q × U × V) + Fintype.card Q)) * (2 : ℝ) ^ ((n : ℝ) * (IUV_Q + η)) /
              ((L₁ : ℝ) * (L₂ : ℝ))
          ≤ ((n + 1 : ℝ) ^ (Fintype.card (Q × U × V) + Fintype.card Q)) * (2 : ℝ) ^ ((n : ℝ) * (IUV_Q + η)) /
              (2 : ℝ) ^ ((n : ℝ) * (R₁' + R₂')) :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by norm_num) _) hL12_ge
        _ = (n + 1 : ℝ) ^ (Fintype.card (Q × U × V) + Fintype.card Q) *
              (2 : ℝ) ^ (-(n : ℝ) * (R₁' + R₂' - (IUV_Q + η))) := by
            rw [mul_div_assoc, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
            congr 2; ring
  obtain ⟨cov_bd, hcov_le, hcov_arg⟩ := hcov_exists
  obtain ⟨enc, dec₁, dec₂, hcode⟩ := marton_random_code_bound W hW hn_pos c hc_sum hδ_pos
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _))
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _))
    hM10_pos hM11_pos hM20_pos hM22_pos hL1_pos hL2_pos hM1_le hM2_le
    (IQU_Y1 - η) (IU_Y1_Q - η) (IQV_Y2 - η) (IV_Y2_Q - η) (IUV_Q + η) cov_bd
    hcov_arg hI₁_n hB₁_n hI₂_n hB₂_n
  -- Compare each of the 7 terms to b_* n
  have hmd1_eq : (Fintype.card (Q × U × Y₁) : ℝ) / (4 * (n : ℝ) * δ ^ 2) = b_md1 n := by
    dsimp only [b_md1]; ring
  have hmd2_eq : (Fintype.card (Q × V × Y₂) : ℝ) / (4 * (n : ℝ) * δ ^ 2) = b_md2 n := by
    dsimp only [b_md2]; ring
  have hA1_le : (if M₁₀ * M₂₀ = 1 then (0 : ℝ) else
      ((M₁₀ * M₂₀ : ℕ) : ℝ) * (M₁₁ : ℝ) * (L₁ : ℝ) *
        ((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card Y₁ + Fintype.card (Q × U))) *
        (2 : ℝ) ^ (-(n : ℝ) * (IQU_Y1 - η))) ≤ b_A1 n := by
    rcases hA1 with ⟨h10, h20⟩ | hlt
    · have h1 : M₁₀ * M₂₀ = 1 := by
        dsimp only [M₁₀, M₂₀]; rw [h10, h20, nat_ceil_two_pow_zero]
      rw [if_pos h1]; dsimp [b_A1]; positivity
    · split_ifs
      · dsimp [b_A1]; positivity
      · have hprod : ((M₁₀ * M₂₀ : ℕ) : ℝ) * (M₁₁ : ℝ) * (L₁ : ℝ) ≤
            16 * (2 : ℝ) ^ ((n : ℝ) * (R₁₀ + R₂₀ + R₁₁ + R₁')) := by
          rw [Nat.cast_mul]
          have h1 := nat_ceil_two_pow_le hR10 n
          have h2 := nat_ceil_two_pow_le hR20 n
          have h3 := nat_ceil_two_pow_le hR11 n
          have h4 := nat_ceil_two_pow_le hR1' n
          have h12 : (M₁₀ : ℝ) * (M₂₀ : ℝ) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * R₁₀) * (2 : ℝ) ^ ((n : ℝ) * R₂₀) := by
            have := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity); linarith
          have h34 : (M₁₁ : ℝ) * (L₁ : ℝ) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * R₁₁) * (2 : ℝ) ^ ((n : ℝ) * R₁') := by
            have := mul_le_mul h3 h4 (Nat.cast_nonneg _) (by positivity); linarith
          have h1234 := mul_le_mul h12 h34 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
          have hrp : (2 : ℝ) ^ ((n : ℝ) * (R₁₀ + R₂₀ + R₁₁ + R₁')) =
              (2 : ℝ) ^ ((n : ℝ) * R₁₀) * (2 : ℝ) ^ ((n : ℝ) * R₂₀) *
                (2 : ℝ) ^ ((n : ℝ) * R₁₁) * (2 : ℝ) ^ ((n : ℝ) * R₁') := by
            simp_rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          rw [hrp]; linarith
        have hg_eq : γ_A1 = (IQU_Y1 - η) - (R₁₀ + R₂₀ + R₁₁ + R₁') := by
          dsimp only [γ_A1, g_A1]; rw [if_pos hlt]; ring
        dsimp only [b_A1]
        rw [hg_eq]
        have hrp : (2 : ℝ) ^ ((n : ℝ) * (R₁₀ + R₂₀ + R₁₁ + R₁')) * (2 : ℝ) ^ (-(n : ℝ) * (IQU_Y1 - η)) =
            (2 : ℝ) ^ (-(n : ℝ) * (IQU_Y1 - η - (R₁₀ + R₂₀ + R₁₁ + R₁'))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        have hstep := mul_le_mul_of_nonneg_right hprod
          (by positivity : (0 : ℝ) ≤
            ((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card Y₁ + Fintype.card (Q × U))) *
            (2 : ℝ) ^ (-(n : ℝ) * (IQU_Y1 - η)))
        calc ((M₁₀ * M₂₀ : ℕ) : ℝ) * (M₁₁ : ℝ) * (L₁ : ℝ) *
                ((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card Y₁ + Fintype.card (Q × U))) *
                (2 : ℝ) ^ (-(n : ℝ) * (IQU_Y1 - η))
            = (((M₁₀ * M₂₀ : ℕ) : ℝ) * (M₁₁ : ℝ) * (L₁ : ℝ)) *
                (((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card Y₁ + Fintype.card (Q × U))) *
                (2 : ℝ) ^ (-(n : ℝ) * (IQU_Y1 - η))) := by ring
          _ ≤ (16 * (2 : ℝ) ^ ((n : ℝ) * (R₁₀ + R₂₀ + R₁₁ + R₁'))) *
                (((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card Y₁ + Fintype.card (Q × U))) *
                (2 : ℝ) ^ (-(n : ℝ) * (IQU_Y1 - η))) := hstep
          _ = 16 * (n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card Y₁ + Fintype.card (Q × U)) *
                ((2 : ℝ) ^ ((n : ℝ) * (R₁₀ + R₂₀ + R₁₁ + R₁')) * (2 : ℝ) ^ (-(n : ℝ) * (IQU_Y1 - η))) := by ring
          _ = _ := by rw [hrp]
  have hB1_le : (if M₁₁ = 1 then (0 : ℝ) else
      (M₁₁ : ℝ) * (L₁ : ℝ) *
        ((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card (Q × Y₁) + Fintype.card (Q × U))) *
        (2 : ℝ) ^ (-(n : ℝ) * (IU_Y1_Q - η))) ≤ b_B1 n := by
    rcases hB1 with h11 | hlt
    · have h1 : M₁₁ = 1 := by dsimp only [M₁₁]; rw [h11, nat_ceil_two_pow_zero]
      rw [if_pos h1]; dsimp [b_B1]; positivity
    · split_ifs
      · dsimp [b_B1]; positivity
      · have hprod : (M₁₁ : ℝ) * (L₁ : ℝ) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * (R₁₁ + R₁')) := by
          have h12 := mul_le_mul (nat_ceil_two_pow_le hR11 n) (nat_ceil_two_pow_le hR1' n)
            (Nat.cast_nonneg _) (by positivity)
          rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; linarith
        have hg_eq : γ_B1 = (IU_Y1_Q - η) - (R₁₁ + R₁') := by
          dsimp only [γ_B1, g_B1]; rw [if_pos hlt]; ring
        dsimp only [b_B1]; rw [hg_eq]
        have hrp : (2 : ℝ) ^ ((n : ℝ) * (R₁₁ + R₁')) * (2 : ℝ) ^ (-(n : ℝ) * (IU_Y1_Q - η)) =
            (2 : ℝ) ^ (-(n : ℝ) * (IU_Y1_Q - η - (R₁₁ + R₁'))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        have hstep := mul_le_mul_of_nonneg_right hprod
          (by positivity : (0 : ℝ) ≤
            ((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card (Q × Y₁) + Fintype.card (Q × U))) *
            (2 : ℝ) ^ (-(n : ℝ) * (IU_Y1_Q - η)))
        calc (M₁₁ : ℝ) * (L₁ : ℝ) *
                ((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card (Q × Y₁) + Fintype.card (Q × U))) *
                (2 : ℝ) ^ (-(n : ℝ) * (IU_Y1_Q - η))
            = ((M₁₁ : ℝ) * (L₁ : ℝ)) *
                (((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card (Q × Y₁) + Fintype.card (Q × U))) *
                (2 : ℝ) ^ (-(n : ℝ) * (IU_Y1_Q - η))) := by ring
          _ ≤ (4 * (2 : ℝ) ^ ((n : ℝ) * (R₁₁ + R₁'))) *
                (((n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card (Q × Y₁) + Fintype.card (Q × U))) *
                (2 : ℝ) ^ (-(n : ℝ) * (IU_Y1_Q - η))) := hstep
          _ = 4 * (n + 1 : ℝ) ^ (Fintype.card (Q × U × Y₁) + Fintype.card (Q × Y₁) + Fintype.card (Q × U)) *
                ((2 : ℝ) ^ ((n : ℝ) * (R₁₁ + R₁')) * (2 : ℝ) ^ (-(n : ℝ) * (IU_Y1_Q - η))) := by ring
          _ = _ := by rw [hrp]
  have hA2_le : (if M₁₀ * M₂₀ = 1 then (0 : ℝ) else
      ((M₁₀ * M₂₀ : ℕ) : ℝ) * (M₂₂ : ℝ) * (L₂ : ℝ) *
        ((n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card Y₂ + Fintype.card (Q × V))) *
        (2 : ℝ) ^ (-(n : ℝ) * (IQV_Y2 - η))) ≤ b_A2 n := by
    rcases hA2 with ⟨h10, h20⟩ | hlt
    · have h1 : M₁₀ * M₂₀ = 1 := by
        dsimp only [M₁₀, M₂₀]; rw [h10, h20, nat_ceil_two_pow_zero]
      rw [if_pos h1]; dsimp [b_A2]; positivity
    · split_ifs
      · dsimp [b_A2]; positivity
      · have hprod : ((M₁₀ * M₂₀ : ℕ) : ℝ) * (M₂₂ : ℝ) * (L₂ : ℝ) ≤
            16 * (2 : ℝ) ^ ((n : ℝ) * (R₁₀ + R₂₀ + R₂₂ + R₂')) := by
          rw [Nat.cast_mul]
          have h12 : (M₁₀ : ℝ) * (M₂₀ : ℝ) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * R₁₀) * (2 : ℝ) ^ ((n : ℝ) * R₂₀) := by
            have := mul_le_mul (nat_ceil_two_pow_le hR10 n) (nat_ceil_two_pow_le hR20 n)
              (Nat.cast_nonneg _) (by positivity); linarith
          have h34 : (M₂₂ : ℝ) * (L₂ : ℝ) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * R₂₂) * (2 : ℝ) ^ ((n : ℝ) * R₂') := by
            have := mul_le_mul (nat_ceil_two_pow_le hR22 n) (nat_ceil_two_pow_le hR2' n)
              (Nat.cast_nonneg _) (by positivity); linarith
          have h1234 := mul_le_mul h12 h34 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
          have hrp : (2 : ℝ) ^ ((n : ℝ) * (R₁₀ + R₂₀ + R₂₂ + R₂')) =
              (2 : ℝ) ^ ((n : ℝ) * R₁₀) * (2 : ℝ) ^ ((n : ℝ) * R₂₀) *
                (2 : ℝ) ^ ((n : ℝ) * R₂₂) * (2 : ℝ) ^ ((n : ℝ) * R₂') := by
            simp_rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          rw [hrp]; linarith
        have hg_eq : γ_A2 = (IQV_Y2 - η) - (R₁₀ + R₂₀ + R₂₂ + R₂') := by
          dsimp only [γ_A2, g_A2]; rw [if_pos hlt]; ring
        dsimp only [b_A2]; rw [hg_eq]
        have hrp : (2 : ℝ) ^ ((n : ℝ) * (R₁₀ + R₂₀ + R₂₂ + R₂')) * (2 : ℝ) ^ (-(n : ℝ) * (IQV_Y2 - η)) =
            (2 : ℝ) ^ (-(n : ℝ) * (IQV_Y2 - η - (R₁₀ + R₂₀ + R₂₂ + R₂'))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        have hstep := mul_le_mul_of_nonneg_right hprod
          (by positivity : (0 : ℝ) ≤
            ((n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card Y₂ + Fintype.card (Q × V))) *
            (2 : ℝ) ^ (-(n : ℝ) * (IQV_Y2 - η)))
        calc ((M₁₀ * M₂₀ : ℕ) : ℝ) * (M₂₂ : ℝ) * (L₂ : ℝ) *
                ((n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card Y₂ + Fintype.card (Q × V))) *
                (2 : ℝ) ^ (-(n : ℝ) * (IQV_Y2 - η))
            = (((M₁₀ * M₂₀ : ℕ) : ℝ) * (M₂₂ : ℝ) * (L₂ : ℝ)) *
                (((n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card Y₂ + Fintype.card (Q × V))) *
                (2 : ℝ) ^ (-(n : ℝ) * (IQV_Y2 - η))) := by ring
          _ ≤ (16 * (2 : ℝ) ^ ((n : ℝ) * (R₁₀ + R₂₀ + R₂₂ + R₂'))) *
                (((n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card Y₂ + Fintype.card (Q × V))) *
                (2 : ℝ) ^ (-(n : ℝ) * (IQV_Y2 - η))) := hstep
          _ = 16 * (n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card Y₂ + Fintype.card (Q × V)) *
                ((2 : ℝ) ^ ((n : ℝ) * (R₁₀ + R₂₀ + R₂₂ + R₂')) * (2 : ℝ) ^ (-(n : ℝ) * (IQV_Y2 - η))) := by ring
          _ = _ := by rw [hrp]
  have hB2_le : (if M₂₂ = 1 then (0 : ℝ) else
      (M₂₂ : ℝ) * (L₂ : ℝ) *
        ((n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card (Q × Y₂) + Fintype.card (Q × V))) *
        (2 : ℝ) ^ (-(n : ℝ) * (IV_Y2_Q - η))) ≤ b_B2 n := by
    rcases hB2 with h22 | hlt
    · have h1 : M₂₂ = 1 := by dsimp only [M₂₂]; rw [h22, nat_ceil_two_pow_zero]
      rw [if_pos h1]; dsimp [b_B2]; positivity
    · split_ifs
      · dsimp [b_B2]; positivity
      · have hprod : (M₂₂ : ℝ) * (L₂ : ℝ) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * (R₂₂ + R₂')) := by
          have h12 := mul_le_mul (nat_ceil_two_pow_le hR22 n) (nat_ceil_two_pow_le hR2' n)
            (Nat.cast_nonneg _) (by positivity)
          rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; linarith
        have hg_eq : γ_B2 = (IV_Y2_Q - η) - (R₂₂ + R₂') := by
          dsimp only [γ_B2, g_B2]; rw [if_pos hlt]; ring
        dsimp only [b_B2]; rw [hg_eq]
        have hrp : (2 : ℝ) ^ ((n : ℝ) * (R₂₂ + R₂')) * (2 : ℝ) ^ (-(n : ℝ) * (IV_Y2_Q - η)) =
            (2 : ℝ) ^ (-(n : ℝ) * (IV_Y2_Q - η - (R₂₂ + R₂'))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        have hstep := mul_le_mul_of_nonneg_right hprod
          (by positivity : (0 : ℝ) ≤
            ((n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card (Q × Y₂) + Fintype.card (Q × V))) *
            (2 : ℝ) ^ (-(n : ℝ) * (IV_Y2_Q - η)))
        calc (M₂₂ : ℝ) * (L₂ : ℝ) *
                ((n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card (Q × Y₂) + Fintype.card (Q × V))) *
                (2 : ℝ) ^ (-(n : ℝ) * (IV_Y2_Q - η))
            = ((M₂₂ : ℝ) * (L₂ : ℝ)) *
                (((n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card (Q × Y₂) + Fintype.card (Q × V))) *
                (2 : ℝ) ^ (-(n : ℝ) * (IV_Y2_Q - η))) := by ring
          _ ≤ (4 * (2 : ℝ) ^ ((n : ℝ) * (R₂₂ + R₂'))) *
                (((n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card (Q × Y₂) + Fintype.card (Q × V))) *
                (2 : ℝ) ^ (-(n : ℝ) * (IV_Y2_Q - η))) := hstep
          _ = 4 * (n + 1 : ℝ) ^ (Fintype.card (Q × V × Y₂) + Fintype.card (Q × Y₂) + Fintype.card (Q × V)) *
                ((2 : ℝ) ^ ((n : ℝ) * (R₂₂ + R₂')) * (2 : ℝ) ^ (-(n : ℝ) * (IV_Y2_Q - η))) := by ring
          _ = _ := by rw [hrp]
  have herr_lt : b_cov n + b_md1 n + b_md2 n + (b_A1 n + b_B1 n) + (b_A2 n + b_B2 n) < ε := by
    have hlt := hN_err n hn_err
    rw [Real.dist_eq, sub_zero] at hlt
    exact (abs_lt.mp hlt).2
  refine ⟨enc, dec₁, dec₂, ?_⟩
  linarith [hcode, hcov_le, hmd1_eq, hmd2_eq, hA1_le, hB1_le, hA2_le, hB2_le, herr_lt]


/-! ### Section 6: Fourier-Motzkin Rate Splitting, Closure, and Final Theorem -/

lemma achievable_zero_zero {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [Nonempty X] (W : X → Y₁ × Y₂ → ℝ) :
    IsBCAchievable W 0 0 := by
  refine ⟨le_rfl, le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (0 : ℝ)))) = 1 := by simp
  refine ⟨fun _ _ _ => Classical.arbitrary X,
    fun _ => ⟨0, by rw [hM]; exact Nat.zero_lt_one⟩,
    fun _ => ⟨0, by rw [hM]; exact Nat.zero_lt_one⟩, ?_⟩
  have hzero : ∀ (m₁ : Fin (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))))))
      (m₂ : Fin (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))))))
      (y : Fin n → Y₁ × Y₂),
      (if (⟨0, by rw [hM]; exact Nat.zero_lt_one⟩ : Fin _) ≠ m₁ ∨
          (⟨0, by rw [hM]; exact Nat.zero_lt_one⟩ : Fin _) ≠ m₂
       then ∏ i : Fin n, W (Classical.arbitrary X) (y i) else 0) = 0 := by
    intro m₁ m₂ y
    have hm1 : (⟨0, by rw [hM]; exact Nat.zero_lt_one⟩ : Fin _) = m₁ :=
      Fin.ext (by have := m₁.isLt; omega)
    have hm2 : (⟨0, by rw [hM]; exact Nat.zero_lt_one⟩ : Fin _) = m₂ :=
      Fin.ext (by have := m₂.isLt; omega)
    rw [if_neg]
    push Not
    exact ⟨hm1, hm2⟩
  simp_rw [hzero, Finset.sum_const_zero, mul_zero]
  exact hε.le

lemma isPMF_joint {α Y₁ Y₂ : Type*} [Fintype α] [Fintype Y₁] [Fintype Y₂]
    {P : α → ℝ} (hP : IsPMF P) {X : Type*} (fX : α → X)
    {W : X → Y₁ × Y₂ → ℝ} (hW : IsBC W) :
    IsPMF (fun z : α × (Y₁ × Y₂) => P z.1 * W (fX z.1) z.2) := by
  refine ⟨fun z => mul_nonneg (hP.1 z.1) (hW.1 _ _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hW.2, mul_one]
  exact hP.2

lemma push_joint_of_push_pmf {Q U V Q' U' V' X Y₁ Y₂ : Type*}
    [Fintype Q] [Fintype U] [Fintype V] [Fintype Q'] [Fintype U'] [Fintype V']
    [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (P : Q × U × V × X → ℝ) (W : X → Y₁ × Y₂ → ℝ)
    (φ : Q × U × V × X → Q' × U' × V' × X) (hφ : ∀ t, (φ t).2.2.2 = t.2.2.2) :
    (fun z : (Q' × U' × V' × X) × (Y₁ × Y₂) => push φ P z.1 * W z.1.2.2.2 z.2) =
    push (fun z : (Q × U × V × X) × (Y₁ × Y₂) => (φ z.1, z.2))
      (fun z => P z.1 * W z.1.2.2.2 z.2) := by
  classical
  ext ⟨t', y'⟩
  unfold push
  dsimp only
  rw [Finset.sum_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  have h1 : ∀ y : Y₁ × Y₂, (if (φ t, y) = (t', y') then P t * W t.2.2.2 y else 0) =
      if y = y' then (if φ t = t' then P t * W t.2.2.2 y' else 0) else 0 := by
    intro y
    by_cases hy : y = y'
    · subst hy; by_cases ht : φ t = t' <;> simp [ht]
    · have hne : (φ t, y) ≠ (t', y') := fun h => hy (congrArg Prod.snd h)
      simp [hy, hne]
  have hR : ∑ y : Y₁ × Y₂, (if (φ t, y) = (t', y') then P t * W t.2.2.2 y else 0) =
      if φ t = t' then P t * W t.2.2.2 y' else 0 := by
    rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  have hL : (if φ t = t' then P t else 0) * W t'.2.2.2 y' =
      if φ t = t' then P t * W t.2.2.2 y' else 0 := by
    by_cases ht : φ t = t'
    · rw [if_pos ht, if_pos ht, ← ht, hφ t]
    · rw [if_neg ht, if_neg ht, zero_mul]
  convert hL.trans hR.symm

lemma cmi_unit_eq_mi {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ} (hp : IsPMF p) :
    cmi (push (fun t : α × β => (t.1, t.2, ())) p) = mi p := by
  unfold cmi mi
  have h1 : ent (push (fun t : α × β × Unit => (t.1, t.2.2)) (push (fun t : α × β => (t.1, t.2, ())) p)) =
      ent (push Prod.fst p) := by
    rw [push_comp]
    have hcomp : ((fun t : α × β × Unit => (t.1, t.2.2)) ∘ fun t : α × β => (t.1, t.2, ())) =
        (Equiv.prodPUnit α).symm ∘ Prod.fst := rfl
    rw [hcomp, ← push_comp, ent_push_equiv]
  have h2 : ent (push (fun t : α × β × Unit => (t.2.1, t.2.2)) (push (fun t : α × β => (t.1, t.2, ())) p)) =
      ent (push Prod.snd p) := by
    rw [push_comp]
    have hcomp : ((fun t : α × β × Unit => (t.2.1, t.2.2)) ∘ fun t : α × β => (t.1, t.2, ())) =
        (Equiv.prodPUnit β).symm ∘ Prod.snd := rfl
    rw [hcomp, ← push_comp, ent_push_equiv]
  have h3 : ent (push (fun t : α × β => (t.1, t.2, ())) p) = ent p := by
    let e : (α × β) ≃ (α × β × Unit) :=
      { toFun := fun t => (t.1, t.2, ())
        invFun := fun t => (t.1, t.2.1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _, ()⟩ => rfl }
    exact ent_push_equiv e p
  have h4 : ent (push (fun t : α × β × Unit => t.2.2) (push (fun t : α × β => (t.1, t.2, ())) p)) = 0 := by
    rw [push_comp]
    unfold ent
    rw [Fintype.sum_unique]
    have hp_val : push ((fun t : α × β × Unit => t.2.2) ∘ fun t : α × β => (t.1, t.2, ())) p () = 1 := by
      unfold push; simp [hp.2]
    change Real.negMulLog (push _ p ()) / Real.log 2 = 0
    rw [hp_val, Real.negMulLog_one, zero_div]
  linarith

lemma mi_prod_unit_eq_mi {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ) :
    mi (push (fun t : α × β => ((t.1, ()), t.2)) p) = mi p := by
  unfold mi
  have h1 : ent (push Prod.fst (push (fun t : α × β => ((t.1, ()), t.2)) p)) = ent (push Prod.fst p) := by
    rw [push_comp]
    have hcomp : (Prod.fst ∘ fun t : α × β => ((t.1, ()), t.2)) = (Equiv.prodPUnit α).symm ∘ Prod.fst := rfl
    rw [hcomp, ← push_comp, ent_push_equiv]
  have h2 : push Prod.snd (push (fun t : α × β => ((t.1, ()), t.2)) p) = push Prod.snd p := by
    rw [push_comp]; rfl
  have h3 : ent (push (fun t : α × β => ((t.1, ()), t.2)) p) = ent p := by
    let e : (α × β) ≃ ((α × Unit) × β) :=
      { toFun := fun t => ((t.1, ()), t.2)
        invFun := fun t => (t.1.1, t.2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨_, ()⟩, _⟩ => rfl }
    exact ent_push_equiv e p
  rw [h1, h2, h3]

lemma fourier_motzkin_split {r₁ r₂ A₁ A₂ B₁ B₂ C : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hC : 0 ≤ C) (hBC : C < B₁ + B₂)
    (_hA₁_ge : B₁ ≤ A₁) (hA₂_ge : B₂ ≤ A₂)
    (hr1_lt : r₁ < A₁) (hr2_lt : r₂ < A₂)
    (hsum1 : r₁ + r₂ < A₁ + B₂ - C) (hsum2 : r₁ + r₂ < B₁ + A₂ - C) :
    ∃ R₁₀ R₁₁ R₂₀ R₂₂ R₁' R₂' : ℝ,
      0 ≤ R₁₀ ∧ 0 ≤ R₁₁ ∧ 0 ≤ R₂₀ ∧ 0 ≤ R₂₂ ∧ 0 ≤ R₁' ∧ 0 ≤ R₂' ∧
      R₁₀ + R₁₁ = r₁ ∧ R₂₀ + R₂₂ = r₂ ∧
      C < R₁' + R₂' ∧
      R₁₀ + R₂₀ + R₁₁ + R₁' < A₁ ∧
      R₁₁ + R₁' < B₁ ∧
      R₁₀ + R₂₀ + R₂₂ + R₂' < A₂ ∧
      R₂₂ + R₂' < B₂ := by
  let lo₁ := max 0 (r₁ - B₁)
  let hi₁ := min r₁ (A₂ - r₂)
  let lo₂ := max 0 (r₂ - B₂)
  let hi₂ := min r₂ (A₁ - r₁)
  have hlo1_lt : lo₁ < hi₁ := by
    dsimp only [lo₁, hi₁]
    exact max_lt (lt_min hr₁ (by linarith)) (lt_min (by linarith) (by linarith))
  have hlo2_lt : lo₂ < hi₂ := by
    dsimp only [lo₂, hi₂]
    exact max_lt (lt_min hr₂ (by linarith)) (lt_min (by linarith) (by linarith))
  let S_lo := max (lo₁ + lo₂) (r₁ + r₂ + C - B₁ - B₂)
  let S_hi := min (hi₁ + hi₂) (A₁ + A₂ - r₁ - r₂ - C)
  have hS_lt : S_lo < S_hi := by
    dsimp only [S_lo, S_hi]
    refine max_lt (lt_min (by linarith) ?_) (lt_min ?_ (by linarith))
    · have h1 : lo₁ + lo₂ ≤ 0 + 0 ∨ lo₁ + lo₂ ≤ 0 + (r₂ - B₂) ∨
          lo₁ + lo₂ ≤ (r₁ - B₁) + 0 ∨ lo₁ + lo₂ ≤ (r₁ - B₁) + (r₂ - B₂) := by
        rcases max_choice 0 (r₁ - B₁) with h | h <;> rcases max_choice 0 (r₂ - B₂) with h' | h' <;>
          simp only [lo₁, lo₂, h, h']
        · exact Or.inl le_rfl
        · exact Or.inr (Or.inl le_rfl)
        · exact Or.inr (Or.inr (Or.inl le_rfl))
        · exact Or.inr (Or.inr (Or.inr le_rfl))
      rcases h1 with h | h | h | h <;> linarith
    · have h2 : hi₁ + hi₂ = r₁ + r₂ ∨ hi₁ + hi₂ = r₁ + (A₁ - r₁) ∨
          hi₁ + hi₂ = (A₂ - r₂) + r₂ ∨ hi₁ + hi₂ = (A₂ - r₂) + (A₁ - r₁) := by
        rcases min_choice r₁ (A₂ - r₂) with h | h <;> rcases min_choice r₂ (A₁ - r₁) with h' | h' <;>
          simp only [hi₁, hi₂, h, h'] <;> tauto
      rcases h2 with h | h | h | h <;> linarith
  let S := (S_lo + S_hi) / 2
  have hS_lo : S_lo < S := by dsimp only [S]; linarith
  have hS_hi : S < S_hi := by dsimp only [S]; linarith
  have hS_gt_lo : lo₁ + lo₂ < S := lt_of_le_of_lt (le_max_left _ _) hS_lo
  have hS_gt_C : r₁ + r₂ + C - B₁ - B₂ < S := lt_of_le_of_lt (le_max_right _ _) hS_lo
  have hS_lt_hi : S < hi₁ + hi₂ := lt_of_lt_of_le hS_hi (min_le_left _ _)
  have hS_lt_A : S < A₁ + A₂ - r₁ - r₂ - C := lt_of_lt_of_le hS_hi (min_le_right _ _)
  have hden_pos : 0 < (hi₁ + hi₂) - (lo₁ + lo₂) := by linarith
  let t := (S - (lo₁ + lo₂)) / ((hi₁ + hi₂) - (lo₁ + lo₂))
  have ht0 : 0 < t := div_pos (by linarith) hden_pos
  have ht1 : t < 1 := (div_lt_one hden_pos).mpr (by linarith)
  let R₁₀ := lo₁ + t * (hi₁ - lo₁)
  let R₂₀ := lo₂ + t * (hi₂ - lo₂)
  have hR10_gt : lo₁ < R₁₀ := by dsimp only [R₁₀]; nlinarith
  have hR10_lt : R₁₀ < hi₁ := by dsimp only [R₁₀]; nlinarith
  have hR20_gt : lo₂ < R₂₀ := by dsimp only [R₂₀]; nlinarith
  have hR20_lt : R₂₀ < hi₂ := by dsimp only [R₂₀]; nlinarith
  have hR10_R20 : R₁₀ + R₂₀ = S := by
    dsimp only [R₁₀, R₂₀, t]
    field_simp [hden_pos.ne']
    ring
  let R₁₁ := r₁ - R₁₀
  let R₂₂ := r₂ - R₂₀
  let U₁ := min (A₁ - r₁ - R₂₀) (B₁ - r₁ + R₁₀)
  let U₂ := min (A₂ - r₂ - R₁₀) (B₂ - r₂ + R₂₀)
  have hU1_pos : 0 < U₁ := by
    dsimp only [U₁]
    refine lt_min ?_ ?_
    · have := lt_of_lt_of_le hR20_lt (min_le_right r₂ (A₁ - r₁)); linarith
    · have := lt_of_le_of_lt (le_max_right 0 (r₁ - B₁)) hR10_gt; linarith
  have hU2_pos : 0 < U₂ := by
    dsimp only [U₂]
    refine lt_min ?_ ?_
    · have := lt_of_lt_of_le hR10_lt (min_le_right r₁ (A₂ - r₂)); linarith
    · have := lt_of_le_of_lt (le_max_right 0 (r₂ - B₂)) hR20_gt; linarith
  have hU12_gt : C < U₁ + U₂ := by
    rcases min_choice (A₁ - r₁ - R₂₀) (B₁ - r₁ + R₁₀) with h1 | h1 <;>
      rcases min_choice (A₂ - r₂ - R₁₀) (B₂ - r₂ + R₂₀) with h2 | h2 <;>
      dsimp only [U₁, U₂] <;> rw [h1, h2] <;> linarith
  let δ := min ((U₁ + U₂ - C) / 3) (min U₁ U₂ / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by have := lt_min hU1_pos hU2_pos; linarith)
  have hδ_le_C : δ ≤ (U₁ + U₂ - C) / 3 := min_le_left _ _
  have hδ_le_U1 : δ ≤ U₁ / 2 := (min_le_right _ _).trans (by linarith [min_le_left U₁ U₂])
  have hδ_le_U2 : δ ≤ U₂ / 2 := (min_le_right _ _).trans (by linarith [min_le_right U₁ U₂])
  refine ⟨R₁₀, R₁₁, R₂₀, R₂₂, U₁ - δ, U₂ - δ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (le_max_left 0 (r₁ - B₁)).trans hR10_gt.le
  · have := lt_of_lt_of_le hR10_lt (min_le_left r₁ (A₂ - r₂)); dsimp only [R₁₁]; linarith
  · exact (le_max_left 0 (r₂ - B₂)).trans hR20_gt.le
  · have := lt_of_lt_of_le hR20_lt (min_le_left r₂ (A₁ - r₁)); dsimp only [R₂₂]; linarith
  · linarith
  · linarith
  · dsimp only [R₁₁]; ring
  · dsimp only [R₂₂]; ring
  · linarith
  · have := min_le_left (A₁ - r₁ - R₂₀) (B₁ - r₁ + R₁₀); dsimp only [R₁₁, U₁] at *; linarith
  · have := min_le_right (A₁ - r₁ - R₂₀) (B₁ - r₁ + R₁₀); dsimp only [R₁₁, U₁] at *; linarith
  · have := min_le_left (A₂ - r₂ - R₁₀) (B₂ - r₂ + R₂₀); dsimp only [R₂₂, U₂] at *; linarith
  · have := min_le_right (A₂ - r₂ - R₁₀) (B₂ - r₂ + R₂₀); dsimp only [R₂₂, U₂] at *; linarith

lemma marton_point_mem_capacity {X Y₁ Y₂ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [DecidableEq X] [DecidableEq Y₁] [DecidableEq Y₂]
    (W : X → Y₁ × Y₂ → ℝ) (hW : IsBC W) {p : ℝ × ℝ}
    (hp : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      ∃ (kQ kU kV : ℕ) (P : Fin kQ × Fin kU × Fin kV × X → ℝ),
        (∀ t, 0 ≤ P t) ∧ (∑ t, P t = 1) ∧
        let joint : (Fin kQ × Fin kU × Fin kV × X) × (Y₁ × Y₂) → ℝ :=
          fun z => P z.1 * W z.1.2.2.2 z.2
        let IQU_Y1 := mi (push (fun z => ((z.1.1, z.1.2.1), z.2.1)) joint)
        let IQV_Y2 := mi (push (fun z => ((z.1.1, z.1.2.2.1), z.2.2)) joint)
        let IU_Y1_Q := cmi (push (fun z => (z.1.2.1, z.2.1, z.1.1)) joint)
        let IV_Y2_Q := cmi (push (fun z => (z.1.2.2.1, z.2.2, z.1.1)) joint)
        let IUV_Q := cmi (push (fun t => (t.2.1, t.2.2.1, t.1)) P)
        p.1 ≤ IQU_Y1 ∧ p.2 ≤ IQV_Y2 ∧
        p.1 + p.2 ≤ IQU_Y1 + IV_Y2_Q - IUV_Q ∧
        p.1 + p.2 ≤ IU_Y1_Q + IQV_Y2 - IUV_Q) :
    p ∈ bcCapacityRegion W := by
  obtain ⟨hp1, hp2, kQ, kU, kV, P, hP0, hP1, h1, h2, h3, h4⟩ := hp
  have hP : IsPMF P := ⟨hP0, hP1⟩
  have hne_P : ∃ t : Fin kQ × Fin kU × Fin kV × X, 0 < P t := by
    by_contra h; push Not at h
    have : ∑ t, P t = 0 := Finset.sum_eq_zero fun t _ => le_antisymm (h t) (hP.1 t)
    linarith [hP.2]
  obtain ⟨⟨_, _, _, x_ne⟩, _⟩ := hne_P
  have : Nonempty X := ⟨x_ne⟩
  by_cases hp0 : p.1 = 0 ∧ p.2 = 0
  · have hpeq : p = (0, 0) := Prod.ext hp0.1 hp0.2
    rw [hpeq]
    exact subset_closure (achievable_zero_zero W)
  · have hsum_pos : 0 < p.1 + p.2 := by
      rcases lt_or_eq_of_le hp1 with h | h
      · linarith
      · rcases lt_or_eq_of_le hp2 with h' | h'
        · linarith
        · exact absurd ⟨h.symm, h'.symm⟩ hp0
    let joint : (Fin kQ × Fin kU × Fin kV × X) × (Y₁ × Y₂) → ℝ := fun z => P z.1 * W z.1.2.2.2 z.2
    have hJ : IsPMF joint := isPMF_joint hP (fun t => t.2.2.2) hW
    let A₁ := mi (push (fun z => ((z.1.1, z.1.2.1), z.2.1)) joint)
    let A₂ := mi (push (fun z => ((z.1.1, z.1.2.2.1), z.2.2)) joint)
    let B₁ := cmi (push (fun z => (z.1.2.1, z.2.1, z.1.1)) joint)
    let B₂ := cmi (push (fun z => (z.1.2.2.1, z.2.2, z.1.1)) joint)
    let C := cmi (push (fun t => (t.2.1, t.2.2.1, t.1)) P)
    let IQ1 := mi (push (fun z => (z.1.1, z.2.1)) joint)
    let IQ2 := mi (push (fun z => (z.1.1, z.2.2)) joint)
    have hchain1 : A₁ = IQ1 + B₁ := by
      have h := mi_pair_eq_add_cmi (push (fun z => ((z.1.1, z.1.2.1), z.2.1)) joint)
      have hL : push (fun t : (Fin kQ × Fin kU) × Y₁ => (t.1.1, t.2))
          (push (fun z => ((z.1.1, z.1.2.1), z.2.1)) joint) = push (fun z => (z.1.1, z.2.1)) joint := by
        rw [push_comp]; rfl
      have hR : push (fun t : (Fin kQ × Fin kU) × Y₁ => (t.1.2, t.2, t.1.1))
          (push (fun z => ((z.1.1, z.1.2.1), z.2.1)) joint) = push (fun z => (z.1.2.1, z.2.1, z.1.1)) joint := by
        rw [push_comp]; rfl
      rw [hL, hR] at h
      exact h
    have hchain2 : A₂ = IQ2 + B₂ := by
      have h := mi_pair_eq_add_cmi (push (fun z => ((z.1.1, z.1.2.2.1), z.2.2)) joint)
      have hL : push (fun t : (Fin kQ × Fin kV) × Y₂ => (t.1.1, t.2))
          (push (fun z => ((z.1.1, z.1.2.2.1), z.2.2)) joint) = push (fun z => (z.1.1, z.2.2)) joint := by
        rw [push_comp]; rfl
      have hR : push (fun t : (Fin kQ × Fin kV) × Y₂ => (t.1.2, t.2, t.1.1))
          (push (fun z => ((z.1.1, z.1.2.2.1), z.2.2)) joint) = push (fun z => (z.1.2.2.1, z.2.2, z.1.1)) joint := by
        rw [push_comp]; rfl
      rw [hL, hR] at h
      exact h
    have hIQ1_nn : 0 ≤ IQ1 := mi_nonneg (isPMF_push _ hJ)
    have hIQ2_nn : 0 ≤ IQ2 := mi_nonneg (isPMF_push _ hJ)
    have hB1_nn : 0 ≤ B₁ := cmi_nonneg (isPMF_push _ hJ)
    have hB2_nn : 0 ≤ B₂ := cmi_nonneg (isPMF_push _ hJ)
    have hC_nn : 0 ≤ C := cmi_nonneg (isPMF_push _ hP)
    -- Any scaled pair (θ * p.1, θ * p.2) with θ ∈ (0, 1) is achievable
    have hscale_ach : ∀ θ : ℝ, 0 < θ → θ < 1 → IsBCAchievable W (θ * p.1) (θ * p.2) := by
      intro θ hθ0 hθ1
      let r₁ := θ * p.1
      let r₂ := θ * p.2
      have hr1_nn : 0 ≤ r₁ := mul_nonneg hθ0.le hp1
      have hr2_nn : 0 ≤ r₂ := mul_nonneg hθ0.le hp2
      have hsum_lt1 : r₁ + r₂ < A₁ + B₂ - C := by
        have : r₁ + r₂ < p.1 + p.2 := by dsimp only [r₁, r₂]; nlinarith
        linarith
      have hsum_lt2 : r₁ + r₂ < B₁ + A₂ - C := by
        have : r₁ + r₂ < p.1 + p.2 := by dsimp only [r₁, r₂]; nlinarith
        linarith
      by_cases hr1_zero : r₁ = 0
      · -- Case 1: r₁ = 0, r₂ > 0
        have hr2_pos : 0 < r₂ := by
          have : 0 < r₁ + r₂ := by dsimp only [r₁, r₂]; nlinarith
          linarith
        have hr2_lt : r₂ < A₂ := by
          have hp2_pos : 0 < p.2 := by
            by_contra h; have : p.2 = 0 := le_antisymm (not_lt.mp h) hp2
            simp [r₂, this] at hr2_pos
          have : r₂ < p.2 := by dsimp only [r₂]; nlinarith
          linarith
        let φ : Fin kQ × Fin kU × Fin kV × X → Unit × Unit × (Fin kQ × Fin kV) × X :=
          fun t => ((), (), (t.1, t.2.2.1), t.2.2.2)
        have hP' : IsPMF (push φ P) := isPMF_push φ hP
        have hJ' := push_joint_of_push_pmf P W φ (fun _ => rfl)
        have hB2' : cmi (push (fun z : (Unit × Unit × (Fin kQ × Fin kV) × X) × (Y₁ × Y₂) =>
            (z.1.2.2.1, z.2.2, z.1.1)) (fun z => push φ P z.1 * W z.1.2.2.2 z.2)) = A₂ := by
          rw [hJ', push_comp]
          have hcomp : ((fun z : (Unit × Unit × (Fin kQ × Fin kV) × X) × (Y₁ × Y₂) => (z.1.2.2.1, z.2.2, z.1.1)) ∘
              fun z : (Fin kQ × Fin kU × Fin kV × X) × (Y₁ × Y₂) => (φ z.1, z.2)) =
              (fun t : (Fin kQ × Fin kV) × Y₂ => (t.1, t.2, ())) ∘
                fun z : (Fin kQ × Fin kU × Fin kV × X) × (Y₁ × Y₂) => ((z.1.1, z.1.2.2.1), z.2.2) := rfl
          rw [hcomp, ← push_comp]
          exact cmi_unit_eq_mi (isPMF_push _ hJ)
        have hach := marton_achievable_of_strict W hW (push φ P) hP' 0 0 0 r₂ 0 0
          le_rfl le_rfl le_rfl hr2_nn le_rfl le_rfl
          (Or.inl (Or.inl inferInstance))
          (Or.inl ⟨rfl, rfl⟩)
          (Or.inl rfl)
          (Or.inl ⟨rfl, rfl⟩)
          (Or.inr (by rw [add_zero, hB2']; exact hr2_lt))
        have hr1_eq : θ * p.1 = 0 := hr1_zero
        simpa [r₂, hr1_eq] using hach
      · have hr1_pos : 0 < r₁ := lt_of_le_of_ne hr1_nn (Ne.symm hr1_zero)
        have hr1_lt : r₁ < A₁ := by
          have hp1_pos : 0 < p.1 := by
            by_contra h; have : p.1 = 0 := le_antisymm (not_lt.mp h) hp1
            simp [r₁, this] at hr1_pos
          have : r₁ < p.1 := by dsimp only [r₁]; nlinarith
          linarith
        by_cases hr2_zero : r₂ = 0
        · -- Case 2: r₂ = 0, r₁ > 0
          let φ : Fin kQ × Fin kU × Fin kV × X → Unit × (Fin kQ × Fin kU) × Unit × X :=
            fun t => ((), (t.1, t.2.1), (), t.2.2.2)
          have hP' : IsPMF (push φ P) := isPMF_push φ hP
          have hJ' := push_joint_of_push_pmf P W φ (fun _ => rfl)
          have hB1' : cmi (push (fun z : (Unit × (Fin kQ × Fin kU) × Unit × X) × (Y₁ × Y₂) =>
              (z.1.2.1, z.2.1, z.1.1)) (fun z => push φ P z.1 * W z.1.2.2.2 z.2)) = A₁ := by
            rw [hJ', push_comp]
            have hcomp : ((fun z : (Unit × (Fin kQ × Fin kU) × Unit × X) × (Y₁ × Y₂) => (z.1.2.1, z.2.1, z.1.1)) ∘
                fun z : (Fin kQ × Fin kU × Fin kV × X) × (Y₁ × Y₂) => (φ z.1, z.2)) =
                (fun t : (Fin kQ × Fin kU) × Y₁ => (t.1, t.2, ())) ∘
                  fun z : (Fin kQ × Fin kU × Fin kV × X) × (Y₁ × Y₂) => ((z.1.1, z.1.2.1), z.2.1) := rfl
            rw [hcomp, ← push_comp]
            exact cmi_unit_eq_mi (isPMF_push _ hJ)
          have hach := marton_achievable_of_strict W hW (push φ P) hP' 0 r₁ 0 0 0 0
            le_rfl hr1_nn le_rfl le_rfl le_rfl le_rfl
            (Or.inl (Or.inr inferInstance))
            (Or.inl ⟨rfl, rfl⟩)
            (Or.inr (by rw [add_zero, hB1']; exact hr1_lt))
            (Or.inl ⟨rfl, rfl⟩)
            (Or.inl rfl)
          have hr2_eq : θ * p.2 = 0 := hr2_zero
          simpa [r₁, hr2_eq] using hach
        · -- Case 3: r₁ > 0 ∧ r₂ > 0
          have hr2_pos : 0 < r₂ := lt_of_le_of_ne hr2_nn (Ne.symm hr2_zero)
          have hr2_lt : r₂ < A₂ := by
            have hp2_pos : 0 < p.2 := by
              by_contra h; have : p.2 = 0 := le_antisymm (not_lt.mp h) hp2
              simp [r₂, this] at hr2_pos
            have : r₂ < p.2 := by dsimp only [r₂]; nlinarith
            linarith
          by_cases hBC : B₁ + B₂ ≤ C
          · -- Subcase 3a: B₁ + B₂ ≤ C
            let φ : Fin kQ × Fin kU × Fin kV × X → Fin kQ × Unit × Unit × X :=
              fun t => (t.1, (), (), t.2.2.2)
            have hP' : IsPMF (push φ P) := isPMF_push φ hP
            have hJ' := push_joint_of_push_pmf P W φ (fun _ => rfl)
            have hA1' : mi (push (fun z : (Fin kQ × Unit × Unit × X) × (Y₁ × Y₂) => ((z.1.1, z.1.2.1), z.2.1))
                (fun z => push φ P z.1 * W z.1.2.2.2 z.2)) = IQ1 := by
              rw [hJ', push_comp]
              have hcomp : ((fun z : (Fin kQ × Unit × Unit × X) × (Y₁ × Y₂) => ((z.1.1, z.1.2.1), z.2.1)) ∘
                  fun z : (Fin kQ × Fin kU × Fin kV × X) × (Y₁ × Y₂) => (φ z.1, z.2)) =
                  (fun t : Fin kQ × Y₁ => ((t.1, ()), t.2)) ∘
                    fun z : (Fin kQ × Fin kU × Fin kV × X) × (Y₁ × Y₂) => (z.1.1, z.2.1) := rfl
              rw [hcomp, ← push_comp]
              exact mi_prod_unit_eq_mi _
            have hA2' : mi (push (fun z : (Fin kQ × Unit × Unit × X) × (Y₁ × Y₂) => ((z.1.1, z.1.2.2.1), z.2.2))
                (fun z => push φ P z.1 * W z.1.2.2.2 z.2)) = IQ2 := by
              rw [hJ', push_comp]
              have hcomp : ((fun z : (Fin kQ × Unit × Unit × X) × (Y₁ × Y₂) => ((z.1.1, z.1.2.2.1), z.2.2)) ∘
                  fun z : (Fin kQ × Fin kU × Fin kV × X) × (Y₁ × Y₂) => (φ z.1, z.2)) =
                  (fun t : Fin kQ × Y₂ => ((t.1, ()), t.2)) ∘
                    fun z : (Fin kQ × Fin kU × Fin kV × X) × (Y₁ × Y₂) => (z.1.1, z.2.2) := rfl
              rw [hcomp, ← push_comp]
              exact mi_prod_unit_eq_mi _
            have hach := marton_achievable_of_strict W hW (push φ P) hP' r₁ 0 r₂ 0 0 0
              hr1_nn le_rfl hr2_nn le_rfl le_rfl le_rfl
              (Or.inl (Or.inl inferInstance))
              (Or.inr (by rw [hA1']; linarith))
              (Or.inl rfl)
              (Or.inr (by rw [hA2']; linarith))
              (Or.inl rfl)
            simpa using hach
          · push Not at hBC
            by_cases hB1_zero : B₁ = 0
            · -- Subcase 3b: B₁ = 0, B₂ > 0
              have hB2_pos : 0 < B₂ := by linarith
              let lo := max 0 (r₂ - B₂)
              let hi := min r₂ (IQ1 - r₁)
              have hlo_lt : lo < hi := by
                dsimp only [lo, hi]
                exact max_lt (lt_min hr2_pos (by linarith)) (lt_min (by linarith) (by linarith))
              let R₂₀ := (lo + hi) / 2
              let R₂₂ := r₂ - R₂₀
              have hR20_gt : lo < R₂₀ := by dsimp only [R₂₀]; linarith
              have hR20_lt : R₂₀ < hi := by dsimp only [R₂₀]; linarith
              let φ : Fin kQ × Fin kU × Fin kV × X → Fin kQ × Unit × Fin kV × X :=
                fun t => (t.1, (), t.2.2.1, t.2.2.2)
              have hP' : IsPMF (push φ P) := isPMF_push φ hP
              have hJ' := push_joint_of_push_pmf P W φ (fun _ => rfl)
              have hA1' : mi (push (fun z : (Fin kQ × Unit × Fin kV × X) × (Y₁ × Y₂) => ((z.1.1, z.1.2.1), z.2.1))
                  (fun z => push φ P z.1 * W z.1.2.2.2 z.2)) = IQ1 := by
                rw [hJ', push_comp]
                have hcomp : ((fun z : (Fin kQ × Unit × Fin kV × X) × (Y₁ × Y₂) => ((z.1.1, z.1.2.1), z.2.1)) ∘
                    fun z : (Fin kQ × Fin kU × Fin kV × X) × (Y₁ × Y₂) => (φ z.1, z.2)) =
                    (fun t : Fin kQ × Y₁ => ((t.1, ()), t.2)) ∘
                      fun z : (Fin kQ × Fin kU × Fin kV × X) × (Y₁ × Y₂) => (z.1.1, z.2.1) := rfl
                rw [hcomp, ← push_comp]
                exact mi_prod_unit_eq_mi _
              have hA2' : mi (push (fun z : (Fin kQ × Unit × Fin kV × X) × (Y₁ × Y₂) => ((z.1.1, z.1.2.2.1), z.2.2))
                  (fun z => push φ P z.1 * W z.1.2.2.2 z.2)) = A₂ := by
                rw [hJ', push_comp]; rfl
              have hB2' : cmi (push (fun z : (Fin kQ × Unit × Fin kV × X) × (Y₁ × Y₂) => (z.1.2.2.1, z.2.2, z.1.1))
                  (fun z => push φ P z.1 * W z.1.2.2.2 z.2)) = B₂ := by
                rw [hJ', push_comp]; rfl
              have hach := marton_achievable_of_strict W hW (push φ P) hP' r₁ 0 R₂₀ R₂₂ 0 0
                hr1_nn le_rfl
                ((le_max_left 0 (r₂ - B₂)).trans hR20_gt.le)
                (by have := lt_of_lt_of_le hR20_lt (min_le_left r₂ (IQ1 - r₁)); dsimp only [R₂₂]; linarith)
                le_rfl le_rfl
                (Or.inl (Or.inl inferInstance))
                (Or.inr (by
                  rw [hA1']
                  have := lt_of_lt_of_le hR20_lt (min_le_right r₂ (IQ1 - r₁)); linarith))
                (Or.inl rfl)
                (Or.inr (by rw [hA2']; dsimp only [R₂₂]; linarith))
                (Or.inr (by
                  rw [hB2']
                  have := lt_of_le_of_lt (le_max_right 0 (r₂ - B₂)) hR20_gt
                  dsimp only [R₂₂]; linarith))
              have hsum2 : R₂₀ + R₂₂ = r₂ := by dsimp only [R₂₂]; ring
              simpa [hsum2] using hach
            · have hB1_pos : 0 < B₁ := lt_of_le_of_ne hB1_nn (Ne.symm hB1_zero)
              by_cases hB2_zero : B₂ = 0
              · -- Subcase 3c: B₂ = 0, B₁ > 0
                let lo := max 0 (r₁ - B₁)
                let hi := min r₁ (IQ2 - r₂)
                have hlo_lt : lo < hi := by
                  dsimp only [lo, hi]
                  exact max_lt (lt_min hr1_pos (by linarith)) (lt_min (by linarith) (by linarith))
                let R₁₀ := (lo + hi) / 2
                let R₁₁ := r₁ - R₁₀
                have hR10_gt : lo < R₁₀ := by dsimp only [R₁₀]; linarith
                have hR10_lt : R₁₀ < hi := by dsimp only [R₁₀]; linarith
                let φ : Fin kQ × Fin kU × Fin kV × X → Fin kQ × Fin kU × Unit × X :=
                  fun t => (t.1, t.2.1, (), t.2.2.2)
                have hP' : IsPMF (push φ P) := isPMF_push φ hP
                have hJ' := push_joint_of_push_pmf P W φ (fun _ => rfl)
                have hA1' : mi (push (fun z : (Fin kQ × Fin kU × Unit × X) × (Y₁ × Y₂) => ((z.1.1, z.1.2.1), z.2.1))
                    (fun z => push φ P z.1 * W z.1.2.2.2 z.2)) = A₁ := by
                  rw [hJ', push_comp]; rfl
                have hB1' : cmi (push (fun z : (Fin kQ × Fin kU × Unit × X) × (Y₁ × Y₂) => (z.1.2.1, z.2.1, z.1.1))
                    (fun z => push φ P z.1 * W z.1.2.2.2 z.2)) = B₁ := by
                  rw [hJ', push_comp]; rfl
                have hA2' : mi (push (fun z : (Fin kQ × Fin kU × Unit × X) × (Y₁ × Y₂) => ((z.1.1, z.1.2.2.1), z.2.2))
                    (fun z => push φ P z.1 * W z.1.2.2.2 z.2)) = IQ2 := by
                  rw [hJ', push_comp]
                  have hcomp : ((fun z : (Fin kQ × Fin kU × Unit × X) × (Y₁ × Y₂) => ((z.1.1, z.1.2.2.1), z.2.2)) ∘
                      fun z : (Fin kQ × Fin kU × Fin kV × X) × (Y₁ × Y₂) => (φ z.1, z.2)) =
                      (fun t : Fin kQ × Y₂ => ((t.1, ()), t.2)) ∘
                        fun z : (Fin kQ × Fin kU × Fin kV × X) × (Y₁ × Y₂) => (z.1.1, z.2.2) := rfl
                  rw [hcomp, ← push_comp]
                  exact mi_prod_unit_eq_mi _
                have hach := marton_achievable_of_strict W hW (push φ P) hP' R₁₀ R₁₁ r₂ 0 0 0
                  ((le_max_left 0 (r₁ - B₁)).trans hR10_gt.le)
                  (by have := lt_of_lt_of_le hR10_lt (min_le_left r₁ (IQ2 - r₂)); dsimp only [R₁₁]; linarith)
                  hr2_nn le_rfl le_rfl le_rfl
                  (Or.inl (Or.inr inferInstance))
                  (Or.inr (by rw [hA1']; dsimp only [R₁₁]; linarith))
                  (Or.inr (by
                    rw [hB1']
                    have := lt_of_le_of_lt (le_max_right 0 (r₁ - B₁)) hR10_gt
                    dsimp only [R₁₁]; linarith))
                  (Or.inr (by
                    rw [hA2']
                    have := lt_of_lt_of_le hR10_lt (min_le_right r₁ (IQ2 - r₂)); linarith))
                  (Or.inl rfl)
                have hsum1 : R₁₀ + R₁₁ = r₁ := by dsimp only [R₁₁]; ring
                simpa [hsum1] using hach
              · -- Subcase 3d: B₁ > 0, B₂ > 0, B₁ + B₂ > C
                have hB2_pos : 0 < B₂ := lt_of_le_of_ne hB2_nn (Ne.symm hB2_zero)
                obtain ⟨R₁₀, R₁₁, R₂₀, R₂₂, R₁', R₂', hR10, hR11, hR20, hR22, hR1', hR2',
                  heq1, heq2, hcov', hA1', hB1', hA2', hB2'⟩ :=
                  fourier_motzkin_split hr1_pos hr2_pos hB1_pos hB2_pos hC_nn hBC
                    (by linarith) (by linarith) hr1_lt hr2_lt hsum_lt1 hsum_lt2
                have hach := marton_achievable_of_strict W hW P hP R₁₀ R₁₁ R₂₀ R₂₂ R₁' R₂'
                  hR10 hR11 hR20 hR22 hR1' hR2'
                  (Or.inr hcov') (Or.inr hA1') (Or.inr hB1') (Or.inr hA2') (Or.inr hB2')
                rwa [heq1, heq2] at hach
    -- Closure: (θ * p.1, θ * p.2) → (p.1, p.2) as θ → 1⁻
    rw [bcCapacityRegion, Metric.mem_closure_iff]
    intro ε hε
    let θ := max ((1 : ℝ) / 2) (1 - ε / (2 * (p.1 + p.2 + 1)))
    have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hθ1 : θ < 1 := by
      dsimp only [θ]
      refine max_lt (by norm_num) ?_
      have : 0 < ε / (2 * (p.1 + p.2 + 1)) := div_pos hε (by linarith)
      linarith
    refine ⟨(θ * p.1, θ * p.2), hscale_ach θ hθ0 hθ1, ?_⟩
    have h1mθ_nn : 0 ≤ 1 - θ := by linarith
    have h1mθ_le : 1 - θ ≤ ε / (2 * (p.1 + p.2 + 1)) := by
      have : 1 - ε / (2 * (p.1 + p.2 + 1)) ≤ θ := le_max_right _ _
      linarith
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, show p.1 - θ * p.1 = (1 - θ) * p.1 by ring,
        abs_of_nonneg (mul_nonneg h1mθ_nn hp1)]
      calc (1 - θ) * p.1
          ≤ (ε / (2 * (p.1 + p.2 + 1))) * p.1 := mul_le_mul_of_nonneg_right h1mθ_le hp1
        _ < (ε / (2 * (p.1 + p.2 + 1))) * (2 * (p.1 + p.2 + 1)) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith))
        _ = ε := div_mul_cancel₀ ε (by linarith)
    · rw [Real.dist_eq, show p.2 - θ * p.2 = (1 - θ) * p.2 by ring,
        abs_of_nonneg (mul_nonneg h1mθ_nn hp2)]
      calc (1 - θ) * p.2
          ≤ (ε / (2 * (p.1 + p.2 + 1))) * p.2 := mul_le_mul_of_nonneg_right h1mθ_le hp2
        _ < (ε / (2 * (p.1 + p.2 + 1))) * (2 * (p.1 + p.2 + 1)) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith))
        _ = ε := div_mul_cancel₀ ε (by linarith)

end OMA.MartonProof

theorem OMA.solution : OMA.R_itp_broadcast_channel_R1.H1 := by
  intro kX kY₁ kY₂ W hW
  exact closure_minimal (fun _ hp => OMA.MartonProof.marton_point_mem_capacity W hW hp) isClosed_closure
