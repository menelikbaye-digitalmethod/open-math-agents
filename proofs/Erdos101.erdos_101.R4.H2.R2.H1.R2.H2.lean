import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R2

namespace OMA.S101ir

open scoped Classical

/-- A proper subspace of `I → ℝ` lies in a hyperplane through the origin. -/
lemma exists_normal {I : Type} [Fintype I] (P : Submodule ℝ (I → ℝ)) (hP : P < ⊤) :
    ∃ a : I → ℝ, a ≠ 0 ∧ ∀ x ∈ P, ∑ j, a j * x j = 0 := by
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top P hP
  have hrep : ∀ x : I → ℝ, f x = ∑ j, f (fun j' => if j = j' then 1 else 0) * x j := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, mul_comm]
  refine ⟨fun j => f (fun j' => if j = j' then 1 else 0), ?_, ?_⟩
  · intro h0
    apply hf
    apply LinearMap.ext
    intro x
    rw [hrep x]
    have hz : ∀ j, f (fun j' => if j = j' then (1 : ℝ) else 0) = 0 := fun j => congrFun h0 j
    simp [hz]
  · intro x hx
    have h1 : f x = 0 := LinearMap.mem_ker.1 (hle hx)
    rw [hrep x] at h1
    exact h1

/-- A tuple of labels is good if it has allowed representatives with independent vectors. -/
def Good {I α β : Type} (B : Finset α) (allowed : α → β → Prop) (v : β → I → ℝ) {k : ℕ}
    (s : Fin k → B) : Prop :=
  ∃ p : Fin k → β, (∀ i, allowed (s i).val (p i)) ∧ LinearIndependent ℝ (fun i => v (p i))

/-- Tuples of labels without independent representatives. -/
noncomputable def badSet {I α β : Type} (B : Finset α) (allowed : α → β → Prop)
    (v : β → I → ℝ) (k : ℕ) : Finset (Fin k → B) :=
  Finset.univ.filter fun s : Fin k → B => ¬ Good B allowed v s

/-- Labels all of whose representatives are orthogonal to `w`. -/
noncomputable def trapped {I α β : Type} [Fintype I] (B : Finset α) (allowed : α → β → Prop)
    (v : β → I → ℝ) (w : I → ℝ) : Finset α :=
  B.filter fun b => ∀ p, allowed b p → ∑ j, w j * v p j = 0

lemma mem_badSet {I α β : Type} {B : Finset α} {allowed : α → β → Prop} {v : β → I → ℝ}
    {k : ℕ} {s : Fin k → B} :
    s ∈ badSet B allowed v k ↔ ¬ Good B allowed v s := by
  simp [badSet]

lemma mem_trapped {I α β : Type} [Fintype I] {B : Finset α} {allowed : α → β → Prop}
    {v : β → I → ℝ} {w : I → ℝ} {b : α} :
    b ∈ trapped B allowed v w ↔ b ∈ B ∧ ∀ p, allowed b p → ∑ j, w j * v p j = 0 := by
  simp [trapped]

lemma bad_zero {I α β : Type} (B : Finset α) (allowed : α → β → Prop) (v : β → I → ℝ) :
    (badSet B allowed v 0).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro s hs
  exact (mem_badSet.1 hs) ⟨fun i => i.elim0, fun i => i.elim0, linearIndependent_empty_type⟩

lemma good_cons {I α β : Type} (B : Finset α) (allowed : α → β → Prop) (v : β → I → ℝ)
    {k : ℕ} (s : Fin (k + 1) → B) (p : Fin k → β)
    (hp : ∀ i, allowed (s i.succ).val (p i))
    (hli : LinearIndependent ℝ (fun i => v (p i))) (q : β) (hq : allowed (s 0).val q)
    (hnot : v q ∉ Submodule.span ℝ (Set.range fun i => v (p i))) :
    Good B allowed v s := by
  refine ⟨Fin.cons q p, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hq
    | succ i => simpa using hp i
  · have h : (fun i => v ((Fin.cons q p : Fin (k + 1) → β) i)) =
        (Fin.cons (v q) (fun i => v (p i)) : Fin (k + 1) → I → ℝ) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [h]
    exact linearIndependent_finCons.2 ⟨hli, hnot⟩

lemma head_injOn {X : Type} (W : Finset X) (k : ℕ) (u : Fin k → W)
    (F : Finset (Fin (k + 1) → W)) (hF : ∀ s ∈ F, Fin.tail s = u) :
    Set.InjOn (fun s : Fin (k + 1) → W => (s 0 : X)) (F : Set (Fin (k + 1) → W)) := by
  intro s hs s' hs' h
  have h1 : Fin.tail s = u := hF s (Finset.mem_coe.1 hs)
  have h2 : Fin.tail s' = u := hF s' (Finset.mem_coe.1 hs')
  have h0 : s 0 = s' 0 := Subtype.ext h
  calc s = Fin.cons (s 0) (Fin.tail s) := (Fin.cons_self_tail s).symm
    _ = Fin.cons (s' 0) (Fin.tail s') := by rw [h0, h1, h2]
    _ = s' := Fin.cons_self_tail s'

lemma fiber_le_card {X : Type} (W : Finset X) (k : ℕ) (u : Fin k → W)
    (F : Finset (Fin (k + 1) → W)) (hF : ∀ s ∈ F, Fin.tail s = u) :
    F.card ≤ W.card := by
  apply Finset.card_le_card_of_injOn (fun s => (s 0 : X))
  · intro s _
    exact Finset.mem_coe.2 (s 0).2
  · exact head_injOn W k u F hF

lemma fiber_le_trap {I α β : Type} [Fintype I] (B : Finset α) (allowed : α → β → Prop)
    (v : β → I → ℝ) (k : ℕ) (hk : k < Fintype.card I) (u : Fin k → B)
    (hu : Good B allowed v u) :
    ∃ w : I → ℝ, w ≠ 0 ∧ ∀ F : Finset (Fin (k + 1) → B),
      (∀ s ∈ F, ¬ Good B allowed v s ∧ Fin.tail s = u) →
        F.card ≤ (trapped B allowed v w).card := by
  obtain ⟨p, hp, hli⟩ := hu
  have hP : Submodule.span ℝ (Set.range fun i => v (p i)) < ⊤ := by
    apply Submodule.lt_top_of_finrank_lt_finrank
    have hr := finrank_range_le_card (R := ℝ) (fun i => v (p i))
    have hr' : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => v (p i))) ≤ k := by
      simpa [Set.finrank] using hr
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  obtain ⟨w, hw, hker⟩ := exists_normal _ hP
  refine ⟨w, hw, ?_⟩
  intro F hF
  apply Finset.card_le_card_of_injOn (fun s => (s 0 : α))
  · intro s hs
    obtain ⟨hbad, htail⟩ := hF s (Finset.mem_coe.1 hs)
    show (s 0 : α) ∈ trapped B allowed v w
    rw [mem_trapped]
    refine ⟨(s 0).2, ?_⟩
    intro q hq
    apply hker
    by_contra hnot
    apply hbad
    refine good_cons B allowed v s p ?_ hli q hq hnot
    intro i
    have hsi : s i.succ = u i := by
      rw [← htail]
      rfl
    rw [hsi]
    exact hp i
  · exact head_injOn B k u F (fun s hs => (hF s hs).2)

lemma card_bad_succ_le {I α β : Type} [Fintype I] (B : Finset α) (allowed : α → β → Prop)
    (v : β → I → ℝ) (M : ℕ)
    (hM : ∀ w : I → ℝ, w ≠ 0 → (trapped B allowed v w).card ≤ M)
    (k : ℕ) (hk : k < Fintype.card I) :
    (badSet B allowed v (k + 1)).card ≤
      (badSet B allowed v k).card * B.card + B.card ^ k * M := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Fin.tail) (t := Finset.univ)
    (by intro s _; simp)]
  rw [← Finset.sum_filter_not_add_sum_filter Finset.univ
    (fun u : Fin k → B => Good B allowed v u)]
  apply add_le_add
  · refine (Finset.sum_le_card_nsmul _ _ _ fun u _ =>
      fiber_le_card B k u _ (fun s hs => (Finset.mem_filter.1 hs).2)).trans ?_
    rw [smul_eq_mul]
    exact le_refl _
  · refine (Finset.sum_le_card_nsmul _ _ M fun u hu => ?_).trans ?_
    · obtain ⟨w, hw, hF⟩ := fiber_le_trap B allowed v k hk u (Finset.mem_filter.1 hu).2
      exact (hF _ (fun s hs => ⟨mem_badSet.1 (Finset.mem_filter.1 hs).1,
        (Finset.mem_filter.1 hs).2⟩)).trans (hM w hw)
    · rw [smul_eq_mul]
      apply Nat.mul_le_mul_right
      calc (Finset.univ.filter fun u : Fin k → B => Good B allowed v u).card
          ≤ Fintype.card (Fin k → B) := Finset.card_le_univ _
        _ = B.card ^ k := by simp

lemma main_bound {I α β : Type} [Fintype I] (B : Finset α) (allowed : α → β → Prop)
    (v : β → I → ℝ) (M : ℕ)
    (hM : ∀ w : I → ℝ, w ≠ 0 → (trapped B allowed v w).card ≤ M) :
    ∀ k : ℕ, k + 1 ≤ Fintype.card I →
      (badSet B allowed v (k + 1)).card ≤ (k + 1) * B.card ^ k * M := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h := card_bad_succ_le B allowed v M hM 0 (by omega)
    rw [bad_zero] at h
    simpa using h
  | succ k ih =>
    intro hk
    have h := card_bad_succ_le B allowed v M hM (k + 1) (by omega)
    have h2 := ih (by omega)
    calc (badSet B allowed v (k + 1 + 1)).card
        ≤ (badSet B allowed v (k + 1)).card * B.card + B.card ^ (k + 1) * M := h
      _ ≤ ((k + 1) * B.card ^ k * M) * B.card + B.card ^ (k + 1) * M :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ h2) _
      _ = (k + 1 + 1) * B.card ^ (k + 1) * M := by ring

lemma exists_max_trapped {I α β : Type} [Fintype I] [Nonempty I] (B : Finset α)
    (allowed : α → β → Prop) (v : β → I → ℝ) :
    ∃ w : I → ℝ, w ≠ 0 ∧ ∀ w' : I → ℝ, w' ≠ 0 →
      (trapped B allowed v w').card ≤ (trapped B allowed v w).card := by
  have hone : (fun _ : I => (1 : ℝ)) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (Classical.arbitrary I)
    simp at h1
  have hne : Set.Nonempty {m : ℕ | ∃ w : I → ℝ, w ≠ 0 ∧ (trapped B allowed v w).card = m} :=
    ⟨_, (fun _ : I => (1 : ℝ)), hone, rfl⟩
  have hbdd : BddAbove {m : ℕ | ∃ w : I → ℝ, w ≠ 0 ∧ (trapped B allowed v w).card = m} := by
    refine ⟨B.card, ?_⟩
    rintro m ⟨w, _, rfl⟩
    exact Finset.card_filter_le _ _
  obtain ⟨w, hw, hwm⟩ := Nat.sSup_mem hne hbdd
  refine ⟨w, hw, fun w' hw' => ?_⟩
  rw [hwm]
  exact le_csSup hbdd ⟨w', hw', rfl⟩

lemma final_bound {I α β : Type} [Fintype I] [Nonempty I] (B : Finset α)
    (allowed : α → β → Prop) (v : β → I → ℝ) (ρ : ℝ)
    (h : ρ * (B.card : ℝ) ^ Fintype.card I ≤
      ((badSet B allowed v (Fintype.card I)).card : ℝ)) :
    ∃ w : I → ℝ, w ≠ 0 ∧
      (ρ / Fintype.card I) * B.card ≤ ((trapped B allowed v w).card : ℝ) := by
  obtain ⟨w, hw, hmax⟩ := exists_max_trapped B allowed v
  refine ⟨w, hw, ?_⟩
  have hn : 0 < Fintype.card I := Fintype.card_pos
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card I = m + 1 := ⟨Fintype.card I - 1, by omega⟩
  have hb := main_bound B allowed v _ hmax m (by omega)
  rw [hm] at h ⊢
  have hbR : ((badSet B allowed v (m + 1)).card : ℝ) ≤
      ((m : ℝ) + 1) * (B.card : ℝ) ^ m * ((trapped B allowed v w).card : ℝ) := by
    exact_mod_cast hb
  rcases B.eq_empty_or_nonempty with hB | hB
  · subst hB
    simp
  · have hN : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
    have hpow : (0 : ℝ) < (B.card : ℝ) ^ m := pow_pos hN m
    have h1 : ρ * (B.card : ℝ) ^ (m + 1) ≤
        ((m : ℝ) + 1) * (B.card : ℝ) ^ m * ((trapped B allowed v w).card : ℝ) := h.trans hbR
    have h2 : (ρ * (B.card : ℝ)) * (B.card : ℝ) ^ m ≤
        (((m : ℝ) + 1) * ((trapped B allowed v w).card : ℝ)) * (B.card : ℝ) ^ m := by
      have e1 : (ρ * (B.card : ℝ)) * (B.card : ℝ) ^ m = ρ * (B.card : ℝ) ^ (m + 1) := by ring
      have e2 : (((m : ℝ) + 1) * ((trapped B allowed v w).card : ℝ)) * (B.card : ℝ) ^ m =
          ((m : ℝ) + 1) * (B.card : ℝ) ^ m * ((trapped B allowed v w).card : ℝ) := by ring
      rw [e1, e2]
      exact h1
    have h3 : ρ * (B.card : ℝ) ≤ ((m : ℝ) + 1) * ((trapped B allowed v w).card : ℝ) :=
      le_of_mul_le_mul_right h2 hpow
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ hm1]
    linarith

lemma card_bad_le {I α β : Type} [Fintype I] (B : Finset α) (allowed : α → β → Prop)
    (v : β → I → ℝ) (T : Finset (I → B))
    (hT : ∀ t ∈ T, ∀ p : I → β, (∀ i, allowed (t i).val (p i)) →
      ¬ LinearIndependent ℝ (fun i => v (p i))) :
    T.card ≤ (badSet B allowed v (Fintype.card I)).card := by
  apply Finset.card_le_card_of_injOn
    (fun (t : I → B) => fun i : Fin (Fintype.card I) => t ((Fintype.equivFin I).symm i))
  · intro t ht
    have hbad := hT t (Finset.mem_coe.1 ht)
    rw [Finset.mem_coe, mem_badSet]
    rintro ⟨p, hp, hli⟩
    apply hbad (fun i => p (Fintype.equivFin I i))
    · intro i
      have hpi := hp (Fintype.equivFin I i)
      simpa using hpi
    · have hc := hli.comp (Fintype.equivFin I) (Fintype.equivFin I).injective
      simpa [Function.comp_def] using hc
  · intro t _ t' _ heq
    funext i
    have hi := congrFun heq (Fintype.equivFin I i)
    simpa using hi

end OMA.S101ir

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2.H2 := by
  intro ι α β _ _ _ B allowed v ρ hρ h
  classical
  refine OMA.S101ir.final_bound B allowed v ρ (h.trans ?_)
  exact Nat.cast_le.mpr (OMA.S101ir.card_bad_le B allowed v _
    (fun t ht => (Finset.mem_filter.1 ht).2))
