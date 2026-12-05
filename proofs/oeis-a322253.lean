import OMAStatements.S_oeis_a322253

-- Proof of OEIS A322253: for odd n, a(n) = b(n) = allInterval(n).

namespace OMA.Solution_oeis_a322253

open OMA.S_oeis_a322253

-- Part 1: Sign-flip involution proving a n = b n whenever n is odd.

private def flipFn {n : ℕ} (x : Fin (n + 1)) : Fin (n + 1) :=
  if Even x.val then x else -x

private lemma val_neg_of_ne_zero {n : ℕ} {x : Fin (n + 1)} (hx : x.val ≠ 0) :
    (-x).val = n + 1 - x.val := by
  rw [Fin.val_neg]
  have hne : x ≠ 0 := fun h => hx (by rw [h]; rfl)
  simp [hne]

private lemma flipFn_involutive {n : ℕ} (hn : Odd n) (x : Fin (n + 1)) :
    flipFn (flipFn x) = x := by
  unfold flipFn
  by_cases h : Even x.val
  · simp [h]
  · simp only [if_neg h]
    have hx0 : x.val ≠ 0 := by
      intro h0
      exact h (by rw [h0]; exact ⟨0, rfl⟩)
    have hval : (-x).val = n + 1 - x.val := val_neg_of_ne_zero hx0
    have hodd : ¬ Even (-x).val := by
      rw [hval, Nat.even_iff]
      rw [Nat.even_iff] at h
      rcases hn with ⟨k, rfl⟩
      omega
    simp [hodd]

private def flipPerm {n : ℕ} (hn : Odd n) : Equiv.Perm (Fin (n + 1)) where
  toFun := flipFn
  invFun := flipFn
  left_inv := flipFn_involutive hn
  right_inv := flipFn_involutive hn

private lemma flipPerm_zero {n : ℕ} (hn : Odd n) : flipPerm hn 0 = 0 := by
  change flipFn (0 : Fin (n + 1)) = 0
  simp [flipFn]

private lemma stepS_trans_flip {n : ℕ} (hn : Odd n) (σ : Equiv.Perm (Fin (n + 1))) :
    stepS (σ.trans (flipPerm hn)) = stepP σ := by
  funext j
  simp only [stepS, stepP, Equiv.trans_apply, flipPerm, Equiv.coe_fn_mk, flipFn]
  split_ifs
  · rfl
  · rw [sub_eq_add_neg]

private lemma a_eq_b_of_odd {n : ℕ} (hn : Odd n) : a n = b n := by
  unfold a b
  refine Finset.card_bij (fun σ _ => σ.trans (flipPerm hn)) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    refine ⟨?_, ?_⟩
    · simp [hσ.1, flipPerm_zero]
    · rw [stepS_trans_flip hn σ]
      exact hσ.2
  · intro σ₁ _ σ₂ _ h
    apply Equiv.ext
    intro j
    have hj := congrArg (fun τ : Equiv.Perm (Fin (n + 1)) => flipPerm hn (τ j)) h
    simpa [Equiv.trans_apply, flipPerm, flipFn_involutive hn] using hj
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨τ.trans (flipPerm hn), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hback : (τ.trans (flipPerm hn)).trans (flipPerm hn) = τ := by
        apply Equiv.ext
        intro j
        exact flipFn_involutive hn (τ j)
      refine ⟨?_, ?_⟩
      · simp [hτ.1, flipPerm_zero]
      · have hs := stepS_trans_flip hn (τ.trans (flipPerm hn))
        rw [hback] at hs
        rw [← hs]
        exact hτ.2
    · apply Equiv.ext
      intro j
      exact flipFn_involutive hn (τ j)

-- Part 2: Bijection between all-interval rows and complete stepS arrangements (for all n).

private def diffFn {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Fin (n + 1) → Fin (n + 1) :=
  Fin.cases 0 (fun i : Fin n => π i.castSucc - π i.succ)

private lemma diffFn_injective {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (hπ : Function.Injective (fun i : Fin n => π i.succ - π i.castSucc)) :
    Function.Injective (diffFn π) := by
  intro a b
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => intro _; rfl
    | succ j =>
      intro hab
      simp only [diffFn, Fin.cases_zero, Fin.cases_succ] at hab
      have heq : π j.castSucc = π j.succ := sub_eq_zero.mp hab.symm
      have hval := congrArg Fin.val (π.injective heq)
      simp at hval
  | succ i =>
    induction b using Fin.cases with
    | zero =>
      intro hab
      simp only [diffFn, Fin.cases_zero, Fin.cases_succ] at hab
      have heq : π i.castSucc = π i.succ := sub_eq_zero.mp hab
      have hval := congrArg Fin.val (π.injective heq)
      simp at hval
    | succ j =>
      intro hab
      simp only [diffFn, Fin.cases_succ] at hab
      have hneg : π i.succ - π i.castSucc = π j.succ - π j.castSucc := by
        have h1 := congrArg Neg.neg hab
        simpa [neg_sub] using h1
      exact congrArg Fin.succ (hπ hneg)

private noncomputable def toStepS {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hπ : Function.Injective (fun i : Fin n => π i.succ - π i.castSucc)) :
    Equiv.Perm (Fin (n + 1)) :=
  π.symm.trans (Equiv.ofBijective (diffFn π) (Finite.injective_iff_bijective.mp (diffFn_injective hπ)))

private lemma toStepS_apply_zero {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (h0 : π 0 = 0) (hπ : Function.Injective (fun i : Fin n => π i.succ - π i.castSucc)) :
    toStepS π hπ 0 = 0 := by
  unfold toStepS
  rw [Equiv.trans_apply]
  have hs0 : π.symm 0 = 0 := π.symm_apply_eq.mpr h0.symm
  rw [hs0]
  simp [diffFn]

private lemma stepS_toStepS_succ {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (hπ : Function.Injective (fun i : Fin n => π i.succ - π i.castSucc)) (i : Fin n) :
    stepS (toStepS π hπ) (π i.succ) = π i.castSucc := by
  simp only [stepS, toStepS, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply,
    diffFn, Fin.cases_succ]
  abel

private lemma iter_stepS_toStepS {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (hπ : Function.Injective (fun i : Fin n => π i.succ - π i.castSucc)) :
    ∀ (t : ℕ) (ht : t ≤ n),
      (stepS (toStepS π hπ))^[t] (π ⟨n, Nat.lt_succ_self n⟩) = π ⟨n - t, by omega⟩ := by
  intro t
  induction t with
  | zero =>
    intro _
    simp
  | succ t ih =>
    intro ht
    rw [Function.iterate_succ_apply', ih (by omega)]
    let i : Fin n := ⟨n - (t + 1), by omega⟩
    have hs : (⟨n - t, by omega⟩ : Fin (n + 1)) = i.succ := Fin.ext (by dsimp [i]; omega)
    have hc : i.castSucc = (⟨n - (t + 1), by omega⟩ : Fin (n + 1)) := Fin.ext rfl
    rw [hs, stepS_toStepS_succ hπ i, hc]

private lemma toStepS_complete {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (hπ : Function.Injective (fun i : Fin n => π i.succ - π i.castSucc)) :
    Complete (stepS (toStepS π hπ)) := by
  refine ⟨π ⟨n, Nat.lt_succ_self n⟩, ?_⟩
  intro t₁ t₂ h
  dsimp at h
  have h1 := iter_stepS_toStepS hπ t₁.val (Nat.lt_succ_iff.mp t₁.isLt)
  have h2 := iter_stepS_toStepS hπ t₂.val (Nat.lt_succ_iff.mp t₂.isLt)
  rw [h1, h2] at h
  have hv := congrArg Fin.val (π.injective h)
  dsimp at hv
  exact Fin.ext (by omega)

private lemma not_in_range_stepS_toStepS {n : ℕ} (hn : 0 < n) {π : Equiv.Perm (Fin (n + 1))}
    (h0 : π 0 = 0) (hπ : Function.Injective (fun i : Fin n => π i.succ - π i.castSucc))
    (y : Fin (n + 1)) :
    stepS (toStepS π hπ) y ≠ π ⟨n, Nat.lt_succ_self n⟩ := by
  obtain ⟨j, rfl⟩ := π.surjective y
  refine Fin.cases ?_ (fun i => ?_) j
  · have hz : stepS (toStepS π hπ) (π 0) = π 0 := by
      rw [h0, stepS, toStepS_apply_zero h0 hπ, add_zero]
    rw [hz]
    intro heq
    have hv := congrArg Fin.val (π.injective heq)
    simp at hv
    omega
  · rw [stepS_toStepS_succ hπ i]
    intro heq
    have hv := congrArg Fin.val (π.injective heq)
    dsimp at hv
    omega

private lemma b_eq_allInterval (n : ℕ) : b n = allInterval n := by
  symm
  unfold allInterval b
  refine Finset.card_bij
    (fun π (hπ : π ∈ Finset.univ.filter _) =>
      toStepS π (Finset.mem_filter.mp hπ).2.2) ?_ ?_ ?_
  · intro π hπ
    have hp := (Finset.mem_filter.mp hπ).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨toStepS_apply_zero hp.1 hp.2, toStepS_complete hp.2⟩
  · intro π₁ hπ₁ π₂ hπ₂ hEq
    have hp₁ := (Finset.mem_filter.mp hπ₁).2
    have hp₂ := (Finset.mem_filter.mp hπ₂).2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Equiv.ext fun _ => Fin.ext (by omega)
    · have hs : π₁ ⟨n, Nat.lt_succ_self n⟩ = π₂ ⟨n, Nat.lt_succ_self n⟩ := by
        obtain ⟨k, hk⟩ := π₂.surjective (π₁ ⟨n, Nat.lt_succ_self n⟩)
        let t : ℕ := n - k.val
        have ht : t ≤ n := Nat.sub_le n k.val
        have hk_eq : (⟨n - t, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp [t]; omega)
        have hit := iter_stepS_toStepS hp₂.2 t ht
        rw [hk_eq, hk, ← hEq] at hit
        cases ht0 : t with
        | zero =>
          rw [ht0] at hit
          simpa using hit.symm
        | succ t' =>
          rw [ht0, Function.iterate_succ_apply'] at hit
          exact absurd hit (not_in_range_stepS_toStepS hn hp₁.1 hp₁.2 _)
      apply Equiv.ext
      intro j
      have h1 := iter_stepS_toStepS hp₁.2 (n - j.val) (Nat.sub_le n j.val)
      have h2 := iter_stepS_toStepS hp₂.2 (n - j.val) (Nat.sub_le n j.val)
      have hj : (⟨n - (n - j.val), by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; omega)
      rw [hj] at h1 h2
      rw [← h1, ← h2, hEq, hs]
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rcases hσ with ⟨hσ0, s, hs⟩
    let orb : Fin (n + 1) → Fin (n + 1) := fun t => (stepS σ)^[t.val] s
    have horb_bij : Function.Bijective orb := Finite.injective_iff_bijective.mp hs
    let orbPerm : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective orb horb_bij
    have horb_end : orb ⟨n, Nat.lt_succ_self n⟩ = 0 := by
      obtain ⟨t0, ht0⟩ := horb_bij.2 0
      by_cases hlt : t0.val < n
      · exfalso
        have hstep : orb ⟨t0.val + 1, by omega⟩ = orb t0 := by
          change (stepS σ)^[t0.val + 1] s = orb t0
          rw [Function.iterate_succ_apply']
          change stepS σ (orb t0) = orb t0
          rw [ht0, stepS, hσ0, add_zero]
        have heq := congrArg Fin.val (hs hstep)
        dsimp at heq
        omega
      · have htn : t0 = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
        rwa [← htn]
    let π : Equiv.Perm (Fin (n + 1)) := Fin.revPerm.trans orbPerm
    have hπ0 : π 0 = 0 := by
      simp only [π, Equiv.trans_apply, Fin.revPerm_apply, orbPerm, Equiv.ofBijective_apply]
      have hr0 : Fin.rev (0 : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp)
      rw [hr0, horb_end]
    have hπ_step : ∀ i : Fin n, π i.castSucc = π i.succ + σ (π i.succ) := by
      intro i
      simp only [π, Equiv.trans_apply, Fin.revPerm_apply, orbPerm, Equiv.ofBijective_apply, orb]
      have hval : (Fin.rev i.castSucc).val = (Fin.rev i.succ).val + 1 := by
        simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
        omega
      rw [hval, Function.iterate_succ_apply', stepS]
    have hπ_diff : ∀ i : Fin n, π i.castSucc - π i.succ = σ (π i.succ) := by
      intro i
      rw [hπ_step i]
      abel
    have hπ_inj : Function.Injective (fun i : Fin n => π i.succ - π i.castSucc) := by
      intro i j h
      have h1 : -(π i.succ - π i.castSucc) = -(π j.succ - π j.castSucc) := congrArg Neg.neg h
      simp only [neg_sub, hπ_diff] at h1
      exact Fin.succ_injective _ (π.injective (σ.injective h1))
    refine ⟨π, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hπ0, hπ_inj⟩
    · apply Equiv.ext
      intro x
      obtain ⟨j, rfl⟩ := π.surjective x
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [toStepS, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply,
          diffFn, Fin.cases_zero, hπ0, hσ0]
      · simp only [toStepS, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply,
          diffFn, Fin.cases_succ, hπ_diff]

private theorem main_proof : type_of% @OMA.S_oeis_a322253.main := by
  refine ⟨?_, ?_⟩
  · intro k hk
    have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
    rw [a_eq_b_of_odd hodd, b_eq_allInterval, A141599]
  · intro n hn
    rw [b_eq_allInterval, A141599]
    rcases hn with ⟨m, rfl⟩
    congr 1
    omega

end OMA.Solution_oeis_a322253

theorem OMA.solution : type_of% @OMA.S_oeis_a322253.main :=
  OMA.Solution_oeis_a322253.main_proof
