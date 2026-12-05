import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H2_R2

/-!
Count prime chains by their terminal prime and distance. The reduction by @Rexarrior and
@bennybuoy supplies the residue observation for multiplication by `A` followed by subtraction
of `1`. Any starting prime hits a multiple of `A - 1` in at most `A - 1` steps. At this positive
step the multiple exceeds `A - 1` and is composite.
-/

open Function

private theorem prime_chain_count (A : ℕ) (hA : 3 ≤ A) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) : T.card ≤ (A - 1) * (T.filter (fun p => A * p - 1 ∉ T)).card := by
  classical
  let M := A - 1
  let f : ℕ → ℕ := fun p => A * p - 1
  have hM : 2 ≤ M := by dsimp [M]; omega
  have hs (p : ℕ) (hp : 2 ≤ p) : M < f p := by
    have hm := Nat.mul_le_mul_left A hp
    dsimp [M, f]
    omega
  have hres_step (p : ℕ) (hp : 2 ≤ p) : (f p + 1) % M = p % M := by
    have hA' : A = M + 1 := by dsimp [M]; omega
    have hpos : 1 ≤ A * p := le_trans (by omega) (Nat.mul_le_mul_left A hp)
    calc
      (f p + 1) % M = (A * p) % M := by simp [f, Nat.sub_add_cancel hpos]
      _ = (M * p + p) % M := by rw [hA', Nat.add_mul, Nat.one_mul]
      _ = p % M := by simp [Nat.add_mod]
  have hit_two (p : ℕ) (hp : 2 ≤ p) (k : ℕ) : 2 ≤ (f^[k]) p := by
    induction k with
    | zero => exact hp
    | succ k ih => rw [iterate_succ_apply']; have h := hs _ ih; omega
  have hres (p : ℕ) (hp : 2 ≤ p) (k : ℕ) : ((f^[k]) p + k) % M = p % M := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply']
      calc
        (f ((f^[k]) p) + (k + 1)) % M = ((f ((f^[k]) p) + 1) + k) % M := by
          congr 1
          omega
        _ = (((f^[k]) p) % M + k % M) % M := by
          rw [Nat.add_mod (f ((f^[k]) p) + 1) k, hres_step _ (hit_two p hp k)]
        _ = p % M := (Nat.add_mod _ _ _).symm.trans ih
  have exitWithin (p : ℕ) (hp : p ∈ T) : ∃ k ≤ M, ¬ (f^[k]) p ∈ T := by
    have hp2 := (hT p hp).two_le
    let k := if p % M = 0 then M else p % M
    have hk : 0 < k ∧ k ≤ M := by
      have hl := Nat.mod_lt p (by omega : 0 < M)
      dsimp [k]
      split <;> omega
    have hkr : k % M = p % M := by
      dsimp [k]
      split <;> simp_all
    have hmul : M ∣ (f^[k]) p := by
      apply Nat.modEq_zero_iff_dvd.mp
      apply Nat.ModEq.add_right_cancel' k
      change ((f^[k]) p + k) % M = (0 + k) % M
      simpa only [zero_add, hkr] using hres p hp2 k
    refine ⟨k, hk.2, fun hkt => ?_⟩
    have hlarge : M < (f^[k]) p := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hj, iterate_succ_apply']
      exact hs _ (hit_two p hp2 j)
    have hprime := hT _ hkt
    exact (hprime.eq_one_or_self_of_dvd M hmul).elim (by omega) (by omega)
  have exit (p : ℕ) (hp : p ∈ T) : ∃ k, ¬ (f^[k]) p ∈ T := by
    obtain ⟨k, _, h⟩ := exitWithin p hp
    exact ⟨k, h⟩
  have exit_bound (p : ℕ) (hp : p ∈ T) : Nat.find (exit p hp) ≤ M := by
    obtain ⟨k, hk, h⟩ := exitWithin p hp
    exact (Nat.find_min' (exit p hp) h).trans hk
  let Tail := T.filter (fun p => f p ∉ T)
  let dest (p : T) : ℕ × ℕ :=
    let k := Nat.find (exit p p.property) - 1
    (k, (f^[k]) p)
  have dest_mem (p : T) : dest p ∈ (Finset.range M).product Tail := by
    let j := Nat.find (exit p p.property)
    have hj : j ≠ 0 := by
      intro eq
      have ht := Nat.find_spec (exit p p.property)
      change ¬ (f^[j]) (p : ℕ) ∈ T at ht
      rw [eq] at ht
      exact ht p.property
    have hl : j - 1 < j := by omega
    have ht : (f^[j - 1]) (p : ℕ) ∈ T := by
      by_contra hn
      exact Nat.find_min (exit p p.property) hl hn
    have hout := Nat.find_spec (exit p p.property)
    change ¬ (f^[j]) (p : ℕ) ∈ T at hout
    rw [show j = (j - 1).succ by omega, iterate_succ_apply'] at hout
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_range.mpr (lt_of_lt_of_le hl (exit_bound p p.property)),
      Finset.mem_filter.mpr ⟨ht, hout⟩⟩
  let embed : T → ((Finset.range M).product Tail) := fun p => ⟨dest p, dest_mem p⟩
  have finj : Injective f := by
    intro p q eq
    dsimp [f] at eq
    by_contra hn
    rcases lt_or_gt_of_ne hn with lt | lt
    · have hstep := Nat.mul_le_mul_left A (show p + 1 ≤ q by omega)
      rw [Nat.mul_add, Nat.mul_one] at hstep
      omega
    · have hstep := Nat.mul_le_mul_left A (show q + 1 ≤ p by omega)
      rw [Nat.mul_add, Nat.mul_one] at hstep
      omega
  have hembed : Injective embed := by
    intro p q h
    have h₁ := congrArg (fun a : ↥((Finset.range M).product Tail) => a.val.1) h
    have h₂ := congrArg (fun a : ↥((Finset.range M).product Tail) => a.val.2) h
    change Nat.find (exit p p.property) - 1 = Nat.find (exit q q.property) - 1 at h₁
    change (f^[Nat.find (exit p p.property) - 1]) (p : ℕ) =
      (f^[Nat.find (exit q q.property) - 1]) (q : ℕ) at h₂
    rw [← h₁] at h₂
    exact Subtype.ext ((finj.iterate _) h₂)
  simpa [M, Tail, f] using Finset.card_le_card_of_injective hembed

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H2_R2.H1 :=
  prime_chain_count
