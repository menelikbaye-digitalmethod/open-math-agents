import OMAStatements.S_oeis_a347769

open OMA.S_oeis_a347769

theorem OMA.solution : type_of% @OMA.S_oeis_a347769.main := by
  intro a ⟨h0, h1, hrec⟩
  have hne_prev : ∀ n j, j < n → a j ≠ a n := by
    intro n j hj
    rcases n with _ | _ | n
    · omega
    · rw [show j = 0 by omega, h0, h1]; omega
    · by_cases hex : ∃ i < n + 2, a i = aliquot (a (n + 1))
      · exact ((hrec (n + 2) (by omega)).2 hex).1 j hj
      · push Not at hex; rw [(hrec (n + 2) (by omega)).1 hex]; exact hex j hj
  have hinj : Function.Injective a := fun i j hij => by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hne_prev j i hlt)
    · rfl
    · exact absurd hij.symm (hne_prev i j hgt)
  have hnot_inf_bdd : ∀ (B : ℕ) (S : Set ℕ), S.Infinite → (∀ n ∈ S, a n ≤ B) → False := by
    intro B S hS hbdd
    obtain ⟨t, htS, htcard⟩ := hS.exists_subset_card_eq (B + 2)
    have hsub : t.image a ⊆ Finset.range (B + 1) := fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd n (htS hn)))
    have hle : (t.image a).card ≤ B + 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_range (B + 1))
    rw [Finset.card_image_of_injective t hinj, htcard] at hle; omega
  constructor
  · intro hbij
    by_contra hnotCD; unfold CatalanDickson at hnotCD; push Not at hnotCD
    obtain ⟨n₀, hn₀⟩ := hnotCD
    have horb_inj : ∀ k₁ k₂, k₁ < k₂ → aliquot^[k₁] n₀ ≠ aliquot^[k₂] n₀ := by
      intro k₁ k₂ hlt heq
      let d := k₂ - k₁
      have hd : 0 < d := by omega
      have hper : ∀ q, aliquot^[k₁ + d * q] n₀ = aliquot^[k₁] n₀ := by
        intro q; induction q with
        | zero => simp
        | succ q ih =>
          rw [show k₁ + d * (q + 1) = d + (k₁ + d * q) by ring, Function.iterate_add_apply, ih,
            ← Function.iterate_add_apply, show d + k₁ = k₂ by omega, ← heq]
      have hbdd : ∀ m, aliquot^[m] n₀ ≤ (Finset.range k₂).sup (fun j => aliquot^[j] n₀) := by
        intro m
        by_cases hm : m < k₁
        · exact Finset.le_sup (f := fun j => aliquot^[j] n₀) (Finset.mem_range.mpr (by omega))
        · let q := (m - k₁) / d; let r := (m - k₁) % d
          have hdiv : d * q + r = m - k₁ := Nat.div_add_mod (m - k₁) d
          have hr : r < d := Nat.mod_lt _ hd
          have hval : aliquot^[m] n₀ = aliquot^[k₁ + r] n₀ := by
            rw [show m = r + (k₁ + d * q) by omega, Function.iterate_add_apply, hper q,
              ← Function.iterate_add_apply, add_comm]
          rw [hval]
          exact Finset.le_sup (f := fun j => aliquot^[j] n₀) (Finset.mem_range.mpr (by omega))
      obtain ⟨m, hm⟩ := hn₀ ((Finset.range k₂).sup (fun j => aliquot^[j] n₀))
      exact absurd (hbdd m) (by omega)
    have hno0 : ∀ k, aliquot^[k] n₀ ≠ 0 := fun k hk =>
      horb_inj k (k + 1) (by omega) (by rw [Function.iterate_succ_apply', hk]; simp [aliquot, Nat.properDivisors_zero])
    have hno1 : ∀ k, aliquot^[k] n₀ ≠ 1 := fun k hk =>
      hno0 (k + 1) (by rw [Function.iterate_succ_apply', hk]; simp [aliquot, Nat.properDivisors_one])
    have hnop : ∀ k, ¬ (aliquot^[k] n₀).Prime := fun k hp =>
      hno1 (k + 1) (by rw [Function.iterate_succ_apply']; exact Nat.sum_properDivisors_eq_one_iff_prime.mpr hp)
    classical
    have hex_idx : ∃ i, ∃ k, a i = aliquot^[k] n₀ := let ⟨i, hi⟩ := hbij.2 n₀; ⟨i, 0, hi⟩
    let i₀ := Nat.find hex_idx
    obtain ⟨k₀, hk₀⟩ := Nat.find_spec hex_idx
    have hmin : ∀ i < i₀, ∀ k, a i ≠ aliquot^[k] n₀ := fun i hi k h => Nat.find_min hex_idx hi ⟨k, h⟩
    have hi0_ge2 : 2 ≤ i₀ := by
      have hne0 : i₀ ≠ 0 := fun h => hno0 k₀ (by rw [← hk₀]; change a i₀ = 0; rw [h, h0])
      have hne1 : i₀ ≠ 1 := fun h => hno1 k₀ (by rw [← hk₀]; change a i₀ = 1; rw [h, h1])
      omega
    have hlock : ∀ m, a (i₀ + m) = aliquot^[k₀ + m] n₀ := by
      intro m; induction m using Nat.strong_induction_on with
      | h m ih =>
        rcases m with _ | m
        · simpa using hk₀
        · have hstep : aliquot (a (i₀ + m)) = aliquot^[k₀ + m + 1] n₀ := by
            rw [ih m (by omega), ← Function.iterate_succ_apply' aliquot (k₀ + m) n₀]
          have hfresh : ∀ j < i₀ + m + 1, a j ≠ aliquot (a (i₀ + m + 1 - 1)) := by
            intro j hj; rw [Nat.add_sub_cancel, hstep]
            by_cases hji : j < i₀
            · exact hmin j hji (k₀ + m + 1)
            · have hj' := ih (j - i₀) (by omega)
              rw [show i₀ + (j - i₀) = j by omega] at hj'
              rw [hj']; exact horb_inj _ _ (by omega)
          have hrec' := (hrec (i₀ + m + 1) (by omega)).1 hfresh
          rw [Nat.add_sub_cancel, hstep] at hrec'
          exact hrec'
    obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes ((Finset.range i₀).sup a + 1)
    obtain ⟨j, hj⟩ := hbij.2 p
    by_cases hji : j < i₀
    · have hle : a j ≤ (Finset.range i₀).sup a := Finset.le_sup (f := a) (Finset.mem_range.mpr hji)
      omega
    · have hj' := hlock (j - i₀)
      rw [show i₀ + (j - i₀) = j by omega, hj] at hj'
      exact hnop (k₀ + (j - i₀)) (hj' ▸ hpprime)
  · intro hCD; refine ⟨hinj, fun M => ?_⟩
    by_contra hM; push Not at hM
    let R : Set ℕ := {n | 2 ≤ n ∧ ∃ j < n, a j = aliquot (a (n - 1))}
    have hRinf : R.Infinite := fun hRfin => by
      let N := hRfin.toFinset.sup id + 2
      have hnoR : ∀ k, N + k ∉ R := fun k hk => by
        have hle : N + k ≤ hRfin.toFinset.sup id := Finset.le_sup (f := id) (hRfin.mem_toFinset.mpr hk)
        omega
      have horb : ∀ k, a (N + k) = aliquot^[k] (a N) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          have hfresh : ∀ j < N + k + 1, a j ≠ aliquot (a (N + k + 1 - 1)) := fun j hj heq =>
            hnoR (k + 1) ⟨by omega, j, by omega, by rw [← Nat.add_assoc]; exact heq⟩
          have hstep := (hrec (N + k + 1) (by omega)).1 hfresh
          rw [Nat.add_sub_cancel] at hstep
          rw [← Nat.add_assoc, hstep, ih, Function.iterate_succ_apply']
      obtain ⟨B, hB⟩ := hCD (a N)
      exact hnot_inf_bdd B (Set.range (fun k => N + k))
        (Set.infinite_range_of_injective fun _ _ h => by omega)
        (by rintro _ ⟨k, rfl⟩; rw [horb]; exact hB k)
    exact hnot_inf_bdd M R hRinf fun n ⟨hn2, hex⟩ => ((hrec n hn2).2 hex).2 fun j _ => hM j
