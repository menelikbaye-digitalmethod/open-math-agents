import OMAStatements.S_oeis_a339148

/-!
# Disproof of the conjectured growth rate of OEIS A339148 (Insulated primes)

We show that the insulated primes have positive lower density among all primes:
there exists `c₃ > 0` such that for all sufficiently large `X`,
`Nat.count Insulated (X + 1) ≥ c₃ * X / Real.log X`.
This contradicts `a(n) ~ c * n^(1 + ε)` for `c, ε > 0`.
-/

open scoped BigOperators ArithmeticFunction.Moebius

namespace OMA.S_oeis_a339148_proof

open OMA.S_oeis_a339148

section BasicPrimeGaps

/-- The `i`-th prime gap `P (i + 1) - P i`. -/
private noncomputable def gap (i : ℕ) : ℕ := P (i + 1) - P i

private lemma P_prime (i : ℕ) : (P i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma P_strictMono : StrictMono P :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma P_zero : P 0 = 2 := by
  simp [P, Nat.nth_prime_zero_eq_two]

private lemma P_odd {i : ℕ} (hi : 1 ≤ i) : Odd (P i) := by
  refine (P_prime i).odd_of_ne_two ?_
  have hlt : P 0 < P i := P_strictMono (by omega)
  rw [P_zero] at hlt
  omega

private lemma gap_pos (i : ℕ) : 0 < gap i := by
  have hlt : P i < P (i + 1) := P_strictMono (Nat.lt_succ_self i)
  unfold gap
  omega

private lemma P_add_gap (i : ℕ) : P i + gap i = P (i + 1) := by
  have hle : P i ≤ P (i + 1) := (P_strictMono (Nat.lt_succ_self i)).le
  unfold gap
  omega

private lemma gap_even {i : ℕ} (hi : 1 ≤ i) : Even (gap i) := by
  have h1 : Odd (P i) := P_odd hi
  have h2 : Odd (P (i + 1)) := P_odd (by omega)
  have hle : P i ≤ P (i + 1) := (P_strictMono (Nat.lt_succ_self i)).le
  unfold gap
  rcases h1 with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  refine ⟨b - a, ?_⟩
  omega

private lemma two_le_gap {i : ℕ} (hi : 1 ≤ i) : 2 ≤ gap i := by
  have hpos := gap_pos i
  rcases gap_even hi with ⟨k, hk⟩
  omega

private lemma D_eq_min {i : ℕ} (hi : 1 ≤ i) : D i = min (gap i - 1) (gap (i - 1)) := by
  have hne : i ≠ 0 := by omega
  unfold D gap
  rw [if_neg hne]
  have h1 : i - 1 + 1 = i := by omega
  rw [h1]

private lemma sum_gap_add_two (N : ℕ) : ∑ i ∈ Finset.range N, gap i + 2 = P N := by
  induction N with
  | zero => simp [P_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, P_add_gap]

private lemma sum_gap_le (N : ℕ) : ∑ i ∈ Finset.range N, gap i ≤ P N := by
  have h := sum_gap_add_two N
  omega

private lemma D_succ_ne_of_even {i : ℕ} (hi : 2 ≤ i) (he : Even (D i)) : D (i + 1) ≠ D i := by
  have hi1 : 1 ≤ i := by omega
  have hD : D i = min (gap i - 1) (gap (i - 1)) := D_eq_min hi1
  have hge_i : 2 ≤ gap i := two_le_gap hi1
  have hodd_i : Odd (gap i - 1) := by
    rcases gap_even hi1 with ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    omega
  have hne1 : D i ≠ gap i - 1 := by
    intro h
    rw [h] at he
    exact (Nat.not_odd_iff_even.mpr he) hodd_i
  have hmin : D i = gap (i - 1) := by
    rw [hD]
    rcases min_cases (gap i - 1) (gap (i - 1)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · exfalso; exact hne1 (hD.trans hm)
    · exact hm
  have hlt : D i < gap i := by
    have hle : D i ≤ gap i - 1 := by rw [hD]; exact min_le_left _ _
    omega
  have hD_succ : D (i + 1) = min (gap (i + 1) - 1) (gap i) := by
    simpa using D_eq_min (i := i + 1) (by omega)
  have hodd_succ : Odd (gap (i + 1) - 1) := by
    have hge_succ : 2 ≤ gap (i + 1) := two_le_gap (i := i + 1) (by omega)
    rcases gap_even (i := i + 1) (by omega) with ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    omega
  intro heq
  rw [hD_succ] at heq
  rcases min_cases (gap (i + 1) - 1) (gap i) with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm] at heq
    rw [heq] at hodd_succ
    exact (Nat.not_odd_iff_even.mpr he) hodd_succ
  · rw [hm] at heq
    omega

private lemma gap_eq_of_D_eq_succ {i : ℕ} (hi : 2 ≤ i) (h : D i = D (i + 1)) :
    gap i = gap (i + 1) := by
  have hnot_even : ¬ Even (D i) := fun he => D_succ_ne_of_even hi he h.symm
  have hodd_D : Odd (D i) := Nat.not_even_iff_odd.mp hnot_even
  have hodd_Dsucc : Odd (D (i + 1)) := by rwa [← h]
  have hD1 : D i = min (gap i - 1) (gap (i - 1)) := D_eq_min (by omega)
  have hD2 : D (i + 1) = min (gap (i + 1) - 1) (gap i) := by
    simpa using D_eq_min (i := i + 1) (by omega)
  have hev_prev : Even (gap (i - 1)) := gap_even (by omega)
  have hev_curr : Even (gap i) := gap_even (by omega)
  have h1 : D i = gap i - 1 := by
    rw [hD1] at hodd_D ⊢
    rcases min_cases (gap i - 1) (gap (i - 1)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact hm
    · exfalso; rw [hm] at hodd_D; exact (Nat.not_even_iff_odd.mpr hodd_D) hev_prev
  have h2 : D (i + 1) = gap (i + 1) - 1 := by
    rw [hD2] at hodd_Dsucc ⊢
    rcases min_cases (gap (i + 1) - 1) (gap i) with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact hm
    · exfalso; rw [hm] at hodd_Dsucc; exact (Nat.not_even_iff_odd.mpr hodd_Dsucc) hev_curr
  have hg1 : 2 ≤ gap i := two_le_gap (by omega)
  have hg2 : 2 ≤ gap (i + 1) := two_le_gap (by omega)
  omega

private lemma P_nth_primeCounting_sub_one_le {X : ℕ} (hX : 2 ≤ X) :
    P (Nat.primeCounting X - 1) ≤ X := by
  have hpos : 0 < Nat.count Nat.Prime (X + 1) := by
    rw [Nat.count_eq_card_filter_range]
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
  have hlt : Nat.primeCounting X - 1 < Nat.count Nat.Prime (X + 1) := by
    rw [Nat.primeCounting, Nat.primeCounting']
    omega
  have hp : P (Nat.primeCounting X - 1) < X + 1 := Nat.nth_lt_of_lt_count hlt
  omega

end BasicPrimeGaps

section ValleyDecomposition

private lemma sum_sub_two_mono_aux {f : ℕ → ℕ} (u : ℕ) :
    ∀ k : ℕ,
      (∀ x y, u ≤ x → x ≤ y → y ≤ u + 2 + k → f x ≤ f y) →
      ∑ j ∈ Finset.Ico u (u + 1 + k), (f (j + 2) - f j) + f u + f (u + 1) =
        f (u + 1 + k) + f (u + 2 + k)
  | 0, hf => by
    have hle : f u ≤ f (u + 2) := hf u (u + 2) le_rfl (by omega) le_rfl
    simp only [add_zero]
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
    omega
  | k + 1, hf => by
    have ih := sum_sub_two_mono_aux u k (fun x y hx hxy hy => hf x y hx hxy (by omega))
    have hle : f (u + 1 + k) ≤ f (u + 2 + (k + 1)) :=
      hf (u + 1 + k) (u + 2 + (k + 1)) (by omega) (by omega) le_rfl
    rw [show u + 1 + (k + 1) = (u + 1 + k) + 1 by omega]
    rw [Finset.sum_Ico_succ_top (by omega)]
    rw [show u + 1 + k + 2 = u + 2 + (k + 1) by omega]
    rw [show u + 1 + k + 1 = u + 2 + k by omega]
    omega

private lemma sum_sub_two_mono {f : ℕ → ℕ} {u n : ℕ} (hun : u + 2 ≤ n)
    (hf : ∀ x y, u ≤ x → x ≤ y → y ≤ n → f x ≤ f y) :
    ∑ j ∈ Finset.Ico u (n - 1), (f (j + 2) - f j) + f u + f (u + 1) = f (n - 1) + f n := by
  obtain ⟨k, hk⟩ : ∃ k, n = u + 2 + k := ⟨n - (u + 2), by omega⟩
  subst hk
  simpa [show u + 2 + k - 1 = u + 1 + k by omega] using sum_sub_two_mono_aux u k hf

private lemma sum_sub_two_anti_aux {f : ℕ → ℕ} (u : ℕ) :
    ∀ k : ℕ,
      (∀ x y, u ≤ x → x ≤ y → y ≤ u + 2 + k → f y ≤ f x) →
      ∑ j ∈ Finset.Ico u (u + 1 + k), (f j - f (j + 2)) + f (u + 1 + k) + f (u + 2 + k) =
        f u + f (u + 1)
  | 0, hf => by
    have hle : f (u + 2) ≤ f u := hf u (u + 2) le_rfl (by omega) le_rfl
    simp only [add_zero]
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
    omega
  | k + 1, hf => by
    have ih := sum_sub_two_anti_aux u k (fun x y hx hxy hy => hf x y hx hxy (by omega))
    have hle : f (u + 2 + (k + 1)) ≤ f (u + 1 + k) :=
      hf (u + 1 + k) (u + 2 + (k + 1)) (by omega) (by omega) le_rfl
    rw [show u + 1 + (k + 1) = (u + 1 + k) + 1 by omega]
    rw [Finset.sum_Ico_succ_top (by omega)]
    rw [show u + 1 + k + 2 = u + 2 + (k + 1) by omega]
    rw [show u + 1 + k + 1 = u + 2 + k by omega]
    omega

private lemma sum_sub_two_anti {f : ℕ → ℕ} {u n : ℕ} (hun : u + 2 ≤ n)
    (hf : ∀ x y, u ≤ x → x ≤ y → y ≤ n → f y ≤ f x) :
    ∑ j ∈ Finset.Ico u (n - 1), (f j - f (j + 2)) + f (n - 1) + f n = f u + f (u + 1) := by
  obtain ⟨k, hk⟩ : ∃ k, n = u + 2 + k := ⟨n - (u + 2), by omega⟩
  subst hk
  simpa [show u + 2 + k - 1 = u + 1 + k by omega] using sum_sub_two_anti_aux u k hf

private lemma card_jumps_mono {f : ℕ → ℕ} {u v M H : ℕ} (hH : 0 < H)
    (hf : ∀ x y, u ≤ x → x ≤ y → y ≤ v → f x ≤ f y) :
    ((Finset.Ico u v).filter
      (fun j => j + 2 ≤ v ∧ f j ≤ M ∧ f (j + 2) ≤ M ∧ H < f (j + 2) - f j)).card
      ≤ 2 * M / H := by
  set S := (Finset.Ico u v).filter
    (fun j => j + 2 ≤ v ∧ f j ≤ M ∧ f (j + 2) ≤ M ∧ H < f (j + 2) - f j)
  by_cases hS : S.Nonempty
  · set m := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    have hm_prop := Finset.mem_filter.mp hm_mem
    have hm_ico := Finset.mem_Ico.mp hm_prop.1
    set v' := m + 2
    have hv' : v' ≤ v := hm_prop.2.1
    have huv' : u + 2 ≤ v' := by omega
    have hsub : S ⊆ Finset.Ico u (v' - 1) := by
      intro j hj
      have hj_le : j ≤ m := Finset.le_max' S j hj
      have hj_u : u ≤ j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
      exact Finset.mem_Ico.mpr ⟨hj_u, by omega⟩
    have hsum1 : S.card * H ≤ ∑ j ∈ S, (f (j + 2) - f j) := by
      calc S.card * H = ∑ _j ∈ S, H := by simp
        _ ≤ ∑ j ∈ S, (f (j + 2) - f j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact (Finset.mem_filter.mp hj).2.2.2.2.le
    have hsum2 : ∑ j ∈ S, (f (j + 2) - f j) ≤ ∑ j ∈ Finset.Ico u (v' - 1), (f (j + 2) - f j) :=
      Finset.sum_le_sum_of_subset hsub
    have htel := sum_sub_two_mono huv' (fun x y hx hxy hy => hf x y hx hxy (hy.trans hv'))
    have hfv' : f v' ≤ M := hm_prop.2.2.2.1
    have hfv'1 : f (v' - 1) ≤ f v' := hf (v' - 1) v' (by omega) (by omega) hv'
    have hle_2M : S.card * H ≤ 2 * M := by omega
    exact (Nat.le_div_iff_mul_le hH).mpr hle_2M
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

private lemma card_jumps_anti {f : ℕ → ℕ} {u v M H : ℕ} (hH : 0 < H)
    (hf : ∀ x y, u ≤ x → x ≤ y → y ≤ v → f y ≤ f x) :
    ((Finset.Ico u v).filter
      (fun j => j + 2 ≤ v ∧ f j ≤ M ∧ f (j + 2) ≤ M ∧ H < f j - f (j + 2))).card
      ≤ 2 * M / H := by
  set S := (Finset.Ico u v).filter
    (fun j => j + 2 ≤ v ∧ f j ≤ M ∧ f (j + 2) ≤ M ∧ H < f j - f (j + 2))
  by_cases hS : S.Nonempty
  · set u' := S.min' hS
    have hu'_mem : u' ∈ S := Finset.min'_mem S hS
    have hu'_prop := Finset.mem_filter.mp hu'_mem
    have hu'_ico := Finset.mem_Ico.mp hu'_prop.1
    have hu'v : u' + 2 ≤ v := hu'_prop.2.1
    have hsub : S ⊆ Finset.Ico u' (v - 1) := by
      intro j hj
      have hj_ge : u' ≤ j := Finset.min'_le S j hj
      have hj_v : j + 2 ≤ v := (Finset.mem_filter.mp hj).2.1
      exact Finset.mem_Ico.mpr ⟨hj_ge, by omega⟩
    have hsum1 : S.card * H ≤ ∑ j ∈ S, (f j - f (j + 2)) := by
      calc S.card * H = ∑ _j ∈ S, H := by simp
        _ ≤ ∑ j ∈ S, (f j - f (j + 2)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact (Finset.mem_filter.mp hj).2.2.2.2.le
    have hsum2 : ∑ j ∈ S, (f j - f (j + 2)) ≤ ∑ j ∈ Finset.Ico u' (v - 1), (f j - f (j + 2)) :=
      Finset.sum_le_sum_of_subset hsub
    have htel := sum_sub_two_anti hu'v (fun x y hx hxy hy => hf x y (hu'_ico.1.trans hx) hxy hy)
    have hfu' : f u' ≤ M := hu'_prop.2.2.1
    have hfu'1 : f (u' + 1) ≤ f u' := hf u' (u' + 1) hu'_ico.1 (by omega) (by omega)
    have hle_2M : S.card * H ≤ 2 * M := by omega
    exact (Nat.le_div_iff_mul_le hH).mpr hle_2M
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

private lemma valley_anti_left {f : ℕ → ℕ} {a b m : ℕ}
    (hm_le : m ≤ b)
    (hmin : ∀ j ∈ Finset.Ico (a + 1) b, j < m → ¬ f j < f (j + 1)) :
    ∀ x y, a + 1 ≤ x → x ≤ y → y ≤ m → f y ≤ f x := by
  intro x y hx hxy hym
  obtain ⟨k, hk⟩ : ∃ k, y = x + k := ⟨y - x, by omega⟩
  subst hk
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : f (x + k) ≤ f x := ih (by omega) (by omega)
    have hnot : ¬ f (x + k) < f (x + k + 1) :=
      hmin (x + k) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega)
    have h2 : f (x + (k + 1)) ≤ f (x + k) := by
      rw [show x + (k + 1) = x + k + 1 by omega]
      omega
    exact h2.trans h1

private lemma valley_mono_right_step {f : ℕ → ℕ} {a b m : ℕ}
    (hma : a + 1 ≤ m)
    (hm_step : m < b → f m < f (m + 1))
    (hno : ∀ j ∈ Finset.Ioo a b, f j ≠ f (j + 1) ∧ ¬ (f (j - 1) < f j ∧ f (j + 1) < f j)) :
    ∀ k : ℕ, m + k + 1 ≤ b → f (m + k) < f (m + k + 1)
  | 0, hk => by simpa using hm_step (by omega)
  | k + 1, hk => by
    have ih := valley_mono_right_step hma hm_step hno k (by omega)
    have hmem : m + k + 1 ∈ Finset.Ioo a b := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    obtain ⟨hne, hnopeak⟩ := hno (m + k + 1) hmem
    have h1 : f (m + k + 1 - 1) < f (m + k + 1) := by simpa using ih
    rw [show m + (k + 1) = m + k + 1 by omega]
    by_contra hle
    have hlt : f (m + k + 1 + 1) < f (m + k + 1) := by omega
    exact hnopeak ⟨h1, hlt⟩

private lemma valley_mono_right {f : ℕ → ℕ} {a b m : ℕ}
    (hma : a + 1 ≤ m)
    (hm_step : m < b → f m < f (m + 1))
    (hno : ∀ j ∈ Finset.Ioo a b, f j ≠ f (j + 1) ∧ ¬ (f (j - 1) < f j ∧ f (j + 1) < f j)) :
    ∀ x y, m ≤ x → x ≤ y → y ≤ b → f x ≤ f y := by
  intro x y hx hxy hyb
  obtain ⟨k, hk⟩ : ∃ k, y = x + k := ⟨y - x, by omega⟩
  subst hk
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : f x ≤ f (x + k) := ih (by omega) (by omega)
    obtain ⟨d, hd⟩ : ∃ d, x + k = m + d := ⟨x + k - m, by omega⟩
    have hstep := valley_mono_right_step hma hm_step hno d (by omega)
    have h2 : f (x + k) ≤ f (x + (k + 1)) := by
      rw [show x + (k + 1) = x + k + 1 by omega, hd]
      exact hstep.le
    exact h1.trans h2

private noncomputable def valleyJumps (f : ℕ → ℕ) (M H a b : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter
    (fun j => j + 2 < b ∧ f j ≤ M ∧ f (j + 2) ≤ M ∧ H < Int.natAbs ((f (j + 2) : ℤ) - f j))

private noncomputable def valleyPeaks (f : ℕ → ℕ) (a b : ℕ) : Finset ℕ :=
  (Finset.Ioo a b).filter (fun j => f j = f (j + 1) ∨ (f (j - 1) < f j ∧ f (j + 1) < f j))

private lemma card_jumps_valley {f : ℕ → ℕ} {a b M H : ℕ} (hH : 0 < H)
    (hno : ∀ j ∈ Finset.Ioo a b, f j ≠ f (j + 1) ∧ ¬ (f (j - 1) < f j ∧ f (j + 1) < f j)) :
    (valleyJumps f M H a b).card ≤ 2 * (2 * M / H) + 2 := by
  by_cases hab : b ≤ a + 2
  · have hempty : valleyJumps f M H a b = ∅ := by
      ext j
      simp only [valleyJumps, Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false,
        not_and]
      intro hj1 hj2
      omega
    rw [hempty, Finset.card_empty]
    omega
  have ha1b : a + 1 ≤ b := by omega
  set T := (Finset.Ico (a + 1) b).filter (fun j => f j < f (j + 1))
  set m := if hT : T.Nonempty then T.min' hT else b
  have hm_ge : a + 1 ≤ m := by
    dsimp [m]
    split_ifs with hT
    · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem T hT)).1).1
    · exact ha1b
  have hm_le : m ≤ b := by
    dsimp [m]
    split_ifs with hT
    · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem T hT)).1).2.le
    · exact le_rfl
  have hmin : ∀ j ∈ Finset.Ico (a + 1) b, j < m → ¬ f j < f (j + 1) := by
    intro j hj hj_lt hfj
    have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hj, hfj⟩
    dsimp [m] at hj_lt
    split_ifs at hj_lt with hT
    · exact (Finset.min'_le T j hjT).not_gt hj_lt
    · exact hT ⟨j, hjT⟩
  have hm_step : m < b → f m < f (m + 1) := by
    intro hmb
    dsimp [m] at hmb ⊢
    split_ifs at hmb ⊢ with hT
    · exact (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
    · omega
  have hanti : ∀ x y, a + 1 ≤ x → x ≤ y → y ≤ m → f y ≤ f x :=
    valley_anti_left hm_le hmin
  have hmono : ∀ x y, m ≤ x → x ≤ y → y ≤ b → f x ≤ f y :=
    valley_mono_right hm_ge hm_step hno
  set S_anti := (Finset.Ico (a + 1) m).filter
    (fun j => j + 2 ≤ m ∧ f j ≤ M ∧ f (j + 2) ≤ M ∧ H < f j - f (j + 2))
  set S_mono := (Finset.Ico m b).filter
    (fun j => j + 2 ≤ b ∧ f j ≤ M ∧ f (j + 2) ≤ M ∧ H < f (j + 2) - f j)
  have hsub : valleyJumps f M H a b ⊆ {a} ∪ {m - 1} ∪ S_anti ∪ S_mono := by
    intro j hj
    simp only [valleyJumps, Finset.mem_filter, Finset.mem_Ico] at hj
    rcases hj with ⟨⟨haj, hjb⟩, hj2b, hfj, hfj2, hjH⟩
    by_cases hja : j = a
    · subst hja; simp
    have ha1j : a + 1 ≤ j := by omega
    by_cases hjm : j + 2 ≤ m
    · have hle : f (j + 2) ≤ f j := hanti j (j + 2) ha1j (by omega) hjm
      have hnat : Int.natAbs ((f (j + 2) : ℤ) - f j) = f j - f (j + 2) := by omega
      rw [hnat] at hjH
      have hj_anti : j ∈ S_anti :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha1j, by omega⟩, hjm, hfj, hfj2, hjH⟩
      simp [hj_anti]
    · by_cases hmj : m ≤ j
      · have hle : f j ≤ f (j + 2) := hmono j (j + 2) hmj (by omega) (by omega)
        have hnat : Int.natAbs ((f (j + 2) : ℤ) - f j) = f (j + 2) - f j := by omega
        rw [hnat] at hjH
        have hj_mono : j ∈ S_mono :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hmj, hjb⟩, by omega, hfj, hfj2, hjH⟩
        simp [hj_mono]
      · have hjm1 : j = m - 1 := by omega
        subst hjm1
        simp
  have hc_anti : S_anti.card ≤ 2 * M / H := card_jumps_anti hH hanti
  have hc_mono : S_mono.card ≤ 2 * M / H := card_jumps_mono hH hmono
  calc (valleyJumps f M H a b).card
      ≤ ({a} ∪ {m - 1} ∪ S_anti ∪ S_mono).card := Finset.card_le_card hsub
    _ ≤ ({a} : Finset ℕ).card + ({m - 1} : Finset ℕ).card + S_anti.card + S_mono.card := by
      have h1 := Finset.card_union_le ({a} ∪ {m - 1} ∪ S_anti) S_mono
      have h2 := Finset.card_union_le ({a} ∪ {m - 1}) S_anti
      have h3 := Finset.card_union_le ({a} : Finset ℕ) {m - 1}
      omega
    _ ≤ 1 + 1 + 2 * M / H + 2 * M / H := by simp only [Finset.card_singleton]; omega
    _ = 2 * (2 * M / H) + 2 := by omega

private lemma card_jumps_le_of_peaks_aux (f : ℕ → ℕ) (M H : ℕ) (hH : 0 < H) :
    ∀ n : ℕ, ∀ a b : ℕ, (valleyPeaks f a b).card ≤ n →
      (valleyJumps f M H a b).card + 2 ≤ ((valleyPeaks f a b).card + 1) * (2 * (2 * M / H) + 4)
  | n, a, b, hn => by
    by_cases hzero : (valleyPeaks f a b).card = 0
    · have hempty : valleyPeaks f a b = ∅ := Finset.card_eq_zero.mp hzero
      have hno : ∀ j ∈ Finset.Ioo a b,
          f j ≠ f (j + 1) ∧ ¬ (f (j - 1) < f j ∧ f (j + 1) < f j) := by
        intro j hj
        by_contra hbad
        have hj_mem : j ∈ valleyPeaks f a b := by
          refine Finset.mem_filter.mpr ⟨hj, ?_⟩
          tauto
        rw [hempty] at hj_mem
        simp at hj_mem
      have hv := card_jumps_valley (M := M) hH hno
      rw [hzero]
      omega
    · have hpos : (valleyPeaks f a b).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
      obtain ⟨p, hp⟩ := hpos
      have hp_mem := Finset.mem_filter.mp hp
      have hp_ioo := Finset.mem_Ioo.mp hp_mem.1
      have hsub1 : valleyPeaks f a p ⊆ (valleyPeaks f a b).erase p := by
        intro j hj
        have hj_mem := Finset.mem_filter.mp hj
        have hj_ioo := Finset.mem_Ioo.mp hj_mem.1
        exact Finset.mem_erase.mpr
          ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hj_ioo.1, by omega⟩, hj_mem.2⟩⟩
      have hsub2 : valleyPeaks f p b ⊆ (valleyPeaks f a b).erase p := by
        intro j hj
        have hj_mem := Finset.mem_filter.mp hj
        have hj_ioo := Finset.mem_Ioo.mp hj_mem.1
        exact Finset.mem_erase.mpr
          ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hj_ioo.2⟩, hj_mem.2⟩⟩
      have hdisj : Disjoint (valleyPeaks f a p) (valleyPeaks f p b) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have h1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hj1).1).2
        have h2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hj2).1).1
        omega
      have hcard_union :
          (valleyPeaks f a p).card + (valleyPeaks f p b).card ≤ (valleyPeaks f a b).card - 1 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        calc (valleyPeaks f a p ∪ valleyPeaks f p b).card
            ≤ ((valleyPeaks f a b).erase p).card :=
              Finset.card_le_card (Finset.union_subset hsub1 hsub2)
          _ = (valleyPeaks f a b).card - 1 := Finset.card_erase_of_mem hp
      obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have ih1 := card_jumps_le_of_peaks_aux f M H hH n' a p (by omega)
      have ih2 := card_jumps_le_of_peaks_aux f M H hH n' p b (by omega)
      have hj_sub :
          valleyJumps f M H a b ⊆
            valleyJumps f M H a p ∪ valleyJumps f M H p b ∪ {p - 2, p - 1} := by
        intro j hj
        simp only [valleyJumps, Finset.mem_filter, Finset.mem_Ico] at hj
        rcases hj with ⟨⟨haj, hjb⟩, hj2b, hfj, hfj2, hjH⟩
        by_cases hjp : j + 2 < p
        · have hj1 : j ∈ valleyJumps f M H a p :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨haj, by omega⟩, hjp, hfj, hfj2, hjH⟩
          simp [hj1]
        · by_cases hpj : p ≤ j
          · have hj2 : j ∈ valleyJumps f M H p b :=
              Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpj, hjb⟩, hj2b, hfj, hfj2, hjH⟩
            simp [hj2]
          · have hcase : j = p - 2 ∨ j = p - 1 := by omega
            rcases hcase with rfl | rfl <;> simp
      have hj_card :
          (valleyJumps f M H a b).card ≤
            (valleyJumps f M H a p).card + (valleyJumps f M H p b).card + 2 := by
        calc (valleyJumps f M H a b).card
            ≤ (valleyJumps f M H a p ∪ valleyJumps f M H p b ∪ {p - 2, p - 1}).card :=
              Finset.card_le_card hj_sub
          _ ≤ (valleyJumps f M H a p ∪ valleyJumps f M H p b).card + ({p - 2, p - 1} : Finset ℕ).card :=
              Finset.card_union_le _ _
          _ ≤ (valleyJumps f M H a p).card + (valleyJumps f M H p b).card + 2 := by
              have h1 := Finset.card_union_le (valleyJumps f M H a p) (valleyJumps f M H p b)
              have h2 : ({p - 2, p - 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
              omega
      set K := 2 * (2 * M / H) + 4
      have hmul :
          ((valleyPeaks f a p).card + 1) * K + ((valleyPeaks f p b).card + 1) * K ≤
            ((valleyPeaks f a b).card + 1) * K := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right K (by omega)
      omega

private lemma card_jumps_le_of_peaks (f : ℕ → ℕ) (M H : ℕ) (hH : 0 < H) (a b : ℕ) :
    (valleyJumps f M H a b).card + 2 ≤ ((valleyPeaks f a b).card + 1) * (2 * (2 * M / H) + 4) :=
  card_jumps_le_of_peaks_aux f M H hH (valleyPeaks f a b).card a b le_rfl

end ValleyDecomposition

section SelbergKTuple

/-- Euler totient inverse ratio `n / φ(n) = ∏_{p ∣ n} (1 - 1/p)⁻¹`. -/
private noncomputable def phiRatio (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹

private lemma one_le_inv_one_sub_inv {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - (p : ℝ)⁻¹ := by
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
    linarith
  rw [one_le_inv₀ hpos]
  have : 0 < (p : ℝ)⁻¹ := by positivity
  linarith

private lemma one_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma prod_le_prod_of_subset_one_le {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    (f : ι → ℝ) (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff hst]
  have hs_nonneg : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi => by linarith [hf i (hst hi)]
  have hdiff_ge : 1 ≤ ∏ i ∈ t \ s, f i :=
    one_le_prod_of_one_le (t \ s) f fun i hi => hf i (Finset.mem_sdiff.mp hi).1
  nlinarith

private lemma one_le_phiRatio (n : ℕ) : 1 ≤ phiRatio n := by
  unfold phiRatio
  exact one_le_prod_of_one_le _ _ fun p hp =>
    one_le_inv_one_sub_inv (Nat.prime_of_mem_primeFactors hp)

private lemma phiRatio_pos (n : ℕ) : 0 < phiRatio n := by
  linarith [one_le_phiRatio n]

private lemma phiRatio_le_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    phiRatio a ≤ phiRatio b := by
  unfold phiRatio
  exact prod_le_prod_of_subset_one_le (Nat.primeFactors_mono hab hb) _ fun p hp =>
    one_le_inv_one_sub_inv (Nat.prime_of_mem_primeFactors hp)

private lemma phiRatio_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    phiRatio (a * b) ≤ phiRatio a * phiRatio b := by
  unfold phiRatio
  rw [Nat.primeFactors_mul ha hb]
  rw [← Finset.union_sdiff_of_subset Finset.subset_union_left]
  have hdisj : Disjoint a.primeFactors ((a.primeFactors ∪ b.primeFactors) \ a.primeFactors) :=
    disjoint_sdiff_self_right
  rw [Finset.prod_union hdisj]
  have ha_nonneg : 0 ≤ ∏ p ∈ a.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ :=
    Finset.prod_nonneg fun p hp => by
      linarith [one_le_inv_one_sub_inv (Nat.prime_of_mem_primeFactors hp)]
  have hdiff_sub : (a.primeFactors ∪ b.primeFactors) \ a.primeFactors ⊆ b.primeFactors := by
    intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_union] at hp
    tauto
  have hdiff_le :
      ∏ p ∈ (a.primeFactors ∪ b.primeFactors) \ a.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ ≤
        ∏ p ∈ b.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ :=
    prod_le_prod_of_subset_one_le hdiff_sub _ fun p hp =>
      one_le_inv_one_sub_inv (Nat.prime_of_mem_primeFactors hp)
  exact mul_le_mul_of_nonneg_left hdiff_le ha_nonneg

private lemma phiRatio_factorial_three : phiRatio (Nat.factorial 3) = 3 := by
  unfold phiRatio
  have h6 : Nat.factorial 3 = 2 * 3 := by decide
  rw [h6, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  have hpair : ({2} ∪ {3} : Finset ℕ) = {2, 3} := by ext x; simp
  rw [hpair, Finset.prod_pair (by norm_num)]
  norm_num

private lemma phiRatio_factorial_four : phiRatio (Nat.factorial 4) = 3 := by
  unfold phiRatio
  have h24 : Nat.factorial 4 = 2 ^ 3 * 3 := by decide
  rw [h24, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow 2 (by norm_num),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  have hpair : ({2} ∪ {3} : Finset ℕ) = {2, 3} := by ext x; simp
  rw [hpair, Finset.prod_pair (by norm_num)]
  norm_num

private noncomputable def tupleProd (h : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ a ∈ h, (n + a)

private lemma tupleProd_strictMono {h : Finset ℕ} (hh : h.Nonempty) :
    StrictMono (tupleProd h) := by
  intro m n hmn
  unfold tupleProd
  obtain ⟨a₀, ha₀⟩ := hh
  have h1 : m + a₀ < n + a₀ := by omega
  have h2 : ∏ a ∈ h.erase a₀, (m + a) ≤ ∏ a ∈ h.erase a₀, (n + a) :=
    Finset.prod_le_prod' fun a _ => by omega
  have hpos : 0 < ∏ a ∈ h.erase a₀, (n + a) := Finset.prod_pos fun a _ => by omega
  rw [← Finset.mul_prod_erase h _ ha₀, ← Finset.mul_prod_erase h _ ha₀]
  calc (m + a₀) * ∏ a ∈ h.erase a₀, (m + a)
      ≤ (m + a₀) * ∏ a ∈ h.erase a₀, (n + a) := Nat.mul_le_mul_left _ h2
    _ < (n + a₀) * ∏ a ∈ h.erase a₀, (n + a) := Nat.mul_lt_mul_of_pos_right h1 hpos

private noncomputable def badRes (h : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun r => d ∣ tupleProd h r)

private lemma tupleProd_modEq {h : Finset ℕ} {m n d : ℕ} (hmn : m ≡ n [MOD d]) :
    tupleProd h m ≡ tupleProd h n [MOD d] := by
  classical
  unfold tupleProd
  induction h using Finset.induction with
  | empty => simp [Nat.ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hmn.add_right a).mul ih

private lemma dvd_tupleProd_iff_mem_badRes {h : Finset ℕ} {n d : ℕ} (hd : 0 < d) :
    d ∣ tupleProd h n ↔ n % d ∈ badRes h d := by
  have hmod : n % d ≡ n [MOD d] := Nat.mod_modEq n d
  have htp : tupleProd h (n % d) ≡ tupleProd h n [MOD d] := tupleProd_modEq hmod
  simp only [badRes, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hdvd
    refine ⟨Nat.mod_lt n hd, ?_⟩
    exact Nat.dvd_of_mod_eq_zero (htp.symm ▸ Nat.dvd_iff_mod_eq_zero.mp hdvd)
  · intro ⟨_, hdvd⟩
    exact Nat.dvd_of_mod_eq_zero (htp ▸ Nat.dvd_iff_mod_eq_zero.mp hdvd)

private lemma badRes_prime_subset {h : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    badRes h p ⊆ h.image (fun a => (p - a % p) % p) := by
  intro r hr
  have hr_mem := Finset.mem_filter.mp hr
  have hrp : r < p := Finset.mem_range.mp hr_mem.1
  have hdvd : p ∣ ∏ a ∈ h, (r + a) := hr_mem.2
  rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
  rcases hdvd with ⟨a, ha, hpa⟩
  rw [Finset.mem_image]
  refine ⟨a, ha, ?_⟩
  have h1 : (r + a) % p = 0 := Nat.mod_eq_zero_of_dvd hpa
  have hap : a % p < p := Nat.mod_lt a hp.pos
  have h2 : (r + a % p) % p = 0 := by
    have : (r + a) % p = (r + a % p) % p := by rw [Nat.add_mod r a p, Nat.add_mod r (a % p) p, Nat.mod_mod]
    rwa [← this]
  by_cases ha0 : a % p = 0
  · rw [ha0] at h2 ⊢
    simp only [Nat.sub_zero, Nat.mod_self]
    rw [Nat.add_zero, Nat.mod_eq_of_lt hrp] at h2
    exact h2.symm
  · have hsum : r + a % p = p := by
      have hpos : 0 < r + a % p := by omega
      have hlt2 : r + a % p < 2 * p := by omega
      rcases Nat.dvd_of_mod_eq_zero h2 with ⟨q, hq⟩
      have hq1 : q = 1 := by
        rcases q with _ | _ | q
        · simp only [mul_zero] at hq; omega
        · rfl
        · nlinarith
      rw [hq1, mul_one] at hq
      exact hq
    rw [show p - a % p = r by omega, Nat.mod_eq_of_lt hrp]

private lemma card_badRes_prime_ge_one {h : Finset ℕ} (hh : h.Nonempty) {p : ℕ} (hp : p.Prime) :
    1 ≤ (badRes h p).card := by
  obtain ⟨a, ha⟩ := hh
  let r := (p - a % p) % p
  have hrp : r < p := Nat.mod_lt _ hp.pos
  have hpa : p ∣ r + a := by
    have hap : a % p < p := Nat.mod_lt a hp.pos
    have hmod : (r + a) % p = 0 := by
      dsimp [r]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      by_cases ha0 : a % p = 0
      · simp [ha0]
      · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : p - a % p < p),
          show p - a % p + a % p = p by omega, Nat.mod_self]
    exact Nat.dvd_of_mod_eq_zero hmod
  have hdvd : p ∣ tupleProd h r := by
    unfold tupleProd
    exact hpa.trans (Finset.dvd_prod_of_mem _ ha)
  exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrp, hdvd⟩⟩

private lemma card_badRes_prime_le {h : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    (badRes h p).card ≤ h.card := by
  exact (Finset.card_le_card (badRes_prime_subset hp)).trans Finset.card_image_le

private lemma card_badRes_prime_eq {h : Finset ℕ} {Δ p : ℕ} (hp : p.Prime)
    (hΔ_dvd : ∀ a ∈ h, ∀ b ∈ h, a < b → b - a ∣ Δ) (hpΔ : ¬ p ∣ Δ) :
    (badRes h p).card = h.card := by
  apply le_antisymm (card_badRes_prime_le hp)
  have hsub : h.image (fun a => (p - a % p) % p) ⊆ badRes h p := by
    intro r hr
    rw [Finset.mem_image] at hr
    rcases hr with ⟨a, ha, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩
    unfold tupleProd
    have hap : a % p < p := Nat.mod_lt a hp.pos
    have hmod : ((p - a % p) % p + a) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      by_cases ha0 : a % p = 0
      · simp [ha0]
      · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : p - a % p < p),
          show p - a % p + a % p = p by omega, Nat.mod_self]
    have hpa : p ∣ (p - a % p) % p + a := Nat.dvd_of_mod_eq_zero hmod
    exact hpa.trans (Finset.dvd_prod_of_mem (fun x => (p - a % p) % p + x) ha)
  have hinj : Set.InjOn (fun a => (p - a % p) % p) (h : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    by_contra hne
    have hmod : a % p = b % p := by
      have hap : a % p < p := Nat.mod_lt a hp.pos
      have hbp : b % p < p := Nat.mod_lt b hp.pos
      by_cases ha0 : a % p = 0 <;> by_cases hb0 : b % p = 0
      · omega
      · have hlt_b : p - b % p < p := by omega
        rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hlt_b] at hab
        omega
      · have hlt_a : p - a % p < p := by omega
        rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hlt_a] at hab
        omega
      · have hlt_a : p - a % p < p := by omega
        have hlt_b : p - b % p < p := by omega
        rw [Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at hab
        omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : p ∣ b - a := (Nat.modEq_iff_dvd' hlt.le).mp hmod
      exact hpΔ (hdvd.trans (hΔ_dvd a ha b hb hlt))
    · have hdvd : p ∣ a - b := (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
      exact hpΔ (hdvd.trans (hΔ_dvd b hb a ha hgt))
  calc h.card = (h.image (fun a => (p - a % p) % p)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (badRes h p).card := Finset.card_le_card hsub

private lemma card_badRes_mul {h : Finset ℕ} {d₁ d₂ : ℕ}
    (hcop : d₁.Coprime d₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (badRes h (d₁ * d₂)).card = (badRes h d₁).card * (badRes h d₂).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun r _ => (r % d₁, r % d₂)) ?_ ?_ ?_
  · intro r hr
    simp only [badRes, Finset.mem_filter, Finset.mem_range] at hr
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · have hmem := (dvd_tupleProd_iff_mem_badRes hd₁).mp ((dvd_mul_right d₁ d₂).trans hr.2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hd₁), (Finset.mem_filter.mp hmem).2⟩
    · have hmem := (dvd_tupleProd_iff_mem_badRes hd₂).mp ((dvd_mul_left d₂ d₁).trans hr.2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hd₂), (Finset.mem_filter.mp hmem).2⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Prod.mk.injEq] at heq
    have hlt1 : r₁ < d₁ * d₂ := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have hlt2 : r₂ < d₁ * d₂ := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have hmod1 : r₁ ≡ r₂ [MOD d₁] := heq.1
    have hmod2 : r₁ ≡ r₂ [MOD d₂] := heq.2
    have hmod : r₁ ≡ r₂ [MOD d₁ * d₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod1, hmod2⟩
    exact Nat.ModEq.eq_of_lt_of_lt hmod hlt1 hlt2
  · intro ⟨a, b⟩ hab
    rw [Finset.mem_product] at hab
    have ha := Finset.mem_filter.mp hab.1
    have hb := Finset.mem_filter.mp hab.2
    have ha_lt : a < d₁ := Finset.mem_range.mp ha.1
    have hb_lt : b < d₂ := Finset.mem_range.mp hb.1
    let r := (Nat.chineseRemainder hcop a b).1
    have hr_lt : r < d₁ * d₂ := Nat.chineseRemainder_lt_mul hcop a b hd₁.ne' hd₂.ne'
    have hmod_a : r ≡ a [MOD d₁] := (Nat.chineseRemainder hcop a b).2.1
    have hmod_b : r ≡ b [MOD d₂] := (Nat.chineseRemainder hcop a b).2.2
    have hr_mod1 : r % d₁ = a := by simpa [Nat.ModEq, Nat.mod_eq_of_lt ha_lt] using hmod_a
    have hr_mod2 : r % d₂ = b := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hb_lt] using hmod_b
    have hdvd1 : d₁ ∣ tupleProd h r := by
      have htp := tupleProd_modEq (h := h) hmod_a
      exact Nat.dvd_of_mod_eq_zero ((Nat.dvd_iff_mod_eq_zero.mp ha.2) ▸ htp)
    have hdvd2 : d₂ ∣ tupleProd h r := by
      have htp := tupleProd_modEq (h := h) hmod_b
      exact Nat.dvd_of_mod_eq_zero ((Nat.dvd_iff_mod_eq_zero.mp hb.2) ▸ htp)
    have hdvd : d₁ * d₂ ∣ tupleProd h r := hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hdvd⟩, Prod.ext hr_mod1 hr_mod2⟩

private lemma card_badRes_squarefree {h : Finset ℕ} {d : ℕ} (hd : Squarefree d) :
    (badRes h d).card = ∏ p ∈ d.primeFactors, (badRes h p).card := by
  induction d using Nat.strong_induction_on with | h d ih =>
  by_cases hd1 : d ≤ 1
  · have hd_eq : d = 1 := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · exfalso; exact hd.ne_zero rfl
      · omega
    subst hd_eq
    simp [badRes, Finset.range_one]
  · have hpos : 1 < d := by omega
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ d := Nat.minFac_dvd d
    let q := d / p
    have hdpq : p * q = d := Nat.mul_div_cancel' hpd
    have hq_pos : 0 < q := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
    have hq_lt : q < d := Nat.div_lt_self (by omega) hp.one_lt
    have hq_sf : Squarefree q := hd.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)
    have hpq_cop : p.Coprime q := by
      rw [hp.coprime_iff_not_dvd]
      intro hpq
      have hp2 : p * p ∣ d := by
        rw [← hdpq]
        exact mul_dvd_mul_left p hpq
      exact hp.prime.not_isUnit (hd p hp2)
    have ihq := ih q hq_lt hq_sf
    rw [← hdpq, card_badRes_mul hpq_cop hp.pos hq_pos, ihq]
    rw [Nat.primeFactors_mul hp.ne_zero hq_pos.ne', hp.primeFactors]
    have hp_not_mem : p ∉ q.primeFactors := by
      intro hmem
      exact (hp.coprime_iff_not_dvd.mp hpq_cop) (Nat.dvd_of_mem_primeFactors hmem)
    rw [Finset.prod_union (Finset.disjoint_singleton_left.mpr hp_not_mem), Finset.prod_singleton]

private lemma card_Icc_mod_eq_bounds (X d r : ℕ) (hd : 0 < d) (hr : r < d) :
    X / d ≤ ((Finset.Icc 1 X).filter (fun n => n % d = r)).card ∧
    ((Finset.Icc 1 X).filter (fun n => n % d = r)).card ≤ X / d + 1 := by
  set S := (Finset.Icc 1 X).filter (fun n => n % d = r)
  constructor
  · by_cases hr0 : r = 0
    · subst hr0
      calc X / d = (Finset.Icc 1 (X / d)).card := by simp
        _ ≤ S.card := by
          refine Finset.card_le_card_of_injOn (fun q => d * q) ?_ ?_
          · intro q hq
            rw [Finset.mem_coe, Finset.mem_Icc] at hq
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩)
            · nlinarith
            · exact (Nat.mul_le_mul_left d hq.2).trans (Nat.mul_div_le X d)
            · simp
          · intro q₁ _ q₂ _ heq
            exact Nat.eq_of_mul_eq_mul_left hd heq
    · calc X / d = (Finset.range (X / d)).card := by simp
        _ ≤ S.card := by
          refine Finset.card_le_card_of_injOn (fun q => d * q + r) ?_ ?_
          · intro q hq
            rw [Finset.mem_coe, Finset.mem_range] at hq
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩)
            · have : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
              nlinarith
            · have h1 : d * q + r < d * (q + 1) := by nlinarith
              have h2 : d * (q + 1) ≤ d * (X / d) := Nat.mul_le_mul_left d hq
              have h3 : d * (X / d) ≤ X := Nat.mul_div_le X d
              nlinarith
            · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          · intro q₁ _ q₂ _ heq
            dsimp only at heq
            have h1 : d * q₁ = d * q₂ := by omega
            exact Nat.eq_of_mul_eq_mul_left hd h1
  · calc S.card ≤ (Finset.Icc 0 (X / d)).card := by
          refine Finset.card_le_card_of_injOn (fun n => n / d) ?_ ?_
          · intro n hn
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
            exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hn.1.2⟩)
          · intro n₁ hn₁ n₂ hn₂ heq
            dsimp only at heq
            have h1 := Nat.div_add_mod n₁ d
            have h2 := Nat.div_add_mod n₂ d
            have hm1 : n₁ % d = r := (Finset.mem_filter.mp hn₁).2
            have hm2 : n₂ % d = r := (Finset.mem_filter.mp hn₂).2
            rw [← h1, ← h2, heq, hm1, hm2]
      _ = X / d + 1 := by simp

private lemma abs_card_Icc_mod_sub_div_le_one (X d r : ℕ) (hd : 0 < d) (hr : r < d) :
    |(((Finset.Icc 1 X).filter (fun n => n % d = r)).card : ℝ) - (X : ℝ) / d| ≤ 1 := by
  obtain ⟨hl, hu⟩ := card_Icc_mod_eq_bounds X d r hd hr
  have hlR : ((X / d : ℕ) : ℝ) ≤ ((Finset.Icc 1 X).filter (fun n => n % d = r)).card := by
    exact_mod_cast hl
  have huR : (((Finset.Icc 1 X).filter (fun n => n % d = r)).card : ℝ) ≤ (X / d : ℕ) + 1 := by
    exact_mod_cast hu
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hdiv_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := by
    rw [le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self X d
  have hlt_div : (X : ℝ) / d < ((X / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd_pos]
    have hnat : X < (X / d + 1) * d := by
      rw [mul_comm]
      exact Nat.lt_mul_div_succ X hd
    exact_mod_cast hnat
  rw [abs_le]
  constructor <;> linarith

private lemma bernoulli_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * x ≤ (1 - x) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := bernoulli_sub_le hx0 hx1 k
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hquad : 1 - ((k + 1 : ℕ) : ℝ) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast
      nlinarith [sq_nonneg x]
    simpa [pow_succ] using hquad.trans hmul

private lemma bernoulli_inv_pow_sub_one_le {p k : ℕ} (hp : k < p) :
    ((1 - (p : ℝ)⁻¹)⁻¹) ^ k - 1 ≤ (k : ℝ) / ((p : ℝ) - k) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hk_lt_p : (k : ℝ) < p := by exact_mod_cast hp
  have hpk_pos : 0 < (p : ℝ) - k := by linarith
  have hpx0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hpx1 : (p : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; exact_mod_cast (by omega : 1 ≤ p)
  have hbern : 1 - (k : ℝ) * (p : ℝ)⁻¹ ≤ (1 - (p : ℝ)⁻¹) ^ k := bernoulli_sub_le hpx0 hpx1 k
  have h1kp_pos : 0 < 1 - (k : ℝ) * (p : ℝ)⁻¹ := by
    rw [sub_pos, mul_inv_lt_iff₀ hp_pos, one_mul]
    exact hk_lt_p
  have hinv_le : ((1 - (p : ℝ)⁻¹) ^ k)⁻¹ ≤ (1 - (k : ℝ) * (p : ℝ)⁻¹)⁻¹ :=
    inv_anti₀ h1kp_pos hbern
  have hpow : ((1 - (p : ℝ)⁻¹)⁻¹) ^ k = ((1 - (p : ℝ)⁻¹) ^ k)⁻¹ := by
    rw [inv_pow]
  rw [hpow]
  have hid : (1 - (k : ℝ) * (p : ℝ)⁻¹)⁻¹ - 1 = (k : ℝ) / ((p : ℝ) - k) := by
    have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hpk0 : (p : ℝ) - k ≠ 0 := hpk_pos.ne'
    field_simp [hp0, hpk0]
    ring
  linarith

private lemma log_add_one_eq_sum :
    ∀ m : ℕ, 1 ≤ m →
      Real.log ((m : ℝ) + 1) = ∑ n ∈ Finset.Icc 1 m, (Real.log ((n : ℝ) + 1) - Real.log n)
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := log_add_one_eq_sum (m + 1) (by omega)
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    push_cast
    ring

private lemma log_le_harmonic (m : ℕ) (hm : 1 ≤ m) :
    Real.log m ≤ ∑ n ∈ Finset.Icc 1 m, (n : ℝ)⁻¹ := by
  have hle1 : Real.log m ≤ Real.log ((m : ℝ) + 1) := by
    apply Real.log_le_log (by exact_mod_cast hm)
    linarith
  have htel := log_add_one_eq_sum m hm
  have hstep : ∀ n ∈ Finset.Icc 1 m, Real.log ((n : ℝ) + 1) - Real.log n ≤ (n : ℝ)⁻¹ := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := by linarith
    have hdiv : ((n : ℝ) + 1) / n = 1 + (n : ℝ)⁻¹ := by
      field_simp [hn_pos.ne']
    rw [← Real.log_div (by linarith) hn_pos.ne', hdiv]
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (n : ℝ)⁻¹)
  exact hle1.trans (htel ▸ Finset.sum_le_sum hstep)

private lemma rpow_div_nat_pow_le {z : ℝ} (hz : 0 ≤ z) {k : ℕ} (hk : 1 ≤ k) :
    (⌊z ^ ((1 : ℝ) / k)⌋₊ : ℝ) ^ k ≤ z := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hfl : (⌊z ^ ((1 : ℝ) / k)⌋₊ : ℝ) ≤ z ^ ((1 : ℝ) / k) :=
    Nat.floor_le (Real.rpow_nonneg hz _)
  calc (⌊z ^ ((1 : ℝ) / k)⌋₊ : ℝ) ^ k
      ≤ (z ^ ((1 : ℝ) / k)) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl k
    _ = z ^ (((1 : ℝ) / k) * k) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
    _ = z := by rw [one_div_mul_cancel hk_pos.ne', Real.rpow_one]

private lemma sum_moebius_divisors (n : ℕ) :
    ∑ e ∈ n.divisors, (μ e : ℝ) = if n = 1 then 1 else 0 := by
  have h1 : (μ * ArithmeticFunction.zeta : ArithmeticFunction ℤ) n = (1 : ArithmeticFunction ℤ) n :=
    congr_arg (fun f => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
  have h2 := congr_arg (Int.cast : ℤ → ℝ) h1
  push_cast at h2
  simpa using h2

private lemma squarefree_prod_primes :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
  classical
  intro S hS
  induction S using Finset.induction with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      rw [hp_prime.coprime_iff_not_dvd]
      intro hdvd
      rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hdvd
      rcases hdvd with ⟨q, hq, hpq⟩
      have hq_prime : q.Prime := hs_prime q hq
      rcases hq_prime.eq_one_or_self_of_dvd p hpq with rfl | rfl
      · exact hp_prime.ne_one rfl
      · exact hp hq
    exact (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, ih hs_prime⟩

private lemma prime_dvd_prod_primes_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {p : ℕ} (hp : p.Prime) : p ∣ (∏ q ∈ S, q) ↔ p ∈ S := by
  rw [Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hpq⟩
    rcases (hS q hq).eq_one_or_self_of_dvd p hpq with rfl | rfl
    · exact absurd rfl hp.ne_one
    · exact hq
  · intro hpS
    exact ⟨p, hpS, dvd_rfl⟩

private lemma sum_inv_smooth_le_phiRatio {B m : ℕ} (hB : 0 < B) :
    ∑ n ∈ Finset.Icc 1 m, (n : ℝ)⁻¹ ≤
      (∑ u ∈ (Finset.Icc 1 m).filter (fun n => n.Coprime B), (u : ℝ)⁻¹) * phiRatio B := by
  classical
  let A := (Finset.Icc 1 m).filter (fun n => n.Coprime B)
  let v : ℕ → ℕ := fun n => ∏ p ∈ B.primeFactors, p ^ (n.factorization p)
  let u : ℕ → ℕ := fun n => n / v n
  have hv_pos : ∀ n, 0 < v n := fun n =>
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hv_dvd : ∀ n ∈ Finset.Icc 1 m, v n ∣ n := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [← Nat.factorization_le_iff_dvd (hv_pos n).ne' hn0]
    intro q
    by_cases hq_prime : q.Prime
    · have hprod : (v n).factorization q = ∑ p ∈ B.primeFactors, (p ^ (n.factorization p)).factorization q := by
        unfold v
        rw [Nat.factorization_prod (fun p hp => (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'),
          Finsupp.finsetSum_apply]
      rw [hprod]
      have hterm : ∀ p ∈ B.primeFactors,
          (p ^ (n.factorization p)).factorization q = if p = q then n.factorization p else 0 := by
        intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp_prime.factorization]
        simp [Finsupp.single_apply]
      rw [Finset.sum_congr rfl hterm]
      simp [Finset.sum_ite_eq']
      split_ifs <;> omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq_prime]
  have hu_mul_v : ∀ n ∈ Finset.Icc 1 m, u n * v n = n :=
    fun n hn => Nat.div_mul_cancel (hv_dvd n hn)
  have hu_mem : ∀ n ∈ Finset.Icc 1 m, u n ∈ A := by
    intro n hn
    have hn_icc := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    have hu_pos : 0 < u n := by
      have := hu_mul_v n hn
      nlinarith [hv_pos n]
    have hu_le : u n ≤ m := (Nat.div_le_self n (v n)).trans hn_icc.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu_pos, hu_le⟩, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hgcd
    set q := (Nat.gcd (u n) B).minFac
    have hq_prime : q.Prime := Nat.minFac_prime hgcd
    have hq_dvd_u : q ∣ u n := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hq_dvd_B : q ∣ B := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hq_mem_B : q ∈ B.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_B, hB.ne'⟩
    have hfac_u : (u n).factorization q = 0 := by
      dsimp [u]
      rw [Nat.factorization_div (hv_dvd n hn)]
      have hfac_v : (v n).factorization q = n.factorization q := by
        dsimp [v]
        rw [Nat.factorization_prod (fun p hp => (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'),
          Finsupp.finsetSum_apply]
        have hterm : ∀ p ∈ B.primeFactors,
            (p ^ (n.factorization p)).factorization q = if p = q then n.factorization p else 0 := by
          intro p hp
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            (Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
          simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hq_mem_B]
      simp [hfac_v]
    have hpos_fac : 0 < (u n).factorization q :=
      hq_prime.factorization_pos_of_dvd hu_pos.ne' hq_dvd_u
    omega
  have hfac_lt : ∀ n ∈ Finset.Icc 1 m, ∀ p ∈ B.primeFactors, n.factorization p < m + 1 := by
    intro n hn p hp
    have hn_le : n ≤ m := (Finset.mem_Icc.mp hn).2
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpow_le : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p)
    have hlt_pow : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
    have h2_le_p : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
      Nat.pow_le_pow_left hp_prime.two_le _
    omega
  let φ : ℕ → ℕ × (B.primeFactors → ℕ) := fun n => (u n, fun p => n.factorization p.1)
  let G : ℕ × (B.primeFactors → ℕ) → ℝ :=
    fun x => (x.1 : ℝ)⁻¹ * ∏ p : B.primeFactors, ((p.1 : ℝ)⁻¹) ^ (x.2 p)
  have hG_eq : ∀ n ∈ Finset.Icc 1 m, G (φ n) = (n : ℝ)⁻¹ := by
    intro n hn
    dsimp [G, φ]
    have hprod_eq : (∏ p : B.primeFactors, ((p.1 : ℝ)⁻¹) ^ (n.factorization p.1)) = ((v n : ℝ))⁻¹ := by
      have hcoe : (v n : ℝ) = ∏ p : B.primeFactors, (p.1 : ℝ) ^ (n.factorization p.1) := by
        unfold v
        rw [← Finset.prod_coe_sort B.primeFactors (fun p => p ^ (n.factorization p))]
        push_cast
        rfl
      rw [hcoe, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [inv_pow]
    rw [← Finset.univ_eq_attach, hprod_eq, ← mul_inv, ← Nat.cast_mul, hu_mul_v n hn]
  have hφ_inj : Set.InjOn φ (Finset.Icc 1 m : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 : u n₁ = u n₂ := congr_arg Prod.fst heq
    have h2 : (fun p : B.primeFactors => n₁.factorization p.1) =
        fun p : B.primeFactors => n₂.factorization p.1 := congr_arg Prod.snd heq
    have hv_eq : v n₁ = v n₂ := by
      unfold v
      rw [← Finset.prod_coe_sort B.primeFactors (fun p => p ^ (n₁.factorization p)),
        ← Finset.prod_coe_sort B.primeFactors (fun p => p ^ (n₂.factorization p))]
      refine Finset.prod_congr rfl fun p _ => ?_
      have h2p := congr_fun h2 p
      rw [h2p]
    rw [← hu_mul_v n₁ hn₁, ← hu_mul_v n₂ hn₂, h1, hv_eq]
  have hφ_sub : (Finset.Icc 1 m).image φ ⊆
      A ×ˢ Fintype.piFinset (fun _ : B.primeFactors => Finset.range (m + 1)) := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨n, hn, rfl⟩
    refine Finset.mem_product.mpr ⟨hu_mem n hn, Fintype.mem_piFinset.mpr fun p => ?_⟩
    exact Finset.mem_range.mpr (hfac_lt n hn p.1 p.2)
  have hsum_le : ∑ n ∈ Finset.Icc 1 m, (n : ℝ)⁻¹ ≤
      ∑ x ∈ A ×ˢ Fintype.piFinset (fun _ : B.primeFactors => Finset.range (m + 1)), G x := by
    calc ∑ n ∈ Finset.Icc 1 m, (n : ℝ)⁻¹
        = ∑ n ∈ Finset.Icc 1 m, G (φ n) := Finset.sum_congr rfl fun n hn => (hG_eq n hn).symm
      _ = ∑ x ∈ (Finset.Icc 1 m).image φ, G x := (Finset.sum_image (fun a ha b hb => hφ_inj ha hb)).symm
      _ ≤ ∑ x ∈ A ×ˢ Fintype.piFinset (fun _ : B.primeFactors => Finset.range (m + 1)), G x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun x _ _ => ?_
        dsimp [G]
        positivity
  have hprod_split :
      ∑ x ∈ A ×ˢ Fintype.piFinset (fun _ : B.primeFactors => Finset.range (m + 1)), G x =
        (∑ a ∈ A, (a : ℝ)⁻¹) *
          ∏ p : B.primeFactors, ∑ e ∈ Finset.range (m + 1), ((p.1 : ℝ)⁻¹) ^ e := by
    dsimp [G]
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    simp_rw [← Finset.univ_eq_attach]
    rw [Finset.prod_univ_sum]
  have hgeom :
      ∏ p : B.primeFactors, ∑ e ∈ Finset.range (m + 1), ((p.1 : ℝ)⁻¹) ^ e ≤ phiRatio B := by
    unfold phiRatio
    rw [← Finset.prod_coe_sort B.primeFactors (fun p => (1 - (p : ℝ)⁻¹)⁻¹)]
    refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p _ => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors p.2
    have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast hp_prime.two_le
    have hlt1 : (p.1 : ℝ)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      right
      linarith
    have hne1 : (p.1 : ℝ)⁻¹ ≠ 1 := hlt1.ne
    rw [geom_sum_eq hne1]
    have hnum : ((p.1 : ℝ)⁻¹) ^ (m + 1) - 1 ≤ 0 := by
      have : ((p.1 : ℝ)⁻¹) ^ (m + 1) ≤ 1 := pow_le_one₀ (by positivity) hlt1.le
      linarith
    have hden_neg : (p.1 : ℝ)⁻¹ - 1 < 0 := by linarith
    calc (((p.1 : ℝ)⁻¹) ^ (m + 1) - 1) / ((p.1 : ℝ)⁻¹ - 1)
        = (1 - ((p.1 : ℝ)⁻¹) ^ (m + 1)) / (1 - (p.1 : ℝ)⁻¹) := by
          rw [← neg_div_neg_eq]; ring_nf
      _ ≤ 1 / (1 - (p.1 : ℝ)⁻¹) := by
          gcongr
          have : 0 ≤ ((p.1 : ℝ)⁻¹) ^ (m + 1) := by positivity
          linarith
      _ = (1 - (p.1 : ℝ)⁻¹)⁻¹ := one_div _
  have hA_nonneg : 0 ≤ ∑ a ∈ A, (a : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
  exact hsum_le.trans (hprod_split.symm ▸ mul_le_mul_of_nonneg_left hgeom hA_nonneg)

private lemma sum_ktuple_rad_eq_le {k m l : ℕ} (hl : Squarefree l) (hkl : ∀ p ∈ l.primeFactors, k < p)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 m) :
    ∑ t ∈ (Fintype.piFinset (fun _ : Fin k => A)).filter
        (fun t => ∏ p ∈ (∏ i : Fin k, t i).primeFactors, p = l),
      (∏ i : Fin k, (t i : ℝ))⁻¹ ≤
      ∏ p ∈ l.primeFactors, ((k : ℝ) / ((p : ℝ) - k)) := by
  classical
  let T := (Fintype.piFinset (fun _ : Fin k => A)).filter
    (fun t => ∏ p ∈ (∏ i : Fin k, t i).primeFactors, p = l)
  let E := (Fintype.piFinset (fun _ : Fin k => Finset.range (m + 1))).erase (fun _ : Fin k => 0)
  let ψ : (Fin k → ℕ) → (l.primeFactors → Fin k → ℕ) :=
    fun t p i => (t i).factorization p.1
  let H : (l.primeFactors → Fin k → ℕ) → ℝ :=
    fun f => ∏ p : l.primeFactors, ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (f p i)
  have ht_sub : ∀ t ∈ T, ∀ i : Fin k, (t i).primeFactors ⊆ l.primeFactors := by
    intro t ht i p hp
    have ht_mem := Finset.mem_filter.mp ht
    have hti_mem : t i ∈ A := Fintype.mem_piFinset.mp ht_mem.1 i
    have hti_pos : 0 < t i := (Finset.mem_Icc.mp (hA hti_mem)).1
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_ti : p ∣ t i := Nat.dvd_of_mem_primeFactors hp
    have hp_dvd_prod : p ∣ ∏ j : Fin k, t j :=
      hp_dvd_ti.trans (Finset.dvd_prod_of_mem t (Finset.mem_univ i))
    have hprod_pos : 0 < ∏ j : Fin k, t j :=
      Finset.prod_pos fun j _ => (Finset.mem_Icc.mp (hA (Fintype.mem_piFinset.mp ht_mem.1 j))).1
    have hp_in_prod : p ∈ (∏ j : Fin k, t j).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_prod, hprod_pos.ne'⟩
    have hp_dvd_l : p ∣ l := by
      rw [← ht_mem.2]
      exact Finset.dvd_prod_of_mem _ hp_in_prod
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_l, hl.ne_zero⟩
  have ht_fac_eq : ∀ t ∈ T, ∀ i : Fin k,
      t i = ∏ p : l.primeFactors, p.1 ^ ((t i).factorization p.1) := by
    intro t ht i
    have hti_mem : t i ∈ A := Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht).1 i
    have hti_pos : 0 < t i := (Finset.mem_Icc.mp (hA hti_mem)).1
    have h1 : ∏ p ∈ (t i).primeFactors, p ^ ((t i).factorization p) = t i := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hti_pos.ne'
    have hsub := ht_sub t ht i
    have h2 : ∏ p ∈ (t i).primeFactors, p ^ ((t i).factorization p) =
        ∏ p ∈ l.primeFactors, p ^ ((t i).factorization p) := by
      refine Finset.prod_subset hsub fun p _ hp_not => ?_
      have h0 : (t i).factorization p = 0 := by
        by_contra hne
        have hp_mem : p ∈ (t i).primeFactors :=
          Nat.support_factorization (t i) ▸ (Finsupp.mem_support_iff.mpr hne)
        exact hp_not hp_mem
      simp [h0]
    conv_lhs => rw [← h1, h2, ← Finset.prod_coe_sort l.primeFactors (fun p => p ^ ((t i).factorization p))]
  have hH_eq : ∀ t ∈ T, H (ψ t) = (∏ i : Fin k, (t i : ℝ))⁻¹ := by
    intro t ht
    dsimp [H, ψ]
    rw [Finset.prod_comm, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hti : (t i : ℝ) = ∏ p : l.primeFactors, (p.1 : ℝ) ^ ((t i).factorization p.1) := by
      exact_mod_cast ht_fac_eq t ht i
    rw [← Finset.univ_eq_attach, hti, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [inv_pow]
  have hψ_inj : Set.InjOn ψ (T : Set (Fin k → ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    ext i
    rw [ht_fac_eq t₁ ht₁ i, ht_fac_eq t₂ ht₂ i]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hcon := congr_fun (congr_fun heq p) i
    dsimp [ψ] at hcon
    rw [hcon]
  have hψ_sub : T.image ψ ⊆ Fintype.piFinset (fun _ : l.primeFactors => E) := by
    intro f hf
    rw [Finset.mem_image] at hf
    rcases hf with ⟨t, ht, rfl⟩
    refine Fintype.mem_piFinset.mpr fun p => Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hzero
      have ht_mem := Finset.mem_filter.mp ht
      have hp_prime := Nat.prime_of_mem_primeFactors p.2
      have hp_dvd_l : p.1 ∣ l := Nat.dvd_of_mem_primeFactors p.2
      have hp_dvd_rad : p.1 ∣ ∏ q ∈ (∏ i : Fin k, t i).primeFactors, q := ht_mem.2 ▸ hp_dvd_l
      rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hp_dvd_rad
      rcases hp_dvd_rad with ⟨q, hq_in, hpq⟩
      have hq_prime := Nat.prime_of_mem_primeFactors hq_in
      have hpq_eq : p.1 = q := by
        rcases hq_prime.eq_one_or_self_of_dvd p.1 hpq with h1 | h2
        · exact absurd h1 hp_prime.ne_one
        · exact h2
      have hq_dvd_prod : q ∣ ∏ i : Fin k, t i := Nat.dvd_of_mem_primeFactors hq_in
      rw [Prime.dvd_finsetProd_iff hq_prime.prime] at hq_dvd_prod
      rcases hq_dvd_prod with ⟨i, _, hqi⟩
      have hti_pos : 0 < t i :=
        (Finset.mem_Icc.mp (hA (Fintype.mem_piFinset.mp ht_mem.1 i))).1
      have hfac_pos : 0 < (t i).factorization p.1 := by
        rw [hpq_eq]
        exact hq_prime.factorization_pos_of_dvd hti_pos.ne' hqi
      have h0 := congr_fun hzero i
      dsimp [ψ] at h0
      omega
    · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
      have hti_icc := Finset.mem_Icc.mp (hA (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht).1 i))
      have hp_prime := Nat.prime_of_mem_primeFactors p.2
      have hpow_le : p.1 ^ ((t i).factorization p.1) ≤ t i :=
        Nat.le_of_dvd hti_icc.1 (Nat.ordProj_dvd (t i) p.1)
      have hlt_pow : (t i).factorization p.1 < 2 ^ ((t i).factorization p.1) := Nat.lt_two_pow_self
      have h2_le_p : 2 ^ ((t i).factorization p.1) ≤ p.1 ^ ((t i).factorization p.1) :=
        Nat.pow_le_pow_left hp_prime.two_le _
      dsimp [ψ]
      omega
  have hsum_le :
      ∑ t ∈ T, (∏ i : Fin k, (t i : ℝ))⁻¹ ≤
        ∑ f ∈ Fintype.piFinset (fun _ : l.primeFactors => E), H f := by
    calc ∑ t ∈ T, (∏ i : Fin k, (t i : ℝ))⁻¹
        = ∑ t ∈ T, H (ψ t) := Finset.sum_congr rfl fun t ht => (hH_eq t ht).symm
      _ = ∑ f ∈ T.image ψ, H f := (Finset.sum_image (fun a ha b hb => hψ_inj ha hb)).symm
      _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : l.primeFactors => E), H f := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hψ_sub fun f _ _ => ?_
        dsimp [H]
        positivity
  have hprod_factor :
      ∑ f ∈ Fintype.piFinset (fun _ : l.primeFactors => E), H f =
        ∏ p : l.primeFactors, ∑ e ∈ E, ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) := by
    dsimp [H]
    simp_rw [← Finset.univ_eq_attach]
    rw [Finset.prod_univ_sum]
  have hterm_le : ∀ p : l.primeFactors,
      ∑ e ∈ E, ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) ≤ (k : ℝ) / ((p.1 : ℝ) - k) := by
    intro p
    have h0_mem : (fun _ : Fin k => 0) ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (m + 1)) :=
      Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr (Nat.zero_lt_succ m)
    have hsplit :
        ∑ e ∈ E, ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) + 1 =
          ∑ e ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (m + 1)),
            ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) := by
      have h1 : (∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (0 : ℕ)) = 1 := by simp
      dsimp [E]
      rw [← h1]
      exact Finset.sum_erase_add _ (fun e => ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i)) h0_mem
    have hpow :
        ∑ e ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (m + 1)),
          ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) =
          (∑ r ∈ Finset.range (m + 1), ((p.1 : ℝ)⁻¹) ^ r) ^ k :=
      (Finset.sum_pow' (Finset.range (m + 1)) (fun r => ((p.1 : ℝ)⁻¹) ^ r) k).symm
    have hp_prime := Nat.prime_of_mem_primeFactors p.2
    have hp_gt_k : k < p.1 := hkl p.1 p.2
    have hlt1 : (p.1 : ℝ)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      right
      exact_mod_cast hp_prime.one_lt
    have hgeom :
        ∑ r ∈ Finset.range (m + 1), ((p.1 : ℝ)⁻¹) ^ r ≤ (1 - (p.1 : ℝ)⁻¹)⁻¹ := by
      rw [geom_sum_eq hlt1.ne]
      have hden : 0 < 1 - (p.1 : ℝ)⁻¹ := by linarith
      calc (((p.1 : ℝ)⁻¹) ^ (m + 1) - 1) / ((p.1 : ℝ)⁻¹ - 1)
          = (1 - ((p.1 : ℝ)⁻¹) ^ (m + 1)) / (1 - (p.1 : ℝ)⁻¹) := by
            rw [← neg_div_neg_eq]; ring_nf
        _ ≤ 1 / (1 - (p.1 : ℝ)⁻¹) := by
            gcongr
            have : 0 ≤ ((p.1 : ℝ)⁻¹) ^ (m + 1) := by positivity
            linarith
        _ = (1 - (p.1 : ℝ)⁻¹)⁻¹ := one_div _
    have hgeom_nonneg : 0 ≤ ∑ r ∈ Finset.range (m + 1), ((p.1 : ℝ)⁻¹) ^ r :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hpow_le :
        (∑ r ∈ Finset.range (m + 1), ((p.1 : ℝ)⁻¹) ^ r) ^ k ≤ ((1 - (p.1 : ℝ)⁻¹)⁻¹) ^ k :=
      pow_le_pow_left₀ hgeom_nonneg hgeom k
    have hbern := bernoulli_inv_pow_sub_one_le (p := p.1) (k := k) hp_gt_k
    linarith
  have hprod_le :
      ∏ p : l.primeFactors, ∑ e ∈ E, ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) ≤
        ∏ p : l.primeFactors, ((k : ℝ) / ((p.1 : ℝ) - k)) := by
    refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => by positivity)
      fun p _ => hterm_le p
  rw [← Finset.prod_coe_sort l.primeFactors (fun p => (k : ℝ) / ((p : ℝ) - k))]
  exact hsum_le.trans (hprod_factor ▸ hprod_le)

private noncomputable def selbergD (s : BoundingSieve) (z : ℕ) : Finset ℕ :=
  s.prodPrimes.divisors.filter (fun d => d ≤ z)

private noncomputable def selbergS (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ l ∈ selbergD s z, s.selbergTerms l

private noncomputable def selbergWeights (s : BoundingSieve) (z : ℕ) (d : ℕ) : ℝ :=
  if d ∈ selbergD s z then
    (μ d : ℝ) * (s.nu d)⁻¹ * ((selbergS s z)⁻¹ * ∑ l ∈ selbergD s z, if d ∣ l then s.selbergTerms l else 0)
  else 0

private lemma selbergS_ge_one (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) : 1 ≤ selbergS s z := by
  have h1 : 1 ∈ selbergD s z :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, BoundingSieve.prodPrimes_ne_zero⟩, hz⟩
  have hg1 : s.selbergTerms 1 = 1 := BoundingSieve.selbergTerms_isMultiplicative.map_one
  have hpos : ∀ l ∈ selbergD s z, 0 ≤ s.selbergTerms l := fun l hl =>
    (BoundingSieve.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le
  unfold selbergS
  calc (1 : ℝ) = s.selbergTerms 1 := hg1.symm
    _ ≤ ∑ l ∈ selbergD s z, s.selbergTerms l := Finset.single_le_sum hpos h1

private lemma selbergWeights_one (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) :
    selbergWeights s z 1 = 1 := by
  have hS_pos : 0 < selbergS s z := by linarith [selbergS_ge_one s z hz]
  have h1 : 1 ∈ selbergD s z :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, BoundingSieve.prodPrimes_ne_zero⟩, hz⟩
  unfold selbergWeights
  rw [if_pos h1, ArithmeticFunction.moebius_apply_one, Int.cast_one, s.nu_mult.map_one, inv_one]
  have hsum1 : ∑ l ∈ selbergD s z, (if (1 : ℕ) ∣ l then s.selbergTerms l else 0) = selbergS s z := by
    unfold selbergS
    refine Finset.sum_congr rfl fun l _ => by simp
  rw [hsum1]
  field_simp [hS_pos.ne']

private lemma selberg_mainSum_eq (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (selbergWeights s z)) = (selbergS s z)⁻¹ := by
  have hS_pos : 0 < selbergS s z := by linarith [selbergS_ge_one s z hz]
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hinner : ∀ l ∈ s.prodPrimes.divisors,
      ∑ d ∈ s.prodPrimes.divisors, (if l ∣ d then s.nu d * selbergWeights s z d else 0) =
        if l ∈ selbergD s z then (selbergS s z)⁻¹ * (μ l : ℝ) * s.selbergTerms l else 0 := by
    intro l hl
    have hl_dvd : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
    have hterm_d : ∀ d ∈ s.prodPrimes.divisors,
        (if l ∣ d then s.nu d * selbergWeights s z d else 0) =
          if d ∈ selbergD s z then
            (if l ∣ d then (μ d : ℝ) * ((selbergS s z)⁻¹ * ∑ m ∈ selbergD s z, if d ∣ m then s.selbergTerms m else 0) else 0)
          else 0 := by
      intro d hd
      by_cases hd_mem : d ∈ selbergD s z
      · rw [if_pos hd_mem]
        have hnu_ne : s.nu d ≠ 0 := BoundingSieve.nu_ne_zero (Nat.dvd_of_mem_divisors hd)
        by_cases hld : l ∣ d
        · rw [if_pos hld, if_pos hld]
          unfold selbergWeights
          rw [if_pos hd_mem]
          field_simp [hnu_ne]
        · simp [hld]
      · rw [if_neg hd_mem]
        split_ifs with hld
        · unfold selbergWeights; rw [if_neg hd_mem, mul_zero]
        · rfl
    rw [Finset.sum_congr rfl hterm_d, ← Finset.sum_filter]
    have hfilt_eq : s.prodPrimes.divisors.filter (fun d => d ∈ selbergD s z) = selbergD s z := by
      ext d; simp only [Finset.mem_filter, selbergD]; tauto
    rw [hfilt_eq]
    have hswap :
        ∑ d ∈ selbergD s z,
            (if l ∣ d then (μ d : ℝ) * ((selbergS s z)⁻¹ * ∑ m ∈ selbergD s z, if d ∣ m then s.selbergTerms m else 0) else 0) =
          ∑ m ∈ selbergD s z, (selbergS s z)⁻¹ * s.selbergTerms m *
            ∑ d ∈ selbergD s z, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0 := by
      have h1 : ∀ d ∈ selbergD s z,
          (if l ∣ d then (μ d : ℝ) * ((selbergS s z)⁻¹ * ∑ m ∈ selbergD s z, if d ∣ m then s.selbergTerms m else 0) else 0) =
            ∑ m ∈ selbergD s z, (selbergS s z)⁻¹ * s.selbergTerms m * (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) := by
        intro d _
        by_cases hld : l ∣ d
        · rw [if_pos hld]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hdm : d ∣ m <;> simp [hld, hdm]; ring
        · rw [if_neg hld]
          symm
          refine Finset.sum_eq_zero fun m _ => ?_
          simp [hld]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    have hmoeb_sum : ∀ m ∈ selbergD s z,
        ∑ d ∈ selbergD s z, (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
          if m = l then (μ l : ℝ) else 0 := by
      intro m hm
      have hm_dvd : m ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1
      have hm_le_z : m ≤ z := (Finset.mem_filter.mp hm).2
      have hm_sf : Squarefree m := BoundingSieve.squarefree_of_dvd_prodPrimes hm_dvd
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_sf.ne_zero
      have hl_pos : 0 < l := Nat.pos_of_ne_zero (BoundingSieve.squarefree_of_dvd_prodPrimes hl_dvd).ne_zero
      by_cases hlm : l ∣ m
      · obtain ⟨q, hq⟩ := hlm
        have hq_pos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hqp
          · simp only [mul_zero] at hq; omega
          · exact hqp
        have hlq_cop : l.Coprime q := (Nat.squarefree_mul_iff.mp (hq ▸ hm_sf)).1
        have hbij :
            ∑ d ∈ selbergD s z, (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
              ∑ e ∈ q.divisors, (μ (l * e) : ℝ) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun d _ => d / l) ?_ ?_ ?_ ?_
          · intro d hd
            have hd_mem := Finset.mem_filter.mp hd
            have hld : l ∣ d := hd_mem.2.1
            have hdm : d ∣ m := hd_mem.2.2
            have hd_dvd_q : d / l ∣ q := by
              rcases hld with ⟨e, rfl⟩
              rw [Nat.mul_div_cancel_left _ hl_pos]
              rw [hq] at hdm
              exact Nat.dvd_of_mul_dvd_mul_left hl_pos hdm
            exact Nat.mem_divisors.mpr ⟨hd_dvd_q, hq_pos.ne'⟩
          · intro d₁ hd₁ d₂ hd₂ heq
            have hld1 := (Finset.mem_filter.mp hd₁).2.1
            have hld2 := (Finset.mem_filter.mp hd₂).2.1
            rw [← Nat.mul_div_cancel' hld1, ← Nat.mul_div_cancel' hld2, heq]
          · intro e he
            have heq := (Nat.mem_divisors.mp he).1
            have hdm : l * e ∣ m := hq ▸ Nat.mul_dvd_mul_left l heq
            have hd_dvd : l * e ∣ s.prodPrimes := hdm.trans hm_dvd
            have hd_le_z : l * e ≤ z := (Nat.le_of_dvd hm_pos hdm).trans hm_le_z
            have hd_Dz : l * e ∈ selbergD s z :=
              Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, BoundingSieve.prodPrimes_ne_zero⟩, hd_le_z⟩
            exact ⟨l * e, Finset.mem_filter.mpr ⟨hd_Dz, dvd_mul_right l e, hdm⟩,
              Nat.mul_div_cancel_left e hl_pos⟩
          · intro d hd
            rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2.1]
        rw [hbij]
        have hmul_mu : ∀ e ∈ q.divisors, (μ (l * e) : ℝ) = (μ l : ℝ) * (μ e : ℝ) := by
          intro e he
          have he_cop : l.Coprime e := hlq_cop.coprime_dvd_right (Nat.mem_divisors.mp he).1
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime he_cop]
          push_cast; rfl
        rw [Finset.sum_congr rfl hmul_mu, ← Finset.mul_sum, sum_moebius_divisors]
        by_cases hq1 : q = 1
        · have hml : m = l := by rw [hq, hq1, mul_one]
          simp [hq1, hml]
        · have hml : m ≠ l := by
            intro h_eq
            rw [h_eq] at hq
            have : l * 1 = l * q := by simpa using hq
            exact hq1 (Nat.eq_of_mul_eq_mul_left hl_pos this).symm
          simp [hq1, hml]
      · have hzero : ∑ d ∈ selbergD s z, (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun d _ => ?_
          split_ifs with hcond
          · exfalso; exact hlm (hcond.1.trans hcond.2)
          · rfl
        have hml : m ≠ l := by intro h_eq; subst h_eq; exact hlm dvd_rfl
        rw [hzero, if_neg hml]
    have hterm_m : ∀ m ∈ selbergD s z,
        (selbergS s z)⁻¹ * s.selbergTerms m * (∑ d ∈ selbergD s z, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
          if m = l then (selbergS s z)⁻¹ * (μ l : ℝ) * s.selbergTerms l else 0 := by
      intro m hm
      rw [hmoeb_sum m hm]
      split_ifs with hml
      · subst hml; ring
      · simp
    rw [Finset.sum_congr rfl hterm_m]
    by_cases hl_Dz : l ∈ selbergD s z
    · rw [if_pos hl_Dz, Finset.sum_ite_eq', if_pos hl_Dz]
    · rw [if_neg hl_Dz]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [if_neg (fun hml => hl_Dz (by rwa [← hml]))]
  have hmain_term : ∀ l ∈ s.prodPrimes.divisors,
      (s.selbergTerms l)⁻¹ * (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeights s z d else 0) ^ 2 =
        if l ∈ selbergD s z then (selbergS s z)⁻¹ ^ 2 * s.selbergTerms l else 0 := by
    intro l hl
    rw [hinner l hl]
    by_cases hl_Dz : l ∈ selbergD s z
    · rw [if_pos hl_Dz, if_pos hl_Dz]
      have hl_sf : Squarefree l := BoundingSieve.squarefree_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hl)
      have hmu2 : (μ l : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hl_sf
      have hg_ne : s.selbergTerms l ≠ 0 :=
        (BoundingSieve.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).ne'
      calc (s.selbergTerms l)⁻¹ * ((selbergS s z)⁻¹ * (μ l : ℝ) * s.selbergTerms l) ^ 2
          = (selbergS s z)⁻¹ ^ 2 * ((μ l : ℝ) ^ 2) * ((s.selbergTerms l)⁻¹ * s.selbergTerms l * s.selbergTerms l) := by ring
        _ = (selbergS s z)⁻¹ ^ 2 * 1 * (1 * s.selbergTerms l) := by rw [hmu2, inv_mul_cancel₀ hg_ne]
        _ = (selbergS s z)⁻¹ ^ 2 * s.selbergTerms l := by ring
    · simp [hl_Dz]
  rw [Finset.sum_congr rfl hmain_term, ← Finset.sum_filter]
  have hfilt_eq : s.prodPrimes.divisors.filter (fun l => l ∈ selbergD s z) = selbergD s z := by
    ext l; simp only [Finset.mem_filter, selbergD]; tauto
  rw [hfilt_eq, ← Finset.mul_sum]
  change (selbergS s z)⁻¹ ^ 2 * selbergS s z = (selbergS s z)⁻¹
  field_simp [hS_pos.ne']

private lemma selberg_weights_abs_le_one (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) :
    ∀ d, |selbergWeights s z d| ≤ 1 := by
  have hS_pos : 0 < selbergS s z := by linarith [selbergS_ge_one s z hz]
  intro d
  by_cases hd_Dz : d ∈ selbergD s z
  · have hd_dvd : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd_Dz).1
    have hd_sf : Squarefree d := BoundingSieve.squarefree_of_dvd_prodPrimes hd_dvd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sf.ne_zero
    let E := (selbergD s z).filter (fun e => d.Coprime e ∧ d * e ≤ z)
    have hsum_l :
        ∑ l ∈ selbergD s z, (if d ∣ l then s.selbergTerms l else 0) =
          s.selbergTerms d * ∑ e ∈ E, s.selbergTerms e := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun l _ => l / d) ?_ ?_ ?_ ?_
      · intro l hl
        have hl_mem := Finset.mem_filter.mp hl
        have hdl : d ∣ l := hl_mem.2
        have hl_dvd : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl_mem.1).1
        have hl_le_z : l ≤ z := (Finset.mem_filter.mp hl_mem.1).2
        have hl_sf : Squarefree l := BoundingSieve.squarefree_of_dvd_prodPrimes hl_dvd
        obtain ⟨e, he⟩ := hdl
        have he_eq : l / d = e := by rw [he, Nat.mul_div_cancel_left e hd_pos]
        have hde_cop : d.Coprime e := (Nat.squarefree_mul_iff.mp (he ▸ hl_sf)).1
        have he_dvd : e ∣ s.prodPrimes := (dvd_mul_left e d).trans (he ▸ hl_dvd)
        have he_pos : 0 < e := by
          rcases Nat.eq_zero_or_pos e with rfl | hep
          · simp only [mul_zero] at he; exact absurd he hl_sf.ne_zero
          · exact hep
        have he_le_z : e ≤ z := by nlinarith
        have he_Dz : e ∈ selbergD s z :=
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he_dvd, BoundingSieve.prodPrimes_ne_zero⟩, he_le_z⟩
        rw [he_eq]
        exact Finset.mem_filter.mpr ⟨he_Dz, hde_cop, he ▸ hl_le_z⟩
      · intro l₁ hl₁ l₂ hl₂ heq
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hl₁).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hl₂).2, heq]
      · intro e he
        have he_mem := Finset.mem_filter.mp he
        have he_dvd : e ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he_mem.1).1
        have hde_cop : d.Coprime e := he_mem.2.1
        have hde_dvd : d * e ∣ s.prodPrimes := hde_cop.mul_dvd_of_dvd_of_dvd hd_dvd he_dvd
        have hde_Dz : d * e ∈ selbergD s z :=
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hde_dvd, BoundingSieve.prodPrimes_ne_zero⟩, he_mem.2.2⟩
        exact ⟨d * e, Finset.mem_filter.mpr ⟨hde_Dz, dvd_mul_right d e⟩,
          Nat.mul_div_cancel_left e hd_pos⟩
      · intro l hl
        obtain ⟨e, he⟩ := (Finset.mem_filter.mp hl).2
        have he_eq : l / d = e := by rw [he, Nat.mul_div_cancel_left e hd_pos]
        have hl_dvd : l ∣ s.prodPrimes :=
          Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
        have hde_cop : d.Coprime e :=
          (Nat.squarefree_mul_iff.mp (he ▸ BoundingSieve.squarefree_of_dvd_prodPrimes hl_dvd)).1
        rw [he_eq, he]
        exact BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime hde_cop
    have hprod_le_S :
        (∑ r ∈ d.divisors, s.selbergTerms r) * (∑ e ∈ E, s.selbergTerms e) ≤ selbergS s z := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((d.divisors ×ˢ E : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro ⟨r₁, e₁⟩ hx1 ⟨r₂, e₂⟩ hx2 heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_product] at hx1 hx2
        have hr1 : r₁ ∣ d := (Nat.mem_divisors.mp hx1.1).1
        have hr2 : r₂ ∣ d := (Nat.mem_divisors.mp hx2.1).1
        have he1 : d.Coprime e₁ := (Finset.mem_filter.mp hx1.2).2.1
        have he2 : d.Coprime e₂ := (Finset.mem_filter.mp hx2.2).2.1
        have hr1_dvd_r2 : r₁ ∣ r₂ := (he2.coprime_dvd_left hr1).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right r₁ e₁)
        have hr2_dvd_r1 : r₂ ∣ r₁ := (he1.coprime_dvd_left hr2).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right r₂ e₂)
        have hr_eq : r₁ = r₂ := Nat.dvd_antisymm hr1_dvd_r2 hr2_dvd_r1
        have hr2_pos : 0 < r₂ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd_pos.ne' hr2)
        have he_eq : e₁ = e₂ := by
          rw [hr_eq] at heq
          exact Nat.eq_of_mul_eq_mul_left hr2_pos heq
        exact Prod.ext hr_eq he_eq
      have hsub : (d.divisors ×ˢ E).image (fun x : ℕ × ℕ => x.1 * x.2) ⊆ selbergD s z := by
        intro m hm
        rw [Finset.mem_image] at hm
        rcases hm with ⟨⟨r, e⟩, hx, rfl⟩
        rw [Finset.mem_product] at hx
        have hr : r ∣ d := (Nat.mem_divisors.mp hx.1).1
        have he_mem := Finset.mem_filter.mp hx.2
        have he_dvd : e ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he_mem.1).1
        have hre_cop : r.Coprime e := he_mem.2.1.coprime_dvd_left hr
        have hre_dvd : r * e ∣ s.prodPrimes := hre_cop.mul_dvd_of_dvd_of_dvd (hr.trans hd_dvd) he_dvd
        have hr_le_d : r ≤ d := Nat.le_of_dvd hd_pos hr
        have hre_le_z : r * e ≤ z := (Nat.mul_le_mul_right e hr_le_d).trans he_mem.2.2
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hre_dvd, BoundingSieve.prodPrimes_ne_zero⟩, hre_le_z⟩
      have hsum_eq :
          ∑ x ∈ d.divisors ×ˢ E, s.selbergTerms x.1 * s.selbergTerms x.2 =
            ∑ m ∈ (d.divisors ×ˢ E).image (fun x : ℕ × ℕ => x.1 * x.2), s.selbergTerms m := by
        have h1 : ∀ x ∈ d.divisors ×ˢ E, s.selbergTerms x.1 * s.selbergTerms x.2 = s.selbergTerms (x.1 * x.2) := by
          intro ⟨r, e⟩ hx
          rw [Finset.mem_product] at hx
          have hr : r ∣ d := (Nat.mem_divisors.mp hx.1).1
          have he_cop : d.Coprime e := (Finset.mem_filter.mp hx.2).2.1
          exact (BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime
            (he_cop.coprime_dvd_left hr)).symm
        rw [Finset.sum_congr rfl h1, Finset.sum_image (fun a ha b hb => hinj ha hb)]
      rw [hsum_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ =>
        (BoundingSieve.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)).le
    have hsum_div : ∑ r ∈ d.divisors, s.selbergTerms r = s.selbergTerms d * (s.nu d)⁻¹ := by
      have h1 := BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv (s := s) hd_dvd
      rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd BoundingSieve.prodPrimes_ne_zero hd_dvd] at h1
      exact h1
    rw [hsum_div] at hprod_le_S
    have hratio_le :
        (s.nu d)⁻¹ * ((selbergS s z)⁻¹ * ∑ l ∈ selbergD s z, if d ∣ l then s.selbergTerms l else 0) ≤ 1 := by
      rw [hsum_l]
      have hmul_le : (s.nu d)⁻¹ * (s.selbergTerms d * ∑ e ∈ E, s.selbergTerms e) ≤ selbergS s z := by
        nlinarith [hprod_le_S]
      have hre :
          (s.nu d)⁻¹ * ((selbergS s z)⁻¹ * (s.selbergTerms d * ∑ e ∈ E, s.selbergTerms e)) =
            (selbergS s z)⁻¹ * ((s.nu d)⁻¹ * (s.selbergTerms d * ∑ e ∈ E, s.selbergTerms e)) := by ring
      rw [hre]
      calc (selbergS s z)⁻¹ * ((s.nu d)⁻¹ * (s.selbergTerms d * ∑ e ∈ E, s.selbergTerms e))
          ≤ (selbergS s z)⁻¹ * selbergS s z :=
            mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hS_pos.le)
        _ = 1 := inv_mul_cancel₀ hS_pos.ne'
    have hratio_nonneg :
        0 ≤ (s.nu d)⁻¹ * ((selbergS s z)⁻¹ * ∑ l ∈ selbergD s z, if d ∣ l then s.selbergTerms l else 0) := by
      have h1 : 0 ≤ (s.nu d)⁻¹ := inv_nonneg.mpr (BoundingSieve.nu_pos_of_dvd_prodPrimes hd_dvd).le
      have h2 : 0 ≤ ∑ l ∈ selbergD s z, if d ∣ l then s.selbergTerms l else 0 :=
        Finset.sum_nonneg fun l hl => by
          split_ifs
          · exact (BoundingSieve.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le
          · exact le_rfl
      positivity
    unfold selbergWeights
    rw [if_pos hd_Dz, mul_assoc, abs_mul, abs_of_nonneg hratio_nonneg]
    have hmu_abs : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    nlinarith [abs_nonneg (μ d : ℝ)]
  · unfold selbergWeights; rw [if_neg hd_Dz, abs_zero]; exact zero_le_one

private lemma selberg_errSum_le (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z)
    (hrem : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ (d : ℝ)) :
    s.errSum (BoundingSieve.lambdaSquared (selbergWeights s z)) ≤ (z : ℝ) ^ 4 := by
  have hw := selberg_weights_abs_le_one s z hz
  let D := selbergD s z
  let w := selbergWeights s z
  have hterm_le : ∀ d ∈ s.prodPrimes.divisors,
      |BoundingSieve.lambdaSquared w d| * |s.rem d| ≤
        ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (z : ℝ) ^ 2 else 0 := by
    intro d hd
    have hd_dvd : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
    have hrem_d : |s.rem d| ≤ (d : ℝ) := hrem d hd_dvd
    have hlam_abs :
        |BoundingSieve.lambdaSquared w d| ≤
          ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 := by
      unfold BoundingSieve.lambdaSquared
      calc |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = d1.lcm d2 then w d1 * w d2 else 0|
          ≤ ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors, if d = d1.lcm d2 then w d1 * w d2 else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0| :=
            Finset.sum_le_sum fun d1 _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 := by
            have hsub1 : ∀ d1 ∈ d.divisors,
                ∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0| ≤
                  if d1 ∈ D then ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 else 0 := by
              intro d1 _
              by_cases h1 : d1 ∈ D
              · rw [if_pos h1]
                have hsub2 : ∀ d2 ∈ d.divisors,
                    |if d = d1.lcm d2 then w d1 * w d2 else 0| ≤
                      if d2 ∈ D then if d = d1.lcm d2 then (1 : ℝ) else 0 else 0 := by
                  intro d2 _
                  by_cases h2 : d2 ∈ D
                  · rw [if_pos h2]
                    split_ifs
                    · rw [abs_mul]
                      exact mul_le_one₀ (hw d1) (abs_nonneg _) (hw d2)
                    · simp
                  · rw [if_neg h2]
                    split_ifs
                    · have hw2 : w d2 = 0 := by unfold w selbergWeights; rw [if_neg h2]
                      simp [hw2]
                    · simp
                calc ∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0|
                    ≤ ∑ d2 ∈ d.divisors, if d2 ∈ D then if d = d1.lcm d2 then (1 : ℝ) else 0 else 0 :=
                      Finset.sum_le_sum hsub2
                  _ = ∑ d2 ∈ d.divisors.filter (fun x => x ∈ D), if d = d1.lcm d2 then (1 : ℝ) else 0 := by
                      rw [Finset.sum_filter]
                  _ ≤ ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 :=
                      Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx => (Finset.mem_filter.mp hx).2)
                        fun _ _ _ => by split_ifs <;> norm_num
              · rw [if_neg h1]
                refine Finset.sum_nonpos fun d2 _ => ?_
                split_ifs
                · have hw1 : w d1 = 0 := by unfold w selbergWeights; rw [if_neg h1]
                  simp [hw1]
                · simp
            calc ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0|
                ≤ ∑ d1 ∈ d.divisors, if d1 ∈ D then ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 else 0 :=
                  Finset.sum_le_sum hsub1
              _ = ∑ d1 ∈ d.divisors.filter (fun x => x ∈ D), ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 := by
                  rw [Finset.sum_filter]
              _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx => (Finset.mem_filter.mp hx).2)
                    fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    calc |BoundingSieve.lambdaSquared w d| * |s.rem d|
        ≤ (∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0) * |s.rem d| :=
          mul_le_mul_of_nonneg_right hlam_abs (abs_nonneg _)
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then |s.rem d| else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d2 _ => by split_ifs <;> ring
      _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (z : ℝ) ^ 2 else 0 := by
          refine Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => ?_
          split_ifs with heq
          · have hd1_le : d1 ≤ z := (Finset.mem_filter.mp hd1).2
            have hd2_le : d2 ≤ z := (Finset.mem_filter.mp hd2).2
            have hlcm_le : d1.lcm d2 ≤ d1 * d2 := Nat.div_le_self (d1 * d2) (d1.gcd d2)
            have hd_le_z2 : d ≤ z ^ 2 := by
              rw [heq]
              calc d1.lcm d2 ≤ d1 * d2 := hlcm_le
                _ ≤ z * z := Nat.mul_le_mul hd1_le hd2_le
                _ = z ^ 2 := by ring
            have hd_R : (d : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast hd_le_z2
            exact hrem_d.trans hd_R
          · exact le_rfl
  unfold BoundingSieve.errSum
  calc ∑ d ∈ s.prodPrimes.divisors, |BoundingSieve.lambdaSquared w d| * |s.rem d|
      ≤ ∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (z : ℝ) ^ 2 else 0 :=
        Finset.sum_le_sum hterm_le
    _ = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ d ∈ s.prodPrimes.divisors, if d = d1.lcm d2 then (z : ℝ) ^ 2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d1 _ => Finset.sum_comm
    _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, (z : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun d1 _ => Finset.sum_le_sum fun d2 _ => ?_
        by_cases hmem : d1.lcm d2 ∈ s.prodPrimes.divisors
        · rw [Finset.sum_ite_eq', if_pos hmem]
        · rw [Finset.sum_ite_eq', if_neg hmem]; positivity
    _ = (D.card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have hcard : D.card ≤ z := by
          calc D.card ≤ (Finset.Icc 1 z).card := by
                refine Finset.card_le_card fun d hd => ?_
                have hd_mem := Finset.mem_filter.mp hd
                have hd_pos : 0 < d :=
                  Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero BoundingSieve.prodPrimes_ne_zero
                    (Nat.mem_divisors.mp hd_mem.1).1)
                exact Finset.mem_Icc.mpr ⟨hd_pos, hd_mem.2⟩
            _ = z := by simp
        have hcardR : (D.card : ℝ) ≤ z := by exact_mod_cast hcard
        gcongr
    _ = (z : ℝ) ^ 4 := by ring

/-- Selberg upper bound sieve for prime `k`-tuples. -/
private lemma selberg_ktuple_bound {k X z Δ : ℕ} {h : Finset ℕ}
    (hk : 1 ≤ k) (hh : h.card = k) (hkz : k < z) (hΔ_pos : 0 < Δ)
    (hΔ_dvd : ∀ a ∈ h, ∀ b ∈ h, a < b → b - a ∣ Δ)
    (hm : 2 ≤ ⌊(z : ℝ) ^ ((1 : ℝ) / k)⌋₊) :
    (((Finset.Icc 1 X).filter (fun n => ∀ a ∈ h, (n + a).Prime)).card : ℝ) ≤
      (z : ℝ) + (z : ℝ) ^ 4 +
        (X : ℝ) * (phiRatio (k.factorial * Δ) / Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / k)⌋₊ : ℝ)) ^ k := by
  classical
  have hh_ne : h.Nonempty := Finset.card_pos.mp (by omega)
  let P_k : ℕ := ∏ p ∈ (Finset.Ioc k z).filter Nat.Prime, p
  have hPk_primes : ∀ p ∈ (Finset.Ioc k z).filter Nat.Prime, p.Prime :=
    fun p hp => (Finset.mem_filter.mp hp).2
  have hPk_sf : Squarefree P_k := squarefree_prod_primes _ hPk_primes
  have hPk_pos : 0 < P_k := Nat.pos_of_ne_zero hPk_sf.ne_zero
  have hp_dvd_Pk_iff : ∀ {p : ℕ}, p.Prime → (p ∣ P_k ↔ k < p ∧ p ≤ z) := by
    intro p hp
    rw [prime_dvd_prod_primes_iff hPk_primes hp, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, hp⟩⟩
  let nu : ArithmeticFunction ℝ := ArithmeticFunction.prodPrimeFactors (fun p => ((badRes h p).card : ℝ) / p)
  have hnu_mult : nu.IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  have hnu_pos : ∀ p : ℕ, p.Prime → p ∣ P_k → 0 < nu p := by
    intro p hp _
    dsimp [nu]
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
    have hc : 1 ≤ (badRes h p).card := card_badRes_prime_ge_one hh_ne hp
    have hc_pos : (0 : ℝ) < (badRes h p).card := by exact_mod_cast hc
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact div_pos hc_pos hp_pos
  have hnu_lt_one : ∀ p : ℕ, p.Prime → p ∣ P_k → nu p < 1 := by
    intro p hp hp_dvd
    dsimp [nu]
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
    have hkp : k < p := ((hp_dvd_Pk_iff hp).mp hp_dvd).1
    have hle : (badRes h p).card ≤ k := hh ▸ card_badRes_prime_le hp
    have hlt_R : ((badRes h p).card : ℝ) < p := by exact_mod_cast (lt_of_le_of_lt hle hkp)
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact (div_lt_one hp_pos).mpr hlt_R
  let s : BoundingSieve :=
    { support := (Finset.Icc 1 X).image (tupleProd h)
      prodPrimes := P_k
      prodPrimes_squarefree := hPk_sf
      weights := fun _ => 1
      weights_nonneg := fun _ => zero_le_one
      totalMass := (X : ℝ)
      nu := nu
      nu_mult := hnu_mult
      nu_pos_of_prime := hnu_pos
      nu_lt_one_of_prime := hnu_lt_one }
  have hnu_eq : ∀ {d : ℕ}, d ∣ P_k → s.nu d = ((badRes h d).card : ℝ) / d := by
    intro d hd
    have hd_sf : Squarefree d := hPk_sf.squarefree_of_dvd hd
    have hd0 : d ≠ 0 := hd_sf.ne_zero
    dsimp [s, nu]
    rw [ArithmeticFunction.prodPrimeFactors_apply hd0, card_badRes_squarefree hd_sf, Nat.cast_prod,
      Finset.prod_div_distrib]
    congr 1
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd_sf]
  have hmult_eq : ∀ {d : ℕ}, d ∣ P_k →
      s.multSum d = ∑ r ∈ badRes h d, (((Finset.Icc 1 X).filter (fun n => n % d = r)).card : ℝ) := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (hPk_sf.squarefree_of_dvd hd).ne_zero
    dsimp [s, BoundingSieve.multSum]
    rw [Finset.sum_image (fun a _ b _ hab => (tupleProd_strictMono hh_ne).injective hab),
      ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hpart : ((Finset.Icc 1 X).filter (fun n => d ∣ tupleProd h n)) =
        (badRes h d).biUnion (fun r => (Finset.Icc 1 X).filter (fun n => n % d = r)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro ⟨hn, hdvd⟩
        exact ⟨n % d, (dvd_tupleProd_iff_mem_badRes hd_pos).mp hdvd, hn, rfl⟩
      · rintro ⟨r, hr, hn, rfl⟩
        exact ⟨hn, (dvd_tupleProd_iff_mem_badRes hd_pos).mpr hr⟩
    rw [hpart, Finset.card_biUnion]
    · push_cast; rfl
    · intro r₁ _ r₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      have hm1 := (Finset.mem_filter.mp hn₁).2
      have hm2 := (Finset.mem_filter.mp hn₂).2
      exact hne (hm1.symm.trans hm2)
  have hrem_le : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ (d : ℝ) := by
    intro d hd
    have hd_Pk : d ∣ P_k := hd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (hPk_sf.squarefree_of_dvd hd_Pk).ne_zero
    unfold BoundingSieve.rem
    rw [hmult_eq hd_Pk, hnu_eq hd_Pk]
    dsimp [s]
    have hcard_mul : ((badRes h d).card : ℝ) / d * (X : ℝ) = ∑ _r ∈ badRes h d, (X : ℝ) / d := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hcard_mul, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ badRes h d, ((((Finset.Icc 1 X).filter (fun n => n % d = r)).card : ℝ) - (X : ℝ) / d)|
        ≤ ∑ r ∈ badRes h d, |(((Finset.Icc 1 X).filter (fun n => n % d = r)).card : ℝ) - (X : ℝ) / d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ badRes h d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr_lt : r < d := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
          exact abs_card_Icc_mod_sub_div_le_one X d r hd_pos hr_lt
      _ = ((badRes h d).card : ℝ) := by simp
      _ ≤ (d : ℝ) := by
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ (Finset.range d))).trans_eq
            (Finset.card_range d)
  have hsifted_ge :
      (((Finset.Icc 1 X).filter (fun n => ∀ a ∈ h, (n + a).Prime)).card : ℝ) ≤
        (z : ℝ) + s.siftedSum := by
    let F := (Finset.Icc 1 X).filter (fun n => ∀ a ∈ h, (n + a).Prime)
    let F₁ := F.filter (fun n => n ≤ z)
    let F₂ := F.filter (fun n => z < n)
    have hF_card : F.card ≤ F₁.card + F₂.card := by
      have hsub : F ⊆ F₁ ∪ F₂ := by
        intro n hn
        by_cases hnz : n ≤ z
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hnz⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, by omega⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hF1_le : F₁.card ≤ z := by
      calc F₁.card ≤ (Finset.Icc 1 z).card := by
            refine Finset.card_le_card fun n hn => ?_
            have hn1 := Finset.mem_filter.mp hn
            have hn2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn1.1).1
            exact Finset.mem_Icc.mpr ⟨hn2.1, hn1.2⟩
        _ = z := by simp
    have hF2_le : (F₂.card : ℝ) ≤ s.siftedSum := by
      dsimp [s, BoundingSieve.siftedSum]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      norm_cast
      refine Finset.card_le_card_of_injOn (tupleProd h) ?_ ?_
      · intro n hn
        rw [Finset.mem_coe, Finset.mem_filter] at hn ⊢
        have hnF := Finset.mem_filter.mp hn.1
        refine ⟨Finset.mem_image_of_mem _ hnF.1, ?_⟩
        rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
        by_contra hgcd
        set p := (Nat.gcd (tupleProd h n) P_k).minFac
        have hp_prime : p.Prime := Nat.minFac_prime hgcd
        have hp_dvd_tp : p ∣ tupleProd h n := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
        have hp_dvd_Pk : p ∣ P_k := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
        have hp_le_z : p ≤ z := ((hp_dvd_Pk_iff hp_prime).mp hp_dvd_Pk).2
        unfold tupleProd at hp_dvd_tp
        rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hp_dvd_tp
        rcases hp_dvd_tp with ⟨a, ha, hpa⟩
        have hna_prime : (n + a).Prime := hnF.2 a ha
        rcases hna_prime.eq_one_or_self_of_dvd p hpa with h1 | h2
        · exact hp_prime.ne_one h1
        · have : z < n + a := by omega
          omega
      · intro a _ b _ hab
        exact (tupleProd_strictMono hh_ne).injective hab
    have hF_R : (F.card : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) := by exact_mod_cast hF_card
    have hF1_R : (F₁.card : ℝ) ≤ z := by exact_mod_cast hF1_le
    linarith
  have hz1 : 1 ≤ z := by omega
  let D_z := selbergD s z
  let g := s.selbergTerms
  let S : ℝ := selbergS s z
  let w := selbergWeights s z
  have hupper : BoundingSieve.IsUpperMoebius (BoundingSieve.lambdaSquared w) :=
    BoundingSieve.upperMoebius_lambdaSquared w (selbergWeights_one s z hz1)
  have hmain_eq : s.mainSum (BoundingSieve.lambdaSquared w) = S⁻¹ :=
    selberg_mainSum_eq s z hz1
  have herr_le : s.errSum (BoundingSieve.lambdaSquared w) ≤ (z : ℝ) ^ 4 :=
    selberg_errSum_le s z hz1 hrem_le
  have hg_pos : ∀ l ∈ D_z, 0 < g l :=
    fun l hl => BoundingSieve.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)
  have hS_pos : 0 < S := by linarith [selbergS_ge_one s z hz1]
  let m := ⌊(z : ℝ) ^ ((1 : ℝ) / k)⌋₊
  have hm_ge1 : 1 ≤ m := by omega
  have hmk_le_z : (m : ℝ) ^ k ≤ z := rpow_div_nat_pow_le (Nat.cast_nonneg z) hk
  have hmk_le_z_nat : m ^ k ≤ z := by exact_mod_cast hmk_le_z
  have hm_le_z_nat : m ≤ z := (Nat.le_self_pow (by omega : k ≠ 0) m).trans hmk_le_z_nat
  let B := k.factorial * Δ
  have hB_pos : 0 < B := Nat.mul_pos (Nat.factorial_pos k) hΔ_pos
  let A := (Finset.Icc 1 m).filter (fun n => n.Coprime B)
  have hlog_le : Real.log m ≤ (∑ u ∈ A, (u : ℝ)⁻¹) * phiRatio B :=
    (log_le_harmonic m hm_ge1).trans (sum_inv_smooth_le_phiRatio hB_pos)
  have hpow_A : (Real.log m / phiRatio B) ^ k ≤ (∑ u ∈ A, (u : ℝ)⁻¹) ^ k := by
    have hdiv : Real.log m / phiRatio B ≤ ∑ u ∈ A, (u : ℝ)⁻¹ :=
      (div_le_iff₀ (phiRatio_pos B)).mpr hlog_le
    have hlog_nonneg : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm_ge1)
    have hdiv_nonneg : 0 ≤ Real.log m / phiRatio B := div_nonneg hlog_nonneg (phiRatio_pos B).le
    exact pow_le_pow_left₀ hdiv_nonneg hdiv k
  have hsum_A_pow :
      (∑ u ∈ A, (u : ℝ)⁻¹) ^ k ≤ S := by
    rw [Finset.sum_pow']
    have hprod_eq : ∀ t : Fin k → ℕ, (∏ i : Fin k, (t i : ℝ)⁻¹) = (∏ i : Fin k, (t i : ℝ))⁻¹ :=
      fun t => Finset.prod_inv_distrib (s := Finset.univ) (f := fun i : Fin k => (t i : ℝ))
    simp_rw [hprod_eq]
    let rad : (Fin k → ℕ) → ℕ := fun t => ∏ p ∈ (∏ i : Fin k, t i).primeFactors, p
    let L_set := (Fintype.piFinset (fun _ : Fin k => A)).image rad
    have hpart :
        ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), (∏ i : Fin k, (t i : ℝ))⁻¹ =
          ∑ l ∈ L_set, ∑ t ∈ (Fintype.piFinset (fun _ : Fin k => A)).filter (fun t => rad t = l),
            (∏ i : Fin k, (t i : ℝ))⁻¹ :=
      (Finset.sum_fiberwise_of_maps_to (fun t ht => Finset.mem_image_of_mem rad ht) _).symm
    rw [hpart]
    have hL_sub : L_set ⊆ D_z := by
      intro l hl
      rw [Finset.mem_image] at hl
      rcases hl with ⟨t, ht, rfl⟩
      have ht_mem := Fintype.mem_piFinset.mp ht
      have hprod_pos : 0 < ∏ i : Fin k, t i :=
        Finset.prod_pos fun i _ => (Finset.mem_Icc.mp (Finset.mem_filter.mp (ht_mem i)).1).1
      have hprod_le_z : ∏ i : Fin k, t i ≤ z := by
        calc ∏ i : Fin k, t i ≤ ∏ _i : Fin k, m :=
              Finset.prod_le_prod' fun i _ => (Finset.mem_Icc.mp (Finset.mem_filter.mp (ht_mem i)).1).2
          _ = m ^ k := by simp
          _ ≤ z := hmk_le_z_nat
      have hrad_dvd_prod : rad t ∣ ∏ i : Fin k, t i :=
        Nat.prod_primeFactors_dvd (∏ i : Fin k, t i)
      have hrad_le_z : rad t ≤ z := (Nat.le_of_dvd hprod_pos hrad_dvd_prod).trans hprod_le_z
      have hrad_sub : (∏ i : Fin k, t i).primeFactors ⊆ (Finset.Ioc k z).filter Nat.Prime := by
        intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd_prod : p ∣ ∏ i : Fin k, t i := Nat.dvd_of_mem_primeFactors hp
        rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hp_dvd_prod
        rcases hp_dvd_prod with ⟨i, _, hpi⟩
        have hti_mem := Finset.mem_filter.mp (ht_mem i)
        have hti_cop : (t i).Coprime B := hti_mem.2
        have hnot_dvd_B : ¬ p ∣ B := by
          intro hpB
          have : p ∣ Nat.gcd (t i) B := Nat.dvd_gcd hpi hpB
          rw [hti_cop.gcd_eq_one] at this
          exact hp_prime.ne_one (Nat.dvd_one.mp this)
        have hkp : k < p := by
          by_contra hle
          have hp_le_k : p ≤ k := by omega
          have hdvd_fac : p ∣ k.factorial := Nat.dvd_factorial hp_prime.pos hp_le_k
          exact hnot_dvd_B (hdvd_fac.trans (dvd_mul_right _ _))
        have hp_le_z : p ≤ z :=
          ((Nat.le_of_dvd (Finset.mem_Icc.mp hti_mem.1).1 hpi).trans
            (Finset.mem_Icc.mp hti_mem.1).2).trans hm_le_z_nat
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hkp, hp_le_z⟩, hp_prime⟩
      have hrad_dvd_Pk : rad t ∣ P_k := by
        dsimp [rad, P_k]
        rw [← Finset.prod_sdiff hrad_sub]
        exact dvd_mul_left _ _
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrad_dvd_Pk, hPk_pos.ne'⟩, hrad_le_z⟩
    have hl_bound : ∀ l ∈ L_set,
        ∑ t ∈ (Fintype.piFinset (fun _ : Fin k => A)).filter (fun t => rad t = l),
          (∏ i : Fin k, (t i : ℝ))⁻¹ ≤ g l := by
      intro l hl
      rw [Finset.mem_image] at hl
      rcases hl with ⟨t, ht, rfl⟩
      have ht_mem := Fintype.mem_piFinset.mp ht
      have hrad_primes : ∀ p ∈ (∏ i : Fin k, t i).primeFactors, p.Prime :=
        fun p hp => Nat.prime_of_mem_primeFactors hp
      have hrad_sf : Squarefree (rad t) := squarefree_prod_primes _ hrad_primes
      have hrad_pf : (rad t).primeFactors = (∏ i : Fin k, t i).primeFactors := by
        ext p
        rw [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hp, hp_dvd, _⟩
          exact (prime_dvd_prod_primes_iff hrad_primes hp).mp hp_dvd
        · intro hp
          have hp_prime := Nat.prime_of_mem_primeFactors hp
          exact ⟨hp_prime, (prime_dvd_prod_primes_iff hrad_primes hp_prime).mpr hp, hrad_sf.ne_zero⟩
      have hrad_prop : ∀ p ∈ (rad t).primeFactors, k < p ∧ ¬ p ∣ Δ := by
        intro p hp
        rw [hrad_pf] at hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd_prod : p ∣ ∏ i : Fin k, t i := Nat.dvd_of_mem_primeFactors hp
        rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hp_dvd_prod
        rcases hp_dvd_prod with ⟨i, _, hpi⟩
        have hti_cop : (t i).Coprime B := (Finset.mem_filter.mp (ht_mem i)).2
        have hnot_dvd_B : ¬ p ∣ B := by
          intro hpB
          have : p ∣ Nat.gcd (t i) B := Nat.dvd_gcd hpi hpB
          rw [hti_cop.gcd_eq_one] at this
          exact hp_prime.ne_one (Nat.dvd_one.mp this)
        have hkp : k < p := by
          by_contra hle
          exact hnot_dvd_B ((Nat.dvd_factorial hp_prime.pos (by omega)).trans (dvd_mul_right _ _))
        exact ⟨hkp, fun hpΔ => hnot_dvd_B (hpΔ.trans (dvd_mul_left _ _))⟩
      have hkl : ∀ p ∈ (rad t).primeFactors, k < p := fun p hp => (hrad_prop p hp).1
      have hA_sub : A ⊆ Finset.Icc 1 m := Finset.filter_subset _ _
      have h1 := sum_ktuple_rad_eq_le hrad_sf hkl hA_sub
      have hg_eq : g (rad t) = ∏ p ∈ (rad t).primeFactors, ((k : ℝ) / ((p : ℝ) - k)) := by
        have hmult := BoundingSieve.selbergTerms_isMultiplicative (s := s)
        dsimp [g]
        conv_lhs =>
          rw [← Nat.prod_primeFactors_of_squarefree hrad_sf,
            hmult.map_prod_of_subset_primeFactors (rad t) (rad t).primeFactors subset_rfl]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hkp : k < p := (hrad_prop p hp).1
        have hpΔ : ¬ p ∣ Δ := (hrad_prop p hp).2
        have hp_dvd_Pk : p ∣ P_k :=
          (Nat.dvd_of_mem_primeFactors hp).trans
            (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (hL_sub (Finset.mem_image_of_mem rad ht))).1)
        have hg_p := BoundingSieve.selbergTerms_apply (s := s) p
        have hnu_p : s.nu p = (k : ℝ) / p := by
          rw [hnu_eq hp_dvd_Pk, card_badRes_prime_eq hp_prime hΔ_dvd hpΔ, hh]
        rw [hg_p, hp_prime.primeFactors, Finset.prod_singleton, hnu_p]
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
        have hpk_pos : (0 : ℝ) < (p : ℝ) - k := by
          have : (k : ℝ) < p := by exact_mod_cast hkp
          linarith
        field_simp [hp_pos.ne', hpk_pos.ne']
      exact h1.trans_eq hg_eq.symm
    calc ∑ l ∈ L_set, ∑ t ∈ (Fintype.piFinset (fun _ : Fin k => A)).filter (fun t => rad t = l),
            (∏ i : Fin k, (t i : ℝ))⁻¹
        ≤ ∑ l ∈ L_set, g l := Finset.sum_le_sum hl_bound
      _ ≤ ∑ l ∈ D_z, g l := Finset.sum_le_sum_of_subset_of_nonneg hL_sub fun l hl _ => (hg_pos l hl).le
  have hS_lower : (Real.log m / phiRatio B) ^ k ≤ S := hpow_A.trans hsum_A_pow
  have hlogm_pos : 0 < Real.log m := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < m)
  have hratio_pos : 0 < (Real.log m / phiRatio B) ^ k :=
    pow_pos (div_pos hlogm_pos (phiRatio_pos B)) k
  have hS_inv_le : S⁻¹ ≤ (phiRatio B / Real.log m) ^ k := by
    calc S⁻¹ ≤ ((Real.log m / phiRatio B) ^ k)⁻¹ := inv_anti₀ hratio_pos hS_lower
      _ = ((Real.log m / phiRatio B)⁻¹) ^ k := (inv_pow _ k).symm
      _ = (phiRatio B / Real.log m) ^ k := by rw [inv_div]
  have hsifted_ub := s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w) hupper
  rw [hmain_eq] at hsifted_ub
  have hX_nonneg : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  calc (((Finset.Icc 1 X).filter (fun n => ∀ a ∈ h, (n + a).Prime)).card : ℝ)
      ≤ (z : ℝ) + s.siftedSum := hsifted_ge
    _ ≤ (z : ℝ) + ((X : ℝ) * S⁻¹ + s.errSum (BoundingSieve.lambdaSquared w)) := by
        dsimp [s] at hsifted_ub ⊢; linarith
    _ ≤ (z : ℝ) + ((X : ℝ) * (phiRatio B / Real.log m) ^ k + (z : ℝ) ^ 4) := by
        gcongr
    _ = (z : ℝ) + (z : ℝ) ^ 4 + (X : ℝ) * (phiRatio B / Real.log m) ^ k := by ring

end SelbergKTuple

section InsulatedDensity

private lemma one_add_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, (1 + x) ^ m ≤ 1 + ((2 : ℝ) ^ m - 1) * x
  | 0 => by norm_num
  | m + 1 => by
    have ih := one_add_pow_le hx0 hx1 m
    have h1x : 0 ≤ 1 + x := by linarith
    have hmul : (1 + x) ^ (m + 1) ≤ (1 + ((2 : ℝ) ^ m - 1) * x) * (1 + x) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih h1x
    have hm1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hx2 : x ^ 2 ≤ x := by nlinarith
    have hpoly : (1 + ((2 : ℝ) ^ m - 1) * x) * (1 + x) ≤ 1 + ((2 : ℝ) ^ (m + 1) - 1) * x := by
      have h1 : ((2 : ℝ) ^ m - 1) * x ^ 2 ≤ ((2 : ℝ) ^ m - 1) * x :=
        mul_le_mul_of_nonneg_left hx2 (by linarith)
      rw [pow_succ]
      nlinarith
    exact hmul.trans hpoly

private lemma sum_inv_sq_Icc_two_le_sub :
    ∀ A : ℕ, ∑ n ∈ Finset.Icc 2 A, ((n : ℝ) ^ 2)⁻¹ ≤ if A ≤ 1 then 0 else 1 - (A : ℝ)⁻¹
  | 0 => by simp
  | 1 => by simp
  | 2 => by
    simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, Finset.Icc_self, Finset.sum_singleton]
    norm_num
  | A + 3 => by
    have ih := sum_inv_sq_Icc_two_le_sub (A + 2)
    have hnot1 : ¬ (A + 2 ≤ 1) := by omega
    have hnot2 : ¬ (A + 3 ≤ 1) := by omega
    rw [if_neg hnot1] at ih
    rw [if_neg hnot2, Finset.sum_Icc_succ_top (by omega)]
    have hA2 : (2 : ℝ) ≤ ((A + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ A + 2)
    have hA3 : ((A + 3 : ℕ) : ℝ) = ((A + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hstep : (((A + 3 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (((A + 2 : ℕ) : ℝ))⁻¹ - (((A + 3 : ℕ) : ℝ))⁻¹ := by
      rw [hA3]
      have hp1 : (0 : ℝ) < ((A + 2 : ℕ) : ℝ) := by linarith
      have hp2 : (0 : ℝ) < ((A + 2 : ℕ) : ℝ) + 1 := by linarith
      rw [inv_sub_inv hp1.ne' hp2.ne', inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private lemma sum_inv_sq_Icc_two_le_one (A : ℕ) :
    ∑ n ∈ Finset.Icc 2 A, ((n : ℝ) ^ 2)⁻¹ ≤ 1 := by
  refine (sum_inv_sq_Icc_two_le_sub A).trans ?_
  split_ifs with h
  · norm_num
  · have hA : (0 : ℝ) ≤ (A : ℝ)⁻¹ := by positivity
    linarith

private lemma sum_phiRatio_pow_le (m A : ℕ) :
    ∑ n ∈ Finset.Icc 1 A, (phiRatio n) ^ m ≤ Real.exp ((2 : ℝ) ^ (m + 1)) * (A : ℝ) := by
  classical
  let K : ℝ := (2 : ℝ) ^ (m + 1)
  have hK_pos : 0 < K := by positivity
  have hprime_pow : ∀ p : ℕ, p.Prime →
      ((1 - (p : ℝ)⁻¹)⁻¹) ^ m ≤ 1 + K / (p : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    have h1p : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 2 / (p : ℝ) := by
      have hsub_pos : 0 < 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
        linarith
      rw [inv_eq_one_div, div_le_iff₀ hsub_pos]
      have hmul : (1 + 2 / (p : ℝ)) * (1 - (p : ℝ)⁻¹) = 1 + ((p : ℝ) - 2) / (p : ℝ) ^ 2 := by
        field_simp [hp_pos.ne']
        ring
      rw [hmul]
      have : 0 ≤ ((p : ℝ) - 2) / (p : ℝ) ^ 2 := div_nonneg (by linarith) (by positivity)
      linarith
    have hinv_nonneg : 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := zero_le_one.trans (one_le_inv_one_sub_inv hp)
    have h2p0 : 0 ≤ 2 / (p : ℝ) := by positivity
    have h2p1 : 2 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact hp2
    have hpow := (pow_le_pow_left₀ hinv_nonneg h1p m).trans (one_add_pow_le h2p0 h2p1 m)
    have hrhs : 1 + ((2 : ℝ) ^ m - 1) * (2 / (p : ℝ)) ≤ 1 + K / (p : ℝ) := by
      have : ((2 : ℝ) ^ m - 1) * (2 / (p : ℝ)) ≤ K / (p : ℝ) := by
        dsimp [K]
        rw [pow_succ]
        have : ((2 : ℝ) ^ m - 1) * 2 ≤ (2 : ℝ) ^ m * 2 := by linarith
        rw [mul_div_assoc']
        gcongr
      linarith
    exact hpow.trans hrhs
  let D_sf := (Finset.Icc 1 A).filter Squarefree
  have hterm_n : ∀ n ∈ Finset.Icc 1 A,
      (phiRatio n) ^ m ≤
        ∑ d ∈ D_sf, if d ∣ n then ∏ p ∈ d.primeFactors, (K / (p : ℝ)) else 0 := by
    intro n hn
    have hn_icc := Finset.mem_Icc.mp hn
    have hn_pos : 0 < n := hn_icc.1
    have hphi_le : (phiRatio n) ^ m ≤ ∏ p ∈ n.primeFactors, (1 + K / (p : ℝ)) := by
      unfold phiRatio
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod (fun p hp => by
        have := (one_le_inv_one_sub_inv (Nat.prime_of_mem_primeFactors hp))
        positivity) fun p hp => hprime_pow p (Nat.prime_of_mem_primeFactors hp)
    rw [Finset.prod_one_add] at hphi_le
    have hpow_eq :
        ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ s, (K / (p : ℝ)) =
          ∑ d ∈ D_sf, if d ∣ n then ∏ p ∈ d.primeFactors, (K / (p : ℝ)) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
      · intro s hs
        have hs_sub := Finset.mem_powerset.mp hs
        have hs_primes : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs_sub hp)
        have hd_sf : Squarefree (∏ p ∈ s, p) := squarefree_prod_primes s hs_primes
        have hd_dvd : (∏ p ∈ s, p) ∣ n := by
          have h1 : (∏ p ∈ s, p) ∣ ∏ p ∈ n.primeFactors, p := by
            rw [← Finset.prod_sdiff hs_sub]; exact dvd_mul_left _ _
          exact h1.trans (Nat.prod_primeFactors_dvd n)
        have hd_pos : 0 < ∏ p ∈ s, p := Nat.pos_of_ne_zero hd_sf.ne_zero
        have hd_le : ∏ p ∈ s, p ≤ A := (Nat.le_of_dvd hn_pos hd_dvd).trans hn_icc.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hd_sf⟩, hd_dvd⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        have hs1_primes : ∀ p ∈ s₁, p.Prime :=
          fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs₁ hp)
        have hs2_primes : ∀ p ∈ s₂, p.Prime :=
          fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs₂ hp)
        ext p
        by_cases hp : p.Prime
        · rw [← prime_dvd_prod_primes_iff hs1_primes hp, ← prime_dvd_prod_primes_iff hs2_primes hp, heq]
        · constructor <;> intro hmem
          · exact absurd (hs1_primes p hmem) hp
          · exact absurd (hs2_primes p hmem) hp
      · intro d hd
        have hd_mem := Finset.mem_filter.mp hd
        have hd_sf : Squarefree d := (Finset.mem_filter.mp hd_mem.1).2
        have hd_dvd : d ∣ n := hd_mem.2
        have hsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hd_dvd hn_pos.ne'
        exact ⟨d.primeFactors, Finset.mem_powerset.mpr hsub, Nat.prod_primeFactors_of_squarefree hd_sf⟩
      · intro s hs
        have hs_primes : ∀ p ∈ s, p.Prime :=
          fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
        have hd_sf : Squarefree (∏ p ∈ s, p) := squarefree_prod_primes s hs_primes
        have hpf : (∏ p ∈ s, p).primeFactors = s := by
          ext p
          rw [Nat.mem_primeFactors]
          constructor
          · rintro ⟨hp, hp_dvd, _⟩
            exact (prime_dvd_prod_primes_iff hs_primes hp).mp hp_dvd
          · intro hp_mem
            have hp_prime := hs_primes p hp_mem
            exact ⟨hp_prime, (prime_dvd_prod_primes_iff hs_primes hp_prime).mpr hp_mem, hd_sf.ne_zero⟩
        rw [hpf]
    exact hphi_le.trans_eq hpow_eq
  have hsum_swap :
      ∑ n ∈ Finset.Icc 1 A, (phiRatio n) ^ m ≤
        ∑ d ∈ D_sf,
          (((Finset.Icc 1 A).filter (fun n => d ∣ n)).card : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ)) := by
    calc ∑ n ∈ Finset.Icc 1 A, (phiRatio n) ^ m
        ≤ ∑ n ∈ Finset.Icc 1 A, ∑ d ∈ D_sf, if d ∣ n then ∏ p ∈ d.primeFactors, (K / (p : ℝ)) else 0 :=
          Finset.sum_le_sum hterm_n
      _ = ∑ d ∈ D_sf, ∑ n ∈ Finset.Icc 1 A, if d ∣ n then ∏ p ∈ d.primeFactors, (K / (p : ℝ)) else 0 :=
          Finset.sum_comm
      _ = ∑ d ∈ D_sf, (((Finset.Icc 1 A).filter (fun n => d ∣ n)).card : ℝ) *
            ∏ p ∈ d.primeFactors, (K / (p : ℝ)) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hterm_d : ∀ d ∈ D_sf,
      (((Finset.Icc 1 A).filter (fun n => d ∣ n)).card : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ)) ≤
        (A : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ) ^ 2) := by
    intro d hd
    have hd_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hd_pos : 0 < d := hd_icc.1
    have hd_sf : Squarefree d := (Finset.mem_filter.mp hd).2
    have hcard_le : ((Finset.Icc 1 A).filter (fun n => d ∣ n)).card ≤ A / d := by
      calc ((Finset.Icc 1 A).filter (fun n => d ∣ n)).card
          ≤ (Finset.Icc 1 (A / d)).card := by
            refine Finset.card_le_card_of_injOn (fun n => n / d) ?_ ?_
            · intro n hn
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
              have hq_pos : 0 < n / d := by
                rcases hn.2 with ⟨q, rfl⟩
                rw [Nat.mul_div_cancel_left q hd_pos]
                rcases Nat.eq_zero_or_pos q with rfl | hqp
                · simp at hn
                · exact hqp
              exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hq_pos, Nat.div_le_div_right hn.1.2⟩)
            · intro n₁ hn₁ n₂ hn₂ heq
              dsimp only at heq
              have h1 := (Finset.mem_filter.mp hn₁).2
              have h2 := (Finset.mem_filter.mp hn₂).2
              rw [← Nat.div_mul_cancel h1, ← Nat.div_mul_cancel h2, heq]
        _ = A / d := by simp
    have hcard_R : (((Finset.Icc 1 A).filter (fun n => d ∣ n)).card : ℝ) ≤ (A : ℝ) / d := by
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
      have h1 : (((Finset.Icc 1 A).filter (fun n => d ∣ n)).card : ℝ) ≤ (A / d : ℕ) := by
        exact_mod_cast hcard_le
      have h2 : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / d := by
        rw [le_div_iff₀ hdR]; exact_mod_cast Nat.div_mul_le_self A d
      exact h1.trans h2
    have hprod_nonneg : 0 ≤ ∏ p ∈ d.primeFactors, (K / (p : ℝ)) :=
      Finset.prod_nonneg fun p _ => by positivity
    have hmul : (((Finset.Icc 1 A).filter (fun n => d ∣ n)).card : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ)) ≤
        ((A : ℝ) / d) * ∏ p ∈ d.primeFactors, (K / (p : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard_R hprod_nonneg
    have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd_sf]
      push_cast
      rfl
    have heq_rhs : ((A : ℝ) / d) * ∏ p ∈ d.primeFactors, (K / (p : ℝ)) =
        (A : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ) ^ 2) := by
      rw [hd_prod, div_eq_mul_inv, mul_assoc]
      congr 1
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      field_simp [hp_pos.ne']
    exact hmul.trans_eq heq_rhs
  have hinj_pf : Set.InjOn (fun d : ℕ => d.primeFactors) (D_sf : Set ℕ) := by
    intro d₁ hd1 d₂ hd2 heq
    dsimp only at heq
    have hsf1 : Squarefree d₁ := (Finset.mem_filter.mp hd1).2
    have hsf2 : Squarefree d₂ := (Finset.mem_filter.mp hd2).2
    rw [← Nat.prod_primeFactors_of_squarefree hsf1, ← Nat.prod_primeFactors_of_squarefree hsf2, heq]
  have hsub_pf : D_sf.image (fun d => d.primeFactors) ⊆ (Nat.primesLE A).powerset := by
    intro s hs
    rw [Finset.mem_image] at hs
    rcases hs with ⟨d, hd, rfl⟩
    rw [Finset.mem_powerset]
    intro p hp
    have hd_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ A := (Nat.le_of_dvd hd_icc.1 (Nat.dvd_of_mem_primeFactors hp)).trans hd_icc.2
    exact Nat.mem_primesLE.mpr ⟨hp_le, hp_prime⟩
  have hsum_pf_le :
      ∑ d ∈ D_sf, ∏ p ∈ d.primeFactors, (K / (p : ℝ) ^ 2) ≤
        ∏ p ∈ Nat.primesLE A, (1 + K / (p : ℝ) ^ 2) := by
    let g_pf : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (K / (p : ℝ) ^ 2)
    have h1 : ∑ d ∈ D_sf, g_pf d.primeFactors = ∑ s ∈ D_sf.image (fun d => d.primeFactors), g_pf s :=
      (Finset.sum_image (fun a ha b hb => hinj_pf ha hb)).symm
    have h2 : ∑ s ∈ D_sf.image (fun d => d.primeFactors), g_pf s ≤
        ∑ s ∈ (Nat.primesLE A).powerset, g_pf s :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_pf fun s _ _ =>
        Finset.prod_nonneg fun p _ => by positivity
    have h3 : ∑ s ∈ (Nat.primesLE A).powerset, g_pf s = ∏ p ∈ Nat.primesLE A, (1 + K / (p : ℝ) ^ 2) :=
      (Finset.prod_one_add _).symm
    exact h1.trans_le (h2.trans_eq h3)
  have hexp_le : ∏ p ∈ Nat.primesLE A, (1 + K / (p : ℝ) ^ 2) ≤ Real.exp K := by
    have h1 : ∏ p ∈ Nat.primesLE A, (1 + K / (p : ℝ) ^ 2) ≤
        Real.exp (∑ p ∈ Nat.primesLE A, K / (p : ℝ) ^ 2) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod (fun p _ => by positivity) fun p _ => ?_
      linarith [Real.add_one_le_exp (K / (p : ℝ) ^ 2)]
    have hsum_le : ∑ p ∈ Nat.primesLE A, K / (p : ℝ) ^ 2 ≤ K := by
      have hsub : Nat.primesLE A ⊆ Finset.Icc 2 A := by
        intro p hp
        have hmem := Nat.mem_primesLE.mp hp
        exact Finset.mem_Icc.mpr ⟨hmem.2.two_le, hmem.1⟩
      calc ∑ p ∈ Nat.primesLE A, K / (p : ℝ) ^ 2
          = K * ∑ p ∈ Nat.primesLE A, ((p : ℝ) ^ 2)⁻¹ := by
            simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
        _ ≤ K * ∑ n ∈ Finset.Icc 2 A, ((n : ℝ) ^ 2)⁻¹ := by
            gcongr
        _ ≤ K * 1 := by gcongr; exact sum_inv_sq_Icc_two_le_one A
        _ = K := mul_one K
    exact h1.trans (Real.exp_le_exp.mpr hsum_le)
  calc ∑ n ∈ Finset.Icc 1 A, (phiRatio n) ^ m
      ≤ ∑ d ∈ D_sf, (((Finset.Icc 1 A).filter (fun n => d ∣ n)).card : ℝ) *
          ∏ p ∈ d.primeFactors, (K / (p : ℝ)) := hsum_swap
    _ ≤ ∑ d ∈ D_sf, (A : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ) ^ 2) := Finset.sum_le_sum hterm_d
    _ = (A : ℝ) * ∑ d ∈ D_sf, ∏ p ∈ d.primeFactors, (K / (p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ (A : ℝ) * Real.exp K := mul_le_mul_of_nonneg_left (hsum_pf_le.trans hexp_le) (Nat.cast_nonneg A)
    _ = Real.exp K * (A : ℝ) := mul_comm _ _

private lemma mul_three_le_sum_cube {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  let M := max a (max b c)
  have haM : a ≤ M := le_max_left _ _
  have hbM : b ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hcM : c ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have h1 : a * b * c ≤ M ^ 3 := by
    have hab : 0 ≤ a * b := mul_nonneg ha hb
    have hM0 : 0 ≤ M := ha.trans haM
    calc a * b * c ≤ (M * M) * M := by gcongr
      _ = M ^ 3 := by ring
  have h2 : M ^ 3 ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
    have hM : M = a ∨ M = b ∨ M = c := by
      rcases max_choice a (max b c) with h | h
      · exact Or.inl h
      · rcases max_choice b c with h' | h'
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    have ha3 : 0 ≤ a ^ 3 := pow_nonneg ha 3
    have hb3 : 0 ≤ b ^ 3 := pow_nonneg hb 3
    have hc3 : 0 ≤ c ^ 3 := pow_nonneg hc 3
    rcases hM with hM | hM | hM <;> rw [hM] <;> linarith
  exact h1.trans h2

private lemma mul_six_le_sum_pow_six {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    a * b * c * d * e * f ≤ a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6 + e ^ 6 + f ^ 6 := by
  let M := max a (max b (max c (max d (max e f))))
  have haM : a ≤ M := le_max_left _ _
  have hbM : b ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hcM : c ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hdM : d ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have heM : e ≤ M :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hfM : f ≤ M :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have h1 : a * b * c * d * e * f ≤ M ^ 6 := by
    calc a * b * c * d * e * f ≤ M * M * M * M * M * M := by gcongr
      _ = M ^ 6 := by ring
  have h2 : M ^ 6 ≤ a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6 + e ^ 6 + f ^ 6 := by
    have ha6 : 0 ≤ a ^ 6 := pow_nonneg ha 6
    have hb6 : 0 ≤ b ^ 6 := pow_nonneg hb 6
    have hc6 : 0 ≤ c ^ 6 := pow_nonneg hc 6
    have hd6 : 0 ≤ d ^ 6 := pow_nonneg hd 6
    have he6 : 0 ≤ e ^ 6 := pow_nonneg he 6
    have hf6 : 0 ≤ f ^ 6 := pow_nonneg hf 6
    dsimp [M]
    rcases max_choice a (max b (max c (max d (max e f)))) with h | h
    · rw [h]; linarith
    · rcases max_choice b (max c (max d (max e f))) with h1 | h1
      · rw [h, h1]; linarith
      · rcases max_choice c (max d (max e f)) with h2 | h2
        · rw [h, h1, h2]; linarith
        · rcases max_choice d (max e f) with h3 | h3
          · rw [h, h1, h2, h3]; linarith
          · rcases max_choice e f with h4 | h4
            · rw [h, h1, h2, h3, h4]; linarith
            · rw [h, h1, h2, h3, h4]; linarith
  exact h1.trans h2

private lemma sum_comp_le_of_fiber_card {α : Type*} (P : Finset α) (B K : ℕ)
    (π : α → ℕ) (f : ℕ → ℝ) (hf : ∀ w, 0 ≤ f w)
    (hmap : ∀ q ∈ P, π q ∈ Finset.Icc 1 B)
    (hfib : ∀ w ∈ Finset.Icc 1 B, (P.filter (fun q => π q = w)).card ≤ K) :
    ∑ q ∈ P, f (π q) ≤ (K : ℝ) * ∑ w ∈ Finset.Icc 1 B, f w := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun q => f (π q))]
  calc ∑ w ∈ Finset.Icc 1 B, ∑ q ∈ P.filter (fun q => π q = w), f (π q)
      = ∑ w ∈ Finset.Icc 1 B, ((P.filter (fun q => π q = w)).card : ℝ) * f w := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_congr rfl (fun q hq => by rw [(Finset.mem_filter.mp hq).2]),
            Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ Finset.Icc 1 B, (K : ℝ) * f w := by
          refine Finset.sum_le_sum fun w hw => ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib w hw) (hf w)
    _ = (K : ℝ) * ∑ w ∈ Finset.Icc 1 B, f w := (Finset.mul_sum _ _ _).symm

private lemma sum_three_tuple_close_le {X M H z : ℕ} (h3z : 3 < z)
    (hm3 : 2 ≤ ⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊) :
    ∑ q ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun q => Int.natAbs ((q.2 : ℤ) - q.1) ≤ H + 1),
        (((Finset.Icc 1 X).filter (fun p => ∀ a ∈ ({0, q.1, q.1 + q.2} : Finset ℕ), (p + a).Prime)).card : ℝ)
      ≤ (M * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
          (X : ℝ) * (108 * Real.exp ((2 : ℝ) ^ 10) * (2 * H + 3) * M) /
            (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by
  classical
  let P3 := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun q => Int.natAbs ((q.2 : ℤ) - q.1) ≤ H + 1)
  have hP3_card : P3.card ≤ M * (2 * H + 3) := by
    have hsub : P3 ⊆ (Finset.Icc 1 M).biUnion
        (fun s => (Finset.Icc (s - (H + 1)) (s + (H + 1))).image (fun t => (s, t))) := by
      intro ⟨s, t⟩ hst
      have hm := Finset.mem_filter.mp hst
      have hs := (Finset.mem_product.mp hm.1).1
      have hdiff : Int.natAbs ((t : ℤ) - s) ≤ H + 1 := hm.2
      refine Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩⟩ <;> omega
    calc P3.card ≤ ((Finset.Icc 1 M).biUnion
            (fun s => (Finset.Icc (s - (H + 1)) (s + (H + 1))).image (fun t => (s, t)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ s ∈ Finset.Icc 1 M,
            ((Finset.Icc (s - (H + 1)) (s + (H + 1))).image (fun t => (s, t))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Finset.Icc 1 M, (2 * H + 3) := by
          refine Finset.sum_le_sum fun s _ => ?_
          calc ((Finset.Icc (s - (H + 1)) (s + (H + 1))).image (fun t => (s, t))).card
              ≤ (Finset.Icc (s - (H + 1)) (s + (H + 1))).card := Finset.card_image_le
            _ ≤ 2 * H + 3 := by simp; omega
      _ = M * (2 * H + 3) := by simp
  have hterm : ∀ q ∈ P3,
      (((Finset.Icc 1 X).filter (fun p => ∀ a ∈ ({0, q.1, q.1 + q.2} : Finset ℕ), (p + a).Prime)).card : ℝ)
        ≤ (z : ℝ) + (z : ℝ) ^ 4 +
            (X : ℝ) * (27 * ((phiRatio q.1) ^ 9 + (phiRatio q.2) ^ 9 + (phiRatio (q.1 + q.2)) ^ 9)) /
              (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by
    intro ⟨s, t⟩ hst
    have hm := Finset.mem_filter.mp hst
    have hs := Finset.mem_Icc.mp (Finset.mem_product.mp hm.1).1
    have ht := Finset.mem_Icc.mp (Finset.mem_product.mp hm.1).2
    let h : Finset ℕ := {0, s, s + t}
    have hh : h.card = 3 := by
      dsimp [h]
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    let Δ := s * t * (s + t)
    have hΔ_pos : 0 < Δ := by positivity [hs.1, ht.1]
    have hΔ_dvd : ∀ a ∈ h, ∀ b ∈ h, a < b → b - a ∣ Δ := by
      intro a ha b hb hab
      dsimp [h] at ha hb
      rcases Finset.mem_insert.mp ha with ha0 | ha1
      · rw [ha0] at hab ⊢
        rcases Finset.mem_insert.mp hb with hb0 | hb1
        · rw [hb0] at hab; omega
        · rcases Finset.mem_insert.mp hb1 with hbs | hb2
          · rw [hbs]; exact ⟨t * (s + t), by dsimp [Δ]; ring⟩
          · rw [Finset.mem_singleton.mp hb2]; exact ⟨s * t, by dsimp [Δ]; ring⟩
      · rcases Finset.mem_insert.mp ha1 with has | ha2
        · rw [has] at hab ⊢
          rcases Finset.mem_insert.mp hb with hb0 | hb1
          · rw [hb0] at hab; omega
          · rcases Finset.mem_insert.mp hb1 with hbs | hb2
            · rw [hbs] at hab; omega
            · rw [Finset.mem_singleton.mp hb2, show s + t - s = t by omega]
              exact ⟨s * (s + t), by dsimp [Δ]; ring⟩
        · rw [Finset.mem_singleton.mp ha2] at hab
          rcases Finset.mem_insert.mp hb with hb0 | hb1
          · rw [hb0] at hab; omega
          · rcases Finset.mem_insert.mp hb1 with hbs | hb2
            · rw [hbs] at hab; omega
            · rw [Finset.mem_singleton.mp hb2] at hab; omega
    have hsieve := selberg_ktuple_bound (k := 3) (X := X) (z := z) (Δ := Δ)
      (by omega) hh h3z hΔ_pos hΔ_dvd hm3
    have hphi : (phiRatio (Nat.factorial 3 * Δ)) ^ 3 ≤
        27 * ((phiRatio s) ^ 9 + (phiRatio t) ^ 9 + (phiRatio (s + t)) ^ 9) := by
      have hst_ne : s * t ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'
      have h6_ne : Nat.factorial 3 ≠ 0 := by positivity
      have h1 : phiRatio (Nat.factorial 3 * Δ) ≤
          3 * phiRatio s * phiRatio t * phiRatio (s + t) := by
        have hst_le : phiRatio (s * t) ≤ phiRatio s * phiRatio t :=
          phiRatio_mul_le (by omega) (by omega)
        calc phiRatio (Nat.factorial 3 * Δ)
            ≤ phiRatio (Nat.factorial 3) * phiRatio Δ := phiRatio_mul_le h6_ne hΔ_ne
          _ = 3 * phiRatio (s * t * (s + t)) := by rw [phiRatio_factorial_three]
          _ ≤ 3 * (phiRatio (s * t) * phiRatio (s + t)) :=
              mul_le_mul_of_nonneg_left (phiRatio_mul_le hst_ne (by omega)) (by norm_num)
          _ ≤ 3 * ((phiRatio s * phiRatio t) * phiRatio (s + t)) := by
              have hpos : 0 ≤ phiRatio (s + t) := (phiRatio_pos _).le
              nlinarith
          _ = 3 * phiRatio s * phiRatio t * phiRatio (s + t) := by ring
      have hnonneg : 0 ≤ phiRatio (Nat.factorial 3 * Δ) := (phiRatio_pos _).le
      have h2 := pow_le_pow_left₀ hnonneg h1 3
      have h3 : (3 * phiRatio s * phiRatio t * phiRatio (s + t)) ^ 3 =
          27 * ((phiRatio s) ^ 3 * (phiRatio t) ^ 3 * (phiRatio (s + t)) ^ 3) := by ring
      have h4 := mul_three_le_sum_cube (pow_nonneg (phiRatio_pos s).le 3)
        (pow_nonneg (phiRatio_pos t).le 3) (pow_nonneg (phiRatio_pos (s + t)).le 3)
      have h5 : ((phiRatio s) ^ 3) ^ 3 + ((phiRatio t) ^ 3) ^ 3 + ((phiRatio (s + t)) ^ 3) ^ 3 =
          (phiRatio s) ^ 9 + (phiRatio t) ^ 9 + (phiRatio (s + t)) ^ 9 := by ring
      linarith
    have hlog_pos : 0 < Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) := by
      apply Real.log_pos; exact_mod_cast (by omega : 1 < ⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊)
    have hdiv_le : (phiRatio (Nat.factorial 3 * Δ) / Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 ≤
        (27 * ((phiRatio s) ^ 9 + (phiRatio t) ^ 9 + (phiRatio (s + t)) ^ 9)) /
          (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right hphi (pow_nonneg hlog_pos.le 3)
    calc (((Finset.Icc 1 X).filter (fun p => ∀ a ∈ h, (p + a).Prime)).card : ℝ)
        ≤ (z : ℝ) + (z : ℝ) ^ 4 + (X : ℝ) * (phiRatio (Nat.factorial 3 * Δ) / Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := hsieve
      _ ≤ (z : ℝ) + (z : ℝ) ^ 4 + (X : ℝ) * ((27 * ((phiRatio s) ^ 9 + (phiRatio t) ^ 9 + (phiRatio (s + t)) ^ 9)) /
            (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3) := by gcongr
      _ = (z : ℝ) + (z : ℝ) ^ 4 + (X : ℝ) * (27 * ((phiRatio s) ^ 9 + (phiRatio t) ^ 9 + (phiRatio (s + t)) ^ 9)) /
            (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by ring
  let C₉ := Real.exp ((2 : ℝ) ^ 10)
  have hsum_s : ∑ q ∈ P3, (phiRatio q.1) ^ 9 ≤ (2 * H + 3 : ℝ) * C₉ * M := by
    have h1 := sum_comp_le_of_fiber_card P3 M (2 * H + 3) Prod.fst (fun w => (phiRatio w) ^ 9)
      (fun w => pow_nonneg (phiRatio_pos w).le 9)
      (fun q hq => (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
      (fun w _ => by
        calc (P3.filter (fun q => q.1 = w)).card
            ≤ (Finset.Icc (w - (H + 1)) (w + (H + 1))).card := by
              refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
              · intro q hq
                have hq_mem := Finset.mem_filter.mp hq
                have hqP := Finset.mem_filter.mp hq_mem.1
                have hdiff : Int.natAbs ((q.2 : ℤ) - q.1) ≤ H + 1 := hqP.2
                have hqw : q.1 = w := hq_mem.2
                rw [Finset.mem_coe, Finset.mem_Icc]
                omega
              · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
                have ha1 : a₁ = w := (Finset.mem_filter.mp h1).2
                have ha2 : a₂ = w := (Finset.mem_filter.mp h2).2
                exact Prod.ext (ha1.trans ha2.symm) heq
          _ ≤ 2 * H + 3 := by simp; omega)
    have hphi_M := sum_phiRatio_pow_le 9 M
    calc ∑ q ∈ P3, (phiRatio q.1) ^ 9
        ≤ ((2 * H + 3 : ℕ) : ℝ) * ∑ w ∈ Finset.Icc 1 M, (phiRatio w) ^ 9 := h1
      _ ≤ (2 * H + 3 : ℝ) * (C₉ * M) := by
          have hcast : ((2 * H + 3 : ℕ) : ℝ) = (2 * H + 3 : ℝ) := by push_cast; ring
          rw [hcast]
          exact mul_le_mul_of_nonneg_left hphi_M (by positivity)
      _ = (2 * H + 3 : ℝ) * C₉ * M := by ring
  have hsum_t : ∑ q ∈ P3, (phiRatio q.2) ^ 9 ≤ (2 * H + 3 : ℝ) * C₉ * M := by
    have h1 := sum_comp_le_of_fiber_card P3 M (2 * H + 3) Prod.snd (fun w => (phiRatio w) ^ 9)
      (fun w => pow_nonneg (phiRatio_pos w).le 9)
      (fun q hq => (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2)
      (fun w _ => by
        calc (P3.filter (fun q => q.2 = w)).card
            ≤ (Finset.Icc (w - (H + 1)) (w + (H + 1))).card := by
              refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
              · intro q hq
                have hq_mem := Finset.mem_filter.mp hq
                have hqP := Finset.mem_filter.mp hq_mem.1
                have hdiff : Int.natAbs ((q.2 : ℤ) - q.1) ≤ H + 1 := hqP.2
                have hqw : q.2 = w := hq_mem.2
                rw [Finset.mem_coe, Finset.mem_Icc]
                omega
              · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
                have hb1 : b₁ = w := (Finset.mem_filter.mp h1).2
                have hb2 : b₂ = w := (Finset.mem_filter.mp h2).2
                exact Prod.ext heq (hb1.trans hb2.symm)
          _ ≤ 2 * H + 3 := by simp; omega)
    have hphi_M := sum_phiRatio_pow_le 9 M
    calc ∑ q ∈ P3, (phiRatio q.2) ^ 9
        ≤ ((2 * H + 3 : ℕ) : ℝ) * ∑ w ∈ Finset.Icc 1 M, (phiRatio w) ^ 9 := h1
      _ ≤ (2 * H + 3 : ℝ) * (C₉ * M) := by
          have hcast : ((2 * H + 3 : ℕ) : ℝ) = (2 * H + 3 : ℝ) := by push_cast; ring
          rw [hcast]
          exact mul_le_mul_of_nonneg_left hphi_M (by positivity)
      _ = (2 * H + 3 : ℝ) * C₉ * M := by ring
  have hsum_st : ∑ q ∈ P3, (phiRatio (q.1 + q.2)) ^ 9 ≤ 2 * (2 * H + 3 : ℝ) * C₉ * M := by
    have h1 := sum_comp_le_of_fiber_card P3 (2 * M) (2 * H + 3) (fun q => q.1 + q.2)
      (fun w => (phiRatio w) ^ 9)
      (fun w => pow_nonneg (phiRatio_pos w).le 9)
      (fun q hq => by
        have hm := Finset.mem_filter.mp hq
        have hs := Finset.mem_Icc.mp (Finset.mem_product.mp hm.1).1
        have ht := Finset.mem_Icc.mp (Finset.mem_product.mp hm.1).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun w _ => by
        calc (P3.filter (fun q => q.1 + q.2 = w)).card
            ≤ (Finset.Icc ((w - (H + 1)) / 2) ((w + H + 1) / 2)).card := by
              refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
              · intro q hq
                have hq_mem := Finset.mem_filter.mp hq
                have hqP := Finset.mem_filter.mp hq_mem.1
                have hdiff : Int.natAbs ((q.2 : ℤ) - q.1) ≤ H + 1 := hqP.2
                have hqw : q.1 + q.2 = w := hq_mem.2
                rw [Finset.mem_coe, Finset.mem_Icc]
                omega
              · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
                have hs1 : a₁ + b₁ = w := (Finset.mem_filter.mp h1).2
                have hs2 : a₂ + b₂ = w := (Finset.mem_filter.mp h2).2
                dsimp at heq
                exact Prod.ext heq (by omega)
          _ ≤ 2 * H + 3 := by simp; omega)
    have hphi_2M := sum_phiRatio_pow_le 9 (2 * M)
    calc ∑ q ∈ P3, (phiRatio (q.1 + q.2)) ^ 9
        ≤ ((2 * H + 3 : ℕ) : ℝ) * ∑ w ∈ Finset.Icc 1 (2 * M), (phiRatio w) ^ 9 := h1
      _ ≤ (2 * H + 3 : ℝ) * (C₉ * ((2 * M : ℕ) : ℝ)) := by
          have hcast : ((2 * H + 3 : ℕ) : ℝ) = (2 * H + 3 : ℝ) := by push_cast; ring
          rw [hcast]
          exact mul_le_mul_of_nonneg_left hphi_2M (by positivity)
      _ = 2 * (2 * H + 3 : ℝ) * C₉ * M := by push_cast; ring
  have hlog_pos : 0 < Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) := by
    apply Real.log_pos; exact_mod_cast (by omega : 1 < ⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊)
  have hcard_R : (P3.card : ℝ) ≤ (M * (2 * H + 3) : ℝ) := by
    exact_mod_cast hP3_card
  calc ∑ q ∈ P3, (((Finset.Icc 1 X).filter (fun p => ∀ a ∈ ({0, q.1, q.1 + q.2} : Finset ℕ), (p + a).Prime)).card : ℝ)
      ≤ ∑ q ∈ P3, ((z : ℝ) + (z : ℝ) ^ 4 +
          (X : ℝ) * (27 * ((phiRatio q.1) ^ 9 + (phiRatio q.2) ^ 9 + (phiRatio (q.1 + q.2)) ^ 9)) /
            (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3) := Finset.sum_le_sum hterm
    _ = (P3.card : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
          (X : ℝ) * (27 * (∑ q ∈ P3, (phiRatio q.1) ^ 9 + ∑ q ∈ P3, (phiRatio q.2) ^ 9 +
            ∑ q ∈ P3, (phiRatio (q.1 + q.2)) ^ 9)) / (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
            ← Finset.mul_sum]
          ring
    _ ≤ (M * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
          (X : ℝ) * (27 * ((2 * H + 3 : ℝ) * C₉ * M + (2 * H + 3 : ℝ) * C₉ * M +
            2 * (2 * H + 3 : ℝ) * C₉ * M)) / (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by
          gcongr
    _ = (M * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
          (X : ℝ) * (108 * C₉ * (2 * H + 3) * M) / (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by ring

private lemma sum_four_tuple_close_le {X M H z : ℕ} (h4z : 4 < z)
    (hm4 : 2 ≤ ⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊) :
    ∑ q ∈ ((Finset.Icc 1 M ×ˢ Finset.Icc 1 (2 * M)) ×ˢ Finset.Icc 1 M).filter
        (fun q => Int.natAbs ((q.2 : ℤ) - q.1.1) ≤ H + 1),
        (((Finset.Icc 1 X).filter
          (fun p => ∀ a ∈ ({0, q.1.1, q.1.1 + q.1.2, q.1.1 + q.1.2 + q.2} : Finset ℕ), (p + a).Prime)).card : ℝ)
      ≤ (2 * M ^ 2 * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
          (X : ℝ) * (1296 * Real.exp ((2 : ℝ) ^ 25) * (2 * H + 3) * M ^ 2) /
            (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4 := by
  classical
  let P3 := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun q => Int.natAbs ((q.2 : ℤ) - q.1) ≤ H + 1)
  have hP3_card : P3.card ≤ M * (2 * H + 3) := by
    have hsub : P3 ⊆ (Finset.Icc 1 M).biUnion
        (fun s => (Finset.Icc (s - (H + 1)) (s + (H + 1))).image (fun t => (s, t))) := by
      intro ⟨s, t⟩ hst
      have hm := Finset.mem_filter.mp hst
      exact Finset.mem_biUnion.mpr ⟨s, (Finset.mem_product.mp hm.1).1,
        Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩
    calc P3.card ≤ ((Finset.Icc 1 M).biUnion
            (fun s => (Finset.Icc (s - (H + 1)) (s + (H + 1))).image (fun t => (s, t)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ s ∈ Finset.Icc 1 M,
            ((Finset.Icc (s - (H + 1)) (s + (H + 1))).image (fun t => (s, t))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Finset.Icc 1 M, (2 * H + 3) := by
          refine Finset.sum_le_sum fun s _ => ?_
          calc ((Finset.Icc (s - (H + 1)) (s + (H + 1))).image (fun t => (s, t))).card
              ≤ (Finset.Icc (s - (H + 1)) (s + (H + 1))).card := Finset.card_image_le
            _ ≤ 2 * H + 3 := by simp; omega
      _ = M * (2 * H + 3) := by simp
  let P4 := ((Finset.Icc 1 M ×ˢ Finset.Icc 1 (2 * M)) ×ˢ Finset.Icc 1 M).filter
    (fun q => Int.natAbs ((q.2 : ℤ) - q.1.1) ≤ H + 1)
  have hP4_card : P4.card ≤ 2 * M ^ 2 * (2 * H + 3) := by
    calc P4.card ≤ (P3 ×ˢ Finset.Icc 1 (2 * M)).card := by
          refine Finset.card_le_card_of_injOn (fun q => ((q.1.1, q.2), q.1.2)) ?_ ?_
          · intro ⟨⟨s, u⟩, t⟩ hq
            have hm := Finset.mem_filter.mp hq
            have hsu := Finset.mem_product.mp (Finset.mem_product.mp hm.1).1
            have ht := (Finset.mem_product.mp hm.1).2
            dsimp only
            exact Finset.mem_coe.mpr (Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsu.1, ht⟩, hm.2⟩, hsu.2⟩)
          · intro ⟨⟨s₁, u₁⟩, t₁⟩ _ ⟨⟨s₂, u₂⟩, t₂⟩ _ heq
            dsimp only at heq
            simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
            rfl
      _ = P3.card * (2 * M) := by simp [Finset.card_product]
      _ ≤ (M * (2 * H + 3)) * (2 * M) := Nat.mul_le_mul_right _ hP3_card
      _ = 2 * M ^ 2 * (2 * H + 3) := by ring
  have hterm : ∀ q ∈ P4,
      (((Finset.Icc 1 X).filter
        (fun p => ∀ a ∈ ({0, q.1.1, q.1.1 + q.1.2, q.1.1 + q.1.2 + q.2} : Finset ℕ), (p + a).Prime)).card : ℝ)
        ≤ (z : ℝ) + (z : ℝ) ^ 4 +
            (X : ℝ) * (81 * ((phiRatio q.1.1) ^ 24 + (phiRatio q.1.2) ^ 24 + (phiRatio q.2) ^ 24 +
              (phiRatio (q.1.1 + q.1.2)) ^ 24 + (phiRatio (q.1.2 + q.2)) ^ 24 +
              (phiRatio (q.1.1 + q.1.2 + q.2)) ^ 24)) /
              (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4 := by
    intro ⟨⟨s, u⟩, t⟩ hq
    have hm := Finset.mem_filter.mp hq
    have hs := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hm.1).1).1
    have hu := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hm.1).1).2
    have ht := Finset.mem_Icc.mp (Finset.mem_product.mp hm.1).2
    dsimp only at hm hs hu ht
    let h : Finset ℕ := {0, s, s + u, s + u + t}
    have hh : h.card = 4 := by
      dsimp [h]
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    let Δ := s * u * t * (s + u) * (u + t) * (s + u + t)
    have hΔ_pos : 0 < Δ := by positivity [hs.1, hu.1, ht.1]
    have hΔ_dvd : ∀ a ∈ h, ∀ b ∈ h, a < b → b - a ∣ Δ := by
      intro a ha b hb hab
      dsimp [h] at ha hb
      rcases Finset.mem_insert.mp ha with ha0 | ha1
      · rw [ha0] at hab ⊢
        rcases Finset.mem_insert.mp hb with hb0 | hb1
        · rw [hb0] at hab; omega
        · rcases Finset.mem_insert.mp hb1 with hbs | hb2
          · rw [hbs]; exact ⟨u * t * (s + u) * (u + t) * (s + u + t), by dsimp [Δ]; ring⟩
          · rcases Finset.mem_insert.mp hb2 with hbsu | hb3
            · rw [hbsu]; exact ⟨s * u * t * (u + t) * (s + u + t), by dsimp [Δ]; ring⟩
            · rw [Finset.mem_singleton.mp hb3]
              exact ⟨s * u * t * (s + u) * (u + t), by dsimp [Δ]; ring⟩
      · rcases Finset.mem_insert.mp ha1 with has | ha2
        · rw [has] at hab ⊢
          rcases Finset.mem_insert.mp hb with hb0 | hb1
          · rw [hb0] at hab; omega
          · rcases Finset.mem_insert.mp hb1 with hbs | hb2
            · rw [hbs] at hab; omega
            · rcases Finset.mem_insert.mp hb2 with hbsu | hb3
              · rw [hbsu, show s + u - s = u by omega]
                exact ⟨s * t * (s + u) * (u + t) * (s + u + t), by dsimp [Δ]; ring⟩
              · rw [Finset.mem_singleton.mp hb3, show s + u + t - s = u + t by omega]
                exact ⟨s * u * t * (s + u) * (s + u + t), by dsimp [Δ]; ring⟩
        · rcases Finset.mem_insert.mp ha2 with hasu | ha3
          · rw [hasu] at hab ⊢
            rcases Finset.mem_insert.mp hb with hb0 | hb1
            · rw [hb0] at hab; omega
            · rcases Finset.mem_insert.mp hb1 with hbs | hb2
              · rw [hbs] at hab; omega
              · rcases Finset.mem_insert.mp hb2 with hbsu | hb3
                · rw [hbsu] at hab; omega
                · rw [Finset.mem_singleton.mp hb3, show s + u + t - (s + u) = t by omega]
                  exact ⟨s * u * (s + u) * (u + t) * (s + u + t), by dsimp [Δ]; ring⟩
          · rw [Finset.mem_singleton.mp ha3] at hab
            rcases Finset.mem_insert.mp hb with hb0 | hb1
            · rw [hb0] at hab; omega
            · rcases Finset.mem_insert.mp hb1 with hbs | hb2
              · rw [hbs] at hab; omega
              · rcases Finset.mem_insert.mp hb2 with hbsu | hb3
                · rw [hbsu] at hab; omega
                · rw [Finset.mem_singleton.mp hb3] at hab; omega
    have hsieve := selberg_ktuple_bound (k := 4) (X := X) (z := z) (Δ := Δ)
      (by omega) hh h4z hΔ_pos hΔ_dvd hm4
    have hphi : (phiRatio (Nat.factorial 4 * Δ)) ^ 4 ≤
        81 * ((phiRatio s) ^ 24 + (phiRatio u) ^ 24 + (phiRatio t) ^ 24 +
          (phiRatio (s + u)) ^ 24 + (phiRatio (u + t)) ^ 24 + (phiRatio (s + u + t)) ^ 24) := by
      have h1 : phiRatio (Nat.factorial 4 * Δ) ≤
          3 * phiRatio s * phiRatio u * phiRatio t *
            phiRatio (s + u) * phiRatio (u + t) * phiRatio (s + u + t) := by
        have h24_ne : Nat.factorial 4 ≠ 0 := by positivity
        have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'
        have hp1 : phiRatio Δ ≤ phiRatio s * phiRatio u * phiRatio t *
            phiRatio (s + u) * phiRatio (u + t) * phiRatio (s + u + t) := by
          dsimp [Δ]
          have ha5 : phiRatio (s * u) ≤ phiRatio s * phiRatio u :=
            phiRatio_mul_le (by omega) (by omega)
          have ha4 : phiRatio (s * u * t) ≤ phiRatio (s * u) * phiRatio t :=
            phiRatio_mul_le (Nat.mul_ne_zero (by omega) (by omega)) (by omega)
          have ha3 : phiRatio (s * u * t * (s + u)) ≤
              phiRatio (s * u * t) * phiRatio (s + u) :=
            phiRatio_mul_le (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)) (by omega)
          have ha2 : phiRatio (s * u * t * (s + u) * (u + t)) ≤
              phiRatio (s * u * t * (s + u)) * phiRatio (u + t) :=
            phiRatio_mul_le (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)) (by omega)) (by omega)
          have ha1 : phiRatio (s * u * t * (s + u) * (u + t) * (s + u + t)) ≤
              phiRatio (s * u * t * (s + u) * (u + t)) * phiRatio (s + u + t) :=
            phiRatio_mul_le (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
          have hpos_t : 0 ≤ phiRatio t := (phiRatio_pos _).le
          have hpos_su : 0 ≤ phiRatio (s + u) := (phiRatio_pos _).le
          have hpos_ut : 0 ≤ phiRatio (u + t) := (phiRatio_pos _).le
          have hpos_sut : 0 ≤ phiRatio (s + u + t) := (phiRatio_pos _).le
          calc phiRatio (s * u * t * (s + u) * (u + t) * (s + u + t))
              ≤ phiRatio (s * u * t * (s + u) * (u + t)) * phiRatio (s + u + t) := ha1
            _ ≤ (phiRatio (s * u * t * (s + u)) * phiRatio (u + t)) * phiRatio (s + u + t) :=
                mul_le_mul_of_nonneg_right ha2 hpos_sut
            _ ≤ ((phiRatio (s * u * t) * phiRatio (s + u)) * phiRatio (u + t)) * phiRatio (s + u + t) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha3 hpos_ut) hpos_sut
            _ ≤ (((phiRatio (s * u) * phiRatio t) * phiRatio (s + u)) * phiRatio (u + t)) * phiRatio (s + u + t) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha4 hpos_su) hpos_ut) hpos_sut
            _ ≤ ((((phiRatio s * phiRatio u) * phiRatio t) * phiRatio (s + u)) * phiRatio (u + t)) * phiRatio (s + u + t) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha5 hpos_t) hpos_su) hpos_ut) hpos_sut
        calc phiRatio (Nat.factorial 4 * Δ)
            ≤ phiRatio (Nat.factorial 4) * phiRatio Δ := phiRatio_mul_le h24_ne hΔ_ne
          _ = 3 * phiRatio Δ := by rw [phiRatio_factorial_four]
          _ ≤ 3 * (phiRatio s * phiRatio u * phiRatio t *
                phiRatio (s + u) * phiRatio (u + t) * phiRatio (s + u + t)) :=
              mul_le_mul_of_nonneg_left hp1 (by norm_num)
          _ = 3 * phiRatio s * phiRatio u * phiRatio t *
                phiRatio (s + u) * phiRatio (u + t) * phiRatio (s + u + t) := by ring
      have hnonneg : 0 ≤ phiRatio (Nat.factorial 4 * Δ) := (phiRatio_pos _).le
      have h2 := pow_le_pow_left₀ hnonneg h1 4
      have h3 : (3 * phiRatio s * phiRatio u * phiRatio t *
            phiRatio (s + u) * phiRatio (u + t) * phiRatio (s + u + t)) ^ 4 =
          81 * ((phiRatio s) ^ 4 * (phiRatio u) ^ 4 * (phiRatio t) ^ 4 *
            (phiRatio (s + u)) ^ 4 * (phiRatio (u + t)) ^ 4 * (phiRatio (s + u + t)) ^ 4) := by ring
      have h4 := mul_six_le_sum_pow_six (pow_nonneg (phiRatio_pos s).le 4)
        (pow_nonneg (phiRatio_pos u).le 4) (pow_nonneg (phiRatio_pos t).le 4)
        (pow_nonneg (phiRatio_pos (s + u)).le 4) (pow_nonneg (phiRatio_pos (u + t)).le 4)
        (pow_nonneg (phiRatio_pos (s + u + t)).le 4)
      have h5 : ((phiRatio s) ^ 4) ^ 6 + ((phiRatio u) ^ 4) ^ 6 + ((phiRatio t) ^ 4) ^ 6 +
            ((phiRatio (s + u)) ^ 4) ^ 6 + ((phiRatio (u + t)) ^ 4) ^ 6 + ((phiRatio (s + u + t)) ^ 4) ^ 6 =
          (phiRatio s) ^ 24 + (phiRatio u) ^ 24 + (phiRatio t) ^ 24 +
            (phiRatio (s + u)) ^ 24 + (phiRatio (u + t)) ^ 24 + (phiRatio (s + u + t)) ^ 24 := by ring
      linarith
    have hlog_pos : 0 < Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ) := by
      apply Real.log_pos; exact_mod_cast (by omega : 1 < ⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    have hdiv_le : (phiRatio (Nat.factorial 4 * Δ) / Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4 ≤
        (81 * ((phiRatio s) ^ 24 + (phiRatio u) ^ 24 + (phiRatio t) ^ 24 +
          (phiRatio (s + u)) ^ 24 + (phiRatio (u + t)) ^ 24 + (phiRatio (s + u + t)) ^ 24)) /
          (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right hphi (pow_nonneg hlog_pos.le 4)
    calc (((Finset.Icc 1 X).filter (fun p => ∀ a ∈ h, (p + a).Prime)).card : ℝ)
        ≤ (z : ℝ) + (z : ℝ) ^ 4 + (X : ℝ) * (phiRatio (Nat.factorial 4 * Δ) / Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4 := hsieve
      _ ≤ (z : ℝ) + (z : ℝ) ^ 4 + (X : ℝ) * ((81 * ((phiRatio s) ^ 24 + (phiRatio u) ^ 24 + (phiRatio t) ^ 24 +
            (phiRatio (s + u)) ^ 24 + (phiRatio (u + t)) ^ 24 + (phiRatio (s + u + t)) ^ 24)) /
            (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4) := by gcongr
      _ = (z : ℝ) + (z : ℝ) ^ 4 + (X : ℝ) * (81 * ((phiRatio s) ^ 24 + (phiRatio u) ^ 24 + (phiRatio t) ^ 24 +
            (phiRatio (s + u)) ^ 24 + (phiRatio (u + t)) ^ 24 + (phiRatio (s + u + t)) ^ 24)) /
            (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4 := by ring
  let C₂₄ := Real.exp ((2 : ℝ) ^ 25)
  have hsum_s : ∑ q ∈ P4, (phiRatio q.1.1) ^ 24 ≤ 2 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 := by
    have h1 := sum_comp_le_of_fiber_card P4 M (2 * M * (2 * H + 3)) (fun q => q.1.1)
      (fun w => (phiRatio w) ^ 24) (fun w => pow_nonneg (phiRatio_pos w).le 24)
      (fun q hq => (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).1)
      (fun w _ => by
        calc (P4.filter (fun q => q.1.1 = w)).card
            ≤ (Finset.Icc 1 (2 * M) ×ˢ Finset.Icc (w - (H + 1)) (w + (H + 1))).card := by
              refine Finset.card_le_card_of_injOn (fun q => (q.1.2, q.2)) ?_ ?_
              · intro ⟨⟨s, u⟩, t⟩ hq
                have hq_mem := Finset.mem_filter.mp hq
                have hqP := Finset.mem_filter.mp hq_mem.1
                have hu := (Finset.mem_product.mp (Finset.mem_product.mp hqP.1).1).2
                have hdiff : Int.natAbs ((t : ℤ) - s) ≤ H + 1 := hqP.2
                have hsw : s = w := hq_mem.2
                dsimp only
                exact Finset.mem_coe.mpr (Finset.mem_product.mpr
                  ⟨hu, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
              · intro ⟨⟨s₁, u₁⟩, t₁⟩ h1 ⟨⟨s₂, u₂⟩, t₂⟩ h2 heq
                dsimp only at heq
                simp only [Prod.mk.injEq] at heq
                have hs1 : s₁ = w := (Finset.mem_filter.mp h1).2
                have hs2 : s₂ = w := (Finset.mem_filter.mp h2).2
                exact Prod.ext (Prod.ext (hs1.trans hs2.symm) heq.1) heq.2
          _ ≤ 2 * M * (2 * H + 3) := by
              rw [Finset.card_product, Nat.card_Icc]
              have hc2 : (Finset.Icc (w - (H + 1)) (w + (H + 1))).card ≤ 2 * H + 3 := by simp; omega
              calc (2 * M + 1 - 1) * (Finset.Icc (w - (H + 1)) (w + (H + 1))).card
                  ≤ 2 * M * (2 * H + 3) := by gcongr; omega)
    have hphi := sum_phiRatio_pow_le 24 M
    calc ∑ q ∈ P4, (phiRatio q.1.1) ^ 24
        ≤ ((2 * M * (2 * H + 3) : ℕ) : ℝ) * ∑ w ∈ Finset.Icc 1 M, (phiRatio w) ^ 24 := h1
      _ ≤ (2 * M * (2 * H + 3) : ℝ) * (C₂₄ * M) := by
          have hcast : ((2 * M * (2 * H + 3) : ℕ) : ℝ) = 2 * M * (2 * H + 3) := by push_cast; ring
          rw [hcast]
          exact mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = 2 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 := by ring
  have hsum_t : ∑ q ∈ P4, (phiRatio q.2) ^ 24 ≤ 2 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 := by
    have h1 := sum_comp_le_of_fiber_card P4 M (2 * M * (2 * H + 3)) (fun q => q.2)
      (fun w => (phiRatio w) ^ 24) (fun w => pow_nonneg (phiRatio_pos w).le 24)
      (fun q hq => (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2)
      (fun w _ => by
        calc (P4.filter (fun q => q.2 = w)).card
            ≤ (Finset.Icc 1 (2 * M) ×ˢ Finset.Icc (w - (H + 1)) (w + (H + 1))).card := by
              refine Finset.card_le_card_of_injOn (fun q => (q.1.2, q.1.1)) ?_ ?_
              · intro ⟨⟨s, u⟩, t⟩ hq
                have hq_mem := Finset.mem_filter.mp hq
                have hqP := Finset.mem_filter.mp hq_mem.1
                have hu := (Finset.mem_product.mp (Finset.mem_product.mp hqP.1).1).2
                have hdiff : Int.natAbs ((t : ℤ) - s) ≤ H + 1 := hqP.2
                have htw : t = w := hq_mem.2
                dsimp only
                exact Finset.mem_coe.mpr (Finset.mem_product.mpr
                  ⟨hu, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
              · intro ⟨⟨s₁, u₁⟩, t₁⟩ h1 ⟨⟨s₂, u₂⟩, t₂⟩ h2 heq
                dsimp only at heq
                simp only [Prod.mk.injEq] at heq
                have ht1 : t₁ = w := (Finset.mem_filter.mp h1).2
                have ht2 : t₂ = w := (Finset.mem_filter.mp h2).2
                exact Prod.ext (Prod.ext heq.2 heq.1) (ht1.trans ht2.symm)
          _ ≤ 2 * M * (2 * H + 3) := by
              rw [Finset.card_product, Nat.card_Icc]
              have hc2 : (Finset.Icc (w - (H + 1)) (w + (H + 1))).card ≤ 2 * H + 3 := by simp; omega
              calc (2 * M + 1 - 1) * (Finset.Icc (w - (H + 1)) (w + (H + 1))).card
                  ≤ 2 * M * (2 * H + 3) := by gcongr; omega)
    have hphi := sum_phiRatio_pow_le 24 M
    calc ∑ q ∈ P4, (phiRatio q.2) ^ 24
        ≤ ((2 * M * (2 * H + 3) : ℕ) : ℝ) * ∑ w ∈ Finset.Icc 1 M, (phiRatio w) ^ 24 := h1
      _ ≤ (2 * M * (2 * H + 3) : ℝ) * (C₂₄ * M) := by
          have hcast : ((2 * M * (2 * H + 3) : ℕ) : ℝ) = 2 * M * (2 * H + 3) := by push_cast; ring
          rw [hcast]
          exact mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = 2 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 := by ring
  have hfib_P3 : ∀ (B : ℕ) (π : (ℕ × ℕ) × ℕ → ℕ),
      (∀ q₁ ∈ P4, ∀ q₂ ∈ P4, π q₁ = π q₂ → q₁.1.1 = q₂.1.1 → q₁.2 = q₂.2 → q₁ = q₂) →
      ∀ w ∈ Finset.Icc 1 B, (P4.filter (fun q => π q = w)).card ≤ M * (2 * H + 3) := by
    intro B π hinj w _
    calc (P4.filter (fun q => π q = w)).card
        ≤ P3.card := by
          refine Finset.card_le_card_of_injOn (fun q => (q.1.1, q.2)) ?_ ?_
          · intro q hq
            have hqP := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
            have hsu := Finset.mem_product.mp (Finset.mem_product.mp hqP.1).1
            have ht := (Finset.mem_product.mp hqP.1).2
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsu.1, ht⟩, hqP.2⟩)
          · intro q₁ h1 q₂ h2 heq
            have h1' := Finset.mem_filter.mp h1
            have h2' := Finset.mem_filter.mp h2
            simp only [Prod.mk.injEq] at heq
            exact hinj q₁ h1'.1 q₂ h2'.1 (h1'.2.trans h2'.2.symm) heq.1 heq.2
      _ ≤ M * (2 * H + 3) := hP3_card
  have hsum_u : ∑ q ∈ P4, (phiRatio q.1.2) ^ 24 ≤ 2 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 := by
    have h1 := sum_comp_le_of_fiber_card P4 (2 * M) (M * (2 * H + 3)) (fun q => q.1.2)
      (fun w => (phiRatio w) ^ 24) (fun w => pow_nonneg (phiRatio_pos w).le 24)
      (fun q hq => (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).2)
      (hfib_P3 (2 * M) (fun q => q.1.2) fun ⟨⟨s₁, u₁⟩, t₁⟩ _ ⟨⟨s₂, u₂⟩, t₂⟩ _ hπ hs ht => by
        dsimp at hπ hs ht; subst hπ; subst hs; subst ht; rfl)
    have hphi := sum_phiRatio_pow_le 24 (2 * M)
    calc ∑ q ∈ P4, (phiRatio q.1.2) ^ 24
        ≤ ((M * (2 * H + 3) : ℕ) : ℝ) * ∑ w ∈ Finset.Icc 1 (2 * M), (phiRatio w) ^ 24 := h1
      _ ≤ (M * (2 * H + 3) : ℝ) * (C₂₄ * ((2 * M : ℕ) : ℝ)) := by
          have hcast : ((M * (2 * H + 3) : ℕ) : ℝ) = M * (2 * H + 3) := by push_cast; ring
          rw [hcast]
          exact mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = 2 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 := by push_cast; ring
  have hsum_su : ∑ q ∈ P4, (phiRatio (q.1.1 + q.1.2)) ^ 24 ≤ 3 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 := by
    have h1 := sum_comp_le_of_fiber_card P4 (3 * M) (M * (2 * H + 3)) (fun q => q.1.1 + q.1.2)
      (fun w => (phiRatio w) ^ 24) (fun w => pow_nonneg (phiRatio_pos w).le 24)
      (fun q hq => by
        have hm := Finset.mem_filter.mp hq
        have hs := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hm.1).1).1
        have hu := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hm.1).1).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (hfib_P3 (3 * M) (fun q => q.1.1 + q.1.2) fun ⟨⟨s₁, u₁⟩, t₁⟩ _ ⟨⟨s₂, u₂⟩, t₂⟩ _ hπ hs ht => by
        simp only at hπ hs ht
        have hu_eq : u₁ = u₂ := by omega
        subst hs; subst ht; subst hu_eq; rfl)
    have hphi := sum_phiRatio_pow_le 24 (3 * M)
    calc ∑ q ∈ P4, (phiRatio (q.1.1 + q.1.2)) ^ 24
        ≤ ((M * (2 * H + 3) : ℕ) : ℝ) * ∑ w ∈ Finset.Icc 1 (3 * M), (phiRatio w) ^ 24 := h1
      _ ≤ (M * (2 * H + 3) : ℝ) * (C₂₄ * ((3 * M : ℕ) : ℝ)) := by
          have hcast : ((M * (2 * H + 3) : ℕ) : ℝ) = M * (2 * H + 3) := by push_cast; ring
          rw [hcast]
          exact mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = 3 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 := by push_cast; ring
  have hsum_ut : ∑ q ∈ P4, (phiRatio (q.1.2 + q.2)) ^ 24 ≤ 3 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 := by
    have h1 := sum_comp_le_of_fiber_card P4 (3 * M) (M * (2 * H + 3)) (fun q => q.1.2 + q.2)
      (fun w => (phiRatio w) ^ 24) (fun w => pow_nonneg (phiRatio_pos w).le 24)
      (fun q hq => by
        have hm := Finset.mem_filter.mp hq
        have hu := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hm.1).1).2
        have ht := Finset.mem_Icc.mp (Finset.mem_product.mp hm.1).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (hfib_P3 (3 * M) (fun q => q.1.2 + q.2) fun ⟨⟨s₁, u₁⟩, t₁⟩ _ ⟨⟨s₂, u₂⟩, t₂⟩ _ hπ hs ht => by
        simp only at hπ hs ht
        have hu_eq : u₁ = u₂ := by omega
        subst hs; subst ht; subst hu_eq; rfl)
    have hphi := sum_phiRatio_pow_le 24 (3 * M)
    calc ∑ q ∈ P4, (phiRatio (q.1.2 + q.2)) ^ 24
        ≤ ((M * (2 * H + 3) : ℕ) : ℝ) * ∑ w ∈ Finset.Icc 1 (3 * M), (phiRatio w) ^ 24 := h1
      _ ≤ (M * (2 * H + 3) : ℝ) * (C₂₄ * ((3 * M : ℕ) : ℝ)) := by
          have hcast : ((M * (2 * H + 3) : ℕ) : ℝ) = M * (2 * H + 3) := by push_cast; ring
          rw [hcast]
          exact mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = 3 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 := by push_cast; ring
  have hsum_sut : ∑ q ∈ P4, (phiRatio (q.1.1 + q.1.2 + q.2)) ^ 24 ≤ 4 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 := by
    have h1 := sum_comp_le_of_fiber_card P4 (4 * M) (M * (2 * H + 3)) (fun q => q.1.1 + q.1.2 + q.2)
      (fun w => (phiRatio w) ^ 24) (fun w => pow_nonneg (phiRatio_pos w).le 24)
      (fun q hq => by
        have hm := Finset.mem_filter.mp hq
        have hs := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hm.1).1).1
        have hu := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hm.1).1).2
        have ht := Finset.mem_Icc.mp (Finset.mem_product.mp hm.1).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (hfib_P3 (4 * M) (fun q => q.1.1 + q.1.2 + q.2) fun ⟨⟨s₁, u₁⟩, t₁⟩ _ ⟨⟨s₂, u₂⟩, t₂⟩ _ hπ hs ht => by
        simp only at hπ hs ht
        have hu_eq : u₁ = u₂ := by omega
        subst hs; subst ht; subst hu_eq; rfl)
    have hphi := sum_phiRatio_pow_le 24 (4 * M)
    calc ∑ q ∈ P4, (phiRatio (q.1.1 + q.1.2 + q.2)) ^ 24
        ≤ ((M * (2 * H + 3) : ℕ) : ℝ) * ∑ w ∈ Finset.Icc 1 (4 * M), (phiRatio w) ^ 24 := h1
      _ ≤ (M * (2 * H + 3) : ℝ) * (C₂₄ * ((4 * M : ℕ) : ℝ)) := by
          have hcast : ((M * (2 * H + 3) : ℕ) : ℝ) = M * (2 * H + 3) := by push_cast; ring
          rw [hcast]
          exact mul_le_mul_of_nonneg_left hphi (by positivity)
      _ = 4 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 := by push_cast; ring
  have hlog_pos : 0 < Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ) := by
    apply Real.log_pos; exact_mod_cast (by omega : 1 < ⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
  have hcard_R : (P4.card : ℝ) ≤ (2 * M ^ 2 * (2 * H + 3) : ℝ) := by
    exact_mod_cast hP4_card
  calc ∑ q ∈ P4, (((Finset.Icc 1 X).filter
          (fun p => ∀ a ∈ ({0, q.1.1, q.1.1 + q.1.2, q.1.1 + q.1.2 + q.2} : Finset ℕ), (p + a).Prime)).card : ℝ)
      ≤ ∑ q ∈ P4, ((z : ℝ) + (z : ℝ) ^ 4 +
          (X : ℝ) * (81 * ((phiRatio q.1.1) ^ 24 + (phiRatio q.1.2) ^ 24 + (phiRatio q.2) ^ 24 +
            (phiRatio (q.1.1 + q.1.2)) ^ 24 + (phiRatio (q.1.2 + q.2)) ^ 24 +
            (phiRatio (q.1.1 + q.1.2 + q.2)) ^ 24)) /
            (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4) := Finset.sum_le_sum hterm
    _ = (P4.card : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
          (X : ℝ) * (81 * (∑ q ∈ P4, (phiRatio q.1.1) ^ 24 + ∑ q ∈ P4, (phiRatio q.1.2) ^ 24 +
            ∑ q ∈ P4, (phiRatio q.2) ^ 24 + ∑ q ∈ P4, (phiRatio (q.1.1 + q.1.2)) ^ 24 +
            ∑ q ∈ P4, (phiRatio (q.1.2 + q.2)) ^ 24 + ∑ q ∈ P4, (phiRatio (q.1.1 + q.1.2 + q.2)) ^ 24)) /
            (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4 := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
            ← Finset.mul_sum]
          ring
    _ ≤ (2 * M ^ 2 * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
          (X : ℝ) * (81 * (2 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 + 2 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 +
            2 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 + 3 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 +
            3 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2 + 4 * (2 * H + 3 : ℝ) * C₂₄ * M ^ 2)) /
            (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4 := by
          gcongr
    _ = (2 * M ^ 2 * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
          (X : ℝ) * (1296 * C₂₄ * (2 * H + 3) * M ^ 2) /
            (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4 := by ring

private lemma phiRatio_two : phiRatio 2 = 2 := by
  unfold phiRatio
  rw [Nat.prime_two.primeFactors, Finset.prod_singleton]
  norm_num

private lemma sum_ap3_le {X G z : ℕ} (h3z : 3 < z)
    (hm3 : 2 ≤ ⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊) :
    ∑ s ∈ Finset.Icc 1 G,
        (((Finset.Icc 1 X).filter (fun p => ∀ a ∈ ({0, s, 2 * s} : Finset ℕ), (p + a).Prime)).card : ℝ)
      ≤ (G : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
          (X : ℝ) * (216 * Real.exp 16 * G) / (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by
  have hterm : ∀ s ∈ Finset.Icc 1 G,
      (((Finset.Icc 1 X).filter (fun p => ∀ a ∈ ({0, s, 2 * s} : Finset ℕ), (p + a).Prime)).card : ℝ)
        ≤ (z : ℝ) + (z : ℝ) ^ 4 +
            (X : ℝ) * (216 * (phiRatio s) ^ 3) / (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by
    intro s hs
    have hs_pos : 0 < s := (Finset.mem_Icc.mp hs).1
    let h : Finset ℕ := {0, s, 2 * s}
    have hh : h.card = 3 := by
      dsimp [h]
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    let Δ := 2 * s
    have hΔ_pos : 0 < Δ := by omega
    have hΔ_dvd : ∀ a ∈ h, ∀ b ∈ h, a < b → b - a ∣ Δ := by
      intro a ha b hb hab
      dsimp [h] at ha hb
      rcases Finset.mem_insert.mp ha with ha0 | ha1
      · rw [ha0] at hab ⊢
        rcases Finset.mem_insert.mp hb with hb0 | hb1
        · rw [hb0] at hab; omega
        · rcases Finset.mem_insert.mp hb1 with hbs | hb2
          · rw [hbs]; exact ⟨2, by dsimp [Δ]; ring⟩
          · rw [Finset.mem_singleton.mp hb2]; exact ⟨1, by dsimp [Δ]; ring⟩
      · rcases Finset.mem_insert.mp ha1 with has | ha2
        · rw [has] at hab ⊢
          rcases Finset.mem_insert.mp hb with hb0 | hb1
          · rw [hb0] at hab; omega
          · rcases Finset.mem_insert.mp hb1 with hbs | hb2
            · rw [hbs] at hab; omega
            · rw [Finset.mem_singleton.mp hb2, show 2 * s - s = s by omega]
              exact ⟨2, by dsimp [Δ]; ring⟩
        · rw [Finset.mem_singleton.mp ha2] at hab
          rcases Finset.mem_insert.mp hb with hb0 | hb1
          · rw [hb0] at hab; omega
          · rcases Finset.mem_insert.mp hb1 with hbs | hb2
            · rw [hbs] at hab; omega
            · rw [Finset.mem_singleton.mp hb2] at hab; omega
    have hsieve := selberg_ktuple_bound (k := 3) (X := X) (z := z) (Δ := Δ)
      (by omega) hh h3z hΔ_pos hΔ_dvd hm3
    have hphi : (phiRatio (Nat.factorial 3 * Δ)) ^ 3 ≤ 216 * (phiRatio s) ^ 3 := by
      have h1 : phiRatio (Nat.factorial 3 * Δ) ≤ 6 * phiRatio s := by
        calc phiRatio (Nat.factorial 3 * (2 * s))
            ≤ phiRatio (Nat.factorial 3) * phiRatio (2 * s) := phiRatio_mul_le (by positivity) (by omega)
          _ = 3 * phiRatio (2 * s) := by rw [phiRatio_factorial_three]
          _ ≤ 3 * (phiRatio 2 * phiRatio s) :=
              mul_le_mul_of_nonneg_left (phiRatio_mul_le (by norm_num) (by omega)) (by norm_num)
          _ = 6 * phiRatio s := by rw [phiRatio_two]; ring
      have h2 := pow_le_pow_left₀ (phiRatio_pos _).le h1 3
      linarith [show (6 * phiRatio s) ^ 3 = 216 * (phiRatio s) ^ 3 by ring]
    have hlog_pos : 0 < Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) := by
      apply Real.log_pos; exact_mod_cast (by omega : 1 < ⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊)
    have hdiv_le : (phiRatio (Nat.factorial 3 * Δ) / Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 ≤
        (216 * (phiRatio s) ^ 3) / (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right hphi (pow_nonneg hlog_pos.le 3)
    calc (((Finset.Icc 1 X).filter (fun p => ∀ a ∈ h, (p + a).Prime)).card : ℝ)
        ≤ (z : ℝ) + (z : ℝ) ^ 4 + (X : ℝ) * (phiRatio (Nat.factorial 3 * Δ) / Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := hsieve
      _ ≤ (z : ℝ) + (z : ℝ) ^ 4 + (X : ℝ) * ((216 * (phiRatio s) ^ 3) / (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3) := by gcongr
      _ = (z : ℝ) + (z : ℝ) ^ 4 + (X : ℝ) * (216 * (phiRatio s) ^ 3) / (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by ring
  have hphi_sum : ∑ s ∈ Finset.Icc 1 G, (phiRatio s) ^ 3 ≤ Real.exp 16 * (G : ℝ) := by
    have h1 := sum_phiRatio_pow_le 3 G
    norm_num at h1
    exact h1
  have hlog_pos : 0 < Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) := by
    apply Real.log_pos; exact_mod_cast (by omega : 1 < ⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊)
  calc ∑ s ∈ Finset.Icc 1 G,
          (((Finset.Icc 1 X).filter (fun p => ∀ a ∈ ({0, s, 2 * s} : Finset ℕ), (p + a).Prime)).card : ℝ)
      ≤ ∑ s ∈ Finset.Icc 1 G, ((z : ℝ) + (z : ℝ) ^ 4 +
          (X : ℝ) * (216 * (phiRatio s) ^ 3) / (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3) :=
        Finset.sum_le_sum hterm
    _ = (G : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
          (X : ℝ) * (216 * ∑ s ∈ Finset.Icc 1 G, (phiRatio s) ^ 3) /
            (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
          Nat.add_sub_cancel, ← Finset.sum_div, ← Finset.mul_sum]
        ring
    _ ≤ (G : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
          (X : ℝ) * (216 * (Real.exp 16 * G)) / (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by
        gcongr
    _ = (G : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
          (X : ℝ) * (216 * Real.exp 16 * G) / (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by ring

private lemma eventually_log_floor_rpow_ge {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ X : ℕ in Filter.atTop,
      4 < ⌊(X : ℝ) ^ ((1 : ℝ) / 10)⌋₊ ∧
        2 ≤ ⌊(⌊(X : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ^ ((1 : ℝ) / k)⌋₊ ∧
        (1 / (10 * ((k : ℝ) + 1))) * Real.log (X : ℝ) ≤
          Real.log (⌊(⌊(X : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ^ ((1 : ℝ) / k)⌋₊ : ℝ) := by
  have htend_z : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 10)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
  have hz_big : ∀ᶠ X : ℕ in Filter.atTop, (200 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10) :=
    htend_z.eventually_ge_atTop 200
  have hlog_tend : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let C_gap : ℝ := 1 / (10 * (k : ℝ)) - 1 / (10 * ((k : ℝ) + 1))
  have hC_pos : 0 < C_gap := by
    dsimp [C_gap]
    rw [sub_pos, one_div_lt_one_div (by positivity) (by positivity)]
    linarith
  have hlog_big : ∀ᶠ X : ℕ in Filter.atTop, Real.log 4 / C_gap ≤ Real.log (X : ℝ) :=
    hlog_tend.eventually_ge_atTop (Real.log 4 / C_gap)
  have hzk_big : ∀ᶠ X : ℕ in Filter.atTop,
      (100 : ℝ) ≤ ((X : ℝ) ^ ((1 : ℝ) / 10) / 2) ^ ((1 : ℝ) / k) := by
    have htend_zk : Filter.Tendsto
        (fun X : ℕ => ((X : ℝ) ^ ((1 : ℝ) / 10) / 2) ^ ((1 : ℝ) / k)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / k)).comp
        (htend_z.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    exact htend_zk.eventually_ge_atTop 100
  filter_upwards [Filter.eventually_ge_atTop 2, hz_big, hzk_big, hlog_big] with X hX2 hXz hXzk hXlog
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  let z := ⌊(X : ℝ) ^ ((1 : ℝ) / 10)⌋₊
  have hz_floor : (X : ℝ) ^ ((1 : ℝ) / 10) / 2 ≤ (z : ℝ) := by
    have h1 := Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 10))
    have h2 : (X : ℝ) ^ ((1 : ℝ) / 10) - 1 ≥ (X : ℝ) ^ ((1 : ℝ) / 10) / 2 := by linarith
    exact h2.trans h1.le
  have hz_ge100 : (100 : ℝ) ≤ z := by linarith
  have hz_gt4 : 4 < z := by
    have h1 : (4 : ℝ) < z := by linarith
    exact_mod_cast h1
  have hz_pow_ge100 : (100 : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / k) := by
    refine hXzk.trans ?_
    exact Real.rpow_le_rpow (by positivity) hz_floor (by positivity)
  let m := ⌊(z : ℝ) ^ ((1 : ℝ) / k)⌋₊
  have hm_floor : (z : ℝ) ^ ((1 : ℝ) / k) / 2 ≤ (m : ℝ) := by
    have h1 := Nat.sub_one_lt_floor ((z : ℝ) ^ ((1 : ℝ) / k))
    have h2 : (z : ℝ) ^ ((1 : ℝ) / k) - 1 ≥ (z : ℝ) ^ ((1 : ℝ) / k) / 2 := by linarith
    exact h2.trans h1.le
  have hm_ge50 : (50 : ℝ) ≤ m := by linarith
  have hm_ge2 : 2 ≤ m := by
    have h1 : (2 : ℝ) ≤ m := by linarith
    exact_mod_cast h1
  have hhalf_le : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / k) := by
    have hk1 : (1 : ℝ) / k ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hk1
  have hm_lower : (1 / 4 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / (10 * k)) ≤ m := by
    have hpow_mul : ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ ((1 : ℝ) / k) = (X : ℝ) ^ ((1 : ℝ) / (10 * k)) := by
      rw [← Real.rpow_mul hX_pos.le]
      congr 1; ring
    have hmul_eq : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ ((1 : ℝ) / k) * ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ ((1 : ℝ) / k)) =
        ((X : ℝ) ^ ((1 : ℝ) / 10) / 2) ^ ((1 : ℝ) / k) / 2 := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.rpow_nonneg hX_pos.le _),
        mul_comm (1 / 2 : ℝ) ((X : ℝ) ^ ((1 : ℝ) / 10)), div_eq_mul_inv]
      norm_num
      ring
    calc (1 / 4 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / (10 * k))
        = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / (10 * k))) := by ring
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ ((1 : ℝ) / k) * ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ ((1 : ℝ) / k)) := by
          gcongr; rw [hpow_mul]
      _ = ((X : ℝ) ^ ((1 : ℝ) / 10) / 2) ^ ((1 : ℝ) / k) / 2 := hmul_eq
      _ ≤ (z : ℝ) ^ ((1 : ℝ) / k) / 2 := by gcongr
      _ ≤ m := hm_floor
  have hlog_m : Real.log ((1 / 4 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / (10 * k))) ≤ Real.log m :=
    Real.log_le_log (by positivity) hm_lower
  have hlog_lhs : Real.log ((1 / 4 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / (10 * k))) =
      (1 / (10 * (k : ℝ))) * Real.log (X : ℝ) - Real.log 4 := by
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hX_pos _).ne',
      Real.log_rpow hX_pos, one_div, Real.log_inv]
    ring
  have hC_mul : Real.log 4 ≤ C_gap * Real.log (X : ℝ) := by
    have h1 := (div_le_iff₀ hC_pos).mp hXlog
    linarith
  have hlog_final : (1 / (10 * ((k : ℝ) + 1))) * Real.log (X : ℝ) ≤ Real.log m := by
    dsimp [C_gap] at hC_mul
    linarith
  exact ⟨hz_gt4, hm_ge2, hlog_final⟩

private lemma card_large_gap_indices_le {X M N : ℕ} (hM : 0 < M) (hPN : P N ≤ X) :
    ((Finset.Ico 2 (N - 2)).filter
      (fun j => M < gap (j - 1) ∨ M < gap j ∨ M < gap (j + 1) ∨ M < gap (j + 2))).card
      ≤ 4 * (X / M) := by
  let R := (Finset.range N).filter (fun r => M < gap r)
  have hR_card : R.card ≤ X / M := by
    have hsum : R.card * M ≤ X := by
      calc R.card * M = ∑ _r ∈ R, M := by simp
        _ ≤ ∑ r ∈ R, gap r := Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2.le
        _ ≤ ∑ r ∈ Finset.range N, gap r :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ P N := sum_gap_le N
        _ ≤ X := hPN
    exact (Nat.le_div_iff_mul_le hM).mpr hsum
  have hsub :
      (Finset.Ico 2 (N - 2)).filter
        (fun j => M < gap (j - 1) ∨ M < gap j ∨ M < gap (j + 1) ∨ M < gap (j + 2)) ⊆
        R.image (· + 1) ∪ R ∪ R.image (· - 1) ∪ R.image (· - 2) := by
    intro j hj
    have hj_mem := Finset.mem_filter.mp hj
    have hj_ico := Finset.mem_Ico.mp hj_mem.1
    rcases hj_mem.2 with h1 | h2 | h3 | h4
    · have hr : j - 1 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩
      have hmem : j ∈ R.image (· + 1) := Finset.mem_image.mpr ⟨j - 1, hr, by omega⟩
      simp [hmem]
    · have hr : j ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2⟩
      simp [hr]
    · have hr : j + 1 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h3⟩
      have hmem : j ∈ R.image (· - 1) := Finset.mem_image.mpr ⟨j + 1, hr, by omega⟩
      simp [hmem]
    · have hr : j + 2 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h4⟩
      have hmem : j ∈ R.image (· - 2) := Finset.mem_image.mpr ⟨j + 2, hr, by omega⟩
      simp [hmem]
  calc ((Finset.Ico 2 (N - 2)).filter
          (fun j => M < gap (j - 1) ∨ M < gap j ∨ M < gap (j + 1) ∨ M < gap (j + 2))).card
      ≤ (R.image (· + 1) ∪ R ∪ R.image (· - 1) ∪ R.image (· - 2)).card := Finset.card_le_card hsub
    _ ≤ (R.image (· + 1) ∪ R ∪ R.image (· - 1)).card + (R.image (· - 2)).card :=
        Finset.card_union_le _ _
    _ ≤ (R.image (· + 1) ∪ R).card + (R.image (· - 1)).card + (R.image (· - 2)).card := by
        have := Finset.card_union_le (R.image (· + 1) ∪ R) (R.image (· - 1))
        omega
    _ ≤ (R.image (· + 1)).card + R.card + (R.image (· - 1)).card + (R.image (· - 2)).card := by
        have := Finset.card_union_le (R.image (· + 1)) R
        omega
    _ ≤ R.card + R.card + R.card + R.card := by
        have h1 : (R.image (· + 1)).card ≤ R.card := Finset.card_image_le
        have h2 : (R.image (· - 1)).card ≤ R.card := Finset.card_image_le
        have h3 : (R.image (· - 2)).card ≤ R.card := Finset.card_image_le
        omega
    _ ≤ 4 * (X / M) := by omega

private lemma card_close_indices_le {X N M H z : ℕ} (hPN : P N ≤ X) (h4z : 4 < z)
    (hm3 : 2 ≤ ⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊) (hm4 : 2 ≤ ⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊) :
    (((Finset.Ico 2 (N - 2)).filter
      (fun j => gap (j - 1) ≤ M ∧ gap j ≤ M ∧ gap (j + 1) ≤ M ∧ gap (j + 2) ≤ M ∧
        Int.natAbs ((D (j + 2) : ℤ) - D j) ≤ H)).card : ℝ)
      ≤ ((M * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
            (X : ℝ) * (108 * Real.exp ((2 : ℝ) ^ 10) * (2 * H + 3) * M) /
              (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3) +
          3 * ((2 * M ^ 2 * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
            (X : ℝ) * (1296 * Real.exp ((2 : ℝ) ^ 25) * (2 * H + 3) * M ^ 2) /
              (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4) := by
  classical
  let C_set := (Finset.Ico 2 (N - 2)).filter
    (fun j => gap (j - 1) ≤ M ∧ gap j ≤ M ∧ gap (j + 1) ≤ M ∧ gap (j + 2) ≤ M ∧
      Int.natAbs ((D (j + 2) : ℤ) - D j) ≤ H)
  let C1 := C_set.filter (fun j => D j = gap j - 1 ∧ D (j + 2) = gap (j + 1))
  let C2 := C_set.filter (fun j => D j = gap (j - 1) ∧ D (j + 2) = gap (j + 1))
  let C3 := C_set.filter (fun j => D j = gap j - 1 ∧ D (j + 2) = gap (j + 2) - 1)
  let C4 := C_set.filter (fun j => D j = gap (j - 1) ∧ D (j + 2) = gap (j + 2) - 1)
  have hsub_C : C_set ⊆ C1 ∪ C2 ∪ C3 ∪ C4 := by
    intro j hj
    have hj_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
    have hDj : D j = gap j - 1 ∨ D j = gap (j - 1) := by
      rw [D_eq_min (by omega)]
      rcases min_cases (gap j - 1) (gap (j - 1)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact Or.inl hm
      · exact Or.inr hm
    have hDj2 : D (j + 2) = gap (j + 2) - 1 ∨ D (j + 2) = gap (j + 1) := by
      have h := D_eq_min (i := j + 2) (by omega)
      rw [show j + 2 - 1 = j + 1 by omega] at h
      rw [h]
      rcases min_cases (gap (j + 2) - 1) (gap (j + 1)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact Or.inl hm
      · exact Or.inr hm
    rcases hDj with h1 | h1 <;> rcases hDj2 with h2 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h1, h2⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hj, h1, h2⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h1, h2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hj, h1, h2⟩)))
  have hC_card : C_set.card ≤ C1.card + C2.card + C3.card + C4.card := by
    have h1 := Finset.card_le_card hsub_C
    have h2 := Finset.card_union_le (C1 ∪ C2 ∪ C3) C4
    have h3 := Finset.card_union_le (C1 ∪ C2) C3
    have h4 := Finset.card_union_le C1 C2
    omega
  let P3 := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun q => Int.natAbs ((q.2 : ℤ) - q.1) ≤ H + 1)
  let P4 := ((Finset.Icc 1 M ×ˢ Finset.Icc 1 (2 * M)) ×ˢ Finset.Icc 1 M).filter
    (fun q => Int.natAbs ((q.2 : ℤ) - q.1.1) ≤ H + 1)
  have hC1_le : (C1.card : ℝ) ≤
      (M * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
        (X : ℝ) * (108 * Real.exp ((2 : ℝ) ^ 10) * (2 * H + 3) * M) /
          (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by
    have hcard1 : C1.card ≤ (P3.biUnion (fun q =>
        (Finset.Icc 1 X).filter (fun p => ∀ a ∈ ({0, q.1, q.1 + q.2} : Finset ℕ), (p + a).Prime))).card := by
      refine Finset.card_le_card_of_injOn P ?_ ?_
      · intro j hj
        have hj1 := Finset.mem_filter.mp hj
        have hjC := Finset.mem_filter.mp hj1.1
        have hj_ico := Finset.mem_Ico.mp hjC.1
        rcases hjC.2 with ⟨_, hgj, hgj1, _, hdiff⟩
        rcases hj1.2 with ⟨hDj, hDj2⟩
        have hgj_pos := gap_pos j
        have hgj1_pos := gap_pos (j + 1)
        have hq_mem : (gap j, gap (j + 1)) ∈ P3 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hgj_pos, hgj⟩, Finset.mem_Icc.mpr ⟨hgj1_pos, hgj1⟩⟩, ?_⟩
          rw [hDj, hDj2] at hdiff
          omega
        have hPj_icc : P j ∈ Finset.Icc 1 X := by
          have hp1 : 1 ≤ P j := (P_prime j).pos
          have hpX : P j ≤ X := (P_strictMono.monotone (by omega : j ≤ N)).trans hPN
          exact Finset.mem_Icc.mpr ⟨hp1, hpX⟩
        refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(gap j, gap (j + 1)), hq_mem,
          Finset.mem_filter.mpr ⟨hPj_icc, fun a ha => ?_⟩⟩)
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · simpa using P_prime j
        · rcases Finset.mem_insert.mp ha1 with rfl | ha2
          · rw [P_add_gap j]; exact P_prime (j + 1)
          · rw [Finset.mem_singleton.mp ha2, ← add_assoc, P_add_gap j, P_add_gap (j + 1)]
            exact P_prime (j + 2)
      · intro j₁ _ j₂ _ heq
        exact P_strictMono.injective heq
    have hsum1 : (C1.card : ℝ) ≤ ∑ q ∈ P3,
        (((Finset.Icc 1 X).filter (fun p => ∀ a ∈ ({0, q.1, q.1 + q.2} : Finset ℕ), (p + a).Prime)).card : ℝ) := by
      exact_mod_cast hcard1.trans Finset.card_biUnion_le
    exact hsum1.trans (sum_three_tuple_close_le (by omega) hm3)
  have hC2_le : (C2.card : ℝ) ≤
      (2 * M ^ 2 * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
        (X : ℝ) * (1296 * Real.exp ((2 : ℝ) ^ 25) * (2 * H + 3) * M ^ 2) /
          (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4 := by
    have hcard2 : C2.card ≤ (P4.biUnion (fun q =>
        (Finset.Icc 1 X).filter
          (fun p => ∀ a ∈ ({0, q.1.1, q.1.1 + q.1.2, q.1.1 + q.1.2 + q.2} : Finset ℕ), (p + a).Prime))).card := by
      refine Finset.card_le_card_of_injOn (fun j => P (j - 1)) ?_ ?_
      · intro j hj
        have hj2 := Finset.mem_filter.mp hj
        have hjC := Finset.mem_filter.mp hj2.1
        have hj_ico := Finset.mem_Ico.mp hjC.1
        rcases hjC.2 with ⟨hgj_prev, hgj, hgj1, _, hdiff⟩
        rcases hj2.2 with ⟨hDj, hDj2⟩
        have h1 := gap_pos (j - 1)
        have h2 := gap_pos j
        have h3 := gap_pos (j + 1)
        have hgj_2M : gap j ≤ 2 * M := by omega
        have hq_mem : ((gap (j - 1), gap j), gap (j + 1)) ∈ P4 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨h1, hgj_prev⟩, Finset.mem_Icc.mpr ⟨h2, hgj_2M⟩⟩,
            Finset.mem_Icc.mpr ⟨h3, hgj1⟩⟩, ?_⟩
          dsimp only
          rw [hDj, hDj2] at hdiff
          omega
        have hPj_icc : P (j - 1) ∈ Finset.Icc 1 X := by
          have hp1 : 1 ≤ P (j - 1) := (P_prime (j - 1)).pos
          have hpX : P (j - 1) ≤ X := (P_strictMono.monotone (by omega : j - 1 ≤ N)).trans hPN
          exact Finset.mem_Icc.mpr ⟨hp1, hpX⟩
        refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨((gap (j - 1), gap j), gap (j + 1)), hq_mem,
          Finset.mem_filter.mpr ⟨hPj_icc, fun a ha => ?_⟩⟩)
        dsimp only at ha ⊢
        have hj_eq : j - 1 + 1 = j := by omega
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · simpa using P_prime (j - 1)
        · rcases Finset.mem_insert.mp ha1 with rfl | ha2
          · rw [P_add_gap (j - 1), hj_eq]; exact P_prime j
          · rcases Finset.mem_insert.mp ha2 with rfl | ha3
            · rw [← add_assoc, P_add_gap (j - 1), hj_eq, P_add_gap j]; exact P_prime (j + 1)
            · rw [Finset.mem_singleton.mp ha3, ← add_assoc, ← add_assoc, P_add_gap (j - 1), hj_eq,
                P_add_gap j, P_add_gap (j + 1)]
              exact P_prime (j + 2)
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : 2 ≤ j₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj₁).1).1).1
        have h2 : 2 ≤ j₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj₂).1).1).1
        have hinj := P_strictMono.injective heq
        omega
    have hsum2 : (C2.card : ℝ) ≤ ∑ q ∈ P4,
        (((Finset.Icc 1 X).filter
          (fun p => ∀ a ∈ ({0, q.1.1, q.1.1 + q.1.2, q.1.1 + q.1.2 + q.2} : Finset ℕ), (p + a).Prime)).card : ℝ) := by
      exact_mod_cast hcard2.trans Finset.card_biUnion_le
    exact hsum2.trans (sum_four_tuple_close_le h4z hm4)
  have hC3_le : (C3.card : ℝ) ≤
      (2 * M ^ 2 * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
        (X : ℝ) * (1296 * Real.exp ((2 : ℝ) ^ 25) * (2 * H + 3) * M ^ 2) /
          (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4 := by
    have hcard3 : C3.card ≤ (P4.biUnion (fun q =>
        (Finset.Icc 1 X).filter
          (fun p => ∀ a ∈ ({0, q.1.1, q.1.1 + q.1.2, q.1.1 + q.1.2 + q.2} : Finset ℕ), (p + a).Prime))).card := by
      refine Finset.card_le_card_of_injOn P ?_ ?_
      · intro j hj
        have hj3 := Finset.mem_filter.mp hj
        have hjC := Finset.mem_filter.mp hj3.1
        have hj_ico := Finset.mem_Ico.mp hjC.1
        rcases hjC.2 with ⟨_, hgj, hgj1, hgj2, hdiff⟩
        rcases hj3.2 with ⟨hDj, hDj2⟩
        have h1 := gap_pos j
        have h2 := gap_pos (j + 1)
        have h3 := gap_pos (j + 2)
        have hgj1_2M : gap (j + 1) ≤ 2 * M := by omega
        have hq_mem : ((gap j, gap (j + 1)), gap (j + 2)) ∈ P4 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨h1, hgj⟩, Finset.mem_Icc.mpr ⟨h2, hgj1_2M⟩⟩,
            Finset.mem_Icc.mpr ⟨h3, hgj2⟩⟩, ?_⟩
          dsimp only
          rw [hDj, hDj2] at hdiff
          omega
        have hPj_icc : P j ∈ Finset.Icc 1 X := by
          have hp1 : 1 ≤ P j := (P_prime j).pos
          have hpX : P j ≤ X := (P_strictMono.monotone (by omega : j ≤ N)).trans hPN
          exact Finset.mem_Icc.mpr ⟨hp1, hpX⟩
        refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨((gap j, gap (j + 1)), gap (j + 2)), hq_mem,
          Finset.mem_filter.mpr ⟨hPj_icc, fun a ha => ?_⟩⟩)
        dsimp only at ha ⊢
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · simpa using P_prime j
        · rcases Finset.mem_insert.mp ha1 with rfl | ha2
          · rw [P_add_gap j]; exact P_prime (j + 1)
          · rcases Finset.mem_insert.mp ha2 with rfl | ha3
            · rw [← add_assoc, P_add_gap j, P_add_gap (j + 1)]; exact P_prime (j + 2)
            · rw [Finset.mem_singleton.mp ha3, ← add_assoc, ← add_assoc, P_add_gap j,
                P_add_gap (j + 1), P_add_gap (j + 2)]
              exact P_prime (j + 3)
      · intro j₁ _ j₂ _ heq
        exact P_strictMono.injective heq
    have hsum3 : (C3.card : ℝ) ≤ ∑ q ∈ P4,
        (((Finset.Icc 1 X).filter
          (fun p => ∀ a ∈ ({0, q.1.1, q.1.1 + q.1.2, q.1.1 + q.1.2 + q.2} : Finset ℕ), (p + a).Prime)).card : ℝ) := by
      exact_mod_cast hcard3.trans Finset.card_biUnion_le
    exact hsum3.trans (sum_four_tuple_close_le h4z hm4)
  have hC4_le : (C4.card : ℝ) ≤
      (2 * M ^ 2 * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
        (X : ℝ) * (1296 * Real.exp ((2 : ℝ) ^ 25) * (2 * H + 3) * M ^ 2) /
          (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4 := by
    have hcard4 : C4.card ≤ (P4.biUnion (fun q =>
        (Finset.Icc 1 X).filter
          (fun p => ∀ a ∈ ({0, q.1.1, q.1.1 + q.1.2, q.1.1 + q.1.2 + q.2} : Finset ℕ), (p + a).Prime))).card := by
      refine Finset.card_le_card_of_injOn (fun j => P (j - 1)) ?_ ?_
      · intro j hj
        have hj4 := Finset.mem_filter.mp hj
        have hjC := Finset.mem_filter.mp hj4.1
        have hj_ico := Finset.mem_Ico.mp hjC.1
        rcases hjC.2 with ⟨hgj_prev, hgj, hgj1, hgj2, hdiff⟩
        rcases hj4.2 with ⟨hDj, hDj2⟩
        have h1 := gap_pos (j - 1)
        have h2 := gap_pos j
        have h3 := gap_pos (j + 1)
        have h4 := gap_pos (j + 2)
        have hsum_pos : 1 ≤ gap j + gap (j + 1) := by omega
        have hsum_2M : gap j + gap (j + 1) ≤ 2 * M := by omega
        have hq_mem : ((gap (j - 1), gap j + gap (j + 1)), gap (j + 2)) ∈ P4 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨h1, hgj_prev⟩, Finset.mem_Icc.mpr ⟨hsum_pos, hsum_2M⟩⟩,
            Finset.mem_Icc.mpr ⟨h4, hgj2⟩⟩, ?_⟩
          dsimp only
          rw [hDj, hDj2] at hdiff
          omega
        have hPj_icc : P (j - 1) ∈ Finset.Icc 1 X := by
          have hp1 : 1 ≤ P (j - 1) := (P_prime (j - 1)).pos
          have hpX : P (j - 1) ≤ X := (P_strictMono.monotone (by omega : j - 1 ≤ N)).trans hPN
          exact Finset.mem_Icc.mpr ⟨hp1, hpX⟩
        refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨((gap (j - 1), gap j + gap (j + 1)), gap (j + 2)), hq_mem,
            Finset.mem_filter.mpr ⟨hPj_icc, fun a ha => ?_⟩⟩)
        dsimp only at ha ⊢
        have hj_eq : j - 1 + 1 = j := by omega
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · simpa using P_prime (j - 1)
        · rcases Finset.mem_insert.mp ha1 with rfl | ha2
          · rw [P_add_gap (j - 1), hj_eq]; exact P_prime j
          · rcases Finset.mem_insert.mp ha2 with rfl | ha3
            · rw [← add_assoc, P_add_gap (j - 1), hj_eq, ← add_assoc, P_add_gap j, P_add_gap (j + 1)]
              exact P_prime (j + 2)
            · rw [Finset.mem_singleton.mp ha3, ← add_assoc, ← add_assoc, P_add_gap (j - 1), hj_eq,
                ← add_assoc, P_add_gap j, P_add_gap (j + 1), P_add_gap (j + 2)]
              exact P_prime (j + 3)
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : 2 ≤ j₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj₁).1).1).1
        have h2 : 2 ≤ j₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj₂).1).1).1
        have hinj := P_strictMono.injective heq
        omega
    have hsum4 : (C4.card : ℝ) ≤ ∑ q ∈ P4,
        (((Finset.Icc 1 X).filter
          (fun p => ∀ a ∈ ({0, q.1.1, q.1.1 + q.1.2, q.1.1 + q.1.2 + q.2} : Finset ℕ), (p + a).Prime)).card : ℝ) := by
      exact_mod_cast hcard4.trans Finset.card_biUnion_le
    exact hsum4.trans (sum_four_tuple_close_le h4z hm4)
  have hC_R : (C_set.card : ℝ) ≤ (C1.card : ℝ) + (C2.card : ℝ) + (C3.card : ℝ) + (C4.card : ℝ) := by
    exact_mod_cast hC_card
  linarith

private noncomputable def cM_const : ℝ := 80
private noncomputable def c9_const : ℝ := Real.exp ((2 : ℝ) ^ 10)
private noncomputable def c24_const : ℝ := Real.exp ((2 : ℝ) ^ 25)
private noncomputable def kClose_const : ℝ :=
  108 * c9_const * 3 * cM_const * 40 ^ 3 + 3 * 1296 * c24_const * 3 * cM_const ^ 2 * 50 ^ 4
private noncomputable def eta_const : ℝ := 1 / (8 * kClose_const)
private noncomputable def bVal_const : ℝ := 8 * cM_const / eta_const + 4
private noncomputable def cPeaks_const : ℝ := 1 / (10 * bVal_const)
private noncomputable def cF_const : ℝ := 8 / cPeaks_const

private lemma cM_const_pos : 0 < cM_const := by unfold cM_const; positivity
private lemma c9_const_pos : 0 < c9_const := by unfold c9_const; positivity
private lemma c24_const_pos : 0 < c24_const := by unfold c24_const; positivity
private lemma kClose_const_pos : 0 < kClose_const := by
  unfold kClose_const; have := c9_const_pos; have := c24_const_pos; have := cM_const_pos; positivity
private lemma eta_const_pos : 0 < eta_const := by
  unfold eta_const; have := kClose_const_pos; positivity
private lemma bVal_const_pos : 0 < bVal_const := by
  unfold bVal_const; have := cM_const_pos; have := eta_const_pos; positivity
private lemma cPeaks_const_pos : 0 < cPeaks_const := by
  unfold cPeaks_const; have := bVal_const_pos; positivity
private lemma cF_const_pos : 0 < cF_const := by
  unfold cF_const; have := cPeaks_const_pos; positivity

private lemma cM_const_eq : cM_const = 80 := rfl
private lemma c9_const_eq : c9_const = Real.exp ((2 : ℝ) ^ 10) := rfl
private lemma c24_const_eq : c24_const = Real.exp ((2 : ℝ) ^ 25) := rfl
private lemma kClose_const_eq :
    kClose_const =
      108 * c9_const * 3 * cM_const * 40 ^ 3 + 3 * 1296 * c24_const * 3 * cM_const ^ 2 * 50 ^ 4 :=
  rfl
private lemma kClose_mul_eta : kClose_const * eta_const = 1 / 8 := by
  have hK := kClose_const_pos
  rw [eta_const]
  field_simp [hK.ne']
private lemma bVal_const_eq : bVal_const = 8 * cM_const / eta_const + 4 := rfl
private lemma cPeaks_div_eq : (0.2 : ℝ) / bVal_const = 2 * cPeaks_const := by
  rw [cPeaks_const]; ring
private lemma cF_const_eq : cF_const = 8 / cPeaks_const := rfl

private lemma exists_pos_insulated_density_eventually :
    ∀ᶠ X : ℕ in Filter.atTop,
      10 ≤ X ∧
      (4 < ⌊(X : ℝ) ^ ((1 : ℝ) / 10)⌋₊ ∧
        2 ≤ ⌊(⌊(X : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ^ ((1 : ℝ) / 3)⌋₊ ∧
        (1 / 40 : ℝ) * Real.log (X : ℝ) ≤
          Real.log (⌊(⌊(X : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ∧
      (2 ≤ ⌊(⌊(X : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ^ ((1 : ℝ) / 4)⌋₊ ∧
        (1 / 50 : ℝ) * Real.log (X : ℝ) ≤
          Real.log (⌊(⌊(X : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ∧
      1 / cM_const ≤ Real.log (X : ℝ) ∧
      3 / eta_const ≤ Real.log (X : ℝ) ∧
      2 / cF_const ≤ Real.log (X : ℝ) ∧
      (8 * (216 * Real.exp 16 * cF_const * 40 ^ 3) / cPeaks_const) ≤ Real.log (X : ℝ) ∧
      (100 ≤ (X : ℝ) / Real.log (X : ℝ) ∧ 5 / cPeaks_const ≤ (X : ℝ) / Real.log (X : ℝ)) ∧
      Real.log ((X : ℝ) + 1) ≤ (0.1 : ℝ) * (X : ℝ) ∧
      (((cM_const * (2 * eta_const + 3) + 6 * cM_const ^ 2 * (2 * eta_const + 3)) *
          ((Real.log (X : ℝ)) ^ 3 * 2 * (X : ℝ) ^ ((2 : ℝ) / 5)))
          ≤ (0.01 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) ∧
        ((cF_const * 2) * (Real.log (X : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5)))
          ≤ (cPeaks_const / 8) * ((X : ℝ) / Real.log (X : ℝ))) := by
  have hM_pos := cM_const_pos
  have hη_pos := eta_const_pos
  have hc_peaks_pos := cPeaks_const_pos
  have hC_F_pos := cF_const_pos
  have hlog_tend : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ge_M : ∀ᶠ X : ℕ in Filter.atTop, 1 / cM_const ≤ Real.log (X : ℝ) :=
    hlog_tend.eventually_ge_atTop (1 / cM_const)
  have hlog_ge_η : ∀ᶠ X : ℕ in Filter.atTop, 3 / eta_const ≤ Real.log (X : ℝ) :=
    hlog_tend.eventually_ge_atTop (3 / eta_const)
  have hlog_ge_F : ∀ᶠ X : ℕ in Filter.atTop, 2 / cF_const ≤ Real.log (X : ℝ) :=
    hlog_tend.eventually_ge_atTop (2 / cF_const)
  have hlog_ge_ap3 : ∀ᶠ X : ℕ in Filter.atTop,
      (8 * (216 * Real.exp 16 * cF_const * 40 ^ 3) / cPeaks_const) ≤ Real.log (X : ℝ) :=
    hlog_tend.eventually_ge_atTop _
  have hlog_X_div : ∀ᶠ X : ℕ in Filter.atTop,
      100 ≤ (X : ℝ) / Real.log (X : ℝ) ∧ 5 / cPeaks_const ≤ (X : ℝ) / Real.log (X : ℝ) := by
    have htend_div : Filter.Tendsto (fun X : ℕ => (X : ℝ) / Real.log (X : ℝ)) Filter.atTop Filter.atTop := by
      have hlo := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
        zero_lt_one
      have hloN := tendsto_natCast_atTop_atTop.eventually hlo
      have htend_half : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 2)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      rw [Filter.tendsto_atTop_atTop]
      intro b
      rw [← Filter.eventually_atTop]
      filter_upwards [hloN, htend_half.eventually_ge_atTop b, Filter.eventually_ge_atTop 2] with X hX hb hX2
      have hX_pos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
      have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
      rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hlog_pos.le, abs_of_nonneg (Real.rpow_nonneg hX_pos.le _), one_mul] at hX
      rw [le_div_iff₀ hlog_pos]
      have hsq : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      nlinarith [mul_le_mul_of_nonneg_left hX (Real.rpow_nonneg hX_pos.le ((1 : ℝ) / 2))]
    exact (htend_div.eventually_ge_atTop 100).and (htend_div.eventually_ge_atTop (5 / cPeaks_const))
  have hlog_add1 : ∀ᶠ X : ℕ in Filter.atTop, Real.log ((X : ℝ) + 1) ≤ (0.1 : ℝ) * (X : ℝ) := by
    have hlo := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1)).bound
      (by norm_num : (0 : ℝ) < 0.05)
    have hloN := tendsto_natCast_atTop_atTop.eventually hlo
    filter_upwards [hloN, Filter.eventually_ge_atTop 20] with X hX hX10
    have hX_pos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hX_ge1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    have hX1_pos : 1 ≤ (X : ℝ) + 1 := by linarith
    have hlog1 : Real.log ((X : ℝ) + 1) ≤ Real.log (2 * (X : ℝ)) := by
      apply Real.log_le_log (by linarith); linarith
    have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) := by
      rw [Real.log_mul (by norm_num) hX_pos.ne']
    have hlog_le : Real.log (X : ℝ) ≤ (0.05 : ℝ) * (X : ℝ) := by
      rw [Real.rpow_one, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hX_ge1), abs_of_nonneg hX_pos.le] at hX
      exact hX
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have : 1 ≤ (0.05 : ℝ) * (X : ℝ) := by
      have : (20 : ℝ) ≤ X := by exact_mod_cast hX10
      linarith
    linarith
  have hz4_small : ∀ᶠ X : ℕ in Filter.atTop,
      ((cM_const * (2 * eta_const + 3) + 6 * cM_const ^ 2 * (2 * eta_const + 3)) * ((Real.log (X : ℝ)) ^ 3 * 2 * (X : ℝ) ^ ((2 : ℝ) / 5)))
        ≤ (0.01 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) ∧
      ((cF_const * 2) * (Real.log (X : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5)))
        ≤ (cPeaks_const / 8) * ((X : ℝ) / Real.log (X : ℝ)) := by
    let A1 : ℝ := (cM_const * (2 * eta_const + 3) + 6 * cM_const ^ 2 * (2 * eta_const + 3)) * 2
    have hA1_pos : 0 < A1 := by positivity
    have hlo1 := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 3 / 5)).bound
      (div_pos (by norm_num : (0 : ℝ) < 0.01) hA1_pos)
    let A2 : ℝ := cF_const * 2
    have hA2_pos : 0 < A2 := by positivity
    have hlo2 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 3 / 5)).bound
      (div_pos (by positivity : 0 < cPeaks_const / 8) hA2_pos)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hlo1,
      tendsto_natCast_atTop_atTop.eventually hlo2, Filter.eventually_ge_atTop 3] with X h1 h2 hX3
    have hX_pos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hpow_split : (X : ℝ) ^ ((2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) = (X : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      abs_of_nonneg (Real.rpow_nonneg hX_pos.le _)] at h1 h2
    constructor
    · rw [mul_div_assoc', le_div_iff₀ hlog_pos]
      have hlog4 : (Real.log (X : ℝ)) ^ 3 * Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      calc ((cM_const * (2 * eta_const + 3) + 6 * cM_const ^ 2 * (2 * eta_const + 3)) * ((Real.log (X : ℝ)) ^ 3 * 2 * (X : ℝ) ^ ((2 : ℝ) / 5))) * Real.log (X : ℝ)
          = A1 * (Real.log (X : ℝ)) ^ (4 : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5) := by
            dsimp [A1]; rw [← hlog4]; ring
        _ ≤ A1 * (0.01 / A1 * (X : ℝ) ^ ((3 : ℝ) / 5)) * (X : ℝ) ^ ((2 : ℝ) / 5) := by
            gcongr
        _ = (0.01 : ℝ) * (X : ℝ) := by
            have : (X : ℝ) ^ ((3 : ℝ) / 5) * (X : ℝ) ^ ((2 : ℝ) / 5) = (X : ℝ) := by linarith [hpow_split]
            calc A1 * (0.01 / A1 * (X : ℝ) ^ ((3 : ℝ) / 5)) * (X : ℝ) ^ ((2 : ℝ) / 5)
                = 0.01 * ((X : ℝ) ^ ((3 : ℝ) / 5) * (X : ℝ) ^ ((2 : ℝ) / 5)) := by field_simp [hA1_pos.ne']
              _ = 0.01 * (X : ℝ) := by rw [this]
    · rw [mul_div_assoc', le_div_iff₀ hlog_pos]
      have hlog2 : Real.log (X : ℝ) * Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      calc ((cF_const * 2) * (Real.log (X : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5))) * Real.log (X : ℝ)
          = A2 * (Real.log (X : ℝ)) ^ (2 : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5) := by
            dsimp [A2]; rw [← hlog2]; ring
        _ ≤ A2 * ((cPeaks_const / 8) / A2 * (X : ℝ) ^ ((3 : ℝ) / 5)) * (X : ℝ) ^ ((2 : ℝ) / 5) := by
            gcongr
        _ = (cPeaks_const / 8) * (X : ℝ) := by
            have : (X : ℝ) ^ ((3 : ℝ) / 5) * (X : ℝ) ^ ((2 : ℝ) / 5) = (X : ℝ) := by linarith [hpow_split]
            calc A2 * ((cPeaks_const / 8) / A2 * (X : ℝ) ^ ((3 : ℝ) / 5)) * (X : ℝ) ^ ((2 : ℝ) / 5)
                = (cPeaks_const / 8) * ((X : ℝ) ^ ((3 : ℝ) / 5) * (X : ℝ) ^ ((2 : ℝ) / 5)) := by field_simp [hA2_pos.ne']
              _ = (cPeaks_const / 8) * (X : ℝ) := by rw [this]
  filter_upwards [Filter.eventually_ge_atTop 10, eventually_log_floor_rpow_ge (k := 3) (by omega),
    eventually_log_floor_rpow_ge (k := 4) (by omega), hlog_ge_M, hlog_ge_η, hlog_ge_F,
    hlog_ge_ap3, hlog_X_div, hlog_add1, hz4_small] with
      X hX10 ⟨hz4, hm3_ge2, hlog_m3⟩ ⟨_, hm4_ge2, hlog_m4⟩ hlogM hlogη hlogF hlogAp3
        hXdiv hlogX1 hz4s
  refine ⟨hX10, ⟨hz4, ?_, ?_⟩, ⟨?_, ?_⟩, hlogM, hlogη, hlogF, hlogAp3, hXdiv, hlogX1, hz4s⟩
  · simpa using hm3_ge2
  · convert hlog_m3 using 1 <;> norm_num
  · simpa using hm4_ge2
  · convert hlog_m4 using 1 <;> norm_num

open Classical in
private lemma insulated_CS_bound {X N M H z : ℕ} {C_M C₉ C₂₄ K_close η : ℝ}
    (hX_pos : (0 : ℝ) < X) (hlog_pos : 0 < Real.log (X : ℝ)) (hlog_ge1 : 1 ≤ Real.log (X : ℝ))
    (hCM_pos : 0 < C_M) (hC9_pos : 0 < C₉) (hC24_pos : 0 < C₂₄) (hη_pos : 0 < η)
    (hC9_eq : C₉ = Real.exp ((2 : ℝ) ^ 10)) (hC24_eq : C₂₄ = Real.exp ((2 : ℝ) ^ 25))
    (hK_eq : K_close = 108 * C₉ * 3 * C_M * 40 ^ 3 + 3 * 1296 * C₂₄ * 3 * C_M ^ 2 * 50 ^ 4)
    (hKη : K_close * η = 1 / 8)
    (hPN : P N ≤ X) (hz4 : 4 < z)
    (hm3_ge2 : 2 ≤ ⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊) (hm4_ge2 : 2 ≤ ⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (hlog_m3 : (1 / 40 : ℝ) * Real.log (X : ℝ) ≤ Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ))
    (hlog_m4 : (1 / 50 : ℝ) * Real.log (X : ℝ) ≤ Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ))
    (hM_le : (M : ℝ) ≤ C_M * Real.log (X : ℝ))
    (hH_le : (H : ℝ) ≤ η * Real.log (X : ℝ))
    (h2H3_le_log : (2 * (H : ℝ) + 3) ≤ 3 * η * Real.log (X : ℝ))
    (hz_pow4_le : (z : ℝ) + (z : ℝ) ^ 4 ≤ 2 * (X : ℝ) ^ ((2 : ℝ) / 5))
    (hz4_1 : (C_M * (2 * η + 3) + 6 * C_M ^ 2 * (2 * η + 3)) *
        ((Real.log (X : ℝ)) ^ 3 * 2 * (X : ℝ) ^ ((2 : ℝ) / 5)) ≤
      (0.01 : ℝ) * ((X : ℝ) / Real.log (X : ℝ))) :
    (((Finset.Ico 2 (N - 2)).filter
      (fun j => gap (j - 1) ≤ M ∧ gap j ≤ M ∧ gap (j + 1) ≤ M ∧ gap (j + 2) ≤ M ∧
        Int.natAbs ((D (j + 2) : ℤ) - D j) ≤ H)).card : ℝ) ≤
      (0.14 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := by
  have hcs := card_close_indices_le (X := X) (N := N) (M := M) (H := H) (z := z) hPN hz4 hm3_ge2 hm4_ge2
  rw [← hC9_eq, ← hC24_eq] at hcs
  have hmain_3 : (X : ℝ) * (108 * C₉ * (2 * H + 3) * M) /
        (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 ≤
      (108 * C₉ * 3 * C_M * 40 ^ 3) * η * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hlog_m3_pos : 0 < Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) :=
      Real.log_pos (by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 1 < 2) hm3_ge2))
    have hden3 : ((1 / 40 : ℝ) * Real.log (X : ℝ)) ^ 3 ≤
        (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      linarith [hlog_m3]
    calc (X : ℝ) * (108 * C₉ * (2 * H + 3) * M) / (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3
        ≤ (X : ℝ) * (108 * C₉ * (3 * η * Real.log (X : ℝ)) * (C_M * Real.log (X : ℝ))) /
            ((1 / 40 : ℝ) * Real.log (X : ℝ)) ^ 3 := by
            gcongr
      _ = (108 * C₉ * 3 * C_M * 40 ^ 3) * η * ((X : ℝ) / Real.log (X : ℝ)) := by
            field_simp [hlog_pos.ne']
  have hmain_4 : 3 * ((X : ℝ) * (1296 * C₂₄ * (2 * H + 3) * M ^ 2) /
        (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4) ≤
      (3 * 1296 * C₂₄ * 3 * C_M ^ 2 * 50 ^ 4) * η * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hlog_m4_pos : 0 < Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ) :=
      Real.log_pos (by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 1 < 2) hm4_ge2))
    have hden4 : ((1 / 50 : ℝ) * Real.log (X : ℝ)) ^ 4 ≤
        (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 4
      linarith [hlog_m4]
    calc 3 * ((X : ℝ) * (1296 * C₂₄ * (2 * H + 3) * M ^ 2) /
            (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4)
        ≤ 3 * ((X : ℝ) * (1296 * C₂₄ * (3 * η * Real.log (X : ℝ)) * (C_M * Real.log (X : ℝ)) ^ 2) /
            ((1 / 50 : ℝ) * Real.log (X : ℝ)) ^ 4) := by
            gcongr
      _ = (3 * 1296 * C₂₄ * 3 * C_M ^ 2 * 50 ^ 4) * η * ((X : ℝ) / Real.log (X : ℝ)) := by
            field_simp [hlog_pos.ne']
  have herr_z : (M * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
        3 * ((2 * M ^ 2 * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4)) ≤
      (0.01 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hpoly : (M * (2 * H + 3) : ℝ) + 3 * (2 * M ^ 2 * (2 * H + 3) : ℝ) ≤
        (C_M * (2 * η + 3) + 6 * C_M ^ 2 * (2 * η + 3)) * (Real.log (X : ℝ)) ^ 3 := by
      have h2H3_alt : (2 * (H : ℝ) + 3) ≤ (2 * η + 3) * Real.log (X : ℝ) := by
        calc (2 * (H : ℝ) + 3) ≤ 2 * (η * Real.log (X : ℝ)) + 3 := by linarith
          _ ≤ 2 * (η * Real.log (X : ℝ)) + 3 * Real.log (X : ℝ) := by nlinarith
          _ = (2 * η + 3) * Real.log (X : ℝ) := by ring
      calc (M * (2 * H + 3) : ℝ) + 3 * (2 * M ^ 2 * (2 * H + 3) : ℝ)
          = (M : ℝ) * (2 * H + 3) + 6 * (M : ℝ) ^ 2 * (2 * H + 3) := by ring
        _ ≤ (C_M * Real.log (X : ℝ)) * ((2 * η + 3) * Real.log (X : ℝ)) +
              6 * (C_M * Real.log (X : ℝ)) ^ 2 * ((2 * η + 3) * Real.log (X : ℝ)) := by
              gcongr
        _ ≤ (C_M * Real.log (X : ℝ)) * ((2 * η + 3) * Real.log (X : ℝ)) * Real.log (X : ℝ) +
              6 * (C_M * Real.log (X : ℝ)) ^ 2 * ((2 * η + 3) * Real.log (X : ℝ)) := by
              have hnonneg : 0 ≤ (C_M * Real.log (X : ℝ)) * ((2 * η + 3) * Real.log (X : ℝ)) := by positivity
              have hmul := le_mul_of_one_le_right hnonneg hlog_ge1
              linarith
        _ = (C_M * (2 * η + 3) + 6 * C_M ^ 2 * (2 * η + 3)) * (Real.log (X : ℝ)) ^ 3 := by ring
    calc (M * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
            3 * ((2 * M ^ 2 * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4))
        = ((M * (2 * H + 3) : ℝ) + 3 * (2 * M ^ 2 * (2 * H + 3) : ℝ)) * ((z : ℝ) + (z : ℝ) ^ 4) := by ring
      _ ≤ ((C_M * (2 * η + 3) + 6 * C_M ^ 2 * (2 * η + 3)) * (Real.log (X : ℝ)) ^ 3) *
            (2 * (X : ℝ) ^ ((2 : ℝ) / 5)) := by gcongr
      _ = (C_M * (2 * η + 3) + 6 * C_M ^ 2 * (2 * η + 3)) *
            ((Real.log (X : ℝ)) ^ 3 * 2 * (X : ℝ) ^ ((2 : ℝ) / 5)) := by ring
      _ ≤ (0.01 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := hz4_1
  calc (((Finset.Ico 2 (N - 2)).filter
          (fun j => gap (j - 1) ≤ M ∧ gap j ≤ M ∧ gap (j + 1) ≤ M ∧ gap (j + 2) ≤ M ∧
            Int.natAbs ((D (j + 2) : ℤ) - D j) ≤ H)).card : ℝ) ≤
      ((M * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
        3 * ((2 * M ^ 2 * (2 * H + 3) : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4))) +
      ((X : ℝ) * (108 * C₉ * (2 * H + 3) * M) / (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 +
        3 * ((X : ℝ) * (1296 * C₂₄ * (2 * H + 3) * M ^ 2) /
          (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) ^ 4)) := by
        linarith only [hcs]
    _ ≤ (0.01 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) +
          K_close * η * ((X : ℝ) / Real.log (X : ℝ)) := by
        have hsum_main : K_close * η * ((X : ℝ) / Real.log (X : ℝ)) =
            (108 * C₉ * 3 * C_M * 40 ^ 3) * η * ((X : ℝ) / Real.log (X : ℝ)) +
              (3 * 1296 * C₂₄ * 3 * C_M ^ 2 * 50 ^ 4) * η * ((X : ℝ) / Real.log (X : ℝ)) := by
          rw [hK_eq]; ring
        linarith only [herr_z, hmain_3, hmain_4, hsum_main]
    _ = (0.135 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := by rw [hKη]; ring
    _ ≤ (0.14 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := by gcongr; norm_num

open Classical in
private lemma insulated_peaks_bound {X N M H : ℕ} {C_M η B_val c_peaks : ℝ}
    (hlog_pos : 0 < Real.log (X : ℝ)) (hCM_pos : 0 < C_M) (hη_pos : 0 < η)
    (hB_pos : 0 < B_val) (hc_peaks_pos : 0 < c_peaks)
    (hB_eq : B_val = 8 * C_M / η + 4)
    (h02 : (0.2 : ℝ) / B_val = 2 * c_peaks)
    (hH_ge1 : 1 ≤ H)
    (hM_le : (M : ℝ) ≤ C_M * Real.log (X : ℝ))
    (hH_ge_half : (η / 2) * Real.log (X : ℝ) ≤ H)
    (hJ_ge : (0.2 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) ≤ ((valleyJumps D M H 2 N).card : ℝ))
    (hXdivP : 5 / c_peaks ≤ (X : ℝ) / Real.log (X : ℝ)) :
    c_peaks * ((X : ℝ) / Real.log (X : ℝ)) ≤ ((valleyPeaks D 2 N).card : ℝ) := by
  let V := valleyPeaks D 2 N
  have hcard_J : ((valleyJumps D M H 2 N).card : ℝ) + 2 ≤
      ((V.card : ℝ) + 1) * ((2 * (2 * M / H) + 4 : ℕ) : ℝ) := by
    exact_mod_cast card_jumps_le_of_peaks D M H hH_ge1 2 N
  have hMH_le : ((2 * (2 * M / H) + 4 : ℕ) : ℝ) ≤ B_val := by
    have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH_ge1
    have hdiv_le : ((2 * M / H : ℕ) : ℝ) ≤ (2 * (M : ℝ)) / H := by
      rw [le_div_iff₀ hH_pos]
      exact_mod_cast Nat.div_mul_le_self (2 * M) H
    have hMH_ratio : (2 * (M : ℝ)) / H ≤ 4 * C_M / η := by
      calc (2 * (M : ℝ)) / H
          ≤ (2 * (C_M * Real.log (X : ℝ))) / ((η / 2) * Real.log (X : ℝ)) := by gcongr
        _ = 4 * C_M / η := by field_simp [hlog_pos.ne', hη_pos.ne']; norm_num
    have hcast : ((2 * (2 * M / H) + 4 : ℕ) : ℝ) = 2 * ((2 * M / H : ℕ) : ℝ) + 4 := by
      push_cast; ring
    rw [hcast]
    have hB_eq' : 2 * (4 * C_M / η) + 4 = B_val := by rw [hB_eq]; ring
    linarith only [hdiv_le, hMH_ratio, hB_eq']
  have hmul_B : (0.2 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) ≤ ((V.card : ℝ) + 1) * B_val := by
    have h1 : ((V.card : ℝ) + 1) * ((2 * (2 * M / H) + 4 : ℕ) : ℝ) ≤ ((V.card : ℝ) + 1) * B_val :=
      mul_le_mul_of_nonneg_left hMH_le (by positivity)
    linarith only [hJ_ge, hcard_J, h1]
  have hV1 : (0.2 / B_val) * ((X : ℝ) / Real.log (X : ℝ)) ≤ (V.card : ℝ) + 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB_pos]
    exact hmul_B
  rw [h02, mul_assoc] at hV1
  have h1_le : 1 ≤ c_peaks * ((X : ℝ) / Real.log (X : ℝ)) := by
    have h1 : 1 / c_peaks ≤ (X : ℝ) / Real.log (X : ℝ) := by
      have : 1 / c_peaks ≤ 5 / c_peaks := by gcongr; norm_num
      linarith
    have h2 := (div_le_iff₀ hc_peaks_pos).mp h1
    linarith [mul_comm c_peaks ((X : ℝ) / Real.log (X : ℝ))]
  linarith only [hV1, h1_le]

open Classical in
private lemma insulated_F_bound {X N G z : ℕ} {c_peaks C_F : ℝ}
    (hX_pos : (0 : ℝ) < X) (hlog_pos : 0 < Real.log (X : ℝ))
    (hc_peaks_pos : 0 < c_peaks) (hC_F_pos : 0 < C_F)
    (hCF_eq : C_F = 8 / c_peaks)
    (hPN : P N ≤ X) (hz4 : 4 < z)
    (hm3_ge2 : 2 ≤ ⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊)
    (hlog_m3 : (1 / 40 : ℝ) * Real.log (X : ℝ) ≤ Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ))
    (hG_ge1 : 1 ≤ G) (hG_le : (G : ℝ) ≤ C_F * Real.log (X : ℝ))
    (hG_ge_half : (C_F / 2) * Real.log (X : ℝ) ≤ G)
    (hz_pow4_le : (z : ℝ) + (z : ℝ) ^ 4 ≤ 2 * (X : ℝ) ^ ((2 : ℝ) / 5))
    (hlogAp3 : 8 * (216 * Real.exp 16 * C_F * 40 ^ 3) / c_peaks ≤ Real.log (X : ℝ))
    (hz4_2 : (C_F * 2) * (Real.log (X : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5)) ≤
      (c_peaks / 8) * ((X : ℝ) / Real.log (X : ℝ))) :
    (((Finset.Ioo 2 N).filter (fun j => D j = D (j + 1))).card : ℝ) ≤
      (c_peaks / 2) * ((X : ℝ) / Real.log (X : ℝ)) := by
  let F := (Finset.Ioo 2 N).filter (fun j => D j = D (j + 1))
  let F_big := F.filter (fun j => G < gap j)
  let F_small := F.filter (fun j => gap j ≤ G)
  have hF_card_le : F.card ≤ F_big.card + F_small.card := by
    have hsub : F ⊆ F_big ∪ F_small := by
      intro j hj
      by_cases hG : G < gap j
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hG⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, by omega⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hF_big_le : (F_big.card : ℝ) ≤ (c_peaks / 4) * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hsub : F_big ⊆ (Finset.range N).filter (fun r => G < gap r) := by
      intro j hj
      have hj1 := Finset.mem_filter.mp hj
      have hj_ioo := Finset.mem_Ioo.mp (Finset.mem_filter.mp hj1.1).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_ioo.2, hj1.2⟩
    have hsum : F_big.card * G ≤ X := by
      calc F_big.card * G = ∑ _j ∈ F_big, G := by simp
        _ ≤ ∑ j ∈ F_big, gap j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.le
        _ ≤ ∑ j ∈ (Finset.range N).filter (fun r => G < gap r), gap j :=
            Finset.sum_le_sum_of_subset hsub
        _ ≤ ∑ j ∈ Finset.range N, gap j :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ P N := sum_gap_le N
        _ ≤ X := hPN
    have hG_pos : (0 : ℝ) < G := by exact_mod_cast hG_ge1
    have hnat_R : (F_big.card : ℝ) * G ≤ X := by exact_mod_cast hsum
    have hdiv1 : (F_big.card : ℝ) ≤ (X : ℝ) / G := (le_div_iff₀ hG_pos).mpr hnat_R
    have hdiv2 : (X : ℝ) / G ≤ (X : ℝ) / ((C_F / 2) * Real.log (X : ℝ)) := by gcongr
    have hdiv3 : (X : ℝ) / ((C_F / 2) * Real.log (X : ℝ)) = (c_peaks / 4) * ((X : ℝ) / Real.log (X : ℝ)) := by
      rw [hCF_eq]; field_simp [hc_peaks_pos.ne', hlog_pos.ne']; norm_num
    linarith
  have hF_small_le : (F_small.card : ℝ) ≤ (c_peaks / 4) * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hcard_small : F_small.card ≤ ((Finset.Icc 1 G).biUnion (fun s =>
        (Finset.Icc 1 X).filter (fun p => ∀ a ∈ ({0, s, 2 * s} : Finset ℕ), (p + a).Prime))).card := by
      refine Finset.card_le_card_of_injOn P ?_ ?_
      · intro j hj
        have hj1 := Finset.mem_filter.mp hj
        have hjF := Finset.mem_filter.mp hj1.1
        have hj_ioo := Finset.mem_Ioo.mp hjF.1
        have hgap_eq : gap j = gap (j + 1) := gap_eq_of_D_eq_succ (by omega) hjF.2
        have hs_icc : gap j ∈ Finset.Icc 1 G := Finset.mem_Icc.mpr ⟨gap_pos j, hj1.2⟩
        have hPj_icc : P j ∈ Finset.Icc 1 X :=
          Finset.mem_Icc.mpr ⟨(P_prime j).pos, (P_strictMono.monotone (by omega : j ≤ N)).trans hPN⟩
        refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨gap j, hs_icc,
          Finset.mem_filter.mpr ⟨hPj_icc, fun a ha => ?_⟩⟩)
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · simpa using P_prime j
        · rcases Finset.mem_insert.mp ha1 with rfl | ha2
          · rw [P_add_gap j]; exact P_prime (j + 1)
          · rw [Finset.mem_singleton.mp ha2, show P j + 2 * gap j = P j + gap j + gap (j + 1) by omega,
              P_add_gap j, P_add_gap (j + 1)]
            exact P_prime (j + 2)
      · intro j₁ _ j₂ _ heq
        exact P_strictMono.injective heq
    have hsum_ap : (F_small.card : ℝ) ≤
        (G : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
          (X : ℝ) * (216 * Real.exp 16 * G) / (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by
      have h1 : (F_small.card : ℝ) ≤ ∑ s ∈ Finset.Icc 1 G,
          (((Finset.Icc 1 X).filter (fun p => ∀ a ∈ ({0, s, 2 * s} : Finset ℕ), (p + a).Prime)).card : ℝ) := by
        exact_mod_cast hcard_small.trans Finset.card_biUnion_le
      exact h1.trans (sum_ap3_le (by omega) hm3_ge2)
    have hterm1 : (G : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) ≤ (c_peaks / 8) * ((X : ℝ) / Real.log (X : ℝ)) := by
      calc (G : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4)
          ≤ (C_F * Real.log (X : ℝ)) * (2 * (X : ℝ) ^ ((2 : ℝ) / 5)) := by gcongr
        _ = (C_F * 2) * (Real.log (X : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5)) := by ring
        _ ≤ (c_peaks / 8) * ((X : ℝ) / Real.log (X : ℝ)) := hz4_2
    have hterm2 : (X : ℝ) * (216 * Real.exp 16 * G) /
          (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 ≤
        (c_peaks / 8) * ((X : ℝ) / Real.log (X : ℝ)) := by
      have hlog_m3_pos : 0 < Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) :=
        Real.log_pos (by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 1 < 2) hm3_ge2))
      have hden3 : ((1 / 40 : ℝ) * Real.log (X : ℝ)) ^ 3 ≤
          (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 3
        linarith [hlog_m3]
      have hfrac : (216 * Real.exp 16 * C_F * 40 ^ 3) / Real.log (X : ℝ) ≤ c_peaks / 8 := by
        rw [div_le_iff₀ hlog_pos]
        have h1 := (div_le_iff₀ hc_peaks_pos).mp hlogAp3
        linarith [mul_comm c_peaks (Real.log (X : ℝ))]
      calc (X : ℝ) * (216 * Real.exp 16 * G) / (Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3
          ≤ (X : ℝ) * (216 * Real.exp 16 * (C_F * Real.log (X : ℝ))) / ((1 / 40 : ℝ) * Real.log (X : ℝ)) ^ 3 := by
            gcongr
        _ = ((216 * Real.exp 16 * C_F * 40 ^ 3) / Real.log (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by
            field_simp [hlog_pos.ne']
        _ ≤ (c_peaks / 8) * ((X : ℝ) / Real.log (X : ℝ)) := by
            gcongr
    linarith
  have hF_R : (F.card : ℝ) ≤ (F_big.card : ℝ) + (F_small.card : ℝ) := by exact_mod_cast hF_card_le
  linarith

open Classical in
/-- Positive lower density of insulated primes among all integers up to `X`.
Follows by combining `card_jumps_le_of_peaks`, `gap_eq_of_D_eq_succ`,
Chebyshev's lower bound `Chebyshev.pi_ge`, and `selberg_ktuple_bound` for `k = 3, 4`
together with the average moment bound for `phiRatio`. -/
private lemma exists_pos_insulated_density :
    ∃ c₃ : ℝ, 0 < c₃ ∧
      ∀ᶠ X : ℕ in Filter.atTop,
        c₃ * (X : ℝ) / Real.log X ≤ (Nat.count Insulated (X + 1) : ℝ) := by
  have hCM_pos := cM_const_pos
  have hC9_pos := c9_const_pos
  have hC24_pos := c24_const_pos
  have hη_pos := eta_const_pos
  have hB_pos := bVal_const_pos
  have hc_peaks_pos := cPeaks_const_pos
  have hC_F_pos := cF_const_pos
  refine ⟨cPeaks_const / 2, by positivity, ?_⟩
  filter_upwards [exists_pos_insulated_density_eventually] with
    X ⟨hX10, ⟨hz4, hm3_ge2, hlog_m3⟩, ⟨hm4_ge2, hlog_m4⟩, hlogM, hlogη, hlogF, hlogAp3,
      ⟨hXdiv10, hXdivP⟩, hlogX1, ⟨hz4_1, hz4_2⟩⟩
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have : (3 : ℝ) < X := by exact_mod_cast (by omega : 3 < X)
    exact (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  let N := Nat.primeCounting X - 1
  have hPN : P N ≤ X := P_nth_primeCounting_sub_one_le (by omega)
  have hpi_ge : (0.55 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) ≤ (Nat.primeCounting X : ℝ) := by
    have hcheb := Chebyshev.pi_ge X
    have hlog2 : (0.693 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc (0.55 : ℝ) * ((X : ℝ) / Real.log (X : ℝ))
        = (0.55 : ℝ) * (X : ℝ) / Real.log (X : ℝ) := by ring
      _ ≤ ((X : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1)) / Real.log (X : ℝ) := by
          gcongr; nlinarith
      _ ≤ (Nat.primeCounting X : ℝ) := hcheb
  have hN_ge : (0.5 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) ≤ (N : ℝ) := by
    have h1 : 1 ≤ Nat.primeCounting X := by
      have hR : (1 : ℝ) ≤ (Nat.primeCounting X : ℝ) := by linarith
      exact_mod_cast hR
    have hNR : (N : ℝ) = (Nat.primeCounting X : ℝ) - 1 := by
      dsimp [N]; rw [Nat.cast_sub h1]; simp
    linarith
  have hN_ge5 : 5 ≤ N := by
    have : (5 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  let M := ⌊cM_const * Real.log (X : ℝ)⌋₊
  let H := ⌊eta_const * Real.log (X : ℝ)⌋₊
  let z := ⌊(X : ℝ) ^ ((1 : ℝ) / 10)⌋₊
  let G := ⌊cF_const * Real.log (X : ℝ)⌋₊
  change 4 < z at hz4
  change 2 ≤ ⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ at hm3_ge2
  change 2 ≤ ⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ at hm4_ge2
  change (1 / 40 : ℝ) * Real.log (X : ℝ) ≤ Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) at hlog_m3
  change (1 / 50 : ℝ) * Real.log (X : ℝ) ≤ Real.log (⌊(z : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ) at hlog_m4
  have hM_ge1 : 1 ≤ M := by
    have : 1 ≤ cM_const * Real.log (X : ℝ) := by
      have := (div_le_iff₀ hCM_pos).mp hlogM
      linarith only [this]
    exact Nat.le_floor (by simpa using this)
  have hH_ge3 : 3 ≤ H := by
    have : 3 ≤ eta_const * Real.log (X : ℝ) := by
      have := (div_le_iff₀ hη_pos).mp hlogη
      linarith only [this]
    exact_mod_cast Nat.le_floor this
  have hH_ge1 : 1 ≤ H := by omega
  have hG_ge1 : 1 ≤ G := by
    have : 1 ≤ cF_const * Real.log (X : ℝ) := by
      have := (div_le_iff₀ hC_F_pos).mp hlogF
      linarith only [this]
    exact Nat.le_floor (by simpa using this)
  have hM_le : (M : ℝ) ≤ cM_const * Real.log (X : ℝ) := Nat.floor_le (by positivity)
  have hH_le : (H : ℝ) ≤ eta_const * Real.log (X : ℝ) := Nat.floor_le (by positivity)
  have hG_le : (G : ℝ) ≤ cF_const * Real.log (X : ℝ) := Nat.floor_le (by positivity)
  have hM_ge_half : (cM_const / 2) * Real.log (X : ℝ) ≤ M := by
    have h1 := Nat.sub_one_lt_floor (cM_const * Real.log (X : ℝ))
    have : (cM_const / 2) * Real.log (X : ℝ) ≤ cM_const * Real.log (X : ℝ) - 1 := by
      have : 1 ≤ (cM_const / 2) * Real.log (X : ℝ) := by
        rw [cM_const_eq]; linarith only [hlog_ge1]
      linarith only [this]
    exact this.trans h1.le
  have hH_ge_half : (eta_const / 2) * Real.log (X : ℝ) ≤ H := by
    have h1 := Nat.sub_one_lt_floor (eta_const * Real.log (X : ℝ))
    have h2 : 1 ≤ (eta_const / 2) * Real.log (X : ℝ) := by
      have := (div_le_iff₀ hη_pos).mp hlogη
      linarith only [this]
    linarith only [h1, h2]
  have hG_ge_half : (cF_const / 2) * Real.log (X : ℝ) ≤ G := by
    have h1 := Nat.sub_one_lt_floor (cF_const * Real.log (X : ℝ))
    have h2 : 1 ≤ (cF_const / 2) * Real.log (X : ℝ) := by
      have := (div_le_iff₀ hC_F_pos).mp hlogF
      linarith only [this]
    linarith only [h1, h2]
  have h2H3_le : (2 * (H : ℝ) + 3) ≤ 3 * (H : ℝ) := by
    have : (3 : ℝ) ≤ H := by exact_mod_cast hH_ge3
    linarith
  have h2H3_le_log : (2 * (H : ℝ) + 3) ≤ 3 * eta_const * Real.log (X : ℝ) := by
    linarith
  have hz_le_rpow : (z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10) := Nat.floor_le (by positivity)
  have hz_pow4_le : (z : ℝ) + (z : ℝ) ^ 4 ≤ 2 * (X : ℝ) ^ ((2 : ℝ) / 5) := by
    have hz_nonneg : (0 : ℝ) ≤ z := Nat.cast_nonneg z
    have h1 : (z : ℝ) ^ 4 ≤ ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ 4 := pow_le_pow_left₀ hz_nonneg hz_le_rpow 4
    have h2 : ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ 4 = (X : ℝ) ^ ((2 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have h3 : (z : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 5) := by
      calc (z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10) := hz_le_rpow
        _ ≤ (X : ℝ) ^ ((2 : ℝ) / 5) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
    linarith
  let LG := (Finset.Ico 2 (N - 2)).filter
    (fun j => M < gap (j - 1) ∨ M < gap j ∨ M < gap (j + 1) ∨ M < gap (j + 2))
  let CS := (Finset.Ico 2 (N - 2)).filter
    (fun j => gap (j - 1) ≤ M ∧ gap j ≤ M ∧ gap (j + 1) ≤ M ∧ gap (j + 2) ≤ M ∧
      Int.natAbs ((D (j + 2) : ℤ) - D j) ≤ H)
  have hpart_Ico : Finset.Ico 2 (N - 2) ⊆ valleyJumps D M H 2 N ∪ LG ∪ CS := by
    intro j hj
    have hj_ico := Finset.mem_Ico.mp hj
    by_cases hlg : M < gap (j - 1) ∨ M < gap j ∨ M < gap (j + 1) ∨ M < gap (j + 2)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, hlg⟩))
    · have h1 : gap (j - 1) ≤ M := by omega
      have h2 : gap j ≤ M := by omega
      have h3 : gap (j + 1) ≤ M := by omega
      have h4 : gap (j + 2) ≤ M := by omega
      by_cases hdiff : Int.natAbs ((D (j + 2) : ℤ) - D j) ≤ H
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h1, h2, h3, h4, hdiff⟩)
      · have hDj : D j ≤ M := by
          rw [D_eq_min (by omega)]
          exact (min_le_right _ _).trans h1
        have hDj2 : D (j + 2) ≤ M := by
          have hd := D_eq_min (i := j + 2) (by omega)
          rw [show j + 2 - 1 = j + 1 by omega] at hd
          rw [hd]
          exact (min_le_right _ _).trans h3
        have hvj : j ∈ valleyJumps D M H 2 N :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj_ico.1, by omega⟩, by omega, hDj, hDj2, by omega⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hvj)
  have hIco_le : N - 4 ≤ (valleyJumps D M H 2 N).card + LG.card + CS.card := by
    have h1 := Finset.card_le_card hpart_Ico
    have h2 := Finset.card_union_le (valleyJumps D M H 2 N ∪ LG) CS
    have h3 := Finset.card_union_le (valleyJumps D M H 2 N) LG
    have h4 : (Finset.Ico 2 (N - 2)).card = N - 4 := by rw [Nat.card_Ico]; omega
    omega
  have hLG_le : (LG.card : ℝ) ≤ (0.1 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hnat := card_large_gap_indices_le (X := X) (M := M) (N := N) hM_ge1 hPN
    have h1 : (LG.card : ℝ) ≤ 4 * ((X : ℝ) / M) := by
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM_ge1
      have hdiv : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / M := by
        rw [le_div_iff₀ hM_pos]; exact_mod_cast Nat.div_mul_le_self X M
      calc (LG.card : ℝ) ≤ ((4 * (X / M) : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = 4 * ((X / M : ℕ) : ℝ) := by push_cast; ring
        _ ≤ 4 * ((X : ℝ) / M) := by gcongr
    have h2 : 4 * ((X : ℝ) / M) ≤ 4 * ((X : ℝ) / ((cM_const / 2) * Real.log (X : ℝ))) := by
      gcongr
    have h3 : 4 * ((X : ℝ) / ((cM_const / 2) * Real.log (X : ℝ))) =
        (8 / cM_const) * ((X : ℝ) / Real.log (X : ℝ)) := by
      ring
    have h4 : 8 / cM_const ≤ (0.1 : ℝ) := by rw [cM_const_eq]; norm_num
    have hdiv_nonneg : 0 ≤ (X : ℝ) / Real.log (X : ℝ) := by positivity
    calc (LG.card : ℝ) ≤ (8 / cM_const) * ((X : ℝ) / Real.log (X : ℝ)) := by linarith
      _ ≤ (0.1 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := mul_le_mul_of_nonneg_right h4 hdiv_nonneg
  have hCS_le : (CS.card : ℝ) ≤ (0.14 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) :=
    insulated_CS_bound hX_pos hlog_pos hlog_ge1 hCM_pos hC9_pos hC24_pos hη_pos
      c9_const_eq c24_const_eq kClose_const_eq kClose_mul_eta hPN hz4 hm3_ge2 hm4_ge2
      hlog_m3 hlog_m4 hM_le hH_le h2H3_le_log hz_pow4_le hz4_1
  have hJ_ge : (0.2 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) ≤ ((valleyJumps D M H 2 N).card : ℝ) := by
    have hN4 : (N : ℝ) - 4 = ((N - 4 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 4 ≤ N)]; simp
    have hIco_R : ((N - 4 : ℕ) : ℝ) ≤
        ((valleyJumps D M H 2 N).card : ℝ) + (LG.card : ℝ) + (CS.card : ℝ) := by
      exact_mod_cast hIco_le
    have h4_le : (4 : ℝ) ≤ 0.06 * ((X : ℝ) / Real.log (X : ℝ)) := by
      linarith [hXdiv10]
    linarith
  let V := valleyPeaks D 2 N
  have hV_ge : cPeaks_const * ((X : ℝ) / Real.log (X : ℝ)) ≤ (V.card : ℝ) :=
    insulated_peaks_bound hlog_pos hCM_pos hη_pos hB_pos hc_peaks_pos bVal_const_eq cPeaks_div_eq
      hH_ge1 hM_le hH_ge_half hJ_ge hXdivP
  let F := (Finset.Ioo 2 N).filter (fun j => D j = D (j + 1))
  let StrictPeak := (Finset.Ioo 2 N).filter (fun j => D (j - 1) < D j ∧ D (j + 1) < D j)
  have hV_sub : V ⊆ F ∪ StrictPeak := by
    intro j hj
    have hj_mem := Finset.mem_filter.mp hj
    rcases hj_mem.2 with heq | hpk
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj_mem.1, heq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj_mem.1, hpk⟩)
  have hV_card_le : V.card ≤ F.card + StrictPeak.card :=
    (Finset.card_le_card hV_sub).trans (Finset.card_union_le _ _)
  have hF_le : (F.card : ℝ) ≤ (cPeaks_const / 2) * ((X : ℝ) / Real.log (X : ℝ)) :=
    insulated_F_bound hX_pos hlog_pos hc_peaks_pos hC_F_pos cF_const_eq hPN hz4 hm3_ge2
      hlog_m3 hG_ge1 hG_le hG_ge_half hz_pow4_le hlogAp3 hz4_2
  have hSP_ge : (cPeaks_const / 2) * ((X : ℝ) / Real.log (X : ℝ)) ≤ (StrictPeak.card : ℝ) := by
    have hV_R : (V.card : ℝ) ≤ (F.card : ℝ) + (StrictPeak.card : ℝ) := by exact_mod_cast hV_card_le
    linarith
  have hSP_le_count : StrictPeak.card ≤ Nat.count Insulated (X + 1) := by
    rw [Nat.count_eq_card_filter_range]
    refine Finset.card_le_card_of_injOn P ?_ ?_
    · intro j hj
      have hj_mem := Finset.mem_filter.mp hj
      have hj_ioo := Finset.mem_Ioo.mp hj_mem.1
      have hlt : P j < P N := P_strictMono hj_ioo.2
      have hltX : P j < X + 1 := by omega
      have hins : Insulated (P j) := ⟨j, by omega, rfl, hj_mem.2.2, hj_mem.2.1⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltX, hins⟩)
    · intro j₁ _ j₂ _ heq
      exact P_strictMono.injective heq
  have hSP_R : (StrictPeak.card : ℝ) ≤ (Nat.count Insulated (X + 1) : ℝ) := by
    exact_mod_cast hSP_le_count
  calc (cPeaks_const / 2) * (X : ℝ) / Real.log (X : ℝ)
      = (cPeaks_const / 2) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    _ ≤ (StrictPeak.card : ℝ) := hSP_ge
    _ ≤ (Nat.count Insulated (X + 1) : ℝ) := hSP_R

end InsulatedDensity

end OMA.S_oeis_a339148_proof

open Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a339148.main) := by
  rintro ⟨c, ε, hc, hε, heq⟩
  obtain ⟨c₃, hc₃, hdens⟩ := OMA.S_oeis_a339148_proof.exists_pos_insulated_density
  have hlower_a : ∀ᶠ n : ℕ in Filter.atTop,
      (c / 2) * (n : ℝ) ^ (1 + ε) ≤ (OMA.S_oeis_a339148.a n : ℝ) := by
    have hbound := heq.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [hbound, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hpos_rhs : 0 ≤ c * (n : ℝ) ^ (1 + ε) := by positivity
    dsimp only [Pi.sub_apply] at hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos_rhs, abs_le] at hn
    linarith [hn.1]
  have hlog_sqrt : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ ((1 : ℝ) / 2) := by
    have hlo := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
      zero_lt_one
    filter_upwards [hlo, Filter.eventually_gt_atTop 1] with x hx hx1
    have hlog_pos : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hpow_pos : 0 ≤ x ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hlog_pos, abs_of_nonneg hpow_pos, one_mul] at hx
    exact hx
  have htend_K : Filter.Tendsto (fun X : ℕ => Nat.count OMA.S_oeis_a339148.Insulated (X + 1))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    have htend_half : Filter.Tendsto (fun X : ℕ => c₃ * (X : ℝ) ^ ((1 : ℝ) / 2))
        Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hc₃
    intro b
    have h1 := hdens
    have h2 : ∀ᶠ X : ℕ in Filter.atTop, Real.log (X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
      tendsto_natCast_atTop_atTop.eventually hlog_sqrt
    have h3 : ∀ᶠ X : ℕ in Filter.atTop, (b : ℝ) ≤ c₃ * (X : ℝ) ^ ((1 : ℝ) / 2) :=
      htend_half.eventually_ge_atTop (b : ℝ)
    rw [← Filter.eventually_atTop]
    filter_upwards [h1, h2, h3, Filter.eventually_ge_atTop 2] with X hX1 hX2 hX3 hX_ge2
    have hX_pos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hdiv_ge : c₃ * (X : ℝ) ^ ((1 : ℝ) / 2) ≤ c₃ * (X : ℝ) / Real.log (X : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      have hmul : (X : ℝ) ^ ((1 : ℝ) / 2) * Real.log (X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hX2 (Real.rpow_nonneg hX_pos.le _)
      have hsq : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) := by
        rw [← Real.rpow_add hX_pos]
        norm_num
      nlinarith
    exact_mod_cast (hX3.trans (hdiv_ge.trans hX1))
  have hbig : ∀ᶠ X : ℕ in Filter.atTop,
      (c / 2) * c₃ ^ (1 + ε) * (X : ℝ) ^ ε ≤ (Real.log (X : ℝ)) ^ (1 + ε) := by
    have h_aK := htend_K.eventually hlower_a
    have h_K1 : ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ Nat.count OMA.S_oeis_a339148.Insulated (X + 1) :=
      htend_K.eventually (Filter.eventually_ge_atTop 1)
    filter_upwards [hdens, h_aK, h_K1, Filter.eventually_ge_atTop 2] with X hXd hXa hXK hX2
    set K := Nat.count OMA.S_oeis_a339148.Insulated (X + 1)
    have hX_pos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have ha_le : OMA.S_oeis_a339148.a K ≤ X := by
      have hlt : OMA.S_oeis_a339148.a K < X + 1 := by
        unfold OMA.S_oeis_a339148.a
        exact Nat.nth_lt_of_lt_count (by omega)
      omega
    have ha_leR : (OMA.S_oeis_a339148.a K : ℝ) ≤ X := by exact_mod_cast ha_le
    have hpow_mono :
        (c₃ * (X : ℝ) / Real.log (X : ℝ)) ^ (1 + ε) ≤ (K : ℝ) ^ (1 + ε) := by
      refine Real.rpow_le_rpow (by positivity) hXd (by positivity)
    have hchain : (c / 2) * (c₃ * (X : ℝ) / Real.log (X : ℝ)) ^ (1 + ε) ≤ (X : ℝ) :=
      (mul_le_mul_of_nonneg_left hpow_mono (by positivity)).trans (hXa.trans ha_leR)
    have hpow_split :
        (c₃ * (X : ℝ) / Real.log (X : ℝ)) ^ (1 + ε) =
          c₃ ^ (1 + ε) * ((X : ℝ) * (X : ℝ) ^ ε) / (Real.log (X : ℝ)) ^ (1 + ε) := by
      rw [Real.div_rpow (by positivity) hlog_pos.le,
        Real.mul_rpow hc₃.le hX_pos.le,
        Real.rpow_add hX_pos, Real.rpow_one]
    rw [hpow_split] at hchain
    have hlogpow_pos : 0 < (Real.log (X : ℝ)) ^ (1 + ε) := Real.rpow_pos_of_pos hlog_pos _
    rw [mul_div_assoc', div_le_iff₀ hlogpow_pos] at hchain
    have hcancel : (X : ℝ) * ((c / 2) * c₃ ^ (1 + ε) * (X : ℝ) ^ ε) ≤
        (X : ℝ) * (Real.log (X : ℝ)) ^ (1 + ε) := by
      linarith
    exact le_of_mul_le_mul_left hcancel hX_pos
  have hsmall : ∀ᶠ X : ℕ in Filter.atTop,
      (Real.log (X : ℝ)) ^ (1 + ε) ≤ ((c / 4) * c₃ ^ (1 + ε)) * (X : ℝ) ^ ε := by
    have hpos_const : 0 < (c / 4) * c₃ ^ (1 + ε) := by positivity
    have hlo := (isLittleO_log_rpow_rpow_atTop (1 + ε) hε).bound hpos_const
    have hloN := tendsto_natCast_atTop_atTop.eventually hlo
    filter_upwards [hloN, Filter.eventually_ge_atTop 2] with X hX hX2
    have hX_pos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      abs_of_nonneg (Real.rpow_nonneg hX_pos.le _)] at hX
    exact hX
  obtain ⟨X, hX2, hXb, hXs⟩ :=
    ((Filter.eventually_ge_atTop 2).and (hbig.and hsmall)).exists
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hpow_pos : 0 < (X : ℝ) ^ ε := Real.rpow_pos_of_pos hX_pos _
  have hcc_pos : 0 < c * c₃ ^ (1 + ε) := mul_pos hc (Real.rpow_pos_of_pos hc₃ _)
  have hlt : ((c / 4) * c₃ ^ (1 + ε)) * (X : ℝ) ^ ε < (c / 2) * c₃ ^ (1 + ε) * (X : ℝ) ^ ε := by
    nlinarith
  linarith

