import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R3

namespace OMA.P_Erdos142_erdos_142_variants_lower_R12_H1_R3_H1

open Erdos142 Filter Real Finset
open scoped BigOperators Classical

namespace Shared

lemma exists_extremizer (k N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
      A.card = Erdos142.r k N := by
  let c : Set ℕ := {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    intro t ht hprog
    by_contra hgt
    have hpos : (0 : ℕ∞) < (k : ℕ∞) := by
      have : (1 : ℕ∞) < (k : ℕ∞) := lt_of_not_ge hgt
      exact lt_trans (by decide) this
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    exact Set.not_isAPOfLength_empty hpos (ht' ▸ hprog)
  have hbdd : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro m ⟨S, hS, _, rfl⟩
    exact (Finset.card_le_card hS).trans (by simp [Nat.card_Icc])
  have hmem : sSup c ∈ c := Nat.sSup_mem hnon hbdd
  obtain ⟨A, hAsub, hAfree, hAcard⟩ := hmem
  exact ⟨A, hAsub, hAfree, hAcard⟩

lemma isAPOfLengthFree_sub_shift {A : Finset ℕ} {k N s : ℕ}
    (hA : (A : Set ℕ).IsAPOfLengthFree k) (B : Finset ℕ)
    (hB : ∀ x ∈ B, s ≤ x + N ∧ x + N - s ∈ A) :
    (B : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hprog
  by_contra hgt
  have hk1 : (1 : ℕ∞) < (k : ℕ∞) := lt_of_not_ge hgt
  have hk0 : (0 : ℕ∞) < (k : ℕ∞) := lt_trans (by decide) hk1
  obtain ⟨a, d, hcard, hteq⟩ := hprog
  have ha_mem : a ∈ t := by rw [hteq]; exact ⟨0, hk0, by simp⟩
  have ha_ge : s ≤ a + N := (hB a (ht ha_mem)).1
  let f : ℕ → ℕ := fun x => x + N - s
  have hf_inj : Set.InjOn f t := by
    intro x hx y hy hxy
    have hx1 := (hB x (ht hx)).1
    have hy1 := (hB y (ht hy)).1
    dsimp only [f] at hxy
    omega
  have hsubA : f '' t ⊆ (A : Set ℕ) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hB x (ht hx)).2
  have hcard' : ENat.card (f '' t) = (k : ℕ∞) := by
    rw [← hcard]
    exact ENat.card_congr (Equiv.Set.imageOfInjOn f t hf_inj).symm
  have heq' : f '' t = {(a + N - s) + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hteq] at hx
      obtain ⟨n, hn, rfl⟩ := hx
      refine ⟨n, hn, ?_⟩
      dsimp only [f]
      simp only [nsmul_eq_mul]
      omega
    · rintro ⟨n, hn, rfl⟩
      refine ⟨a + n • d, by rw [hteq]; exact ⟨n, hn, rfl⟩, ?_⟩
      dsimp only [f]
      simp only [nsmul_eq_mul]
      omega
  have hle1 := hA (f '' t) hsubA ⟨a + N - s, d, hcard', heq'⟩
  exact hgt hle1

-- Universal weighted translation averaging over ANY subset I ⊆ Finset.range (N + 1)
-- (covers Icc 1 N, range N, Icc (sqrt N + 1) N, and arbitrary sign w!)
-- Telescoping harmonic lower bound on Icc (m + 1) N:
-- ∑ n ∈ Icc (m + 1) N, (n : ℝ)⁻¹ ≥ log (N + 1) - log (m + 1)
-- Greedy translate covering step: given U ⊆ Icc 1 N and A ⊆ Icc 1 N nonempty,
-- there exists a shift t < 2 * N leaving U' := U \ {x | x + N ∈ A + t} with
-- (2 * N) * U'.card ≤ (2 * N - A.card) * U.card!
lemma greedy_step (N : ℕ) (hN : 0 < N) (A U : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hU : U ⊆ Finset.Icc 1 N) :
    ∃ t : ℕ, (2 * N : ℝ) * ((U.filter (fun x => ¬ ∃ y ∈ A, x + N = y + t)).card : ℝ) ≤
      ((2 * N : ℝ) - (A.card : ℝ)) * (U.card : ℝ) := by
  let S := Finset.range (2 * N)
  let cov : ℕ → Finset ℕ := fun t => U.filter (fun x => ∃ y ∈ A, x + N = y + t)
  have hsum : ∑ t ∈ S, (cov t).card = A.card * U.card := by
    have h1 : ∀ t ∈ S, (cov t).card = ∑ x ∈ U, if (∃ y ∈ A, x + N = y + t) then 1 else 0 := by
      intro t _; rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ x ∈ U, ∑ t ∈ S, (if (∃ y ∈ A, x + N = y + t) then 1 else 0) = A.card := by
      intro x hx
      have hx1 := (Finset.mem_Icc.mp (hU hx)).1
      have hxN := (Finset.mem_Icc.mp (hU hx)).2
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun t ht => x + N - t) ?_ ?_ ?_
      · intro t ht
        obtain ⟨y, hyA, heq⟩ := (Finset.mem_filter.mp ht).2
        have : x + N - t = y := by omega
        rw [this]; exact hyA
      · intro t1 ht1 t2 ht2 heq
        obtain ⟨y1, hy1, he1⟩ := (Finset.mem_filter.mp ht1).2
        obtain ⟨y2, hy2, he2⟩ := (Finset.mem_filter.mp ht2).2
        omega
      · intro y hyA
        have hy1 := (Finset.mem_Icc.mp (hA hyA)).1
        have hyN := (Finset.mem_Icc.mp (hA hyA)).2
        refine ⟨x + N - y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨y, hyA, by omega⟩⟩, by omega⟩
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hSne : S.Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨t0, ht0, hmax⟩ := Finset.exists_max_image S (fun t => (cov t).card) hSne
  have hge : A.card * U.card ≤ (2 * N) * (cov t0).card := by
    calc A.card * U.card = ∑ t ∈ S, (cov t).card := hsum.symm
      _ ≤ ∑ _t ∈ S, (cov t0).card := Finset.sum_le_sum (fun t ht => hmax t ht)
      _ = (2 * N) * (cov t0).card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hpart : (U.filter (fun x => ¬ ∃ y ∈ A, x + N = y + t0)).card + (cov t0).card = U.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (fun x => ∃ y ∈ A, x + N = y + t0)
  have hgeR : (A.card : ℝ) * (U.card : ℝ) ≤ (2 * (N : ℝ)) * ((cov t0).card : ℝ) := by exact_mod_cast hge
  have hpartR : ((U.filter (fun x => ¬ ∃ y ∈ A, x + N = y + t0)).card : ℝ) + ((cov t0).card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast hpart
  exact ⟨t0, by nlinarith⟩

-- Iterated greedy covering: after q steps, uncovered count ≤ N * (1 - |A| / (2 * N)) ^ q!
lemma greedy_iter (N : ℕ) (hN : 0 < N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    ∀ q : ℕ, ∃ t : Fin q → ℕ,
      (((Finset.Icc 1 N).filter (fun x => ∀ j : Fin q, ¬ ∃ y ∈ A, x + N = y + t j)).card : ℝ) ≤
        (N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ q := by
  intro q
  induction q with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp [Nat.card_Icc]
  | succ q ih =>
    obtain ⟨t, ht⟩ := ih
    let U := (Finset.Icc 1 N).filter (fun x => ∀ j : Fin q, ¬ ∃ y ∈ A, x + N = y + t j)
    obtain ⟨tnew, htnew⟩ := greedy_step N hN A U hA (Finset.filter_subset _ _)
    let t' : Fin (q + 1) → ℕ := Fin.snoc t tnew
    have hEq : (Finset.Icc 1 N).filter (fun x => ∀ j : Fin (q + 1), ¬ ∃ y ∈ A, x + N = y + t' j) =
        U.filter (fun x => ¬ ∃ y ∈ A, x + N = y + tnew) := by
      ext x
      simp only [U, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hall⟩
        exact ⟨⟨hx, fun j => by simpa [t', Fin.snoc_castSucc] using hall j.castSucc⟩,
          by simpa [t', Fin.snoc_last] using hall (Fin.last q)⟩
      · rintro ⟨⟨hx, hq⟩, hlast⟩
        refine ⟨hx, fun j => Fin.lastCases ?_ ?_ j⟩
        · simpa [t', Fin.snoc_last] using hlast
        · intro i; simpa [t', Fin.snoc_castSucc] using hq i
    refine ⟨t', ?_⟩
    rw [hEq]
    have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have hstep : ((U.filter (fun x => ¬ ∃ y ∈ A, x + N = y + tnew)).card : ℝ) ≤
        (1 - (A.card : ℝ) / (2 * (N : ℝ))) * (U.card : ℝ) := by
      have hdiv : 1 - (A.card : ℝ) / (2 * (N : ℝ)) = ((2 * (N : ℝ)) - (A.card : ℝ)) / (2 * (N : ℝ)) := by
        field_simp [ne_of_gt h2Npos]
      rw [hdiv, div_mul_eq_mul_div, le_div_iff₀ h2Npos]
      linarith
    have hfac_nn : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
      have hAleN : (A.card : ℝ) ≤ (N : ℝ) := by
        have := (Finset.card_le_card hA).trans (by simp [Nat.card_Icc] : (Finset.Icc 1 N).card ≤ N)
        exact_mod_cast this
      rw [sub_nonneg, div_le_one h2Npos]; linarith
    calc ((U.filter (fun x => ¬ ∃ y ∈ A, x + N = y + tnew)).card : ℝ)
        ≤ (1 - (A.card : ℝ) / (2 * (N : ℝ))) * (U.card : ℝ) := hstep
      _ ≤ (1 - (A.card : ℝ) / (2 * (N : ℝ))) * ((N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ q) :=
          mul_le_mul_of_nonneg_left ht hfac_nn
      _ = (N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ (q + 1) := by rw [pow_succ]; ring

-- Full greedy translate covering for N ≥ 10 (where log N ≥ 2)!
lemma greedy_cover_of_ge (N : ℕ) (hN : 10 ≤ N) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hAne : A.Nonempty) :
    ∃ q : ℕ, (q : ℝ) * (A.card : ℝ) ≤ 4 * (N : ℝ) * Real.log (N : ℝ) ∧
      ∃ t : Fin q → ℕ, ∀ x ∈ Finset.Icc 1 N, ∃ j : Fin q, ∃ y ∈ A, x + N = y + t j := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
  have hAleN : (A.card : ℝ) ≤ (N : ℝ) := by
    have := (Finset.card_le_card hA).trans (by simp [Nat.card_Icc] : (Finset.Icc 1 N).card ≤ N)
    exact_mod_cast this
  have hlog2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have hexp1 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
    have hexp2 : Real.exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have hN10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  set q : ℕ := Nat.floor (2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ)) + 1
  have hq_gt : 2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ) < (q : ℝ) := by
    have := Nat.lt_floor_add_one (2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ))
    push_cast [q]; linarith
  have hq_le : (q : ℝ) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ) + 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * (N : ℝ) * Real.log (N : ℝ) / (A.card : ℝ) by positivity)
    push_cast [q]; linarith
  have hqA_le : (q : ℝ) * (A.card : ℝ) ≤ 4 * (N : ℝ) * Real.log (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hq_le hApos.le
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hApos), one_mul] at h1
    nlinarith
  obtain ⟨t, ht⟩ := greedy_iter N (by omega) A hA q
  -- Show uncovered count < 1, hence = 0!
  have hlt1 : (((Finset.Icc 1 N).filter (fun x => ∀ j : Fin q, ¬ ∃ y ∈ A, x + N = y + t j)).card : ℝ) < 1 := by
    have hbase : 1 - (A.card : ℝ) / (2 * (N : ℝ)) ≤ Real.exp (-((A.card : ℝ) / (2 * (N : ℝ)))) := by
      have := Real.add_one_le_exp (-((A.card : ℝ) / (2 * (N : ℝ))))
      linarith
    have hbase_nn : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hpow_le : (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ q ≤
        Real.exp (-((q : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))))) := by
      calc (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ q
          ≤ (Real.exp (-((A.card : ℝ) / (2 * (N : ℝ))))) ^ q := pow_le_pow_left₀ hbase_nn hbase q
        _ = Real.exp ((q : ℝ) * (-((A.card : ℝ) / (2 * (N : ℝ))))) := (Real.exp_nat_mul _ q).symm
        _ = Real.exp (-((q : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))))) := by ring_nf
    have hexp_lt : Real.exp (-((q : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))))) < Real.exp (-Real.log (N : ℝ)) := by
      apply Real.exp_lt_exp.mpr
      have hmul : 2 * (N : ℝ) * Real.log (N : ℝ) < (q : ℝ) * (A.card : ℝ) :=
        (div_lt_iff₀ hApos).mp hq_gt
      have hdiv : Real.log (N : ℝ) < (q : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))) := by
        rw [← mul_div_assoc, lt_div_iff₀ (show (0 : ℝ) < 2 * (N : ℝ) by positivity)]
        linarith
      linarith
    have hNexp : (N : ℝ) * Real.exp (-Real.log (N : ℝ)) = 1 := by
      rw [Real.exp_neg, Real.exp_log hNpos]; field_simp [ne_of_gt hNpos]
    calc (((Finset.Icc 1 N).filter (fun x => ∀ j : Fin q, ¬ ∃ y ∈ A, x + N = y + t j)).card : ℝ)
        ≤ (N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ q := ht
      _ ≤ (N : ℝ) * Real.exp (-((q : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))))) :=
          mul_le_mul_of_nonneg_left hpow_le hNpos.le
      _ < (N : ℝ) * Real.exp (-Real.log (N : ℝ)) := mul_lt_mul_of_pos_left hexp_lt hNpos
      _ = 1 := hNexp
  have hzero : ((Finset.Icc 1 N).filter (fun x => ∀ j : Fin q, ¬ ∃ y ∈ A, x + N = y + t j)).card = 0 := by
    have : (((Finset.Icc 1 N).filter (fun x => ∀ j : Fin q, ¬ ∃ y ∈ A, x + N = y + t j)).card : ℕ) < 1 := by
      exact_mod_cast hlt1
    omega
  refine ⟨q, hqA_le, t, fun x hx => ?_⟩
  by_contra hno
  have hmem : x ∈ (Finset.Icc 1 N).filter (fun x => ∀ j : Fin q, ¬ ∃ y ∈ A, x + N = y + t j) :=
    Finset.mem_filter.mpr ⟨hx, not_exists.mp hno⟩
  have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
  omega

end Shared

private theorem h1_78330 :
    ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in atTop,
      ∃ (q : ℕ) (f : ℕ → Fin q),
        (q : ℝ) * (r k N : ℝ) ≤ 4 * N * Real.log (N : ℝ) ∧
        ∀ j : Fin q, {x : ℕ | x ∈ Set.Icc 1 N ∧ f x = j}.IsAPOfLengthFree k := by
  intro k hk
  filter_upwards [eventually_ge_atTop (10 : ℕ)] with N hN
  obtain ⟨A, hAsub, hAfree, hAcard⟩ := Shared.exists_extremizer k N
  have hAne : A.Nonempty := by
    -- {1} ⊆ Icc 1 N is k-AP-free since k ≥ 3, so r k N ≥ 1!
    have h1free : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
      intro t ht hprog
      by_contra hgt
      have hsub : t ⊆ ({1} : Set ℕ) := by simpa using ht
      rcases Set.subset_singleton_iff_eq.mp hsub with rfl | rfl
      · obtain ⟨_, _, hcard, _⟩ := hprog
        simp at hcard; exact hgt (by rw [← hcard]; decide)
      · obtain ⟨_, _, hcard, _⟩ := hprog
        simp at hcard; exact hgt (by rw [← hcard])
    have hr1 : 1 ≤ r k N := by
      have hmem : 1 ∈ {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
          (_ : (S : Set ℕ).IsAPOfLengthFree k)} :=
        ⟨{1}, by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp [Finset.mem_Icc]; omega,
          h1free, Finset.card_singleton 1⟩
      have hbdd : BddAbove {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
          (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
        refine ⟨N, ?_⟩
        rintro m ⟨S, hS, _, rfl⟩
        exact (Finset.card_le_card hS).trans (by simp [Nat.card_Icc])
      exact le_csSup hbdd hmem
    exact Finset.card_pos.mp (by omega)
  obtain ⟨q, hq_le, t, ht⟩ := Shared.greedy_cover_of_ge N hN A hAsub hAne
  rw [hAcard] at hq_le
  have hq_pos : 0 < q := by
    obtain ⟨j, _, _⟩ := ht 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    exact Fin.pos j
  -- Define f : ℕ → Fin q choosing a witness j with ∃ y ∈ A, x + N = y + t j for x ∈ Icc 1 N!
  let f : ℕ → Fin q := fun x =>
    if hx : x ∈ Finset.Icc 1 N then (ht x hx).choose else ⟨0, hq_pos⟩
  refine ⟨q, f, hq_le, fun j => ?_⟩
  -- Each color class C_j := {x ∈ Icc 1 N | f x = j} satisfies ∀ x ∈ C_j, t j ≤ x + N ∧ x + N - t j ∈ A!
  let B : Finset ℕ := (Finset.Icc 1 N).filter (fun x => f x = j)
  have hB_eq : (B : Set ℕ) = {x : ℕ | x ∈ Set.Icc 1 N ∧ f x = j} := by
    ext x; simp [B, Set.mem_Icc, Finset.mem_Icc]
  rw [← hB_eq]
  apply Shared.isAPOfLengthFree_sub_shift (N := N) (s := t j) hAfree B
  intro x hx
  obtain ⟨hxIcc, hfx⟩ := Finset.mem_filter.mp hx
  have hspec := (ht x hxIcc).choose_spec
  have hch : (ht x hxIcc).choose = j := by
    dsimp only [f] at hfx
    rw [dif_pos hxIcc] at hfx
    exact hfx
  rw [hch] at hspec
  obtain ⟨y, hyA, heq⟩ := hspec
  refine ⟨by omega, ?_⟩
  have : x + N - t j = y := by omega
  rw [this]; exact hyA

end OMA.P_Erdos142_erdos_142_variants_lower_R12_H1_R3_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3.H1 :=
  OMA.P_Erdos142_erdos_142_variants_lower_R12_H1_R3_H1.h1_78330
