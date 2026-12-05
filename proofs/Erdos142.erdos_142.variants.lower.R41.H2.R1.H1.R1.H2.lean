import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R41.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R41.H2.R1.H1.R1
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R1_H2

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden): basic facts about `Erdos142.r` (max AP-free subset of `[1, N]`). -/

private lemma od_free_empty (k : ℕ) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
  intro t ht hap
  have h0 : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
  subst h0
  obtain ⟨a, d, hc, -⟩ := hap
  rw [← hc]
  change Set.encard (∅ : Set ℕ) ≤ 1
  simp

private lemma od_free_mono {s t : Set ℕ} {l : ℕ∞} (h : t ⊆ s) (hs : s.IsAPOfLengthFree l) :
    t.IsAPOfLengthFree l :=
  fun u hu hap => hs u (hu.trans h) hap

private lemma od_ap_shift {t : Set ℕ} {l : ℕ∞} (c : ℕ) (h : t.IsAPOfLength l) :
    ((· + c) '' t).IsAPOfLength l := by
  obtain ⟨a, d, hcard, heq⟩ := h
  refine ⟨a + c, d, ?_, ?_⟩
  · rw [← hcard]
    first
    | exact (add_left_injective c).encard_image t
    | exact Function.Injective.encard_image (add_left_injective c) t
    | (change Set.encard _ = Set.encard _; exact (add_left_injective c).encard_image t)
  · rw [heq]
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, by simp only [smul_eq_mul]; ring⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨a + n • d, ⟨n, hn, rfl⟩, by simp only [smul_eq_mul]; ring⟩

private lemma od_r_le {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) : S.card ≤ Erdos142.r k N := by
  show S.card ≤ Set.IsAPOfLengthFree.maxCard k N
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro x ⟨T, hT, -, rfl⟩
    simpa using Finset.card_le_card hT
  · exact ⟨S, hS, hf, rfl⟩

private lemma od_r_leN (k N : ℕ) : Erdos142.r k N ≤ N := by
  show Set.IsAPOfLengthFree.maxCard k N ≤ _
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · exact ⟨0, ∅, Finset.empty_subset _, od_free_empty k, rfl⟩
  · rintro x ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS

private lemma od_r_mono (k : ℕ) {N N' : ℕ} (h : N ≤ N') : Erdos142.r k N ≤ Erdos142.r k N' := by
  show Set.IsAPOfLengthFree.maxCard k N ≤ _
  conv_lhs => unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · exact ⟨0, ∅, Finset.empty_subset _, od_free_empty k, rfl⟩
  · rintro x ⟨S, hS, hf, rfl⟩
    exact od_r_le (hS.trans (Finset.Icc_subset_Icc le_rfl h)) hf

private lemma od_r_add (k n m : ℕ) : Erdos142.r k (n + m) ≤ Erdos142.r k n + Erdos142.r k m := by
  show Set.IsAPOfLengthFree.maxCard k (n + m) ≤ _
  conv_lhs => unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · exact ⟨0, ∅, Finset.empty_subset _, od_free_empty k, rfl⟩
  · rintro x ⟨S, hS, hf, rfl⟩
    have hsplit : (S.filter (fun x => x ≤ n)).card + (S.filter (fun x => ¬ x ≤ n)).card = S.card := by
      first
      | exact Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ n)
      | exact Finset.filter_card_add_filter_neg_card_eq_card (fun x => x ≤ n)
      | exact Finset.card_filter_add_card_filter_compl (s := S) (fun x => x ≤ n)
    have h1 : (S.filter (fun x => x ≤ n)).card ≤ Erdos142.r k n := by
      apply od_r_le
      · intro x hx
        obtain ⟨hxS, hxn⟩ := Finset.mem_filter.mp hx
        have := Finset.mem_Icc.mp (hS hxS)
        exact Finset.mem_Icc.mpr ⟨this.1, hxn⟩
      · refine od_free_mono ?_ hf
        intro x hx
        exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
    have h2 : (S.filter (fun x => ¬ x ≤ n)).card ≤ Erdos142.r k m := by
      have hinj : Set.InjOn (fun x => x - n) ((S.filter (fun x => ¬ x ≤ n) : Finset ℕ) : Set ℕ) := by
        intro a ha b hb hab
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        simp only at hab
        omega
      rw [← Finset.card_image_of_injOn hinj]
      apply od_r_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have h := Finset.mem_filter.mp hx
        have := Finset.mem_Icc.mp (hS h.1)
        rw [Finset.mem_Icc]
        omega
      · intro t ht hap
        apply hf ((· + n) '' t)
        · rintro _ ⟨y, hy, rfl⟩
          have hy' := ht hy
          rw [Finset.coe_image] at hy'
          obtain ⟨x, hx, rfl⟩ := hy'
          have h := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
          have hx' : x - n + n = x := by omega
          show x - n + n ∈ (S : Set ℕ)
          rw [hx']
          exact Finset.mem_coe.mpr h.1
        · exact od_ap_shift n hap
    omega

private lemma od_r_mul (k q b : ℕ) : Erdos142.r k (q * b) ≤ q * Erdos142.r k b := by
  induction q with
  | zero => simpa using od_r_leN k 0
  | succ q ih =>
    rw [add_mul, one_mul, add_mul, one_mul]
    exact (od_r_add k _ _).trans (Nat.add_le_add_right ih _)

private lemma od_free_shift {S : Set ℕ} {l : ℕ∞} (c : ℕ) (hS : S.IsAPOfLengthFree l) :
    ((· + c) '' S).IsAPOfLengthFree l := by
  intro u hu hap
  by_contra hl
  rw [not_le] at hl
  obtain ⟨a, d, hcard, heq⟩ := hap
  have hau : a ∈ u := by
    rw [heq]
    exact ⟨0, lt_trans (by norm_num : ((0 : ℕ) : ℕ∞) < 1) hl, by simp⟩
  have hge : ∀ x ∈ u, c ≤ x := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := hu hx
    show c ≤ y + c
    omega
  have hac := hge a hau
  have hinj : Set.InjOn (· - c) u := by
    intro x hx y hy hxy
    have := hge x hx
    have := hge y hy
    simp only at hxy
    omega
  refine absurd (hS ((· - c) '' u) ?_ ⟨a - c, d, ?_, ?_⟩) (not_le.mpr hl)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hu hx
    show y + c - c ∈ S
    rwa [Nat.add_sub_cancel]
  · rw [← hcard]
    first
    | exact hinj.encard_image
    | exact Set.InjOn.encard_image hinj
  · rw [heq]
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
      refine ⟨n, hn, ?_⟩
      simp only [smul_eq_mul]
      generalize n * d = m
      omega
    · rintro ⟨n, hn, rfl⟩
      refine ⟨a + n • d, ⟨n, hn, rfl⟩, ?_⟩
      simp only [smul_eq_mul]
      generalize n * d = m
      omega

private lemma od_r_mem (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞) ∧ S.card = Erdos142.r k N := by
  have hne : Set.Nonempty {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞))} := ⟨0, ∅, Finset.empty_subset _, od_free_empty k, rfl⟩
  have hb : BddAbove {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞))} := by
    refine ⟨N, ?_⟩
    rintro x ⟨T, hT, -, rfl⟩
    simpa using Finset.card_le_card hT
  obtain ⟨S, hS, hf, h⟩ := Nat.sSup_mem hne hb
  exact ⟨S, hS, hf, h⟩

private lemma od_free_of_shift {A : Set ℕ} {l : ℕ∞} (c : ℕ) (h : ((· + c) '' A).IsAPOfLengthFree l) :
    A.IsAPOfLengthFree l :=
  fun u hu hap => h _ (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hu hx, rfl⟩) (od_ap_shift c hap)

private lemma od_avg (k N : ℕ) (hN : 0 < N) (w : ℕ → ℝ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree (k : ℕ∞) ∧
      (Erdos142.r k N : ℝ) * (∑ n ∈ Finset.Icc 1 N, w n) ≤ (2 * N : ℝ) * ∑ n ∈ A, w n := by
  classical
  obtain ⟨S, hS, hf, hc⟩ := od_r_mem k N
  obtain ⟨At, hAt⟩ : ∃ At : ℕ → Finset ℕ, At = fun t =>
      (S.filter (fun s => N < s + t ∧ s + t ≤ 2 * N)).image (fun s => s + t - N) := ⟨_, rfl⟩
  have hAsub : ∀ t, At t ⊆ Finset.Icc 1 N := by
    intro t y hy
    rw [hAt] at hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    have := (Finset.mem_filter.mp hs).2
    rw [Finset.mem_Icc]
    omega
  have hAfree : ∀ t, ((At t : Finset ℕ) : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
    intro t
    apply od_free_of_shift N
    refine od_free_mono ?_ (od_free_shift t hf)
    rintro _ ⟨x, hx, rfl⟩
    have hx' := Finset.mem_coe.mp hx
    rw [hAt] at hx'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx'
    have h := Finset.mem_filter.mp hs
    refine ⟨s, Finset.mem_coe.mpr h.1, ?_⟩
    show s + t = s + t - N + N
    omega
  have hsumA : ∀ t, ∑ n ∈ At t, w n =
      ∑ s ∈ S, if (N < s + t ∧ s + t ≤ 2 * N) then w (s + t - N) else 0 := by
    intro t
    rw [hAt]
    simp only
    rw [Finset.sum_image, Finset.sum_filter]
    intro a ha b hb hab
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    simp only at hab
    omega
  have hinner : ∀ s ∈ S, ∑ t ∈ Finset.range (2 * N),
      (if (N < s + t ∧ s + t ≤ 2 * N) then w (s + t - N) else 0) = ∑ n ∈ Finset.Icc 1 N, w n := by
    intro s hs
    have hs' := Finset.mem_Icc.mp (hS hs)
    rw [← Finset.sum_filter]
    apply Finset.sum_nbij' (fun t => s + t - N) (fun n => n + N - s)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Finset.mem_coe] at ht ⊢
      omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Finset.mem_coe] at hn ⊢
      omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Finset.mem_coe] at ht ⊢
      omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Finset.mem_coe] at hn ⊢
      omega
    · intro t ht
      rfl
  have htotal : ∑ t ∈ Finset.range (2 * N), ∑ n ∈ At t, w n =
      (Erdos142.r k N : ℝ) * ∑ n ∈ Finset.Icc 1 N, w n := by
    rw [Finset.sum_congr rfl (fun t _ => hsumA t), Finset.sum_comm,
      Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hc]
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (Finset.range (2 * N))
    (fun t => ∑ n ∈ At t, w n) ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨At t, hAsub t, hAfree t, ?_⟩
  calc (Erdos142.r k N : ℝ) * ∑ n ∈ Finset.Icc 1 N, w n
      = ∑ t' ∈ Finset.range (2 * N), ∑ n ∈ At t', w n := htotal.symm
    _ ≤ ∑ t' ∈ Finset.range (2 * N), ∑ n ∈ At t, w n := Finset.sum_le_sum hmax
    _ = (2 * N : ℝ) * ∑ n ∈ At t, w n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-! Opus-D (@dogaozden): greedy covering of `[1, N]` by translates of `A`. -/

private lemma od_cover_avg (N : ℕ) (A U : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hU : U ⊆ Finset.Icc 1 N) :
    ∑ t ∈ Finset.range (2 * N), (U.filter (fun x => ∃ y ∈ A, x + N = y + t)).card = U.card * A.card := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones U, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [one_mul, ← Finset.card_filter]
  have hx' := Finset.mem_Icc.mp (hU hx)
  rw [show (Finset.range (2 * N)).filter (fun t => ∃ y ∈ A, x + N = y + t) =
      A.image (fun y => x + N - y) by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨-, y, hy, h⟩
      exact ⟨y, hy, by omega⟩
    · rintro ⟨y, hy, rfl⟩
      have := Finset.mem_Icc.mp (hA hy)
      exact ⟨by omega, y, hy, by omega⟩]
  rw [Finset.card_image_of_injOn]
  intro a ha b hb h
  have := Finset.mem_Icc.mp (hA ha)
  have := Finset.mem_Icc.mp (hA hb)
  simp only at h
  omega

private lemma od_cover (N : ℕ) (hN : 2 ≤ N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hne : A.Nonempty) :
    ∃ T : Finset ℕ, (T.card : ℝ) * A.card ≤ 4 * N * Real.log N ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ t ∈ T, ∃ y ∈ A, x + N = y + t := by
  classical
  have ha1 : 1 ≤ A.card := Finset.card_pos.mpr hne
  have haN : A.card ≤ N := by simpa using Finset.card_le_card hA
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hapos : (0 : ℝ) < A.card := by exact_mod_cast ha1
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (A.card : ℝ) / (2 * N) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by
    rw [hx]
    have : (A.card : ℝ) ≤ N := by exact_mod_cast haN
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨Unc, hUnc⟩ : ∃ Unc : Finset ℕ → Finset ℕ,
      Unc = fun T => (Finset.Icc 1 N).filter (fun z => ∀ t ∈ T, ¬ ∃ y ∈ A, z + N = y + t) := ⟨_, rfl⟩
  have greedy : ∀ m : ℕ, ∃ T : Finset ℕ, T.card ≤ m ∧ ((Unc T).card : ℝ) ≤ N * (1 - x) ^ m := by
    intro m
    induction m with
    | zero => exact ⟨∅, by simp, by simp [hUnc]⟩
    | succ m ih =>
      obtain ⟨T, hT, hU⟩ := ih
      have hUsub : Unc T ⊆ Finset.Icc 1 N := by rw [hUnc]; exact Finset.filter_subset _ _
      have havg := od_cover_avg N A (Unc T) hA hUsub
      obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (Finset.range (2 * N))
        (fun t => ((Unc T).filter (fun z => ∃ y ∈ A, z + N = y + t)).card)
        ⟨0, Finset.mem_range.mpr (by omega)⟩
      have hbig : (Unc T).card * A.card ≤ 2 * N * ((Unc T).filter (fun z => ∃ y ∈ A, z + N = y + t)).card := by
        rw [← havg]
        calc _ ≤ ∑ t' ∈ Finset.range (2 * N), ((Unc T).filter (fun z => ∃ y ∈ A, z + N = y + t)).card :=
              Finset.sum_le_sum hmax
          _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      refine ⟨insert t T, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
      have hU' : Unc (insert t T) = (Unc T).filter (fun z => ¬ ∃ y ∈ A, z + N = y + t) := by
        rw [hUnc]
        simp only [Finset.filter_filter]
        apply Finset.filter_congr
        intro z _
        simp only [Finset.mem_insert, forall_eq_or_imp]
        tauto
      rw [hU']
      have hsplit : ((Unc T).filter (fun z => ∃ y ∈ A, z + N = y + t)).card +
          ((Unc T).filter (fun z => ¬ ∃ y ∈ A, z + N = y + t)).card = (Unc T).card := by
        first
        | exact Finset.card_filter_add_card_filter_not (s := Unc T) _
        | exact Finset.filter_card_add_filter_neg_card_eq_card _
      have h1 : (((Unc T).filter (fun z => ¬ ∃ y ∈ A, z + N = y + t)).card : ℝ) =
          (Unc T).card - ((Unc T).filter (fun z => ∃ y ∈ A, z + N = y + t)).card := by
        have := congrArg (Nat.cast (R := ℝ)) hsplit
        push_cast at this
        linarith
      have h2 : ((Unc T).card : ℝ) * A.card ≤
          2 * N * ((Unc T).filter (fun z => ∃ y ∈ A, z + N = y + t)).card := by exact_mod_cast hbig
      have h3 : ((Unc T).card : ℝ) * x ≤ ((Unc T).filter (fun z => ∃ y ∈ A, z + N = y + t)).card := by
        have e : ((Unc T).card : ℝ) * x = ((Unc T).card * A.card) / (2 * N) := by rw [hx]; ring
        rw [e]
        first
        | (rw [div_le_iff₀ (by positivity)]; linarith)
        | (rw [div_le_iff (by positivity)]; linarith)
      rw [h1, pow_succ]
      calc ((Unc T).card : ℝ) - ((Unc T).filter (fun z => ∃ y ∈ A, z + N = y + t)).card
          ≤ (Unc T).card - (Unc T).card * x := by linarith
        _ = (Unc T).card * (1 - x) := by ring
        _ ≤ N * (1 - x) ^ m * (1 - x) := mul_le_mul_of_nonneg_right hU (by linarith)
        _ = N * ((1 - x) ^ m * (1 - x)) := by ring
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊2 * N * Real.log N / A.card⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨T, hT, hU⟩ := greedy m
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log N := by
    have h1 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    linarith
  have hlogpos : 0 ≤ 2 * N * Real.log N / A.card := by positivity
  have hmgt : 2 * N * Real.log N / A.card < m := by
    rw [hm]
    push_cast
    exact Nat.lt_floor_add_one _
  have hmle : (m : ℝ) ≤ 2 * N * Real.log N / A.card + 1 := by
    rw [hm]
    push_cast
    have := Nat.floor_le hlogpos
    linarith
  have hzero : (Unc T).card = 0 := by
    have hxm : Real.log N < x * m := by
      have h1 : 2 * N * Real.log N < m * A.card := by
        first
        | exact (div_lt_iff₀ hapos).mp hmgt
        | exact (div_lt_iff hapos).mp hmgt
      have e : x * m = (m * A.card) / (2 * N) := by rw [hx]; ring
      rw [e]
      first
      | (rw [lt_div_iff₀ (by positivity)]; linarith)
      | (rw [lt_div_iff (by positivity)]; linarith)
    have hlt : ((Unc T).card : ℝ) < 1 := by
      calc ((Unc T).card : ℝ) ≤ N * (1 - x) ^ m := hU
        _ ≤ N * Real.exp (-x * m) := by
          apply mul_le_mul_of_nonneg_left _ hNpos.le
          have hb : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
          calc (1 - x) ^ m ≤ (Real.exp (-x)) ^ m := by
                first
                | exact pow_le_pow_left (by linarith) hb m
                | exact pow_le_pow_left₀ (by linarith) hb m
            _ = Real.exp (-x * m) := by rw [← Real.exp_nat_mul]; ring_nf
        _ < N * Real.exp (-Real.log N) := by
          apply mul_lt_mul_of_pos_left _ hNpos
          apply Real.exp_lt_exp.mpr
          linarith
        _ = 1 := by
          rw [Real.exp_neg, Real.exp_log hNpos]
          field_simp
    have : (Unc T).card < 1 := by exact_mod_cast hlt
    omega
  refine ⟨T, ?_, ?_⟩
  · have hTc : (T.card : ℝ) ≤ 2 * N * Real.log N / A.card + 1 := by
      have : (T.card : ℝ) ≤ m := by exact_mod_cast hT
      linarith
    have haN' : (A.card : ℝ) ≤ N := by exact_mod_cast haN
    have e : (2 * N * Real.log N / A.card + 1) * A.card = 2 * N * Real.log N + A.card := by
      field_simp
    calc (T.card : ℝ) * A.card ≤ (2 * N * Real.log N / A.card + 1) * A.card :=
          mul_le_mul_of_nonneg_right hTc hapos.le
      _ = 2 * N * Real.log N + A.card := e
      _ ≤ 4 * N * Real.log N := by nlinarith [mul_le_mul_of_nonneg_left hlog2 hNpos.le]
  · intro z hz
    by_contra hcon
    have hmem : z ∈ Unc T := by
      rw [hUnc]
      exact Finset.mem_filter.mpr ⟨hz, fun t ht h => hcon ⟨t, ht, h⟩⟩
    rw [Finset.card_eq_zero.mp hzero] at hmem
    simp at hmem

private lemma od_free_single (k : ℕ) (hk : 2 ≤ k) (z : ℕ) :
    (({z} : Finset ℕ) : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
  intro t ht hap
  obtain ⟨a, d, hc, -⟩ := hap
  exfalso
  have hts : t ⊆ ({z} : Set ℕ) := by simpa using ht
  have h1 : t.encard ≤ 1 := by
    calc t.encard ≤ ({z} : Set ℕ).encard := by
          first
          | exact Set.encard_le_card hts
          | exact Set.encard_le_encard hts
          | exact Set.encard_mono hts
      _ = 1 := Set.encard_singleton z
  have h2 : (k : ℕ∞) ≤ 1 := by rw [← hc]; exact h1
  have : k ≤ 1 := by exact_mod_cast h2
  omega

private lemma od_r_pos (k N : ℕ) (hk : 2 ≤ k) (hN : 1 ≤ N) : 1 ≤ Erdos142.r k N := by
  have := od_r_le (k := k) (N := N) (S := {1}) (by intro x hx; rw [Finset.mem_singleton] at hx; subst hx; rw [Finset.mem_Icc]; omega)
    (od_free_single k hk 1)
  simpa using this

private lemma od_color (k N : ℕ) (hk : 2 ≤ k) (hN : 2 ≤ N) :
    ∃ q : ℕ, ∃ c : ℕ → Fin q, (q : ℝ) * (Erdos142.r k N : ℝ) ≤ 4 * N * Real.log N ∧
      ∀ j : Fin q, {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = j}.IsAPOfLengthFree (k : ℕ∞) := by
  classical
  obtain ⟨S, hS, hf, hc⟩ := od_r_mem k N
  have hne : S.Nonempty := by
    rw [← Finset.card_pos, hc]
    exact od_r_pos k N hk (by omega)
  obtain ⟨T, hTc, hcov⟩ := od_cover N hN S hS hne
  have h1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  obtain ⟨t0, ht0, -⟩ := hcov 1 h1
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, g = fun x =>
      if h : x ∈ Finset.Icc 1 N then Classical.choose (hcov x h) else t0 := ⟨_, rfl⟩
  have hgT : ∀ x, g x ∈ T := by
    intro x
    rw [hg]
    simp only
    split_ifs with h
    · exact (Classical.choose_spec (hcov x h)).1
    · exact ht0
  have hgcov : ∀ x ∈ Finset.Icc 1 N, ∃ y ∈ S, x + N = y + g x := by
    intro x hx
    rw [hg]
    simp only [dif_pos hx]
    exact (Classical.choose_spec (hcov x hx)).2
  refine ⟨T.card, fun x => T.equivFin ⟨g x, hgT x⟩, ?_, ?_⟩
  · rw [← hc]
    exact hTc
  · intro j
    apply od_free_of_shift N
    refine od_free_mono ?_ (od_free_shift ((T.equivFin.symm j : ℕ)) hf)
    rintro _ ⟨x, ⟨hxI, hxj⟩, rfl⟩
    have hxI' : x ∈ Finset.Icc 1 N := by
      rw [Finset.mem_Icc]
      exact hxI
    obtain ⟨y, hy, hxy⟩ := hgcov x hxI'
    have hgj : g x = (T.equivFin.symm j : ℕ) := by
      rw [← hxj]
      simp
    refine ⟨y, Finset.mem_coe.mpr hy, ?_⟩
    show y + (T.equivFin.symm j : ℕ) = x + N
    rw [← hgj]
    omega

private lemma od_ap_set (a d k : ℕ) (hd : 0 < d) :
    ({x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < (k : ℕ∞)), a + n • d = x} : Set ℕ).IsAPOfLength (k : ℕ∞) := by
  refine ⟨a, d, ?_, rfl⟩
  have e : ({x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < (k : ℕ∞)), a + n • d = x} : Set ℕ) =
      (((Finset.range k).image (fun n => a + n * d) : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_setOf_eq, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      smul_eq_mul, Nat.cast_lt, exists_prop]
  change Set.encard _ = _
  rw [e, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _
    (fun x y h => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)), Finset.card_range]

private lemma od_no_mono {q k N : ℕ} (c : ℕ → Fin q)
    (hfree : ∀ j : Fin q, {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = j}.IsAPOfLengthFree (k : ℕ∞)) (hk : 2 ≤ k)
    (a d : ℕ) (ha : 1 ≤ a) (hd : 0 < d) (hle : a + (k - 1) * d ≤ N)
    (hmono : ∀ i < k, c (a + i * d) = c a) : False := by
  have h := hfree (c a) _ ?_ (od_ap_set a d k hd)
  · have : k ≤ 1 := by exact_mod_cast h
    omega
  · rintro _ ⟨n, hn, rfl⟩
    have hn' : n < k := by exact_mod_cast hn
    have hnd : n * d ≤ (k - 1) * d := Nat.mul_le_mul_right _ (by omega)
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · show a + n • d ≤ N
      rw [smul_eq_mul]
      omega
    · show c (a + n • d) = c a
      rw [smul_eq_mul]
      exact hmono n hn'

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R1.H2
  intro k j hk
  obtain ⟨S, hSsub, hSfree, hScard⟩ := od_r_mem k (2 ^ j)
  have hN0 : 0 < 2 ^ j := by positivity
  haveI : NeZero (2 * 2 ^ j) := ⟨by positivity⟩
  have hSb : ∀ s ∈ S, 1 ≤ s ∧ s ≤ 2 ^ j := fun s hs => Finset.mem_Icc.mp (hSsub hs)
  have hvalS : ∀ s ∈ S, ((s : ZMod (2 * 2 ^ j))).val = s := by
    intro s hs
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    have := (hSb s hs).2
    omega
  have hinj : Set.InjOn (fun s : ℕ => (s : ZMod (2 * 2 ^ j))) (S : Set ℕ) := by
    intro s hs s' hs' h
    have h' := congrArg ZMod.val h
    simp only at h'
    rwa [hvalS s hs, hvalS s' hs'] at h'
  have helper : ∀ g0 E : ℕ, 0 < E → (∀ n < k, g0 + n * E ∈ S) → False := by
    intro g0 E hE hg
    have hu : {y : ℕ | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < (k : ℕ∞)), g0 + n • E = y} ⊆ (S : Set ℕ) := by
      rintro y ⟨n, hn, rfl⟩
      rw [smul_eq_mul]
      exact hg n (by exact_mod_cast hn)
    have himg : {y : ℕ | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < (k : ℕ∞)), g0 + n • E = y} =
        (fun n : ℕ => g0 + n • E) '' ((Finset.range k : Finset ℕ) : Set ℕ) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio, Nat.cast_lt, exists_prop]
    have hfinj : Set.InjOn (fun n : ℕ => g0 + n • E) ((Finset.range k : Finset ℕ) : Set ℕ) := by
      intro a _ b _ h
      simp only [smul_eq_mul] at h
      exact Nat.eq_of_mul_eq_mul_right hE (by omega)
    have hcardu : ({y : ℕ | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < (k : ℕ∞)), g0 + n • E = y}).encard = (k : ℕ∞) := by
      rw [himg, hfinj.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
    have hk1 := hSfree _ hu ⟨g0, E, hcardu, rfl⟩
    have : k ≤ 1 := by exact_mod_cast hk1
    omega
  refine ⟨S.image (fun s : ℕ => (s : ZMod (2 * 2 ^ j))), ?_, ?_⟩
  · intro t ht hap
    obtain ⟨a, d, hcard, heq⟩ := hap
    by_contra hl
    have hmem : ∀ n < k, a + n • d ∈ t := by
      intro n hn
      rw [heq]
      exact ⟨n, by exact_mod_cast hn, rfl⟩
    obtain ⟨s, hs_def⟩ : ∃ s : ℕ → ℕ, ∀ n, s n = (a + n • d).val := ⟨_, fun _ => rfl⟩
    have hsS : ∀ n < k, s n ∈ S := by
      intro n hn
      obtain ⟨s', hs', he⟩ := Finset.mem_image.mp (ht (hmem n hn))
      rw [hs_def, ← he, hvalS s' hs']
      exact hs'
    have rel : ∀ n, n + 2 < k → s (n + 2) + s n = s (n + 1) + s (n + 1) := by
      intro n hn
      have hx : (a + (n + 2) • d) + (a + n • d) = (a + (n + 1) • d) + (a + (n + 1) • d) := by
        simp only [nsmul_eq_mul]
        push_cast
        ring
      have hv := congrArg ZMod.val hx
      rw [ZMod.val_add (a + (n + 2) • d) (a + n • d), ZMod.val_add (a + (n + 1) • d) (a + (n + 1) • d),
        ← hs_def, ← hs_def, ← hs_def] at hv
      have b2 := hSb _ (hsS (n + 2) hn)
      have b0 := hSb _ (hsS n (by omega))
      have b1 := hSb _ (hsS (n + 1) (by omega))
      set M := 2 * 2 ^ j with hM
      have hMN : M = 2 ^ j + 2 ^ j := by omega
      by_cases hu : s (n + 2) + s n < M <;> by_cases hw : s (n + 1) + s (n + 1) < M
      · rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hw] at hv
      · have hw' : s (n + 1) + s (n + 1) = M := by omega
        rw [Nat.mod_eq_of_lt hu, hw', Nat.mod_self] at hv
        omega
      · have hu' : s (n + 2) + s n = M := by omega
        rw [Nat.mod_eq_of_lt hw, hu', Nat.mod_self] at hv
        omega
      · omega
    obtain ⟨D, hD⟩ : ∃ D : ℤ, D = (s 1 : ℤ) - s 0 := ⟨_, rfl⟩
    have lin : ∀ n, n + 1 < k → ((s n : ℤ) = s 0 + n * D) ∧ ((s (n + 1) : ℤ) = s 0 + (n + 1) * D) := by
      intro n
      induction n with
      | zero =>
        intro _
        constructor
        · simp
        · rw [hD]
          push_cast
          ring
      | succ m ih =>
        intro h
        obtain ⟨_, h2⟩ := ih (by omega)
        have hr := rel m (by omega)
        have hrZ : ((s (m + 2) : ℕ) : ℤ) + s m = s (m + 1) + s (m + 1) := by exact_mod_cast hr
        obtain ⟨h1', _⟩ := ih (by omega)
        refine ⟨by push_cast; linarith, ?_⟩
        push_cast
        have e : m + 1 + 1 = m + 2 := rfl
        rw [e]
        linarith
    have lin' : ∀ n < k, (s n : ℤ) = s 0 + n * D := by
      intro n hn
      rcases n with _ | n
      · simp
      · have := (lin n (by omega)).2
        push_cast at this ⊢
        linarith
    rcases lt_trichotomy D 0 with hneg | hzero | hpos
    · apply helper (s (k - 1)) (-D).toNat (by omega)
      intro n hn
      have hE : (((-D).toNat : ℕ) : ℤ) = -D := Int.toNat_of_nonneg (by omega)
      have e1 := lin' (k - 1 - n) (by omega)
      have e2 := lin' (k - 1) (by omega)
      have hc : ((k - 1 - n : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - n := by omega
      have key : s (k - 1) + n * (-D).toNat = s (k - 1 - n) := by
        have : ((s (k - 1) + n * (-D).toNat : ℕ) : ℤ) = ((s (k - 1 - n) : ℕ) : ℤ) := by
          push_cast
          rw [hE, e1, e2, hc]
          ring
        exact_mod_cast this
      rw [key]
      exact hsS _ (by omega)
    · have h10 : s 1 = s 0 := by omega
      have hx : a + 1 • d = a + 0 • d := by
        apply ZMod.val_injective
        rw [← hs_def, ← hs_def, h10]
      simp only [one_smul, zero_smul, add_zero] at hx
      have hd0 : d = 0 := by
        have := congrArg (fun z => z - a) hx
        simpa using this
      have hsub : t ⊆ {a} := by
        rw [heq]
        rintro y ⟨n, _, rfl⟩
        simp [hd0]
      have hle : t.encard ≤ ({a} : Set (ZMod (2 * 2 ^ j))).encard := Set.encard_le_encard hsub
      have hcard' : t.encard = (k : ℕ∞) := hcard
      rw [Set.encard_singleton, hcard'] at hle
      exact hl (by exact_mod_cast hle)
    · apply helper (s 0) D.toNat (by omega)
      intro n hn
      have hE : ((D.toNat : ℕ) : ℤ) = D := Int.toNat_of_nonneg (by omega)
      have e1 := lin' n hn
      have key : s 0 + n * D.toNat = s n := by
        have : ((s 0 + n * D.toNat : ℕ) : ℤ) = ((s n : ℕ) : ℤ) := by
          push_cast
          rw [hE, e1]
        exact_mod_cast this
      rw [key]
      exact hsS n hn
  · rw [Finset.card_image_of_injOn hinj, hScard]

end ODStep_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R1.H2 := ODStep_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R1_H2.leaf
