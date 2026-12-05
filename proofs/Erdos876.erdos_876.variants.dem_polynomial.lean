import FormalConjectures.ErdosProblems.«876»

open Filter Finset Real
open scoped BigOperators Topology

namespace OMA.E876

private def P (M : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => let (p, q) := P M k; (M * p + (M ^ 2 - 1) * q, p + M * q)

private noncomputable abbrev rt (M : ℕ) : ℝ := √((M : ℝ) ^ 2 - 1)
private abbrev ix (B n : ℕ) := Nat.log B (n + 1)
private abbrev mu (B n : ℕ) := B ^ (ix B n + 1) + (n + 1)
private abbrev nu (B n : ℕ) := mu B n * (P (8 * B ^ 2) (ix B n + 1)).2
private abbrev ni (B n : ℕ) := mu B n * (P (8 * B ^ 2) (ix B n + 1)).1
private noncomputable abbrev sm (B : ℕ) : ℝ := (8 * B ^ 2 : ℕ) - rt (8 * B ^ 2)
private noncomputable abbrev df (B n : ℕ) : ℝ := (mu B n : ℝ) * (sm B) ^ (ix B n + 1)

private lemma emb {M : ℕ} (hM : 2 ≤ M) (k : ℕ) :
    ((P M k).1 : ℝ) + (P M k).2 * rt M = ((M : ℝ) + rt M) ^ k ∧
    ((P M k).1 : ℝ) - (P M k).2 * rt M = ((M : ℝ) - rt M) ^ k := by
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hn : 1 ≤ M ^ 2 := by nlinarith
  have hr : (rt M) ^ 2 = (M : ℝ) ^ 2 - 1 := sq_sqrt (by nlinarith)
  induction k with
  | zero => simp [P]
  | succ k ih =>
    simp only [P, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_pow, Nat.cast_one,
      pow_succ _ k, ← ih.1, ← ih.2]
    constructor <;> nlinarith only [congrArg (fun z : ℝ => ((P M k).2 : ℝ) * z) hr]

private lemma pMono {M : ℕ} (hM : 1 ≤ M) : Monotone fun k => (P M k).2 :=
  monotone_nat_of_le_succ fun k => by have := Nat.mul_le_mul_right (P M k).2 hM; simp [P]; omega

private lemma muBnd {B : ℕ} (hB : 2 ≤ B) (n : ℕ) : B ^ (ix B n + 1) ≤ mu B n ∧ mu B n < 2 * B ^ (ix B n + 1) := by
  have : n + 1 < B ^ (ix B n + 1) := Nat.lt_pow_succ_log_self hB (n + 1); dsimp [mu]; omega

private lemma nuMono {B : ℕ} (hB : 2 ≤ B) : StrictMono (nu B) := fun i j hij =>
  Nat.mul_lt_mul_of_lt_of_le
    (Nat.add_lt_add_of_le_of_lt (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (Nat.log_monotone (by omega)))) (by omega))
    (pMono (by nlinarith) (Nat.succ_le_succ (Nat.log_monotone (by omega))))
    (lt_of_lt_of_le (by simp [P] : 0 < (P (8 * B ^ 2) 1).2) (pMono (by nlinarith) (by omega)))

private lemma smBnd {B : ℕ} (hB : 2 ≤ B) : 0 < sm B ∧ (B : ℝ) ^ 2 * sm B ≤ 1 / 8 := by
  let M := 8 * B ^ 2
  have hM : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by dsimp [M]; nlinarith)
  have hr : (rt M) ^ 2 = (M : ℝ) ^ 2 - 1 := sq_sqrt (by nlinarith)
  have hrr : 0 ≤ rt M := sqrt_nonneg _
  have hp : 0 < (M : ℝ) - rt M := by nlinarith
  have h1 : ((M : ℝ) - rt M) * ((M : ℝ) + rt M) = 1 := by nlinarith
  have hM' : (M : ℝ) = 8 * (B : ℝ) ^ 2 := by simp [M]
  exact ⟨hp, by nlinarith only [h1, mul_nonneg hp.le hrr, congrArg (fun z : ℝ => z * ((M : ℝ) - rt M)) hM']⟩

private lemma dfBnd {B : ℕ} (hB : 2 ≤ B) (n : ℕ) :
    ((B : ℝ) * sm B) ^ (ix B n + 1) ≤ df B n ∧ df B n < 2 * ((B : ℝ) * sm B) ^ (ix B n + 1) := by
  obtain ⟨lo, hi⟩ := muBnd hB n
  have hp : 0 < (sm B) ^ (ix B n + 1) := pow_pos (smBnd hB).1 _
  rw [mul_pow]; exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast lo) hp.le,
    by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) hp⟩

private lemma dfPos {B : ℕ} (hB : 2 ≤ B) (n : ℕ) : 0 < df B n :=
  (pow_pos (mul_pos (by exact_mod_cast (show 0 < B by omega)) (smBnd hB).1) _).trans_le (dfBnd hB n).1

private lemma totDf {B : ℕ} (hB : 2 ≤ B) (T : Finset ℕ) : ∑ i ∈ T, df B i < 1 := by
  classical
  have hs := smBnd hB
  have loc (j : ℕ) : ∑ i ∈ T.filter (fun i => ix B i = j), df B i ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
    let U := T.filter fun i => ix B i = j
    have hcard : U.card ≤ B ^ (j + 1) := by
      simpa using card_le_card (show U ⊆ range (B ^ (j + 1)) from fun i hi => by
        have h : i + 1 < B ^ (ix B i + 1) := Nat.lt_pow_succ_log_self hB (i + 1)
        rw [(mem_filter.mp hi).2] at h; exact mem_range.mpr (by omega))
    calc ∑ i ∈ U, df B i ≤ ∑ _i ∈ U, 2 * ((B : ℝ) * sm B) ^ (j + 1) :=
          sum_le_sum fun i hi => by simpa [(mem_filter.mp hi).2] using (dfBnd hB i).2.le
      _ = U.card * (2 * ((B : ℝ) * sm B) ^ (j + 1)) := by simp
      _ ≤ (B : ℝ) ^ (j + 1) * (2 * ((B : ℝ) * sm B) ^ (j + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by have := hs.1; positivity)
      _ = 2 * ((B : ℝ) ^ 2 * sm B) ^ (j + 1) := by rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ 2 * (1 / 8 : ℝ) ^ (j + 1) := by gcongr <;> first | (have := hs.1; positivity) | exact hs.2
      _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
          rw [pow_succ]; have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2) j; linarith
  rw [← sum_fiberwise_of_maps_to (g := ix B) (s := T) (t := T.image (ix B)) (fun i hi => mem_image_of_mem _ hi) (df B)]
  calc _ ≤ ∑ j ∈ T.image (ix B), (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := sum_le_sum fun j _ => loc j
    _ ≤ (1 / 4 : ℝ) * 2 := by
        rw [← mul_sum]; gcongr
        have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).sum_le_tsum
          (T.image (ix B)) fun _ _ => by positivity
        rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)] at h; norm_num at h ⊢; exact h
    _ < 1 := by norm_num

private lemma sumFree {B : ℕ} (hB : 2 ≤ B) : Erdos876.IsSubsetSumFree (Set.range (nu B)) := by
  classical
  have hpos (n : ℕ) : 0 < nu B n :=
    (by simp [P, ix] : 0 < nu B 0).trans_le ((nuMono hB).monotone (Nat.zero_le n))
  have h2df {i n : ℕ} (hi : i ≤ n) : df B n < 2 * df B i := by
    have hbr : (2 : ℝ) ≤ B := by exact_mod_cast hB
    obtain ⟨hp, hu⟩ := smBnd hB
    have hcmp : (B : ℝ) * sm B ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right (show (B : ℝ) ≤ (B : ℝ) ^ 2 by nlinarith) hp.le]
    exact (dfBnd hB n).2.trans_le (by
      gcongr; exact (pow_le_pow_of_le_one (by positivity) hcmp (Nat.succ_le_succ (Nat.log_monotone (by omega)))).trans (dfBnd hB i).1)
  have hdeq (m : ℕ) : df B m = (ni B m : ℝ) - (nu B m : ℝ) * rt (8 * B ^ 2) := by
    dsimp [df, sm, ni, nu]; rw [← (emb (by nlinarith : 2 ≤ 8 * B ^ 2) (ix B m + 1)).2]; push_cast; ring
  rintro _ ⟨n, rfl⟩
  refine ⟨hpos n, fun ⟨S, hS, heq⟩ => ?_⟩
  let T := (range n).filter fun i => nu B i ∈ S
  have hT : ∀ i ∈ T, i < n := fun i hi => mem_range.mp (mem_filter.mp hi).1
  have him : T.image (nu B) = S := by
    ext x; refine ⟨fun hx => let ⟨i, hi, hix⟩ := mem_image.mp hx; hix ▸ (mem_filter.mp hi).2, fun hx => ?_⟩
    obtain ⟨⟨i, rfl⟩, hlt⟩ := hS hx
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr ((nuMono hB).lt_iff_lt.mp hlt), hx⟩, rfl⟩
  rw [← him, sum_image fun _ _ _ _ h => (nuMono hB).injective h] at heq
  have hdiff : ∑ i ∈ T, df B i - df B n = (↑(∑ i ∈ T, ni B i) : ℝ) - ni B n := by
    simp only [hdeq, sum_sub_distrib, ← sum_mul, heq, Nat.cast_sum]; ring
  have htot := totDf hB T; have hen : df B n < 1 := by simpa using totDf hB {n}
  have hnn : 0 ≤ ∑ i ∈ T, df B i := sum_nonneg fun i _ => (dfPos hB i).le
  have hnear : ∑ i ∈ T, ni B i = ni B n := by
    have h1 : ∑ i ∈ T, ni B i < ni B n + 1 := by exact_mod_cast (by linarith only [htot, dfPos hB n, hdiff] : (↑(∑ i ∈ T, ni B i) : ℝ) < ni B n + 1)
    have h2 : ni B n < ∑ i ∈ T, ni B i + 1 := by exact_mod_cast (by linarith only [hen, hnn, hdiff] : (ni B n : ℝ) < ↑(∑ i ∈ T, ni B i) + 1)
    omega
  rw [hnear, sub_self] at hdiff
  rcases lt_trichotomy T.card 1 with h | h | h
  · have hT0 : T = ∅ := card_eq_zero.mp (by omega); simp only [hT0, sum_empty] at heq; exact (hpos n).ne' heq
  · obtain ⟨i, hi⟩ := card_eq_one.mp h; have hin := hT i (by simp [hi]); simp [hi] at heq; exact (nuMono hB hin).ne heq.symm
  · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp h
    have h' : df B i + df B j ≤ ∑ k ∈ T, df B k := by
      simpa [hij] using sum_le_sum_of_subset_of_nonneg (show {i, j} ⊆ T by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
        fun k _ _ => (dfPos hB k).le
    linarith only [h', hdiff, h2df (hT i hi).le, h2df (hT j hj).le]

end OMA.E876

open Filter Real OMA.E876 in
theorem OMA.solution : type_of% @Erdos876.erdos_876.variants.dem_polynomial := fun δ hδ => by
  obtain ⟨B, hpow, hB⟩ := ((((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 16).and
    (eventually_ge_atTop (2 : ℕ))).exists
  have hi := Set.infinite_range_of_injective (nuMono hB).injective
  refine ⟨Set.range (nu B), hi, sumFree hB, 32 * (B : ℝ) ^ 3, fun n => ?_⟩
  have hh : Nat.nth (· ∈ Set.range (nu B)) n = nu B n := by
    simpa [Set.mem_range_self] using (Nat.nth_comp_of_strictMono (p := (· ∈ Set.range (nu B))) (n := n) (nuMono hB)
      (fun _ h => h) fun hf => (hi hf).elim).symm
  rw [hh]
  let s := ix B n; let M := 8 * B ^ 2
  have hM : 2 ≤ M := by dsimp [M]; nlinarith
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hr : (rt M) ^ 2 = (M : ℝ) ^ 2 - 1 := sq_sqrt (by nlinarith)
  have hP : ((P M (s + 1)).2 : ℝ) ≤ (2 * (M : ℝ)) ^ (s + 1) := by
    have hl : 1 ≤ rt M := by nlinarith [sqrt_nonneg ((M : ℝ) ^ 2 - 1)]
    have hu : rt M ≤ M := by nlinarith [sqrt_nonneg ((M : ℝ) ^ 2 - 1)]
    calc ((P M (s + 1)).2 : ℝ) ≤ (P M (s + 1)).1 + (P M (s + 1)).2 * rt M := by
          nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (P M (s + 1)).2), Nat.cast_nonneg (α := ℝ) (P M (s + 1)).1]
      _ = ((M : ℝ) + rt M) ^ (s + 1) := (emb hM (s + 1)).1
      _ ≤ (2 * (M : ℝ)) ^ (s + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hm : (mu B n : ℝ) ≤ 2 * (B : ℝ) ^ (s + 1) := by exact_mod_cast (muBnd hB n).2.le
  have hx : (B : ℝ) ^ s ≤ n + 1 := by exact_mod_cast Nat.pow_le_of_le_log (by omega : n + 1 ≠ 0) le_rfl
  have hbr : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hbase : 16 * (B : ℝ) ^ 3 ≤ (B : ℝ) ^ (3 + δ) := by
    change 16 ≤ (B : ℝ) ^ δ at hpow
    rw [rpow_add hbr]; norm_num; nlinarith [mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (B : ℝ) ^ 3)]
  calc (nu B n : ℝ) = (mu B n : ℝ) * (P M (s + 1)).2 := by simp [s, M]
    _ ≤ (2 * (B : ℝ) ^ (s + 1)) * (2 * (M : ℝ)) ^ (s + 1) := mul_le_mul hm hP (Nat.cast_nonneg _) (by positivity)
    _ = 2 * (16 * (B : ℝ) ^ 3) ^ (s + 1) := by dsimp [M]; push_cast; rw [mul_assoc, ← mul_pow]; congr 2; ring
    _ = 32 * (B : ℝ) ^ 3 * (16 * (B : ℝ) ^ 3) ^ s := by rw [pow_succ]; ring
    _ ≤ 32 * (B : ℝ) ^ 3 * ((B : ℝ) ^ (3 + δ)) ^ s := by gcongr
    _ = 32 * (B : ℝ) ^ 3 * ((B : ℝ) ^ s) ^ (3 + δ) := by
        rw [← rpow_natCast ((B : ℝ) ^ (3 + δ)) s, ← rpow_mul hbr.le, mul_comm (3 + δ), rpow_mul hbr.le, rpow_natCast]
    _ ≤ 32 * (B : ℝ) ^ 3 * ((n : ℝ) + 1) ^ (3 + δ) := by gcongr
