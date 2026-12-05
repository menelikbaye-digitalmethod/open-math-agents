import OMAReductions.R_OeisA262403_conjecture_4_R1
import Mathlib

/-!
The 780 intervals with endpoints in `[2, 40]` are compared by clearing the
denominators and taking the resulting integer sums modulo the common denominator.
-/

open Finset

/-- The prime counts at the triangular numbers through index 40. -/
private def counts : Array ℕ :=
  #[0, 0, 2, 3, 4, 6, 8, 9, 11, 14, 16, 18, 21, 24, 27, 30, 32, 36, 39, 42, 46,
    50, 54, 58, 62, 66, 70, 74, 79, 84, 90, 94, 99, 102, 108, 114, 121, 126, 131, 137, 141]

/-- The least common multiple of the nonzero entries in the prime-count table. -/
private def commonDenominator : ℕ := 3916418559491436886087200

/-- Prefix sums of the reciprocal prime counts scaled by the common denominator. -/
private def prefixSums : Array ℕ :=
  #[0, 0, 0,
    1958209279745718443043600, 3263682132909530738406000, 4242786772782389959927800,
    4895523199364296107609000, 5385075519300725718369900, 5820233137021996483490700,
    6176271187884854382225900, 6456015370705671302660700, 6700791530673886108041150,
    6918370339534521490601550, 7104866461415066104224750, 7268050568060542641145050,
    7413103107300966229518650, 7543650392617347459054890, 7666038472601454861745115,
    7774827877031772553025315, 7875248865736681191130115, 7968496926676953497941715,
    8053636460578941256334915, 8131964831768769994056659, 8204491101388981788243459,
    8272015559311247941451859, 8335183600593367891227459, 8394523275737177541016659,
    8450472112301340925103619, 8503396687429603585726419, 8552971605904178736183219,
    8599595636374314889589019, 8643111398146441966101099, 8684775425375074273399899,
    8724335208804280706592699, 8762731469191451656456299, 8798994604001557553549699,
    8833349152769026298164499, 8865716248302013379867699, 8896798935282104148804899,
    8926695260163718170836099, 8955282256948327199201699, 8983058275100748737400899]

private def signature (jk : ℕ × ℕ) : ℕ :=
  (prefixSums[jk.2 + 1]! - prefixSums[jk.1]!) % commonDenominator

/-- The interval `(4, 4)` is omitted and checked separately against `(2, 5)`. -/
private def intervals : List (ℕ × ℕ) :=
  ((List.range 41).flatMap fun j => (List.range 41).map fun k => (j, k)).filter
    (fun jk => decide (2 ≤ jk.1 ∧ jk.1 ≤ jk.2 ∧ jk ≠ (4, 4)))

private def bucket (r : ℕ) : List (ℕ × ℕ) :=
  intervals.filter (fun jk => signature jk % 16 == r)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem counts_step (i : ℕ) (hi : i < 40) :
    counts[i + 1]! = counts[i]! +
      Nat.count (fun k => Nat.Prime (Nat.triangular i + 1 + k)) (i + 1) := by
  interval_cases i <;> decide +kernel

private theorem counts_eq (i : ℕ) (hi : i ≤ 40) :
    OeisA262403.primeCountTriangular i = counts[i]! := by
  induction i with
  | zero => decide
  | succ i ih =>
    have htri : Nat.triangular (i + 1) + 1 = (Nat.triangular i + 1) + (i + 1) := by
      unfold Nat.triangular
      have h : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by ring
      rw [h]
      omega
    change Nat.count Nat.Prime (Nat.triangular (i + 1) + 1) = counts[i + 1]!
    rw [htri, Nat.count_add, counts_step i (by omega)]
    rw [← ih (by omega)]
    rfl

private def weight (i : ℕ) : ℕ := commonDenominator / counts[i]!

private theorem prefixSums_step (i : ℕ) (hi : i ≤ 40) :
    prefixSums[i + 1]! = prefixSums[i]! + weight i := by
  interval_cases i <;> decide +kernel

private theorem prefixSums_eq (j : ℕ) (hj : j ≤ 41) :
    prefixSums[j]! = ∑ i ∈ range j, weight i := by
  induction j with
  | zero => decide
  | succ j ih => rw [Finset.sum_range_succ, prefixSums_step j (by omega), ih (by omega)]

private theorem weight_eq (i : ℕ) (hi : i ≤ 40) :
    (weight i : ℚ) / commonDenominator = ((counts[i]! : ℕ) : ℚ)⁻¹ := by
  interval_cases i <;> decide +kernel

private theorem sum_weights (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ 40) :
    prefixSums[k + 1]! - prefixSums[j]! = ∑ i ∈ Icc j k, weight i := by
  rw [prefixSums_eq (k + 1) (by omega), prefixSums_eq j (by omega),
    ← Finset.sum_range_add_sum_Ico _ (by omega : j ≤ k + 1),
    Finset.Ico_add_one_right_eq_Icc, Nat.add_sub_cancel_left]

private theorem fract_nat_div (v : ℕ) :
    Int.fract ((v : ℚ) / commonDenominator) =
      ((v % commonDenominator : ℕ) : ℚ) / commonDenominator := by
  have hd : (0 : ℚ) < commonDenominator := by decide +kernel
  have hsplit : (v : ℚ) / commonDenominator =
      ((v / commonDenominator : ℕ) : ℚ) + ((v % commonDenominator : ℕ) : ℚ) / commonDenominator := by
    conv_lhs => rw [← Nat.div_add_mod v commonDenominator]
    push_cast
    rw [add_div, mul_comm (commonDenominator : ℚ), mul_div_cancel_right₀ _ hd.ne']
  rw [hsplit, Int.fract_natCast_add]
  apply Int.fract_eq_self.mpr
  refine ⟨by positivity, (div_lt_one hd).mpr ?_⟩
  exact_mod_cast Nat.mod_lt v (by decide : 0 < commonDenominator)

private theorem eq_signature {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ 40) :
    Int.fract (∑ i ∈ Icc j k, (OeisA262403.primeCountTriangular i : ℚ)⁻¹) =
      (signature (j, k) : ℚ) / commonDenominator := by
  have hsum :
      (∑ i ∈ Icc j k, (OeisA262403.primeCountTriangular i : ℚ)⁻¹) =
        ((∑ i ∈ Icc j k, weight i : ℕ) : ℚ) / commonDenominator := by
    rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    apply sum_congr rfl
    intro i hi
    have hib := (mem_Icc.mp hi).2.trans hk
    rw [counts_eq i hib, ← div_eq_mul_inv, weight_eq i hib]
  rw [hsum, fract_nat_div]
  unfold signature
  rw [sum_weights j k hjk hk]

private theorem interval_mem {j k : ℕ} (hj : 1 < j) (hjk : j ≤ k) (hk : k ≤ 40)
    (hne : (j, k) ≠ (4, 4)) : (j, k) ∈ intervals := by
  simp only [intervals, List.mem_filter, decide_eq_true_eq, List.mem_flatMap, List.mem_range,
    List.mem_map]
  refine ⟨⟨j, by omega, k, by omega, rfl⟩, by omega, hjk, hne⟩

-- Equal signatures lie in the same bucket. Checking each bucket keeps the finite proof small.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem bucket_nodup (r : ℕ) (hr : r < 16) : ((bucket r).map signature).Nodup := by
  interval_cases r <;> decide +kernel

private theorem signatures_inj : Set.InjOn signature {jk | jk ∈ intervals} := by
  intro x hx y hy heq
  have hx' : x ∈ bucket (signature x % 16) := List.mem_filter.mpr ⟨hx, by simp⟩
  have hy' : y ∈ bucket (signature x % 16) := List.mem_filter.mpr ⟨hy, by simp [heq]⟩
  exact List.inj_on_of_nodup_map (bucket_nodup _ (Nat.mod_lt _ (by decide))) hx' hy' heq

private theorem hspecial : signature (4, 4) = signature (2, 5) := by decide +kernel

theorem OMA.solution : OMA.R_OeisA262403_conjecture_4_R1.H1 := by
  intro j k s t hj hjk hjs hst hne heq _ hk _ ht
  rw [eq_signature hjk hk, eq_signature hst ht] at heq
  have hd : (commonDenominator : ℚ) ≠ 0 := by decide +kernel
  have heq' : signature (j, k) = signature (s, t) := by
    have hmul := congrArg (fun x : ℚ => x * commonDenominator) heq
    change (signature (j, k) : ℚ) / commonDenominator * commonDenominator =
      (signature (s, t) : ℚ) / commonDenominator * commonDenominator at hmul
    simp only [div_mul_cancel₀ _ hd] at hmul
    exact_mod_cast hmul
  have h25 : (2, 5) ∈ intervals := interval_mem (by omega) (by omega) (by omega) (by decide)
  by_cases hleft : (j, k) = (4, 4)
  · have hright : (s, t) ≠ (4, 4) := fun h => hne (hleft.trans h.symm)
    have he : (2, 5) = (s, t) :=
      signatures_inj h25 (interval_mem (by omega) hst ht hright)
        (by simpa only [hleft, hspecial] using heq')
    have hj4 := congrArg Prod.fst hleft
    have hs2 := congrArg Prod.fst he
    simp at hj4 hs2
    omega
  · by_cases hright : (s, t) = (4, 4)
    · have he : (j, k) = (2, 5) :=
        signatures_inj (interval_mem hj hjk hk hleft) h25
          (by simpa only [hright, hspecial] using heq')
      exact ⟨(Prod.mk.inj he).1, (Prod.mk.inj he).2, (Prod.mk.inj hright).1, (Prod.mk.inj hright).2⟩
    · exact (hne (signatures_inj (interval_mem hj hjk hk hleft)
        (interval_mem (by omega) hst ht hright) heq')).elim
