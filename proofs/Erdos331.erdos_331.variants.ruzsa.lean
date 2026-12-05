import FormalConjectures.ErdosProblems.«331»
import Mathlib.Analysis.PSeries

/-! Shorter proof of the Ruzsa variant of Erdős Problem 331 (disjoint-block argument). -/

open Filter
open scoped Asymptotics Topology BigOperators Classical

private lemma block_lim (A : Set ℕ) {c : ℝ}
    (h : (fun n : ℕ ↦ (Nat.count (· ∈ A) n : ℝ)) ~[atTop] (fun n : ℕ ↦ c * (n : ℝ) ^ (1 / 2 : ℝ)))
    (i : ℕ) :
    Tendsto (fun n : ℕ ↦ (((Finset.Ico ((i + 1) * n) ((i + 2) * n)).filter (· ∈ A)).card : ℝ) / Real.sqrt n)
      atTop (𝓝 (c * (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1)))) := by
  have ht : Tendsto (fun n : ℕ ↦ (Nat.count (· ∈ A) n : ℝ) / Real.sqrt n) atTop (𝓝 c) := by
    obtain ⟨φ, hφ, heq⟩ := h.exists_eq_mul
    have h1 : Tendsto (fun n ↦ φ n * c) atTop (𝓝 c) := by simpa only [one_mul] using hφ.mul_const c
    refine h1.congr' ?_
    filter_upwards [heq, eventually_ge_atTop 1] with n hn h1
    change (Nat.count (· ∈ A) n : ℝ) = φ n * (c * (n : ℝ) ^ (1 / 2 : ℝ)) at hn
    rw [hn, ← Real.sqrt_eq_rpow, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  have sc (k : ℕ) (hk : 0 < k) : Tendsto (fun n : ℕ ↦ (Nat.count (· ∈ A) (k * n) : ℝ) / Real.sqrt n)
      atTop (𝓝 (c * Real.sqrt k)) := by
    refine ((ht.comp (tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hk) tendsto_id)).mul_const
      (Real.sqrt k)).congr fun n ↦ ?_
    change (Nat.count (· ∈ A) (k * n) : ℝ) / Real.sqrt (↑(k * n) : ℝ) * Real.sqrt k = _
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity), div_mul_eq_mul_div₀, mul_comm _ (Real.sqrt k),
      mul_div_mul_left _ _ (by positivity)]
  have hd := (sc (i + 2) (by omega)).sub (sc (i + 1) (by omega))
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, ← mul_sub] at hd
  refine hd.congr fun n ↦ ?_
  rw [← sub_div]; congr 1
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have hsub : (Finset.range ((i + 1) * n)).filter (· ∈ A) ⊆ (Finset.range ((i + 2) * n)).filter (· ∈ A) :=
    fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨hx.1.trans_le (Nat.mul_le_mul_right n (by omega)), hx.2⟩
  have hfe : (Finset.range ((i + 2) * n)).filter (· ∈ A) \ (Finset.range ((i + 1) * n)).filter (· ∈ A) =
      (Finset.Ico ((i + 1) * n) ((i + 2) * n)).filter (· ∈ A) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    by_cases hx : x ∈ A <;> simp [hx]; omega
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [hfe] at hc; exact (eq_sub_of_add_eq (by exact_mod_cast hc)).symm

theorem OMA.solution : type_of% @Erdos331.erdos_331.variants.ruzsa := by
  rintro A B ⟨cA, hcA, hA⟩ ⟨cB, hcB, hB⟩
  by_contra hinf
  obtain ⟨C, hC⟩ := ((Set.not_infinite.1 hinf).image Prod.fst).bddAbove
  have hinj (a b a' b' : ℕ) (ha : a ∈ A) (hb : b ∈ B) (ha' : a' ∈ A) (hb' : b' ∈ B)
      (hCa : C + 1 ≤ a) (he : (a : ℤ) - b = (a' : ℤ) - b') : a = a' ∧ b = b' := by
    by_cases haa : a = a'
    · exact ⟨haa, by omega⟩
    · have : a ≤ C := hC ⟨(a, a', b, b'), ⟨ha, ha', hb, hb', haa, by omega⟩, rfl⟩
      omega
  have hbd (K : ℕ) : (cA * cB) * ∑ i ∈ Finset.range K,
      (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1)) ^ 2 ≤ 2 := by
    let Q (i N : ℕ) := Finset.Ico ((i + 1) * N) ((i + 2) * N)
    have hsum : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range K,
        (((Q i N).filter (· ∈ A)).card : ℝ) * (((Q i N).filter (· ∈ B)).card : ℝ) / N) atTop
        (𝓝 ((cA * cB) * ∑ i ∈ Finset.range K, (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1)) ^ 2)) := by
      rw [Finset.mul_sum]
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      convert (block_lim A hA i).mul (block_lim B hB i) using 1
      · funext N; rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
      · congr 1; ring
    have htop : Tendsto (fun N : ℕ ↦ 2 + (N : ℝ)⁻¹) atTop (𝓝 (2 : ℝ)) := by
      simpa only [add_zero, Function.comp_def] using
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).const_add (2 : ℝ)
    refine le_of_tendsto_of_tendsto hsum htop ?_
    filter_upwards [eventually_ge_atTop (C + 1)] with N hN
    let P (i : ℕ) := ((Q i N).filter (· ∈ A)) ×ˢ ((Q i N).filter (· ∈ B))
    have hdisj : (↑(Finset.range K) : Set ℕ).PairwiseDisjoint P := fun i _ j _ hij ↦
      Finset.disjoint_left.2 fun p hpi hpj ↦ by
        simp only [P, Q, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at hpi hpj
        rcases lt_or_gt_of_ne hij with h | h
        · have := Nat.mul_le_mul_right N (show i + 2 ≤ j + 1 by omega); omega
        · have := Nat.mul_le_mul_right N (show j + 2 ≤ i + 1 by omega); omega
    have hdiff : Set.InjOn (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2) ↑((Finset.range K).biUnion P) := by
      intro p hp q hq hpq
      obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.1 hp
      obtain ⟨j, _, hqj⟩ := Finset.mem_biUnion.1 hq
      simp only [P, Q, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at hpi hqj
      have hle : C + 1 ≤ p.1 := hN.trans ((Nat.le_mul_of_pos_left N (by omega)).trans hpi.1.1.1)
      obtain ⟨h1, h2⟩ := hinj p.1 p.2 q.1 q.2 hpi.1.2 hpi.2.2 hqj.1.2 hqj.2.2 hle hpq
      exact Prod.ext h1 h2
    have hsub : ((Finset.range K).biUnion P).image (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2) ⊆
        Finset.Icc (-(N : ℤ)) N := by
      intro d hd; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
      obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.1 hp
      simp only [P, Q, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at hpi
      have : (i + 2) * N = (i + 1) * N + N := by ring
      rw [Finset.mem_Icc]; omega
    have hcnt : ∑ i ∈ Finset.range K, ((Q i N).filter (· ∈ A)).card * ((Q i N).filter (· ∈ B)).card ≤ 2 * N + 1 := by
      calc _ = ((Finset.range K).biUnion P).card := by rw [Finset.card_biUnion hdisj]; simp [P]
        _ = (((Finset.range K).biUnion P).image (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2)).card :=
          (Finset.card_image_of_injOn hdiff).symm
        _ ≤ (Finset.Icc (-(N : ℤ)) N).card := Finset.card_le_card hsub
        _ = 2 * N + 1 := by rw [Int.card_Icc]; omega
    have hcast : ∑ i ∈ Finset.range K, (((Q i N).filter (· ∈ A)).card : ℝ) * (((Q i N).filter (· ∈ B)).card : ℝ) ≤
        2 * (N : ℝ) + 1 := by exact_mod_cast hcnt
    have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [← Finset.sum_div]
    exact (div_le_div_of_nonneg_right hcast hp.le).trans_eq (by field_simp)
  have hf : Summable (fun i : ℕ ↦ (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1)) ^ 2) :=
    summable_of_sum_range_le (c := 2 / (cA * cB)) (fun _ ↦ sq_nonneg _) fun K ↦
      (le_div_iff₀ (mul_pos hcA hcB)).2 (by simpa only [mul_comm _ (cA * cB)] using hbd K)
  have hlow (i : ℕ) : 1 / (4 * ((i : ℝ) + 2)) ≤ (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1)) ^ 2 := by
    set a := Real.sqrt ((i : ℝ) + 2); set b := Real.sqrt ((i : ℝ) + 1)
    have ha : a ^ 2 = (i : ℝ) + 2 := Real.sq_sqrt (by positivity)
    have hb : b ^ 2 = (i : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hba : b ≤ a := Real.sqrt_le_sqrt (by linarith)
    have h1 : 1 ≤ (a - b) * (2 * a) := by
      have : (a - b) * (a + b) = 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (show a + b ≤ 2 * a by linarith) (sub_nonneg.2 hba)]
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ ((a - b) * (2 * a)) ^ 2 := pow_le_pow_left₀ zero_le_one h1 2
      _ = (a - b) ^ 2 * (4 * ((i : ℝ) + 2)) := by rw [mul_pow, mul_pow, ha]; ring
  have hsh : Summable (fun i : ℕ ↦ 1 / ((i + 2 : ℕ) : ℝ)) :=
    ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlow hf).mul_left 4).congr fun i ↦ by
      push_cast; field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).1 hsh)
