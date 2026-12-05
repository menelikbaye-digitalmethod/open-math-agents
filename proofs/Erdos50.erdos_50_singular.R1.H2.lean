import OMAReductions.R_Erdos50_erdos_50_singular_R1

/-! Assembly of `Erdos50.erdos_50_singular.R1.H2`.

The step's reduction `R_Erdos50_erdos_50_singular_R1_H2_R1` proves it from the hypotheses `H1`, `H2`, each of which already has a merged proof upstream. A submission may import only its prerequisite module, so the reduction is reproduced here verbatim (its `import` line aside) and the child proof bodies are carried verbatim; the step follows by applying `main` to them.

No new search is performed and no certificate is altered. -/

/-! Approximate the totient ratio by the totient ratio of an isolated divisor.
For almost every integer in the density sense one needs a divisor d above any
given threshold, sharing precisely the prime factors up to d⁴. A first-moment
bound shows that the omitted primes usually change the ratio by at most d⁻².
The intervals of this radius have summable lengths, giving a Lebesgue-null
limsup. The prime-tail estimates are adapted from @Genbox's Schoenberg proof. -/
namespace OMA.R_Erdos50_erdos_50_singular_R1_H2_R1
open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped Classical

lemma one_sub_nonneg' (p : ℕ) : 0 ≤ 1 - 1 / (p : ℝ) := by
  rcases Nat.eq_zero_or_pos p with h | h
  · simp [h]
  · have : (1 : ℝ) / p ≤ 1 := by
      rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h
    linarith

lemma g_nonneg (D : Finset ℕ) : 0 ≤ ∏ p ∈ D, (1 - 1 / (p : ℝ)) := Finset.prod_nonneg fun p _ => one_sub_nonneg' p

lemma phi_eq {n : ℕ} (hn : n ≠ 0) :
    (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  simpa [one_div] using h

lemma prod_ge (s : Finset ℕ) : 1 - ∑ p ∈ s, 1 / (p : ℝ) ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 := one_sub_nonneg' a
    have hy : 0 ≤ ∑ p ∈ s, 1 / (p : ℝ) := Finset.sum_nonneg fun p _ => by positivity
    have hx : 0 ≤ 1 / (a : ℝ) := by positivity
    have : (1 - 1 / (a : ℝ)) * (1 - ∑ p ∈ s, 1 / (p : ℝ)) ≤
        (1 - 1 / (a : ℝ)) * ∏ p ∈ s, (1 - 1 / (p : ℝ)) := mul_le_mul_of_nonneg_left ih h0
    nlinarith

lemma phi_split {n : ℕ} (hn : n ≠ 0) (K : ℕ) :
    (Nat.totient n : ℝ) = n *
      ((∏ p ∈ ((Finset.range (K+1)).filter Nat.Prime).filter (· ∣ n), (1 - 1/(p:ℝ))) *
       ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), (1 - 1/(p:ℝ))) := by
  rw [phi_eq hn, ← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ K)]
  congr 2
  congr 1
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2, _⟩, h4⟩; exact ⟨⟨by omega, h1⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h2, h3, hn⟩, by omega⟩

lemma tail_sq (K : ℕ) (hK : 1 ≤ K) (N : ℕ) :
    ∑ m ∈ (Finset.range N).filter (fun m => ¬ m ≤ K), 1 / (m : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  have key : ∀ j : ℕ, ∑ m ∈ (Finset.range (j + K + 1)).filter (fun m => ¬ m ≤ K),
      1 / (m : ℝ) ^ 2 ≤ 1 / (K : ℝ) - 1 / ((j + K : ℕ) : ℝ) := by
    intro j
    induction j with
    | zero =>
      have : (Finset.range (0 + K + 1)).filter (fun m => ¬ m ≤ K) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro m hm; simp only [Finset.mem_range] at hm; omega
      rw [this]; simp
    | succ j ih =>
      rw [show j + 1 + K + 1 = (j + K + 1) + 1 by ring, Finset.range_add_one,
        Finset.filter_insert, if_pos (by omega),
        Finset.sum_insert (by simp)]
      have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
      have hjK : (0 : ℝ) < (j + K : ℕ) := by push_cast; positivity
      have e : 1 / (((j + K + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / ((j + K : ℕ) : ℝ) - 1 / ((j + 1 + K : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  have hsub : (Finset.range N).filter (fun m => ¬ m ≤ K) ⊆
      (Finset.range (N + K + 1)).filter (fun m => ¬ m ≤ K) :=
    Finset.filter_subset_filter _ (Finset.range_subset_range.2 (by omega))
  calc _ ≤ ∑ m ∈ (Finset.range (N + K + 1)).filter (fun m => ¬ m ≤ K), 1 / (m : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / (K : ℝ) - 1 / ((N + K : ℕ) : ℝ) := key N
    _ ≤ 1 / (K : ℝ) := by
        have : (0 : ℝ) ≤ 1 / ((N + K : ℕ) : ℝ) := by positivity
        linarith

lemma card_mult_le (p N : ℕ) (hp : 0 < p) :
    (((Finset.range N).filter (fun n => p ∣ n ∧ n ≠ 0)).card : ℝ) ≤ N / p := by
  have h : (Finset.range N).filter (fun n => p ∣ n ∧ n ≠ 0) ⊆
      (Finset.Icc 1 (N / p)).image (p * ·) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, ⟨k, rfl⟩, hn0⟩ := hn
    simp only [Finset.mem_image, Finset.mem_Icc]
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos k with h | h
      · simp [h] at hn0
      · exact h
    · rw [Nat.le_div_iff_mul_le hp]; linarith
  have h1 := Finset.card_le_card h
  have h2 := Finset.card_image_le (s := Finset.Icc 1 (N / p)) (f := (p * ·))
  simp only [Nat.card_Icc, add_tsub_cancel_right] at h2
  have h3 : ((Finset.range N).filter (fun n => p ∣ n ∧ n ≠ 0)).card ≤ N / p := h1.trans h2
  calc (((Finset.range N).filter (fun n => p ∣ n ∧ n ≠ 0)).card : ℝ) ≤ ((N / p : ℕ) : ℝ) := by
        exact_mod_cast h3
    _ ≤ N / p := Nat.cast_div_le

lemma sum_hK (K N : ℕ) (hK1 : 1 ≤ K) : ∑ n ∈ Finset.range N, (∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), 1 / (p : ℝ)) ≤ N / K := by
  let hK := fun (K n : ℕ) => ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), 1 / (p : ℝ)
  have e1 : ∀ n ∈ Finset.range N, hK K n = ∑ p ∈ Finset.range N,
      if (p.Prime ∧ ¬ p ≤ K) ∧ (p ∣ n ∧ n ≠ 0) then 1 / (p : ℝ) else 0 := by
    intro n hn
    rw [← Finset.sum_filter]
    dsimp only [hK]
    congr 1
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range] at hn ⊢
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero h3) h2) hn, ⟨h1, h4⟩, h2, h3⟩
    · rintro ⟨_, ⟨h1, h4⟩, h2, h3⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  have e2 : ∀ p ∈ Finset.range N, (∑ n ∈ Finset.range N,
      if (p.Prime ∧ ¬ p ≤ K) ∧ (p ∣ n ∧ n ≠ 0) then 1 / (p : ℝ) else 0) ≤
      if ¬ p ≤ K then N * (1 / (p : ℝ) ^ 2) else 0 := by
    intro p _
    by_cases hp : p.Prime ∧ ¬ p ≤ K
    · have hiff : ∀ n, ((p.Prime ∧ ¬ p ≤ K) ∧ (p ∣ n ∧ n ≠ 0)) ↔ (p ∣ n ∧ n ≠ 0) :=
        fun n => ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
      rw [if_pos hp.2, Finset.sum_congr rfl (fun n _ => if_congr (hiff n) rfl rfl),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have := card_mult_le p N hp.1.pos
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
      calc (((Finset.range N).filter (fun n => p ∣ n ∧ n ≠ 0)).card : ℝ) * (1 / p)
          ≤ (N / p) * (1 / p) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = N * (1 / (p : ℝ) ^ 2) := by field_simp
    · have : ∀ n, ¬ ((p.Prime ∧ ¬ p ≤ K) ∧ (p ∣ n ∧ n ≠ 0)) := fun n h => hp h.1
      simp only [this, if_false, Finset.sum_const_zero]
      split_ifs <;> positivity
  calc _ ≤ ∑ p ∈ Finset.range N, (if ¬ p ≤ K then N * (1 / (p : ℝ) ^ 2) else 0) :=
        Finset.sum_le_sum e2
    _ = N * ∑ m ∈ (Finset.range N).filter (fun m => ¬ m ≤ K), 1 / (m : ℝ) ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_filter]
    _ ≤ N * (1 / K) := mul_le_mul_of_nonneg_left (tail_sq K hK1 N) (by positivity)
    _ = N / K := by ring

lemma cnt_bad (K N : ℕ) (hK1 : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    (((Finset.range N).filter (fun n => δ <
      ∑ p ∈ n.primeFactors.filter (fun p => ¬p ≤ K), (1:ℝ)/(p:ℕ))).card : ℝ) ≤ N / (K * δ) := by
  let cnt := fun (S : Set ℕ) (b : ℕ) => ((Finset.range b).filter (· ∈ S)).card
  let hK := fun (K n : ℕ) => ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), 1 / (p : ℝ)
  have hnn : ∀ n, 0 ≤ hK K n := fun n => Finset.sum_nonneg fun p _ => by positivity
  have h1 : (cnt {n | δ < hK K n} N : ℝ) * δ ≤ ∑ n ∈ Finset.range N, hK K n := by
    calc (((Finset.range N).filter (· ∈ {n | δ < hK K n})).card : ℝ) * δ
        = ∑ n ∈ (Finset.range N).filter (· ∈ {n | δ < hK K n}), δ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ (Finset.range N).filter (· ∈ {n | δ < hK K n}), hK K n :=
          Finset.sum_le_sum fun n hn => (Finset.mem_filter.1 hn).2.le
      _ ≤ ∑ n ∈ Finset.range N, hK K n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => hnn n)
  have h2 := sum_hK K N hK1
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK1
  have h3 : (cnt {n | δ < hK K n} N : ℝ) * δ ≤ N / K := h1.trans h2
  rw [le_div_iff₀ hK'] at h3
  rw [le_div_iff₀ (by positivity)]
  calc (cnt {n | δ < hK K n} N : ℝ) * (K * δ) = cnt {n | δ < hK K n} N * δ * K := by ring
    _ ≤ N := h3

/-- The closed-set inequality for empirical measures, with their continuous limiting CDF. -/
def H1 : Prop :=
  let cnt := fun (S : Set ℕ) (b : ℕ) => ((Finset.range b).filter (· ∈ S)).card
  let ratio := fun (n : ℕ) => (n.totient : ℝ) / n
  ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f →
    ContinuousOn f (Icc 0 1) → ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    EqOn f (cdf μ) (Icc 0 1) ∧ ∀ C : Set ℝ, IsClosed C → ∀ a : ℝ,
    (∀ᶠ N : ℕ in atTop, a*N ≤ (cnt (ratio ⁻¹' C) N : ℝ)) → ENNReal.ofReal a ≤ μ C

/-- Almost every integer has an isolated initial segment of its prime factors
at some bounded scale above any prescribed threshold. This is a finite
divisibility-pattern question to which the Chinese remainder theorem applies. -/
def H2 : Prop :=
  let cnt := fun (S : Set ℕ) (b : ℕ) => ((Finset.range b).filter (· ∈ S)).card
  let status := fun (Q : Finset ℕ) (n : ℕ) => Q.filter (· ∣ n)
  let QK := fun (K : ℕ) => (Finset.range (K + 1)).filter Nat.Prime
  let isolated := fun (d n : ℕ) => n ≠ 0 ∧ status (QK (d^4)) n = d.primeFactors
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ᶠ N : ℕ in atTop,
    (1-ε)*N ≤ (cnt {n | ∃ d ∈ Finset.Ioc K D, isolated d n} N : ℝ)

lemma approx {d n : ℕ} (hd : 0 < d)
    (hi : n ≠ 0 ∧ ((Finset.range (d^4+1)).filter Nat.Prime).filter (· ∣ n) = d.primeFactors)
    (hb : (∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ d^4), 1/(p:ℝ)) ≤ 1/(d:ℝ)^2) :
    (n.totient : ℝ)/n ∈ Icc ((d.totient:ℝ)/d - 1/(d:ℝ)^2) ((d.totient:ℝ)/d) := by
  let g := fun (D : Finset ℕ) => ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let ratio := fun (n : ℕ) => (n.totient : ℝ) / n
  obtain ⟨hn,hp⟩ := hi
  have factor : ratio n = g d.primeFactors *
      ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ d^4), (1 - 1/(p:ℝ)) := by
    simp [ratio,g,phi_split hn (d^4),hp, hn]
  have center : ratio d = g d.primeFactors := by
    simp [ratio,phi_eq hd.ne',g,hd.ne']
  have g₀ := g_nonneg d.primeFactors
  have prod_le (S : Finset ℕ) : ∏ p ∈ S, (1 - 1/(p:ℝ)) ≤ 1 :=
    Finset.prod_le_one (fun p _ => one_sub_nonneg' p) (fun p _ => sub_le_self _ (by positivity))
  have g₁ := prod_le d.primeFactors
  change g d.primeFactors ≤ 1 at g₁
  let S := n.primeFactors.filter (fun p => ¬ p ≤ d^4)
  have hlow : 1-1/(d:ℝ)^2 ≤ ∏ p ∈ S, (1-1/(p:ℝ)) :=
    (sub_le_sub_left hb 1).trans (prod_ge S)
  change ratio d - _ ≤ ratio n ∧ ratio n ≤ ratio d
  rw [center,factor]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlow g₀,
      mul_le_mul_of_nonneg_right g₁ (show 0 ≤ 1/(d:ℝ)^2 by positivity)]
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left (prod_le S) g₀

lemma count_window (K D N : ℕ) (hk : 1 ≤ K) :
  let cnt := fun (S : Set ℕ) (b : ℕ) => ((Finset.range b).filter (· ∈ S)).card
  let status := fun (Q : Finset ℕ) (n : ℕ) => Q.filter (· ∣ n)
  let hK := fun (K n : ℕ) => ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), 1 / (p : ℝ)
  let QK := fun (K : ℕ) => (Finset.range (K + 1)).filter Nat.Prime
  let ratio := fun (n : ℕ) => (n.totient : ℝ) / n
  let window := fun (d : ℕ) => Icc (ratio d - 1/(d:ℝ)^2) (ratio d)
  let isolated := fun (d n : ℕ) => n ≠ 0 ∧ status (QK (d^4)) n = d.primeFactors
  (cnt {n | ∃ d ∈ Finset.Ioc K D, isolated d n} N : ℝ) ≤
    cnt (ratio ⁻¹' (⋃ d ∈ Finset.Ioc K D, window d)) N + N/(K:ℝ) := by
  intro cnt status hK QK ratio window isolated
  classical
  let I := Finset.Ioc K D
  let B (d : ℕ) := (Finset.range N).filter (fun n => 1/(d:ℝ)^2 < hK (d^4) n)
  let A := (Finset.range N).filter (fun n => ratio n ∈ ⋃ d ∈ I, window d)
  have incl : (Finset.range N).filter (fun n => ∃ d ∈ I, isolated d n) ⊆ A ∪ I.biUnion B := by
    intro n hn
    obtain ⟨hn, d, hd, hi⟩ := Finset.mem_filter.mp hn
    by_cases hb : 1/(d:ℝ)^2 < hK (d^4) n
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_filter.mpr ⟨hn,hb⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,mem_iUnion.mpr ⟨d,
        mem_iUnion.mpr ⟨hd,approx (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hd).1) hi (le_of_not_gt hb)⟩⟩⟩)
  have card := (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_biUnion_le) _))
  have cast : (cnt {n | ∃ d ∈ I, isolated d n} N : ℝ) ≤
      (A.card:ℝ) + ∑ d ∈ I, ((B d).card:ℝ) := by
    have e : cnt {n | ∃ d ∈ I, isolated d n} N = ((Finset.range N).filter (fun n => ∃ d ∈ I, isolated d n)).card := by
      apply congrArg Finset.card
      ext n
      simp [cnt]
    rw [e]
    exact_mod_cast card
  apply cast.trans
  apply add_le_add_right
  calc
    ∑ d ∈ I, ((B d).card:ℝ) ≤ ∑ d ∈ I, (N:ℝ)*(1/(d:ℝ)^2) := by
      apply Finset.sum_le_sum
      intro d hd
      have dp : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hd).1
      have h := cnt_bad (d^4) N (Nat.one_le_pow _ _ dp) (δ := 1/(d:ℝ)^2) (by positivity)
      change ((B d).card:ℝ) ≤ _ at h
      push_cast at h
      exact h.trans_eq (by field_simp)
    _ = (N:ℝ) * (∑ d ∈ I, 1/(d:ℝ)^2) := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      have he : I = (Finset.range (D+1)).filter (fun d => ¬d ≤ K) := by ext d; simp [I]; omega
      rw [he,div_eq_mul_inv (N:ℝ)]
      simpa only [one_div] using mul_le_mul_of_nonneg_left (tail_sq K hk (D+1)) (Nat.cast_nonneg (α := ℝ) N)

lemma volume_rare :
    let ratio (n : ℕ) := (n.totient:ℝ) / n
    let window (d : ℕ) := Icc (ratio d - 1/(d:ℝ)^2) (ratio d)
    ∀ᵐ x : ℝ, ∀ᶠ d : ℕ in atTop, x ∉ window d := by
  intro ratio window
  apply ae_eventually_notMem
  have meas (d : ℕ) : volume (window d) = ENNReal.ofReal (1/(d:ℝ)^2) := by
    simp [window,Real.volume_Icc]
  change (∑' d, volume (window d)) ≠ ⊤
  simp_rw [meas]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n : ℕ => by positivity)
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))]
  exact ENNReal.ofReal_ne_top

theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_singular_R1.H2 := by
  let cnt := fun (S : Set ℕ) (b : ℕ) => ((Finset.range b).filter (· ∈ S)).card
  let ratio := fun (n : ℕ) => (n.totient : ℝ) / n
  let window := fun (d : ℕ) => Icc (ratio d - 1/(d:ℝ)^2) (ratio d)
  classical
  intro law isolated_often f hf hc
  obtain ⟨μ,hprob,heq,hclosed⟩ := law f hf hc
  letI := hprob
  let U (k : ℕ) := ⋃ d ≥ k, window d
  have full (k : ℕ) : μ (U k) = 1 := by
    apply le_antisymm prob_le_one
    by_contra! h
    have hμ : (μ (U k)).toReal < 1 := by
      exact_mod_cast (ENNReal.toReal_lt_toReal (measure_ne_top μ (U k)) ENNReal.one_ne_top).mpr h
    let ε := (1-(μ (U k)).toReal)/3
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
    let K := max (max k 1) m
    have hK : 1 ≤ K := (le_max_right _ _).trans (le_max_left ..)
    have hk : k ≤ K := (le_max_left ..).trans (le_max_left ..)
    have inv : 1/(K:ℝ) ≤ ε := by
      have a : 1/ε ≤ (K:ℝ) := hm.le.trans (by exact_mod_cast (le_max_right (max k 1) m))
      calc 1/(K:ℝ) ≤ 1/(1/ε) := one_div_le_one_div_of_le (by positivity) a
           _ = ε := by simp
    obtain ⟨D,hD⟩ := isolated_often K ε hε
    let C := ⋃ d ∈ Finset.Ioc K D, window d
    have closed : IsClosed C := isClosed_biUnion_finset fun _ _ => isClosed_Icc
    have lb := hclosed C closed (1-2*ε) (by
      filter_upwards [hD] with N hN
      have bound := count_window K D N hK
      change _ ≤ (cnt (ratio ⁻¹' C) N : ℝ) + _ at bound
      have err : (N:ℝ)/K ≤ ε*N := by
        simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right inv (Nat.cast_nonneg (α := ℝ) N)
      have comb := hN.trans bound
      change (1-2*ε)*N ≤ (cnt (ratio ⁻¹' C) N : ℝ)
      linarith only [comb,err])
    have incl : C ⊆ U k := by
      intro x hx
      obtain ⟨d,hh⟩ := mem_iUnion.mp hx
      obtain ⟨hd,hx⟩ := mem_iUnion.mp hh
      exact mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨hk.trans (Finset.mem_Ioc.mp hd).1.le,hx⟩⟩
    have := ENNReal.toReal_mono (measure_ne_top μ (U k)) (lb.trans (measure_mono incl))
    rw [ENNReal.toReal_ofReal (by dsimp [ε]; linarith [ENNReal.toReal_nonneg (a := μ (U k))])] at this
    dsimp [ε] at this
    linarith
  have lim : ∀ᵐ x ∂μ, ∃ᶠ d : ℕ in atTop, x ∈ window d := by
    have hall : ∀ k, ∀ᵐ x ∂μ, x ∈ U k := by
      intro k
      rw [ae_iff]
      change μ (U k)ᶜ = 0
      have hms : MeasurableSet (U k) := MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun _ => measurableSet_Icc
      rw [measure_compl hms (measure_ne_top μ (U k)),full]
      simp
    filter_upwards [ae_all_iff.mpr hall] with x hx
    apply frequently_atTop.mpr
    intro k
    simpa [U] using hx k
  have sing : μ ⟂ₘ volume := Measure.mutuallySingular_iff_disjoint_ae.mpr
    (disjoint_of_disjoint_of_mem (s := {x | ∃ᶠ d : ℕ in atTop, x ∈ window d})
      disjoint_compl_right lim (by
        filter_upwards [volume_rare] with x hx
        exact fun h => h hx))
  have dh := (cdf μ).ae_hasDerivAt
  rw [measure_cdf] at dh
  filter_upwards [ae_restrict_of_ae dh,ae_restrict_of_ae sing.rnDeriv_ae_eq_zero,
    ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with x hx hz hxI
  rw [hz] at hx
  simpa using (hx.hasDerivWithinAt.congr (fun y hy => heq hy) (heq hxI)).derivWithin
    (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) x hxI)

end OMA.R_Erdos50_erdos_50_singular_R1_H2_R1

-- `H1`, carried verbatim from `proofs/Erdos50.erdos_50_singular.R1.H2.R1.H1.lean`.
namespace PhiEmpirical
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical

private noncomputable def numberBelow (S : Set ℕ) (N : ℕ) := ((Finset.range N).filter (· ∈ S)).card
private noncomputable def value (n : ℕ) : ℝ := n.totient/(n:ℝ)

private lemma density_count (S : Set ℕ) (N : ℕ) : S.partialDensity univ N =
    (numberBelow S N : ℝ)/N := by
  have h : S ∩ Iio N = ↑((Finset.range N).filter (· ∈ S)) := by ext n; simp [and_comm]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  rw [h,Set.ncard_coe_finset,Nat.ncard_Iio]
  rfl

private lemma count_compare {S T : Set ℕ} {K : ℕ} (h : ∀ n ≥ K, n ∈ S → n ∈ T) (N : ℕ) :
    numberBelow S N ≤ numberBelow T N + K := by
  let U := (Finset.range N).filter (· ∈ T)
  have sub : (Finset.range N).filter (· ∈ S) ⊆ U ∪ Finset.range K := by
    intro n hn
    obtain ⟨hN,hs⟩ := Finset.mem_filter.mp hn
    by_cases b : n<K
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr b)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hN,h n (by omega) hs⟩)
  simpa [numberBelow,U] using (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

private lemma density_transfer {S T : Set ℕ} {K : ℕ} {a : ℝ} (h : ∀ n ≥ K, n ∈ S ↔ n ∈ T)
    (lim : S.HasDensity a) : Tendsto (fun N : ℕ => (numberBelow T N : ℝ)/N) atTop (𝓝 a) := by
  have base : Tendsto (fun N : ℕ => (numberBelow S N : ℝ)/N) atTop (𝓝 a) := by
    simpa only [Set.HasDensity,density_count] using lim
  have small : Tendsto (fun N : ℕ => (K:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lo := base.sub small
  have hi := base.add small
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
  · intro N
    have e : (numberBelow S N:ℝ) ≤ numberBelow T N+K := by exact_mod_cast count_compare (fun n b => (h n b).mp) N
    change (numberBelow S N:ℝ)/N - K/N ≤ _
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · intro N
    have e : (numberBelow T N:ℝ) ≤ numberBelow S N+K := by exact_mod_cast count_compare (fun n b => (h n b).mpr) N
    change _ ≤ (numberBelow S N:ℝ)/N + K/N
    rw [←add_div]
    exact div_le_div_of_nonneg_right e (Nat.cast_nonneg _)

private noncomputable def boundedValue (n : ℕ) : Icc (0:ℝ) 1 :=
  ⟨value n,by
    dsimp [value]
    refine ⟨by positivity, ?_⟩
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    · exact (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast Nat.totient_le n)⟩

private noncomputable def indexMeasure (N : ℕ) : ProbabilityMeasure ℕ :=
  ⟨uniformOn (Finset.range (N+1) : Set ℕ),
    isProbabilityMeasure_uniformOn (Finset.range (N+1)).finite_toSet (by simp)⟩

private noncomputable def law (N : ℕ) : ProbabilityMeasure (Icc (0:ℝ) 1) :=
  (indexMeasure N).map (f := boundedValue) (measurable_of_countable _).aemeasurable

private noncomputable def realLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  (law N).map (f := Subtype.val) continuous_subtype_val.measurable.aemeasurable

private lemma law_eval (N : ℕ) {C : Set ℝ} (hC : MeasurableSet C) :
    (realLaw N : Measure ℝ) C = ENNReal.ofReal ((numberBelow (value ⁻¹' C) (N+1):ℝ)/(N+1)) := by
  rw [realLaw,ProbabilityMeasure.map_apply' _ _ hC,law,ProbabilityMeasure.map_apply' _ _
    (continuous_subtype_val.measurable hC)]
  let R := Finset.range (N+1)
  let S := R.filter (· ∈ value ⁻¹' C)
  change uniformOn (R : Set ℕ) (value ⁻¹' C) = _
  rw [← uniformOn_inter_self R.finite_toSet]
  have eq : (R : Set ℕ) ∩ value ⁻¹' C = (S : Set ℕ) := by ext n; simp [S]
  rw [eq,uniformOn_apply_finset,Finset.inter_eq_right.mpr (Finset.filter_subset ..)]
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast]
  simp [R,S,numberBelow,ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]


private lemma claim : OMA.R_Erdos50_erdos_50_singular_R1_H2_R1.H1 := by
  classical
  intro f hf hc
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let L : Filter ℕ := U
  haveI : L.NeBot := U.neBot'
  have hL : L ≤ atTop := Ultrafilter.of_le _
  let ν := (U.map law).lim
  have weak : Tendsto law L (𝓝 ν) := (U.map law).le_nhds_lim
  let μ : ProbabilityMeasure ℝ := ν.map (f := Subtype.val) continuous_subtype_val.measurable.aemeasurable
  have weakR : Tendsto realLaw L (𝓝 μ) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous law ν weak continuous_subtype_val
  refine ⟨(μ : Measure ℝ), inferInstance, ?_, ?_⟩
  · have strict (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        Tendsto (fun n => (realLaw n : Measure ℝ) (Iio t)) L (𝓝 (ENNReal.ofReal (f t))) := by
      have start := hf t ht
      have lim := density_transfer (T := value ⁻¹' Iio t) (K := 1) (by
        intro n hn
        change (n.totient:ℝ) < t*n ↔ (n.totient:ℝ)/n < t
        exact (div_lt_iff₀ (by exact_mod_cast (by omega : 0<n))).symm) start
      have comp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (lim.comp ((tendsto_add_atTop_nat 1).mono_left hL))
      apply comp.congr fun n => ?_
      simpa only [Function.comp_apply,Nat.cast_add,Nat.cast_one] using (law_eval n measurableSet_Iio).symm
    have topval : f 1 = 1 := by
      have h := hf 1 (by simp)
      have left : Tendsto (fun N : ℕ => (numberBelow {n : ℕ | (n.totient:ℝ)<1*n} N:ℝ)/N)
          atTop (𝓝 (f 1)) := by simpa only [Set.HasDensity,density_count] using h
      have right := density_transfer (S := (univ : Set ℕ))
        (T := {n : ℕ | (n.totient:ℝ)<1*n}) (K:=2) (by
          intro n hn
          simp only [mem_univ,mem_setOf_eq,one_mul,true_iff]
          exact_mod_cast Nat.totient_lt n (by omega : 1<n)) Set.HasDensity.univ_nat_hasDensity_one
      exact tendsto_nhds_unique left right
    have leftRay (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
        (μ:Measure ℝ).real (Iio s) ≤ f s := by
      have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto weakR (isOpen_Iio (a:=s))
      rw [(strict s hs).liminf_eq] at h
      simpa only [Measure.real,ENNReal.toReal_ofReal (hf s hs).nonneg] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    intro t ht
    rw [cdf_eq_real]
    apply le_antisymm
    · have h : ENNReal.ofReal (f t) ≤ (μ:Measure ℝ) (Iic t) := calc
        _ = L.limsup (fun n => (realLaw n : Measure ℝ) (Iio t)) := (strict t ht).limsup_eq.symm
        _ ≤ L.limsup (fun n => (realLaw n : Measure ℝ) (Iic t)) :=
          limsup_le_limsup (Eventually.of_forall fun _ => measure_mono Iio_subset_Iic_self)
        _ ≤ _ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto weakR isClosed_Iic
      simpa only [Measure.real,ENNReal.toReal_ofReal (hf t ht).nonneg] using
        ENNReal.toReal_mono (measure_ne_top _ _) h
    · rcases ht.2.eq_or_lt with rfl|ht'
      · rw [topval]
        exact measureReal_le_one
      have ev : Ioc t 1 ∈ 𝓝[>] t := Ioc_mem_nhdsGT ht'
      have incl : 𝓝[>] t ≤ 𝓝[Icc 0 1] t := le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (mem_of_superset ev fun y hy => ⟨ht.1.trans hy.1.le,hy.2⟩))
      apply ge_of_tendsto ((hc t ht).mono_left incl)
      filter_upwards [ev] with y hy
      exact (measureReal_mono (μ := (μ : Measure ℝ)) (Iic_subset_Iio.mpr hy.1)).trans (leftRay y ⟨ht.1.trans hy.1.le,hy.2⟩)
  · intro C hC a bound
    apply le_trans _ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto weakR hC)
    apply le_limsup_of_frequently_le'
    apply Eventually.frequently
    have shifted := (tendsto_add_atTop_nat 1).eventually bound
    apply (shifted.filter_mono hL).mono
    intro n hn
    rw [law_eval n hC.measurableSet]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    simpa only [Nat.cast_add,Nat.cast_one,numberBelow,show value = (fun n : ℕ => (n.totient:ℝ)/n) from rfl] using hn

end PhiEmpirical
theorem subH1 : OMA.R_Erdos50_erdos_50_singular_R1_H2_R1.H1 := PhiEmpirical.claim

-- `H2`, carried verbatim from `proofs/Erdos50.erdos_50_singular.R1.H2.R1.H2.lean`.
namespace OMA.R_Erdos50_erdos_50_singular_R1_H2_R1_H2_R1

open Finset Filter
open scoped Classical

def H1 : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ b : ℕ, 2 ≤ b → ∃ y : ℕ, b ≤ y ∧
    (∏ p ∈ (range (b+1)).filter Nat.Prime, p) ≤ y ∧
    let Q := (Finset.Ioc b (y^20)).filter Nat.Prime
    η ≤ ∑ T ∈ Q.powerset.filter (fun T => T.Nonempty ∧
      (∀ p ∈ T, p ≤ y) ∧ (∏ p ∈ T, p) ≤ y^4),
      (∏ p ∈ T, 1/(p:ℝ)) * ∏ p ∈ Q \ T, (1-1/(p:ℝ))

def H2 : Prop :=
  ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime) → ∀ R : Finset ℕ → Prop,
    let q := ∏ p ∈ Q, p
    (((range q).filter (fun n => R (Q.filter (· ∣ n)))).card : ℝ) / q =
      ∑ T ∈ Q.powerset.filter R, (∏ p ∈ T, 1/(p:ℝ)) * ∏ p ∈ Q \ T, (1-1/(p:ℝ))

lemma crt_upper {m q : ℕ} (hc : m.Coprime q) (A B : Finset ℕ) :
    ((range (m*q)).filter (fun n => n%m ∈ A ∧ n%q ∈ B)).card ≤ A.card * B.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun n : ℕ => (n%m,n%q))
  · intro n hn
    exact mem_product.mpr (mem_filter.mp hn).2
  · intro u hu v hv h
    have eq := (Nat.modEq_and_modEq_iff_modEq_mul hc).1
      ⟨show u ≡ v [MOD m] from congrArg Prod.fst h, show u ≡ v [MOD q] from congrArg Prod.snd h⟩
    exact eq.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hu).1) (mem_range.mp (mem_filter.mp hv).1)

lemma periodic_upper (m N : ℕ) (A : Finset ℕ) :
    ((range N).filter (fun n => n%m ∈ A)).card ≤ (N/m+1)*A.card := by
  calc
    _ ≤ ((range (N/m+1)) ×ˢ A).card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n/m,n%m))
      · intro n hn
        obtain ⟨hn,ha⟩ := mem_filter.mp hn
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hn).le)),ha⟩
      · intro u _ v _ h
        have h₁ : u/m=v/m := congrArg Prod.fst h
        have h₂ : u%m=v%m := congrArg Prod.snd h
        calc
          u = u%m + m*(u/m) := (Nat.mod_add_div ..).symm
          _ = v%m + m*(v/m) := by rw [h₁,h₂]
          _ = v := Nat.mod_add_div ..
    _ = _ := by simp

lemma amplify (P : ℕ → ℕ → Prop) (mono : ∀ D E, D ≤ E → ∀ n, P D n → P E n)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (blocks : ∀ m : ℕ, 0 < m → ∃ q : ℕ, 0 < q ∧ m.Coprime q ∧
      ∃ B ⊆ range q, η*q ≤ (B.card:ℝ) ∧ ∃ D, ∀ n : ℕ, 0 < n → n%q ∈ B → P D n) :
    ∀ ε : ℝ, 0<ε → ∃ D, ∀ᶠ N : ℕ in atTop,
      (1-ε)*N ≤ (((range N).filter (P D)).card:ℝ) := by
  classical
  have iter (j : ℕ) : ∃ m : ℕ, 0 < m ∧ ∃ A : Finset ℕ,
      (A.card:ℝ) ≤ (1-η)^j*m ∧ ∃ D, ∀ n : ℕ, 0 < n → n%m ∉ A → P D n := by
    induction j with
    | zero =>
      refine ⟨1,by decide,{0},by simp,0,?_⟩
      intro n _ h
      exact h (by simp [Nat.mod_one]) |>.elim
    | succ j ih =>
      obtain ⟨m,hm,A,hA,D,hD⟩ := ih
      obtain ⟨q,hq,hc,B,hsub,hB,E,hE⟩ := blocks m hm
      let C := (range (m*q)).filter fun n => n%m ∈ A ∧ n%q ∈ range q \ B
      have hcomp : ((range q \ B).card : ℝ) ≤ (1-η)*q := by
        rw [card_sdiff_of_subset hsub,card_range,Nat.cast_sub (by simpa using card_le_card hsub)]
        linarith
      refine ⟨m*q,Nat.mul_pos hm hq,C,?_,max D E,?_⟩
      · have e : C.card ≤ A.card * (range q \ B).card := crt_upper hc A _
        calc
          (C.card:ℝ) ≤ (A.card:ℝ)*((range q \ B).card:ℝ) := by exact_mod_cast e
          _ ≤ ((1-η)^j*m)*((1-η)*q) := mul_le_mul hA hcomp (by positivity)
            (mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))
          _ = _ := by rw [pow_succ,Nat.cast_mul]; ring
      · intro n hn hnC
        by_cases ha : n%m ∈ A
        · apply mono E _ (le_max_right ..) n
          apply hE n hn
          by_contra hb
          apply hnC
          apply mem_filter.mpr
          refine ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hm hq)),?_⟩
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m q),Nat.mod_mod_of_dvd _ (dvd_mul_left q m)]
          exact ⟨ha,mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),hb⟩⟩
        · exact mono D _ (le_max_left ..) n (hD n hn ha)
  intro ε hε
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (by positivity : 0<ε/2) (by linarith : 1-η<1)
  obtain ⟨m,hm,A,hA,D,hD⟩ := iter j
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt ((2*((A.card:ℝ)+1))/ε)
  refine ⟨D,?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hN' : (N₀:ℝ)≤N := by exact_mod_cast hN
  have err : (A.card:ℝ)+1 ≤ ε/2*N := by
    have e := (div_lt_iff₀ hε).mp hN₀
    nlinarith [mul_le_mul_of_nonneg_right hN' hε.le]
  let F := (range N).filter fun n => n%m ∈ A
  let G := (range N).filter (P D)
  have sub : range N ⊆ insert 0 (F ∪ G) := by
    intro n hn
    by_cases h0 : n=0
    · simp [h0]
    apply mem_insert_of_mem
    by_cases hb : n%m∈A
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,hD n (Nat.pos_of_ne_zero h0) hb⟩)
  have cnt : N ≤ F.card + G.card + 1 := by
    have v := (card_le_card sub).trans (card_insert_le ..)
    simp only [card_range] at v
    have := card_union_le F G
    omega
  have bound : (F.card:ℝ) ≤ ε/2*N + A.card := by
    have e := periodic_upper m N A
    have hdiv : (N/m:ℕ)*m ≤ N := Nat.div_mul_le_self _ _
    have nd : ((N/m:ℕ):ℝ)*m ≤ N := by exact_mod_cast hdiv
    have hA' := hA.trans (mul_le_mul_of_nonneg_right hj.le (Nat.cast_nonneg _))
    calc
      _ ≤ (((N/m:ℕ):ℝ)+1)*A.card := by exact_mod_cast e
      _ = ((N/m:ℕ):ℝ)*A.card + A.card := by ring
      _ ≤ ((N/m:ℕ):ℝ)*(ε/2*m) + A.card := by gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left nd (by positivity : 0≤ε/2)]
  have cnt' : (N:ℝ) ≤ F.card+G.card+1 := by exact_mod_cast cnt
  change _ ≤ (G.card:ℝ)
  linarith

theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_singular_R1_H2_R1.H2 := by
  intro windows crt K
  classical
  let P (D n : ℕ) := ∃ d ∈ Finset.Ioc K D, n ≠ 0 ∧
    (((range (d^4+1)).filter Nat.Prime).filter (· ∣ n)) = d.primeFactors
  obtain ⟨η,hη,hη1,win⟩ := windows
  apply amplify P (fun D E h n ⟨d,hd,hi⟩ =>
    ⟨d, mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1,(mem_Ioc.mp hd).2.trans h⟩,hi⟩) hη hη1
  intro m hm
  let b := max (max K m) 2
  have hbm : m ≤ b := (le_max_right K m).trans (le_max_left ..)
  have hbK : K ≤ b := (le_max_left K m).trans (le_max_left ..)
  obtain ⟨y,hby,hprim,hw⟩ := win b (le_max_right ..)
  let Q := (Finset.Ioc b (y^20)).filter Nat.Prime
  let q := ∏ p ∈ Q, p
  have primes (p) (hp : p∈Q) : Nat.Prime p := (mem_filter.mp hp).2
  have hq : 0<q := prod_pos fun p hp => (primes p hp).pos
  have hc : m.Coprime q := Nat.Coprime.prod_right fun p hp =>
    ((primes p hp).coprime_iff_not_dvd.mpr (fun h =>
      (mem_Ioc.mp (mem_filter.mp hp).1).1.not_ge ((Nat.le_of_dvd hm h).trans hbm))).symm
  let R (T : Finset ℕ) := T.Nonempty ∧ (∀ p ∈ T, p≤y) ∧ (∏ p ∈ T,p)≤y^4
  let B := (range q).filter (fun n => R (Q.filter (· ∣ n)))
  have hcf := crt Q primes R
  dsimp only at hcf
  have hmB : η*q ≤ (B.card:ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hq : (0:ℝ)<q)).mp
    apply hw.trans
    convert! hcf.symm.le using 1
    · apply sum_congr _ (fun _ _ => rfl)
      ext T
      simp only [mem_filter,Q,R]
    · apply congrArg₂ (fun (A : Finset ℕ) (z : ℕ) => (A.card:ℝ)/z) _ rfl
      ext n
      simp only [B,q,mem_filter]
  refine ⟨q,hq,hc,B,filter_subset ..,hmB,y^5,?_⟩
  intro n hn hb
  let T := Q.filter (· ∣ n)
  have eq : Q.filter (· ∣ n%q) = T := by
    apply filter_congr
    intro p hp
    exact Nat.dvd_mod_iff (show p ∣ q from dvd_prod_of_mem id hp)
  obtain ⟨hT,hyT,hprod⟩ : R T := eq ▸ (mem_filter.mp hb).2
  let S := ((range (b+1)).filter Nat.Prime).filter (· ∣ n)
  have hs (p) (hp : p∈S) : Nat.Prime p := (mem_filter.mp (mem_filter.mp hp).1).2
  have ht (p) (hp : p∈T) : Nat.Prime p := primes p (mem_filter.mp hp).1
  have ds : Disjoint S T := by
    apply disjoint_left.mpr
    intro p hp ht'
    have := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
    have := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp ht').1).1).1
    omega
  let d := ∏ p ∈ S ∪ T, p
  have hdp : 0 < d := prod_pos fun p hp => (mem_union.mp hp).elim (fun h => (hs p h).pos) (fun h => (ht p h).pos)
  have hfac : d.primeFactors = S ∪ T := Nat.primeFactors_prod fun p hp => (mem_union.mp hp).elim (hs p) (ht p)
  have small : (∏ p ∈ S,p) ≤ y := by
    apply le_trans _ hprim
    exact Nat.le_of_dvd (prod_pos fun p hp => (mem_filter.mp hp).2.pos)
      (prod_dvd_prod_of_subset _ _ id (filter_subset ..))
  have hdy : d ≤ y^5 := by
    dsimp [d]
    rw [prod_union ds]
    exact (Nat.mul_le_mul small hprod).trans_eq (by ring)
  obtain ⟨p,hp⟩ := hT
  have hpd : p ∣ d := dvd_prod_of_mem _ (mem_union_right S hp)
  have hbp := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  refine ⟨d,mem_Ioc.mpr ⟨hbK.trans_lt (hbp.trans_le (Nat.le_of_dvd hdp hpd)),hdy⟩,hn.ne',?_⟩
  rw [hfac]
  have hd4 : d^4 ≤ y^20 := by simpa [←pow_mul] using Nat.pow_le_pow_left hdy 4
  ext p
  constructor
  · intro hp
    obtain ⟨⟨hp4,prime⟩,divides⟩ := mem_filter.mp hp |>.imp_left mem_filter.mp
    by_cases hb' : p≤b
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),prime⟩,divides⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨by omega,(Nat.le_of_lt_succ (mem_range.mp hp4)).trans hd4⟩,prime⟩,divides⟩)
  · intro hp
    have hdiv : p∣d := dvd_prod_of_mem _ hp
    have hlow : d ≤ d^4 := Nat.le_self_pow (by decide) d
    obtain h | h := mem_union.mp hp
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_dvd hdp hdiv; omega),hs p h⟩,(mem_filter.mp h).2⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_dvd hdp hdiv; omega),ht p h⟩,(mem_filter.mp h).2⟩

end OMA.R_Erdos50_erdos_50_singular_R1_H2_R1_H2_R1


-- Zeta23.FromPNTPlus.EulerMaclaurin
section




open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2


lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp)
    (RCLike.continuous_ofReal.comp_aestronglyMeasurable aestronglyMeasurable_B1) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end

-- Zeta23.FromPNTPlus.Mertens
section




namespace Mertens


open Real Finset Filter Asymptotics
open ArithmeticFunction hiding log

lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa

theorem sum_log_eq {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n =
      x * log x - (x - ⌊x⌋₊ - 1 / 2) * log x - x + 1 + ∫ t in 1..x, (t - ⌊t⌋₊ - 1 / 2) / t := by
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  have : 1 = ⌊(1 : ℝ)⌋₊ := by simp
  nth_rw 1 [this]
  rw [sum_eq_integral_add_integral_deriv (by norm_num) hx (fun _ _ ↦ (by fun_prop (disch := grind)))]
  · simp only [log_one, B1, Nat.floor_one, Nat.cast_one, sub_self, zero_sub,
    RCLike.ofReal_real_eq_id, id_eq, mul_neg, zero_mul, neg_zero, integral_log, mul_zero, sub_zero,
    deriv_log']
    ring_nf
    congr
    ext
    ring
  · simp only [deriv_log', Set.uIcc_of_le hx]
    fun_prop (disch := grind)

theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)


lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_log_factorial (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n = log (Nat.floor x).factorial := by
    rw [←prod_Ico_id_eq_factorial, ←log_prod, prod_natCast]
    · congr
    intro x hx
    simp at hx ⊢; grind


theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem sum_mangoldt_div_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind

theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by positivity)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring


theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]

theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ sum_mangoldt_div_eq_log hx⟩

end Mertens
end

-- Zeta23.Defs
section

open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23


def paperFT (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ u : ℝ, f u * Complex.exp (Complex.I * z * (u : ℂ))


def l (T : ℝ) : ℝ := Real.log (T / (2 * Real.pi))

def ell1 (T : ℝ) : ℝ := l T + 2 * Real.log 2 - 1

def D0 (T : ℝ) : ℝ := Real.sqrt T


def mu (τ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re
    - Real.log Real.pi / (2 * Real.pi)

def PiX (X : ℝ) (τ : ℝ) : ℝ :=
  let s : ℂ := 1 / 2 + Complex.I * τ
  1 / (2 * Real.pi * (1 / 4 + τ ^ 2)) + (1 / Real.pi) * (((X : ℂ) ^ s - 1) / s).re

def PX (X : ℝ) (τ : ℝ) : ℝ :=
  -(1 / Real.pi) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (Λ n) / Real.sqrt n * Real.cos (τ * Real.log n)

def nuX (X : ℝ) (τ : ℝ) : ℝ := mu τ + PiX X τ + PX X τ


def gammaOf (ρ : ℂ) : ℂ := (ρ - 1 / 2) / Complex.I

def reflect (ρ : ℂ) : ℂ := 1 - (starRingEnd ℂ) ρ

structure ZeroConfig where
  /-- the set 𝒵 of distinct zeros -/
  carrier : Set ℂ
  /-- multiplicity m_ρ (value irrelevant off carrier) -/
  mult : ℂ → ℕ
  one_le_mult : ∀ ρ ∈ carrier, 1 ≤ mult ρ
  strip : ∀ ρ ∈ carrier, 0 ≤ ρ.re ∧ ρ.re ≤ 1
  reflect_mem : ∀ ρ ∈ carrier, reflect ρ ∈ carrier
  mult_reflect : ∀ ρ ∈ carrier, mult (reflect ρ) = mult ρ
  /-- local finiteness in the ordinate: finitely many zeros with T₁ < γ ≤ T₂ -/
  finite_window : ∀ T₁ T₂ : ℝ, (carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

namespace ZeroConfig

variable (Z : ZeroConfig)

def window (T₁ T₂ : ℝ) : Set ℂ := Z.carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}

def N (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ Z.window T₁ T₂, Z.mult ρ

def Wsummand (f g : ℝ → ℂ) (ρ : ℂ) : ℂ :=
  (Z.mult ρ : ℂ) * paperFT f (gammaOf ρ) * (starRingEnd ℂ) (paperFT g ((starRingEnd ℂ) (gammaOf ρ)))

def W (f g : ℝ → ℂ) : ℂ := ∑' ρ : Z.carrier, Z.Wsummand f g ρ

end ZeroConfig


structure TaperProfile (ϱ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 3 ϱ
  monotone : Monotone ϱ
  eq_zero : ∀ x ≤ 0, ϱ x = 0
  eq_one : ∀ x ≥ 1, ϱ x = 1

structure Params where
  ϱ : ℝ → ℝ
  lam : ℝ
  w : ℝ

structure Params.Valid (P : Params) : Prop where
  taper : TaperProfile P.ϱ
  lam_pos : 0 < P.lam
  lam_le_one : P.lam ≤ 1
  one_le_w : 1 ≤ P.w

namespace Params

variable (P : Params) (T : ℝ)

def L : ℝ := P.lam * l T

def X : ℝ := Real.exp (P.L T)

def d : ℕ := ⌊P.L T * T / (2 * Real.pi)⌋₊

def phi (u : ℝ) : ℝ := P.ϱ ((P.L T / 2 - |u|) / P.w)

def a : ℝ := (P.L T)⁻¹ * ∫ u : ℝ, (P.phi T u) ^ 2

def b : ℝ := (P.L T)⁻¹ * ∫ u : ℝ, (P.phi T u) ^ 4

def autocorr (v : ℝ → ℝ) (y : ℝ) : ℝ := ∫ u : ℝ, v u * v (u + y)

def g (y : ℝ) : ℝ := autocorr (fun u => (P.phi T u) ^ 2) y

def crho : ℝ :=
  4 * (⨆ x : ℝ, |deriv P.ϱ x|) + 4 * ∫ x : ℝ, |deriv (deriv P.ϱ) x|

def psi (r : ℝ) : ℝ := if r = 0 then P.L T else min (P.L T) (min (2 / |r|) (P.crho / (P.w * r ^ 2)))


end Params


namespace ZeroConfig

def ZIprime (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.window (T - D0 T) (2 * T + D0 T)

def offLine (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ {ρ | ρ.re ≠ 1 / 2}

def p (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.offLine T).ncard / 2

end ZeroConfig

end Zeta23
end
end

-- Zeta23.Hypotheses
section

open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23


def ExplicitFormulaPaper (Z : ZeroConfig) : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ (f g : ℝ → ℂ), ContDiff ℝ 2 f → ContDiff ℝ 2 g →
    tsupport f ⊆ Icc (-(L / 2)) (L / 2) → tsupport g ⊆ Icc (-(L / 2)) (L / 2) →
    Summable (fun ρ : Z.carrier => Z.Wsummand f g ρ) ∧
    Integrable (fun τ : ℝ => paperFT f τ * conj (paperFT g τ) * (nuX (Real.exp L) τ : ℂ)) ∧
    Z.W f g = ∫ τ : ℝ, paperFT f τ * conj (paperFT g τ) * (nuX (Real.exp L) τ : ℂ)


structure RiemannVonMangoldt (Z : ZeroConfig) : Prop where
  main : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(Z.N T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1 T| ≤ C * Real.log T
  local_count : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)


structure ChebyshevMertens : Prop where
  cheb1a : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ≤ C * x
  cheb1b : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n ≤ 3 * Real.sqrt x
  cheb1c : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n) ≤ C * Real.sqrt x / Real.log x
  cheb1d : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 ≤ C * x * Real.log x
  cheb2a : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n - Real.log x ^ 2 / 2| ≤ C * Real.log x
  cheb2b : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n) - Real.log x ^ 3 / 6|
      ≤ C * Real.log x ^ 2


def MVHilbert (C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (freq δ : ι → ℝ) (x z : ι → ℂ),
    Function.Injective freq → (∀ r, 0 < δ r) → (∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) →
    ‖∑ r, ∑ s, if r = s then (0 : ℂ) else x r * conj (z s) / ((freq r - freq s : ℝ) : ℂ)‖
      ≤ C * Real.sqrt (∑ r, ‖x r‖ ^ 2 / δ r) * Real.sqrt (∑ r, ‖z r‖ ^ 2 / δ r)


structure GammaFacts : Prop where
  even : ∀ τ : ℝ, mu (-τ) = mu τ
  smooth : ContDiff ℝ ∞ mu
  monotoneOn : MonotoneOn mu (Ici 0)
  mu_zero_le : ∀ τ : ℝ, mu 0 ≤ mu τ
  neg_one_lt_mu_zero : -1 < mu 0
  stirling : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
    |mu τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2
  deriv_bound : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| → |deriv mu τ| ≤ C / |τ|
  int_mu : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(∫ τ in T..(2 * T), mu τ) - T * ell1 T / (2 * Real.pi)| ≤ C / T
  int_mu_sq : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(∫ τ in T..(2 * T), mu τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ C * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2


structure PaperInputs (Z : ZeroConfig) : Prop where
  /-- H-EF  [prop:EF]/[eq:EF] -/
  EF : ExplicitFormulaPaper Z
  /-- H-RvM [eq:RvM] + local count [prop:tail] -/
  RvM : RiemannVonMangoldt Z
  /-- H-cheb [lem:cheb] -/
  cheb : ChebyshevMertens
  /-- H-MV [lem:MV], ∃ absolute constant -/
  MV : ∃ C : ℝ, 0 < C ∧ MVHilbert C
  /-- H-Γ [eq:mufacts] + Γ-halves of [eq:muints] -/
  Gamma : GammaFacts

end Zeta23
end
end

-- Zeta23.Chebyshev
section

namespace Zeta23
namespace Cheb

open Finset Real Chebyshev
open ArithmeticFunction hiding log
open scoped Nat.Prime




section Cheb1b

open MeasureTheory intervalIntegral

end Cheb1b




section Cheb2

open MeasureTheory

theorem mertensFirst {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x| ≤ Real.log 4 + 4 :=
  Mertens.sum_mangoldt_div_eq_log hx


end Cheb2

end Cheb
end Zeta23
end

-- LeanClassics.MertensSecond
section

open Real Finset Filter Asymptotics MeasureTheory Set
open ArithmeticFunction hiding log

noncomputable section

namespace LeanClassics.MertensSecond

def c (n : ℕ) : ℝ := if n.Prime then Real.log n / n else 0

def e (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n - if n.Prime then Real.log n else 0

def S (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k

lemma e_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, e k = Chebyshev.psi t - Chebyshev.theta t := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, ← Finset.sum_sub_distrib]
  rfl

lemma S_eq (t : ℝ) : S t = ∑ p ∈ Finset.Icc 0 ⌊t⌋₊ with p.Prime, Real.log p / p := by
  rw [S, Finset.sum_filter]; rfl

lemma psi_sub_theta_bound : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t →
    0 ≤ Chebyshev.psi t - Chebyshev.theta t ∧ Chebyshev.psi t - Chebyshev.theta t ≤ C * √t := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C 0, le_max_right _ _, fun t ht => ⟨by linarith [Chebyshev.theta_le_psi t], ?_⟩⟩
  exact (hC t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

lemma lambda_sub_S_bound : ∃ D, ∀ x : ℝ, 2 ≤ x →
    |(∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k / k) - S x| ≤ D := by
  obtain ⟨C, hC0, hC⟩ := psi_sub_theta_bound
  refine ⟨3 * C, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have habel := sum_mul_eq_sub_integral_mul₁ e (f := fun t : ℝ => t⁻¹)
    (by simp [e]) (by simp [e]) x
    (fun t ht => differentiableAt_inv (by linarith [ht.1]))
    (by
      refine ContinuousOn.integrableOn_Icc fun t ht => ?_
      have ht0 : t ≠ 0 := by linarith [ht.1]
      refine ContinuousAt.continuousWithinAt ?_
      have : deriv (fun t : ℝ => t⁻¹) = fun t => -(t ^ 2)⁻¹ := funext fun _ => deriv_inv
      rw [this]
      exact (((continuous_pow 2 : Continuous fun s : ℝ => s ^ 2).continuousAt).inv₀
        (pow_ne_zero 2 ht0)).neg)
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ((k : ℝ)⁻¹) * e k
      = (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k / k) - S x := by
    rw [S, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [e, c]
    split_ifs <;> ring
  rw [hlhs] at habel
  simp only [e_sum] at habel
  rw [habel]
  -- the boundary term
  have hb := hC x hx0.le
  have h1 : |x⁻¹ * (Chebyshev.psi x - Chebyshev.theta x)| ≤ C := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hx0.le) hb.1), inv_mul_le_iff₀ hx0]
    have hs : √x ≤ x := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    nlinarith [hb.2, mul_le_mul_of_nonneg_left hs hC0]
  -- the integral term
  have hint : IntegrableOn (fun t : ℝ => C * t ^ (-(3 : ℝ) / 2)) (Set.Ioc 2 x) := by
    have := (intervalIntegral.intervalIntegrable_rpow (μ := volume) (r := -(3 : ℝ) / 2) (a := 2) (b := x)
      (Or.inr (by rw [Set.uIcc_of_le hx]; intro h; linarith [h.1]))).const_mul C
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp this
  have h2 : ‖∫ t in Set.Ioc 2 x, deriv (fun t : ℝ => t⁻¹) t
      * (Chebyshev.psi t - Chebyshev.theta t)‖ ≤ ∫ t in Set.Ioc 2 x, C * t ^ (-(3 : ℝ) / 2) := by
    refine norm_integral_le_of_norm_le hint ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := by linarith [ht.1]
    have hbt := hC t ht0.le
    rw [deriv_inv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity),
      abs_of_nonneg hbt.1]
    calc (t ^ 2)⁻¹ * (Chebyshev.psi t - Chebyshev.theta t) ≤ (t ^ 2)⁻¹ * (C * √t) :=
          mul_le_mul_of_nonneg_left hbt.2 (by positivity)
      _ = C * t ^ (-(3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, show -(3 : ℝ) / 2 = 1 / 2 - 2 by norm_num,
            Real.rpow_sub ht0, Real.rpow_two]
          field_simp
  have h3 : ∫ t in Set.Ioc 2 x, C * t ^ (-(3 : ℝ) / 2) ≤ 2 * C := by
    rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, by rw [Set.uIcc_of_le hx]; intro h; linarith [h.1]⟩)]
    have hx' : 0 ≤ x ^ (-(3 : ℝ) / 2 + 1) := Real.rpow_nonneg hx0.le _
    have h2' : (2 : ℝ) ^ (-(3 : ℝ) / 2 + 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have e : (x ^ (-(3 : ℝ) / 2 + 1) - 2 ^ (-(3 : ℝ) / 2 + 1)) / (-(3 : ℝ) / 2 + 1)
        = 2 * (2 ^ (-(3 : ℝ) / 2 + 1) - x ^ (-(3 : ℝ) / 2 + 1)) := by ring
    rw [e]
    nlinarith
  rw [Real.norm_eq_abs] at h2
  have := abs_sub (x⁻¹ * (Chebyshev.psi x - Chebyshev.theta x))
    (∫ t in Set.Ioc 2 x, deriv (fun t : ℝ => t⁻¹) t * (Chebyshev.psi t - Chebyshev.theta t))
  linarith

theorem S_sub_log_bound : ∃ K, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x → |S x - Real.log x| ≤ K := by
  obtain ⟨D, hD⟩ := lambda_sub_S_bound
  refine ⟨Real.log 4 + 4 + |D|, by positivity, fun x hx => ?_⟩
  have h1 := Zeta23.Cheb.mertensFirst (x := x) (by linarith)
  have hIcc : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k / k
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / n := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]; simp
  have h2 := hD x hx
  rw [hIcc] at h2
  have := abs_sub_le (S x) (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / n)
    (Real.log x)
  rw [abs_sub_comm] at h2
  linarith [le_abs_self D]


lemma S_measurable : Measurable S := by
  have : S = (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, c k) ∘ (fun t : ℝ => ⌊t⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

lemma hasDerivAt_neg_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t => -(Real.log t)⁻¹) (t⁻¹ / Real.log t ^ 2) t := by
  have hl := (Real.log_pos ht).ne'
  have := ((Real.hasDerivAt_log (by linarith)).inv hl).neg
  exact this.congr_deriv (by ring)

lemma tendsto_neg_inv_log : Tendsto (fun t => -(Real.log t)⁻¹) atTop (nhds 0) := by
  simpa using (tendsto_log_atTop.inv_tendsto_atTop).neg

lemma integrableOn_tail {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun t => t⁻¹ / Real.log t ^ 2) (Ioi x) :=
  integrableOn_Ioi_deriv_of_nonneg ((hasDerivAt_neg_inv_log hx).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_neg_inv_log (hx.trans ht))
    (fun t ht => by have : 0 < t := (by linarith [show x < t from ht]); positivity)
    tendsto_neg_inv_log

lemma integral_tail {x : ℝ} (hx : 1 < x) :
    ∫ t in Ioi x, t⁻¹ / Real.log t ^ 2 = (Real.log x)⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    ((hasDerivAt_neg_inv_log hx).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_neg_inv_log (hx.trans ht))
    (fun t ht => by have : 0 < t := (by linarith [show x < t from ht]); positivity)
    tendsto_neg_inv_log]
  ring

def h (t : ℝ) : ℝ := t⁻¹ * (S t - Real.log t) / Real.log t ^ 2

lemma h_measurable : Measurable h :=
  (measurable_inv.mul (S_measurable.sub Real.measurable_log)).div (Real.measurable_log.pow_const 2)

lemma integrableOn_h {K : ℝ} (hK : ∀ x : ℝ, 2 ≤ x → |S x - Real.log x| ≤ K) {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn h (Ioi x) := by
  refine Integrable.mono' ((integrableOn_tail (by linarith)).const_mul K)
    h_measurable.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht2 : 2 ≤ t := by linarith [show x < t from ht]
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  rw [h, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (inv_pos.mpr (by linarith)),
    abs_of_pos (by positivity : 0 < Real.log t ^ 2), mul_div_assoc', mul_comm K]
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hK t ht2) (by positivity)) (inv_nonneg.mpr (by linarith))

theorem sum_inv_prime_explicit : ∃ B K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x) - B|
      ≤ K / Real.log x := by
  obtain ⟨K, hK0, hK⟩ := S_sub_log_bound
  set I := ∫ t in Ioi 2, h t with hI
  refine ⟨1 - Real.log (Real.log 2) + I, 2 * K, by positivity, fun x hx => ?_⟩
  have hx1 : 1 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  -- Abel summation against 1/log t
  have habel := sum_mul_eq_sub_integral_mul₁ c (f := fun t : ℝ => (Real.log t)⁻¹)
    (by simp [c]) (by simp [c]) x
    (fun z hz => by
      have hz1 : 1 < z := by linarith [hz.1]
      exact ((Real.hasDerivAt_log (by linarith)).inv (Real.log_pos hz1).ne').differentiableAt)
    (by
      refine ContinuousOn.integrableOn_Icc fun z ⟨hz, _⟩ ↦ ContinuousWithinAt.congr ?_
        (fun _ _ ↦ deriv_inv_log_apply) deriv_inv_log_apply
      have : z ≠ 0 := by linarith
      have : Real.log z ^ 2 ≠ 0 := by
        refine pow_ne_zero 2 <| Real.log_ne_zero_of_pos_of_ne_one ?_ ?_ <;> linarith
      exact ContinuousAt.continuousWithinAt <| by fun_prop)
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log k)⁻¹ * c k
      = ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c]
    split_ifs with hk
    · have : Real.log k ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by exact_mod_cast hk.pos)
        (by exact_mod_cast hk.ne_one)
      field_simp
    · simp
  rw [hlhs] at habel
  simp only [deriv_inv_log_apply,
    show ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = S t from fun _ => rfl] at habel
  rw [habel]
  -- split the integral
  have hsplitfun : ∀ t ∈ Ioc (2 : ℝ) x, -t⁻¹ / Real.log t ^ 2 * S t = -(t⁻¹ / Real.log t + h t) := by
    intro t ht
    have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    simp only [h]; field_simp; ring
  have hA : IntegrableOn (fun t : ℝ => t⁻¹ / Real.log t) (Ioc 2 x) := by
    refine (ContinuousOn.integrableOn_Icc fun t ht => ?_).mono_set Ioc_subset_Icc_self
    have : t ≠ 0 := by linarith [ht.1]
    have : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hH2 := integrableOn_h hK (le_refl 2)
  have hHx := integrableOn_h hK hx
  have hJ : ∫ t in Ioc 2 x, -t⁻¹ / Real.log t ^ 2 * S t
      = -((∫ t in Ioc 2 x, t⁻¹ / Real.log t) + ∫ t in Ioc 2 x, h t) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hsplitfun, integral_neg,
      integral_add hA (hH2.mono_set Ioc_subset_Ioi_self)]
  have hLL : ∫ t in Ioc 2 x, t⁻¹ / Real.log t = Real.log (Real.log x) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hx]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (Real.log t))
      (fun t ht => ?_) ?_
    · have ht1 : 1 < t := by
        rw [Set.uIcc_of_le hx] at ht; linarith [ht.1]
      have hl := (Real.log_pos ht1).ne'
      exact ((Real.hasDerivAt_log (by linarith)).log hl).congr_deriv (by field_simp)
    · refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hx] at ht
      have : t ≠ 0 := by linarith [ht.1]
      have : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hU : ∫ t in Ioi 2, h t = (∫ t in Ioc 2 x, h t) + ∫ t in Ioi x, h t := by
    rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hH2.mono_set Ioc_subset_Ioi_self) hHx]
  have hT : |∫ t in Ioi x, h t| ≤ K * (Real.log x)⁻¹ := by
    have hb : ‖∫ t in Ioi x, h t‖ ≤ ∫ t in Ioi x, K * (t⁻¹ / Real.log t ^ 2) := by
      refine norm_integral_le_of_norm_le ((integrableOn_tail hx1).const_mul K) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht2 : 2 ≤ t := by linarith [show x < t from ht]
      have hl : 0 < Real.log t := Real.log_pos (by linarith)
      rw [h, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (inv_pos.mpr (by linarith)),
        abs_of_pos (by positivity : 0 < Real.log t ^ 2), mul_div_assoc]
      calc t⁻¹ * (|S t - Real.log t| / Real.log t ^ 2) ≤ t⁻¹ * (K / Real.log t ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hK t ht2) (by positivity))
              (inv_nonneg.mpr (by linarith))
        _ = K * (t⁻¹ / Real.log t ^ 2) := by ring
    rw [integral_const_mul, integral_tail hx1, Real.norm_eq_abs] at hb
    exact hb
  have hR : |(Real.log x)⁻¹ * (S x - Real.log x)| ≤ K * (Real.log x)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlx), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK x hx) (inv_nonneg.mpr hlx.le)
  have hSx : (Real.log x)⁻¹ * S x = 1 + (Real.log x)⁻¹ * (S x - Real.log x) := by
    field_simp; ring
  rw [hJ, hLL, hSx, div_eq_mul_inv]
  have key : 1 + (Real.log x)⁻¹ * (S x - Real.log x)
      - -((Real.log (Real.log x) - Real.log (Real.log 2)) + ∫ t in Ioc 2 x, h t)
      - Real.log (Real.log x) - (1 - Real.log (Real.log 2) + I)
      = (Real.log x)⁻¹ * (S x - Real.log x) - ∫ t in Ioi x, h t := by
    rw [hI, hU]; ring
  rw [key]
  have := abs_sub ((Real.log x)⁻¹ * (S x - Real.log x)) (∫ t in Ioi x, h t)
  linarith

end LeanClassics.MertensSecond
end
end

-- LeanClassics.MertensThird
section

open Real Finset Filter Asymptotics MeasureTheory Set Topology

noncomputable section

namespace LeanClassics.MertensThird


lemma integral_exp_neg_mul_log :
    ∫ v in Ioi (0 : ℝ), Real.exp (-v) * Real.log v = -Real.eulerMascheroniConstant := by
  have hD := Complex.hasDerivAt_GammaIntegral (s := 1) (by norm_num)
  have hev : Complex.GammaIntegral =ᶠ[𝓝 (1 : ℂ)] Complex.Gamma := by
    have : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [this] with s hs
    exact (Complex.Gamma_eq_integral hs).symm
  have hG := (hD.congr_of_eventuallyEq hev.symm)
  have hR : HasDerivAt Real.Gamma
      ((∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t))).re) 1 := by
    exact hG.real_of_complex
  have hint : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t)))
      = ((∫ t : ℝ in Ioi 0, Real.exp (-t) * Real.log t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [sub_self, Complex.cpow_zero, one_mul]
    push_cast; ring
  rw [hint, Complex.ofReal_re] at hR
  rw [Real.eulerMascheroniConstant_eq_neg_deriv, hR.deriv, neg_neg]

def fγ (v : ℝ) : ℝ := Real.exp (-v) * Real.log v

lemma abs_log_le {v : ℝ} (hv : 0 < v) : |Real.log v| ≤ 2 * v ^ (-(1 : ℝ) / 2) + v := by
  have hw : 0 ≤ v ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hv.le _
  rcases le_or_gt 1 v with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    linarith [Real.log_le_sub_one_of_pos hv]
  · rw [abs_of_neg (Real.log_neg hv h1)]
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hv (-(1 : ℝ) / 2))
    rw [Real.log_rpow hv] at h
    linarith

lemma integrableOn_fγ : IntegrableOn fγ (Ioi 0) := by
  have h1 := (Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)).const_mul 2
  have h2 := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  refine Integrable.mono' (h1.add h2)
    (((Real.measurable_exp.comp measurable_neg).mul Real.measurable_log).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
  have hv0 : 0 < v := hv
  have e1 : v ^ ((1 : ℝ) / 2 - 1) = v ^ (-(1 : ℝ) / 2) := by norm_num
  have e2 : v ^ ((2 : ℝ) - 1) = v := by norm_num
  simp only [Pi.add_apply, e1, e2]
  rw [fγ, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_left (abs_log_le hv0) (Real.exp_pos (-v)).le
  linarith

lemma tendsto_integral_Ioi_fγ :
    Tendsto (fun c => ∫ v in Ioi c, fγ v) (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
  rw [← integral_exp_neg_mul_log]
  have hI : Integrable fγ (volume.restrict (Ioi 0)) := integrableOn_fγ
  have key : (fun c => ∫ v in Ioi 0, (Ioi c).indicator fγ v) =ᶠ[𝓝[>] (0 : ℝ)]
      fun c => ∫ v in Ioi c, fγ v := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (le_of_lt (show (0 : ℝ) < c from hc)))]
  refine Tendsto.congr' key ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun v => ‖fγ v‖)
    (Eventually.of_forall fun c => (hI.indicator measurableSet_Ioi).aestronglyMeasurable)
    (Eventually.of_forall fun c => Eventually.of_forall fun v => norm_indicator_le_norm_self _ _)
    hI.norm ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < v from hv)] with c hc
  exact (Set.indicator_of_mem (show v ∈ Set.Ioi c from hc.2) fγ).symm


def P (t : ℝ) : ℝ := ∑ p ∈ Finset.Icc 0 ⌊t⌋₊ with p.Prime, (1 / p : ℝ)

lemma P_measurable : Measurable P := by
  have : P = (fun n : ℕ => ∑ p ∈ Finset.Icc 0 n with p.Prime, (1 / p : ℝ)) ∘ (fun t : ℝ => ⌊t⌋₊) :=
    rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

lemma P_nonneg (t : ℝ) : 0 ≤ P t := Finset.sum_nonneg fun _ _ => by positivity

section
variable {B K : ℝ} (hK0 : 0 ≤ K)
  (hBK : ∀ x : ℝ, 2 ≤ x → |P x - Real.log (Real.log x) - B| ≤ K / Real.log x)

def r (B : ℝ) (u : ℝ) : ℝ := P (Real.exp u) - B - Real.log u

lemma r_measurable (B : ℝ) : Measurable (r B) :=
  ((P_measurable.comp Real.measurable_exp).sub measurable_const).sub Real.measurable_log

include hBK in
lemma abs_r_le {u : ℝ} (hu : Real.log 2 ≤ u) : |r B u| ≤ K / u := by
  have h2 : 2 ≤ Real.exp u := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp u := Real.exp_le_exp.mpr hu
  have := hBK (Real.exp u) h2
  rw [Real.log_exp] at this
  rw [r, show P (Real.exp u) - B - Real.log u = P (Real.exp u) - Real.log u - B by ring]
  exact this

lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

include hK0 hBK in
lemma eps_identity {ε : ℝ} (hε : 0 < ε) :
    ε * (∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)) + Real.log ε
      = (∫ v in Ioi (ε * Real.log 2), fγ v)
        + Real.log ε * (1 - Real.exp (-(ε * Real.log 2)))
        + ∫ v in Ioi (ε * Real.log 2), Real.exp (-v) * r B (v / ε) := by
  set a := Real.log 2 with ha
  have ha0 : 0 < a := log_two_pos'
  set Q : ℝ → ℝ := fun u => P (Real.exp u) - B with hQ
  -- t = e^u
  have h1 : ∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)
      = ∫ u in Ioi a, Real.exp (-(ε * u)) * Q u := by
    rw [← integral_comp_log_Ioi (fun u => Real.exp (-(ε * u)) * Q u) (by norm_num : (0 : ℝ) < 2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans (by norm_num) ht
    simp only [hQ, smul_eq_mul, Real.exp_log ht0]
    rw [show -(1 + ε) = -1 + -ε by ring, Real.rpow_add ht0, Real.rpow_neg_one,
      Real.rpow_def_of_pos ht0]
    ring_nf
  -- u = v/ε
  have h2 : ∫ u in Ioi a, Real.exp (-(ε * u)) * Q u
      = ε⁻¹ * ∫ v in Ioi (ε * a), Real.exp (-v) * Q (v / ε) := by
    rw [← smul_eq_mul, ← integral_comp_mul_left_Ioi (fun v => Real.exp (-v) * Q (v / ε)) a hε]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [mul_div_cancel_left₀ _ hε.ne']
  -- split
  have hint1 : IntegrableOn fγ (Ioi (ε * a)) :=
    integrableOn_fγ.mono_set (Set.Ioi_subset_Ioi (by positivity))
  have hint2 : IntegrableOn (fun v => Real.log ε * Real.exp (-v)) (Ioi (ε * a)) :=
    (integrableOn_exp_neg_Ioi _).const_mul _
  have hint3 : IntegrableOn (fun v => Real.exp (-v) * r B (v / ε)) (Ioi (ε * a)) := by
    refine Integrable.mono' ((integrableOn_exp_neg_Ioi (ε * a)).const_mul (K / a))
      ((Real.measurable_exp.comp measurable_neg).mul
        ((r_measurable B).comp (measurable_id.div_const ε))).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
    have hv' : a < v / ε := by rw [lt_div_iff₀ hε]; linarith [show ε * a < v from hv]
    have hr := abs_r_le hBK hv'.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right (hr.trans ?_) (Real.exp_pos _).le
    exact div_le_div_of_nonneg_left hK0 ha0 hv'.le
  have h3 : ∫ v in Ioi (ε * a), Real.exp (-v) * Q (v / ε)
      = (∫ v in Ioi (ε * a), fγ v) - (∫ v in Ioi (ε * a), Real.log ε * Real.exp (-v))
        + ∫ v in Ioi (ε * a), Real.exp (-v) * r B (v / ε) := by
    have e : ∫ v in Ioi (ε * a), Real.exp (-v) * Q (v / ε)
        = ∫ v in Ioi (ε * a), ((fγ v - Real.log ε * Real.exp (-v))
          + Real.exp (-v) * r B (v / ε)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      have hv0 : 0 < v := lt_trans (by positivity) hv
      simp only [hQ, r, fγ, Real.log_div hv0.ne' hε.ne']
      ring
    rw [e, integral_add (f := fun v => fγ v - Real.log ε * Real.exp (-v)) (hint1.sub hint2) hint3,
      integral_sub hint1 hint2]
  rw [h1, h2, h3, integral_const_mul, integral_exp_neg_Ioi, ← mul_assoc, mul_inv_cancel₀ hε.ne',
    one_mul]
  ring

include hK0 hBK in
theorem tendsto_eps_integral :
    Tendsto (fun ε => ε * (∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)) + Real.log ε) (𝓝[>] 0)
      (𝓝 (-Real.eulerMascheroniConstant)) := by
  set a := Real.log 2 with ha
  have ha0 : 0 < a := log_two_pos'
  have hid : (fun ε => (∫ v in Ioi (ε * a), fγ v) + Real.log ε * (1 - Real.exp (-(ε * a)))
      + ∫ v in Ioi (ε * a), Real.exp (-v) * r B (v / ε)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => ε * (∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)) + Real.log ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (eps_identity hK0 hBK hε).symm
  refine Tendsto.congr' hid ?_
  rw [show -Real.eulerMascheroniConstant = -Real.eulerMascheroniConstant + 0 + 0 by ring]
  have hc : Tendsto (fun ε : ℝ => ε * a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun ε : ℝ => ε * a) (𝓝 0) (𝓝 (0 * a)) := tendsto_id.mul_const a
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hε ha0
  refine ((tendsto_integral_Ioi_fγ.comp hc).add ?_).add ?_
  · -- log ε (1 − e^{−εa}) → 0
    have hml : Tendsto (fun ε : ℝ => a * |ε * Real.log ε|) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝 0) (𝓝 (0 * Real.log 0)) :=
        Real.continuous_mul_log.tendsto 0
      rw [zero_mul] at h0
      simpa using (h0.abs.const_mul a).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hml
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    have hx : 0 ≤ ε * a := by positivity
    have e1 : 1 - Real.exp (-(ε * a)) ≤ ε * a := by linarith [Real.add_one_le_exp (-(ε * a))]
    have e2 : 0 ≤ 1 - Real.exp (-(ε * a)) := by
      have : Real.exp (-(ε * a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg e2, abs_mul, abs_of_pos hε0]
    calc |Real.log ε| * (1 - Real.exp (-(ε * a))) ≤ |Real.log ε| * (ε * a) :=
          mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
      _ = a * (ε * |Real.log ε|) := by ring
  · -- dominated convergence for the remainder
    have hI : Integrable (fun v => K / a * Real.exp (-v)) (volume.restrict (Ioi 0)) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have key : (fun ε => ∫ v in Ioi 0, (Ioi (ε * a)).indicator
        (fun v => Real.exp (-v) * r B (v / ε)) v) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε => ∫ v in Ioi (ε * a), Real.exp (-v) * r B (v / ε) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      rw [setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by positivity))]
    refine Tendsto.congr' key ?_
    have hD := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (μ := volume.restrict (Ioi (0 : ℝ))) (f := fun _ : ℝ => (0 : ℝ))
      (F := fun ε v => (Ioi (ε * a)).indicator (fun v => Real.exp (-v) * r B (v / ε)) v)
      (fun v => K / a * Real.exp (-v))
      (Eventually.of_forall fun ε => (Measurable.indicator
        ((Real.measurable_exp.comp measurable_neg).mul
          ((r_measurable B).comp (measurable_id.div_const ε))) measurableSet_Ioi).aestronglyMeasurable)
      ?_ hI ?_
    · rwa [integral_zero] at hD
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      refine Eventually.of_forall fun v => ?_
      by_cases hv : v ∈ Ioi (ε * a)
      · rw [Set.indicator_of_mem hv, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          mul_comm]
        have hv' : a < v / ε := by rw [lt_div_iff₀ hε0]; linarith [show ε * a < v from hv]
        refine mul_le_mul_of_nonneg_right ((abs_r_le hBK hv'.le).trans ?_) (Real.exp_pos _).le
        exact div_le_div_of_nonneg_left hK0 ha0 hv'.le
      · rw [Set.indicator_of_notMem hv, norm_zero]; positivity
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
      have hv0 : 0 < v := hv
      have hlim : Tendsto (fun ε : ℝ => K * Real.exp (-v) / v * ε) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => K * Real.exp (-v) / v * ε) (𝓝 0)
            (𝓝 (K * Real.exp (-v) / v * 0)) := tendsto_id.const_mul _
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      by_cases hvm : v ∈ Ioi (ε * a)
      · rw [Set.indicator_of_mem hvm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hv' : a < v / ε := by rw [lt_div_iff₀ hε0]; linarith [show ε * a < v from hvm]
        have hr := abs_r_le hBK hv'.le
        calc Real.exp (-v) * |r B (v / ε)| ≤ Real.exp (-v) * (K / (v / ε)) :=
              mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
          _ = K * Real.exp (-v) / v * ε := by field_simp
      · rw [Set.indicator_of_notMem hvm, norm_zero]; positivity

end


def aσ (σ : ℝ) (n : ℕ) : ℝ := if n.Prime then (n : ℝ) ^ (-σ) else 0

lemma summable_aσ {σ : ℝ} (hσ : 1 < σ) : Summable (aσ σ) := by
  refine (Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).of_nonneg_of_le
    (fun n => by unfold aσ; split_ifs <;> positivity) (fun n => ?_)
  unfold aσ; split_ifs <;> [exact le_rfl; positivity]

section
variable {B K : ℝ} (hK0 : 0 ≤ K)
  (hBK : ∀ x : ℝ, 2 ≤ x → |P x - Real.log (Real.log x) - B| ≤ K / Real.log x)

include hK0 hBK in
lemma P_le_log {t : ℝ} (ht : 2 ≤ t) : P t ≤ Real.log t + (|B| + K / Real.log 2) := by
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have h1 := (abs_le.mp (hBK t ht)).2
  have h2 := Real.log_le_sub_one_of_pos hlt
  have h3 : K / Real.log t ≤ K / Real.log 2 :=
    div_le_div_of_nonneg_left hK0 log_two_pos' (Real.log_le_log (by norm_num) ht)
  linarith [le_abs_self B]

include hK0 hBK in
lemma integrableOn_rpow_mul_P {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t => t ^ (-(1 + ε)) * P t) (Ioi 2) := by
  set C0 := |B| + K / Real.log 2
  have hC0 : 0 ≤ C0 := by have := log_two_pos'; positivity
  have hi1 := (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + ε / 2) < -1)
    (by norm_num : (0 : ℝ) < 2)).const_mul (2 / ε)
  have hi2 := (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + ε) < -1)
    (by norm_num : (0 : ℝ) < 2)).const_mul C0
  refine Integrable.mono' (hi1.add hi2)
    (((measurable_id.pow_const _).mul P_measurable).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht2 : 2 ≤ t := le_of_lt ht
  have ht0 : 0 < t := by linarith
  have hP := P_le_log hK0 hBK ht2
  have hlog := Real.log_le_rpow_div ht0.le (by positivity : 0 < ε / 2)
  have hw : 0 < t ^ (-(1 + ε)) := Real.rpow_pos_of_pos ht0 _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw, abs_of_nonneg (P_nonneg t)]
  have e : t ^ (-(1 + ε)) * (t ^ (ε / 2) / (ε / 2)) = 2 / ε * t ^ (-(1 + ε / 2)) := by
    rw [mul_div_assoc', ← Real.rpow_add ht0]
    field_simp
    ring_nf
  calc t ^ (-(1 + ε)) * P t ≤ t ^ (-(1 + ε)) * (t ^ (ε / 2) / (ε / 2) + C0) :=
        mul_le_mul_of_nonneg_left (by linarith) hw.le
    _ = 2 / ε * t ^ (-(1 + ε / 2)) + C0 * t ^ (-(1 + ε)) := by rw [mul_add, e]; ring

include hK0 hBK in
lemma tsum_aσ_eq {ε : ℝ} (hε : 0 < ε) :
    ∑' n, aσ (1 + ε) n = ε * ∫ t in Ioi 2, t ^ (-(1 + ε)) * P t := by
  set c₁ : ℕ → ℝ := fun n => if n.Prime then 1 / n else 0 with hc₁
  have hPsum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c₁ k = P t := fun t => by
    rw [P, Finset.sum_filter]
  have hderiv : deriv (fun t : ℝ => t ^ (-ε)) = fun t => -ε * t ^ (-ε - 1) := Real.deriv_rpow_const' _
  have habel : ∀ N : ℕ, 2 ≤ N → ∑ k ∈ Finset.Icc 0 N, aσ (1 + ε) k
      = (N : ℝ) ^ (-ε) * P N + ε * ∫ t in (2 : ℝ)..N, t ^ (-(1 + ε)) * P t := by
    intro N hN
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h := sum_mul_eq_sub_integral_mul₁ c₁ (f := fun t : ℝ => t ^ (-ε))
      (by simp [hc₁]) (by simp [hc₁, Nat.not_prime_one]) (N : ℝ)
      (fun t ht => Real.differentiableAt_rpow_const_of_ne _ (by linarith [ht.1]))
      (by
        rw [hderiv]
        refine ContinuousOn.integrableOn_Icc fun t ht => ?_
        exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _
          (Or.inl (by linarith [ht.1])))).continuousWithinAt)
    simp only [hPsum, hderiv] at h
    rw [Nat.floor_natCast] at h
    have hl : ∑ k ∈ Finset.Icc 0 N, (k : ℝ) ^ (-ε) * c₁ k = ∑ k ∈ Finset.Icc 0 N, aσ (1 + ε) k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hc₁, aσ]
      split_ifs with hk
      · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.pos
        rw [show -(1 + ε) = -ε + -1 by ring, Real.rpow_add hk0, Real.rpow_neg_one, one_div]
      · simp
    rw [hl] at h
    rw [h, intervalIntegral.integral_of_le hN', ← integral_const_mul, sub_eq_add_neg, ← integral_neg]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := by linarith [ht.1]
    rw [show -ε - 1 = -(1 + ε) by ring]
    ring
  -- limits along N → ∞
  have hsum := (summable_aσ (by linarith : 1 < 1 + ε)).hasSum.tendsto_sum_nat
  have hL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 0 N, aσ (1 + ε) k) atTop
      (𝓝 (∑' n, aσ (1 + ε) n)) := by
    have := hsum.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun N => ?_
    simp [Function.comp, Nat.range_succ_eq_Icc_zero]
  have hint := integrableOn_rpow_mul_P hK0 hBK hε
  have hI := intervalIntegral_tendsto_integral_Ioi 2 hint tendsto_natCast_atTop_atTop
  have hB0 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-ε) * P N) atTop (𝓝 0) := by
    set C0 := |B| + K / Real.log 2
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ ε) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
    have h2 := tendsto_rpow_neg_atTop hε
    have h3 : Tendsto (fun x : ℝ => Real.log x / x ^ ε + C0 * x ^ (-ε)) atTop (𝓝 0) := by
      simpa using h1.add (h2.const_mul C0)
    refine squeeze_zero' (Eventually.of_forall fun N => mul_nonneg (by positivity) (P_nonneg _))
      ?_ (h3.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hP := P_le_log hK0 hBK hN'
    simp only [Function.comp]
    rw [Real.rpow_neg hN0.le, div_eq_mul_inv, mul_comm (Real.log N)]
    have : 0 ≤ ((N : ℝ) ^ ε)⁻¹ := by positivity
    nlinarith
  have hR : Tendsto (fun N : ℕ => (N : ℝ) ^ (-ε) * P N + ε * ∫ t in (2 : ℝ)..N, t ^ (-(1 + ε)) * P t)
      atTop (𝓝 (0 + ε * ∫ t in Ioi 2, t ^ (-(1 + ε)) * P t)) := hB0.add (hI.const_mul ε)
  rw [zero_add] at hR
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (habel N hN).symm

end


def lt (σ : ℝ) (n : ℕ) : ℝ := if n.Prime then -Real.log (1 - (n : ℝ) ^ (-σ)) else 0

def dd (σ : ℝ) (n : ℕ) : ℝ := if n.Prime then -Real.log (1 - (n : ℝ) ^ (-σ)) - (n : ℝ) ^ (-σ) else 0

lemma rpow_neg_le_inv {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 1 ≤ σ) :
    0 ≤ (n : ℝ) ^ (-σ) ∧ (n : ℝ) ^ (-σ) ≤ 1 / n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨by positivity, ?_⟩
  calc (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
    _ = 1 / n := by rw [Real.rpow_neg_one, one_div]

lemma abs_delta_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    |-Real.log (1 - y) - y| ≤ 2 * y ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := y) (by rw [abs_of_nonneg h0]; linarith) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at h
  rw [abs_of_nonneg h0] at h
  rw [show -Real.log (1 - y) - y = -(y + Real.log (1 - y)) by ring, abs_neg]
  refine h.trans ?_
  rw [show y ^ (1 + 1) = y ^ 2 by ring, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sq_nonneg y) (by linarith : 0 ≤ 1 - 2 * y)]

lemma abs_dd_le {σ : ℝ} (hσ : 1 ≤ σ) (n : ℕ) : ‖dd σ n‖ ≤ 2 / (n : ℝ) ^ 2 := by
  unfold dd
  split_ifs with hp
  · obtain ⟨h0, h1⟩ := rpow_neg_le_inv hp.two_le hσ
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    have h12 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    rw [Real.norm_eq_abs]
    refine (abs_delta_le h0 (h1.trans h12)).trans ?_
    have : ((n : ℝ) ^ (-σ)) ^ 2 ≤ (1 / n) ^ 2 := pow_le_pow_left₀ h0 h1 2
    rw [div_pow, one_pow] at this
    calc 2 * ((n : ℝ) ^ (-σ)) ^ 2 ≤ 2 * (1 / (n : ℝ) ^ 2) := by linarith
      _ = 2 / (n : ℝ) ^ 2 := by ring
  · simp only [norm_zero]; positivity

lemma summable_bound : Summable (fun n : ℕ => 2 / (n : ℝ) ^ 2) := by
  have := (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2
  simpa [div_eq_mul_inv] using this

lemma summable_dd {σ : ℝ} (hσ : 1 ≤ σ) : Summable (dd σ) :=
  Summable.of_norm_bounded summable_bound (abs_dd_le hσ)

lemma lt_eq (σ : ℝ) : lt σ = fun n => aσ σ n + dd σ n := by
  funext n; unfold lt aσ dd; split_ifs <;> ring

lemma zeta_eq_exp {σ : ℝ} (hσ : 1 < σ) :
    riemannZeta σ = ((Real.exp (∑' n, lt σ n) : ℝ) : ℂ) := by
  rw [← riemannZeta_eulerProduct_exp_log (s := σ) (by simpa using hσ), Complex.ofReal_exp,
    Complex.ofReal_tsum]
  congr 1
  have := tsum_subtype {p : ℕ | p.Prime} (fun n : ℕ => -Complex.log (1 - (n : ℂ) ^ (-(σ : ℂ))))
  refine this.trans (tsum_congr fun n => ?_)
  by_cases hp : n.Prime
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    obtain ⟨h0, h1⟩ := rpow_neg_le_inv hp.two_le hσ.le
    have h12 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    rw [Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hp), lt, if_pos hp,
      Complex.ofReal_neg, Complex.ofReal_log (by linarith), Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.ofReal_natCast]
  · rw [Set.indicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hp), lt, if_neg hp,
      Complex.ofReal_zero]

lemma tendsto_one_add : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝 1) := by
  have : Tendsto (fun ε : ℝ => 1 + ε) (𝓝 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_id
  rw [add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma tendsto_L_add_log :
    Tendsto (fun ε => (∑' n, lt (1 + ε) n) + Real.log ε) (𝓝[>] 0) (𝓝 0) := by
  have hg : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 1).comp tendsto_one_add
      rw [Complex.ofReal_one] at this
      exact this
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
  have h1 := (Complex.continuous_re.tendsto _).comp (riemannZeta_residue_one.comp hg)
  simp only [Complex.one_re] at h1
  have h2 := h1.log one_ne_zero
  rw [Real.log_one] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Function.comp]
  rw [zeta_eq_exp (by linarith), show (((1 + ε : ℝ) : ℂ) - 1) = ((ε : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_mul, Complex.ofReal_re, Real.log_mul hε.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

lemma tendsto_tsum_dd :
    Tendsto (fun ε => ∑' n, dd (1 + ε) n) (𝓝[>] 0) (𝓝 (∑' n, dd 1 n)) := by
  refine tendsto_tsum_of_dominated_convergence summable_bound (fun k => ?_) ?_
  · unfold dd
    split_ifs with hp
    · have hk : (k : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      obtain ⟨_, h1⟩ := rpow_neg_le_inv hp.two_le le_rfl
      have hn2 : (2 : ℝ) ≤ k := by exact_mod_cast hp.two_le
      have h12 : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
      have hc : ContinuousAt (fun σ : ℝ => (k : ℝ) ^ (-σ)) 1 :=
        continuousAt_const.rpow continuousAt_neg (Or.inl hk)
      have hc2 : ContinuousAt (fun σ : ℝ => -Real.log (1 - (k : ℝ) ^ (-σ)) - (k : ℝ) ^ (-σ)) 1 :=
        ((continuousAt_const.sub hc).log (by
          intro h; change (1 : ℝ) - (k : ℝ) ^ (-(1 : ℝ)) = 0 at h; linarith)).neg.sub hc
      exact hc2.tendsto.comp tendsto_one_add
    · exact tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact abs_dd_le (by linarith)



section
variable {B K : ℝ} (hK0 : 0 ≤ K)
  (hBK : ∀ x : ℝ, 2 ≤ x → |P x - Real.log (Real.log x) - B| ≤ K / Real.log x)

include hK0 hBK in
lemma tendsto_tsum_aσ_add_log :
    Tendsto (fun ε => (∑' n, aσ (1 + ε) n) + Real.log ε) (𝓝[>] 0)
      (𝓝 (-Real.eulerMascheroniConstant + B)) := by
  have h2 : Tendsto (fun ε : ℝ => B * (2 : ℝ) ^ (-ε)) (𝓝[>] 0) (𝓝 B) := by
    have hc : Continuous (fun ε : ℝ => (2 : ℝ) ^ (-ε)) :=
      continuous_const.rpow continuous_neg (fun _ => Or.inl two_ne_zero)
    have := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul B
    simpa using this
  refine ((tendsto_eps_integral hK0 hBK).add h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [tsum_aσ_eq hK0 hBK hε]
  have hi1 := integrableOn_rpow_mul_P hK0 hBK hε
  have hi2 := (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + ε) < -1)
    (by norm_num : (0 : ℝ) < 2)).const_mul B
  have hsplit : ∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)
      = (∫ t in Ioi 2, t ^ (-(1 + ε)) * P t) - ∫ t in Ioi 2, B * t ^ (-(1 + ε)) := by
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    ring
  rw [hsplit, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by norm_num),
    show -(1 + ε) + 1 = -ε by ring]
  field_simp
  ring

include hK0 hBK in
lemma B_eq : B = Real.eulerMascheroniConstant - ∑' n, dd 1 n := by
  have h := (tendsto_tsum_aσ_add_log hK0 hBK).add tendsto_tsum_dd
  have h' : Tendsto (fun ε => (∑' n, lt (1 + ε) n) + Real.log ε) (𝓝[>] 0)
      (𝓝 (-Real.eulerMascheroniConstant + B + ∑' n, dd 1 n)) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [lt_eq, (summable_aσ (by linarith)).tsum_add (summable_dd (by linarith))]
    ring
  have := tendsto_nhds_unique h' tendsto_L_add_log
  linarith

end

lemma dd_one (n : ℕ) : dd 1 n = if n.Prime then -Real.log (1 - 1 / n) - 1 / n else 0 := by
  unfold dd; rw [Real.rpow_neg_one, one_div]

theorem tendsto_sum_inv_prime_sub_log_log :
    Tendsto (fun x : ℝ => (∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x))
      atTop (𝓝 (Real.eulerMascheroniConstant
        + ∑' n : ℕ, if n.Prime then Real.log (1 - 1 / n) + 1 / n else 0)) := by
  obtain ⟨B, K, hK0, hBK⟩ := MertensSecond.sum_inv_prime_explicit
  have hB := B_eq (B := B) hK0 hBK
  have hD : (∑' n : ℕ, if n.Prime then Real.log (1 - 1 / n) + 1 / n else 0) = -∑' n, dd 1 n := by
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [dd_one]; split_ifs <;> ring
  rw [hD, ← sub_eq_add_neg, ← hB]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hK : Tendsto (fun x : ℝ => K / Real.log x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hK
  filter_upwards [eventually_ge_atTop 2] with x hx
  exact hBK x hx

theorem tendsto_prod_div_log :
    Tendsto (fun x : ℝ => (∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))⁻¹) / Real.log x)
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  obtain ⟨B, K, hK0, hBK⟩ := MertensSecond.sum_inv_prime_explicit
  have hB := B_eq (B := B) hK0 hBK
  have hM := tendsto_sum_inv_prime_sub_log_log
  have hD : (∑' n : ℕ, if n.Prime then Real.log (1 - 1 / n) + 1 / n else 0) = -∑' n, dd 1 n := by
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [dd_one]; split_ifs <;> ring
  rw [hD] at hM
  have hpart : Tendsto (fun x : ℝ => ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n) atTop (𝓝 (∑' n, dd 1 n)) := by
    have h0 := (summable_dd le_rfl).hasSum.tendsto_sum_nat
    have h1 := h0.comp ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ)))
    refine h1.congr fun x => ?_
    simp [Function.comp, Nat.range_succ_eq_Icc_zero]
  have hsum := hM.add hpart
  rw [show Real.eulerMascheroniConstant + -∑' n, dd 1 n + ∑' n, dd 1 n
    = Real.eulerMascheroniConstant by ring] at hsum
  refine ((Real.continuous_exp.tendsto _).comp hsum).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hfac : ∀ p ∈ Finset.filter (fun p => p.Prime) (Finset.Icc 0 ⌊x⌋₊), 0 < (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have : 0 < 1 - 1 / (p : ℝ) := by linarith
    positivity
  have hprod := Finset.prod_pos hfac
  have hlog : Real.log (∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))⁻¹)
      = (∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) + ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n := by
    have hdd : ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n
        = ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (-Real.log (1 - 1 / (p : ℝ)) - 1 / p) := by
      simp only [dd_one]; rw [Finset.sum_filter]
    rw [Real.log_prod fun p hp => (hfac p hp).ne', hdd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_inv]; ring
  simp only [Function.comp]
  rw [show ∀ a b c : ℝ, a - b + c = (a + c) - b from fun a b c => by ring, ← hlog, Real.exp_sub,
    Real.exp_log hprod, Real.exp_log hlx]

end LeanClassics.MertensThird
end
end

namespace Iso50
open Filter Finset Real Topology
open scoped Classical
noncomputable def primesTo (x : ℕ) := (Finset.Icc 0 x).filter Nat.Prime
noncomputable def rho (x : ℕ) : ℝ := ∏ p ∈ primesTo x, (1-1/(p:ℝ))
noncomputable def w (T : Finset ℕ) : ℝ := ∏ p ∈ T, ((p:ℝ)-1)
lemma one_sub_inv_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact this
  linarith

noncomputable def L (T : Finset ℕ) : ℝ := ∑ p ∈ T, Real.log p

noncomputable def Q (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ))

lemma Q_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : 0 < Q P :=
  Finset.prod_pos fun p hp => one_sub_inv_pos (hP p hp)

lemma w_pos {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : 0 < w T :=
  Finset.prod_pos fun p hp => sub_pos.mpr (by exact_mod_cast (hT p hp).one_lt)
lemma w_insert {q : ℕ} {T : Finset ℕ} (hq : q ∉ T) : w (insert q T) = ((q : ℝ) - 1) * w T := by
  rw [w, Finset.prod_insert hq, ← w]

lemma L_insert {q : ℕ} {T : Finset ℕ} (hq : q ∉ T) : L (insert q T) = Real.log q + L T := by
  rw [L, Finset.sum_insert hq, ← L]

lemma inv_Q_insert {q : ℕ} {P : Finset ℕ} (hq : q ∉ P) (hqp : q.Prime) :
    1 / Q (insert q P) = (1 + 1 / ((q : ℝ) - 1)) * (1 / Q P) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hqp.one_lt
  rw [Q, Finset.prod_insert hq, ← Q]
  have : (1 : ℝ) - 1 / q ≠ 0 := (one_sub_inv_pos hqp).ne'
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hqsub : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne'
  by_cases hQ : Q P = 0
  · simp [hQ]
  field_simp [hq0, hqsub, hQ, this]
  ring

lemma sum_inv_w (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ T ∈ P.powerset, 1 / w T = 1 / Q P := by
  induction P using Finset.induction_on with
  | empty => simp [w, Q]
  | insert q P hq ih =>
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hqp := hP q (mem_insert_self q P)
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hqp.one_lt
    rw [Finset.sum_powerset_insert hq, inv_Q_insert hq hqp, ← ih hP', add_mul, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun T hT => ?_
    have hqT : q ∉ T := fun h => hq (Finset.mem_powerset.mp hT h)
    rw [w_insert hqT]
    have := w_pos (fun p hp => hP' p (Finset.mem_powerset.mp hT hp))
    have : (q : ℝ) - 1 ≠ 0 := by linarith
    field_simp

lemma sum_L_div_w (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ T ∈ P.powerset, L T / w T = (1 / Q P) * ∑ p ∈ P, Real.log p / p := by
  induction P using Finset.induction_on with
  | empty => simp [L]
  | insert q P hq ih =>
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hqp := hP q (mem_insert_self q P)
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hqp.one_lt
    have hq0 : (q : ℝ) - 1 ≠ 0 := by linarith
    rw [Finset.sum_powerset_insert hq, inv_Q_insert hq hqp, Finset.sum_insert hq]
    have h2 : ∑ T ∈ P.powerset, L (insert q T) / w (insert q T) =
        (1 / ((q : ℝ) - 1)) * (∑ T ∈ P.powerset, L T / w T) +
          (Real.log q / ((q : ℝ) - 1)) * ∑ T ∈ P.powerset, 1 / w T := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hqT : q ∉ T := fun h => hq (Finset.mem_powerset.mp hT h)
      have := w_pos (fun p hp => hP' p (Finset.mem_powerset.mp hT hp))
      rw [w_insert hqT, L_insert hqT]
      field_simp
      ring
    rw [h2, ih hP', sum_inv_w P hP']
    have hq0' : (q : ℝ) ≠ 0 := by linarith
    field_simp
    ring

lemma sum_bad_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {t : ℝ} (ht : 0 < t) :
    ∑ T ∈ P.powerset.filter (fun T => t < L T), 1 / w T ≤
      (1 / Q P) * (∑ p ∈ P, Real.log p / p) / t := by
  rw [le_div_iff₀ ht, ← sum_L_div_w P hP, Finset.sum_mul]
  calc ∑ T ∈ P.powerset.filter (fun T => t < L T), 1 / w T * t
      ≤ ∑ T ∈ P.powerset.filter (fun T => t < L T), L T / w T := by
        refine Finset.sum_le_sum fun T hT => ?_
        obtain ⟨hT1, hT2⟩ := Finset.mem_filter.mp hT
        have := w_pos (fun p hp => hP p (Finset.mem_powerset.mp hT1 hp))
        rw [div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right hT2.le this.le
    _ ≤ ∑ T ∈ P.powerset, L T / w T := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T hT _ => ?_
        have := w_pos (fun p hp => hP p (Finset.mem_powerset.mp hT hp))
        refine div_nonneg (Finset.sum_nonneg fun p hp => Real.log_natCast_nonneg p) this.le

lemma eventually_inv_rho :
    ∀ᶠ x : ℝ in atTop,
      Real.exp Real.eulerMascheroniConstant / 2 * Real.log x ≤ 1 / rho ⌊x⌋₊ ∧
      1 / rho ⌊x⌋₊ ≤ 2 * Real.exp Real.eulerMascheroniConstant * Real.log x := by
  have hM := LeanClassics.MertensThird.tendsto_prod_div_log
  set E := Real.exp Real.eulerMascheroniConstant
  have hE : 0 < E := Real.exp_pos _
  have h1 := hM.eventually (lt_mem_nhds (show E / 2 < E by linarith))
  have h2 := hM.eventually (gt_mem_nhds (show E < 2 * E by linarith))
  filter_upwards [h1, h2, eventually_gt_atTop (Real.exp 1)] with x hx1 hx2 hxe
  have hlog : 0 < Real.log x := Real.log_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hrho : 1 / rho ⌊x⌋₊ = ∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))⁻¹ := by
    rw [rho, primesTo, Finset.prod_inv_distrib, one_div]
  rw [hrho]
  rw [lt_div_iff₀ hlog] at hx1
  rw [div_lt_iff₀ hlog] at hx2
  constructor <;> linarith

lemma exp_L {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : Real.exp (L T) = ∏ p ∈ T, (p : ℝ) := by
  rw [L, Real.exp_sum]
  exact Finset.prod_congr rfl fun p hp => Real.exp_log (by exact_mod_cast (hT p hp).pos)

lemma rho_pos (b : ℕ) : 0 < rho b := Q_pos fun _ hp => (mem_filter.mp hp).2

lemma factors_strip {b y : ℕ} (hby : b≤y) :
    Q ((Ioc b y).filter Nat.Prime) * rho b = rho y := by
  have h : primesTo b ⊆ primesTo y := by
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hm).2.trans hby⟩,hp⟩
  have eq : (Ioc b y).filter Nat.Prime = primesTo y \ primesTo b := by
    apply Finset.ext
    intro p
    constructor
    · intro h
      obtain ⟨v,hp⟩ := mem_filter.mp h
      obtain ⟨hb,hy⟩ := mem_Ioc.mp v
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hy⟩,hp⟩,
        fun h => hb.not_ge (mem_Icc.mp (mem_filter.mp h).1).2⟩
    · intro h
      obtain ⟨hy,hn⟩ := mem_sdiff.mp h
      obtain ⟨hy,hp⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,(mem_Icc.mp hy).2⟩,hp⟩
      exact lt_of_not_ge (fun hb => hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hb⟩,hp⟩))
  rw [eq,Q,rho,rho,prod_sdiff h]

lemma weight_factor {U T : Finset ℕ} (hu : ∀ p ∈ U, Nat.Prime p) (ht : T ⊆ U) :
    (∏ p ∈ T, 1/(p:ℝ)) * (∏ p ∈ U \ T, (1-1/(p:ℝ))) = Q U * (1/w T) := by
  have e (p : ℕ) (hp : p∈T) : 1/(p:ℝ) = (1-1/p)/((p:ℝ)-1) := by
    have hp' : (1:ℝ)<p := by exact_mod_cast (hu p (ht hp)).one_lt
    field_simp [sub_ne_zero.mpr hp'.ne']
  calc
    _ = (∏ p ∈ T, ((1-1/(p:ℝ))/((p:ℝ)-1))) * (∏ p ∈ U \ T, (1-1/(p:ℝ))) := by
      rw [prod_congr rfl e]
    _ = ((∏ p ∈ U \ T, (1-1/(p:ℝ))) * (∏ p ∈ T, (1-1/(p:ℝ)))) / w T := by
      rw [prod_div_distrib,w]; ring
    _ = _ := by rw [prod_sdiff ht,Q]; ring

lemma mass_small_nonempty (M : Finset ℕ) (hm : ∀ p ∈ M, p.Prime) {y : ℕ}
    (hl : 0 < log y) (hsum : ∑ p ∈ M, log p / p ≤ 2*log y) (he : Q M ≤ 1/4) :
    1/(4*Q M) ≤ ∑ T ∈ (M.powerset.filter (fun T => L T ≤ 4*log y)).erase ∅, 1/w T := by
  classical
  have hq := Q_pos hm
  have hmom := sum_bad_le M hm (by linarith : 0<4*log y)
  have rest : ∑ T ∈ M.powerset.filter (fun T => 4*log y < L T), 1/w T ≤ (1/2)*(1/Q M) := by
    apply hmom.trans
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0≤1/Q M)]
  let G := M.powerset.filter fun T => L T ≤ 4*log y
  have h0 : ∅ ∈ G := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [L,hl.le]⟩
  have eq := sum_erase_add (s := G) (fun T => 1/w T) h0
  have hw0 : w ∅ = 1 := by simp [w]
  rw [hw0,div_one] at eq
  have allw := sum_inv_w M hm
  rw [← sum_filter_add_sum_filter_not M.powerset (fun T => L T ≤ 4*log y)] at allw
  simp only [not_le] at allw
  have h4 : (4:ℝ)≤1/Q M := (le_div_iff₀ hq).mpr (by linarith)
  change _ ≤ ∑ T ∈ G.erase ∅, 1/w T
  change (∑ T ∈ G, 1/w T) + _ = _ at allw
  rw [show 1/(4*Q M) = (1/4)*(1/Q M) by ring]
  linarith

lemma choose_scale (b : ℕ) (hb : 2 ≤ b) (M₀ : ℕ) :
    ∃ y : ℕ, b ≤ y ∧ M₀ ≤ y ∧ 0 < log y ∧
      (∑ p ∈ primesTo y, log p / p) ≤ 2*log y ∧
      Q ((Ioc b y).filter Nat.Prime) ≤ 1/4 ∧
      Q ((Ioc b y).filter Nat.Prime) ≤ 80*Q ((Ioc b (y^20)).filter Nat.Prime) := by
  let E := exp eulerMascheroniConstant
  have he : 0<E := exp_pos _
  have hbρ := rho_pos b
  have natmer : ∀ᶠ n : ℕ in atTop, E/2*log n ≤ 1/rho n ∧ 1/rho n ≤ 2*E*log n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually eventually_inv_rho] with n hn
    simpa [E] using hn
  obtain ⟨Y,hY⟩ := eventually_atTop.mp natmer
  obtain ⟨C,_,hc⟩ := LeanClassics.MertensSecond.S_sub_log_bound
  have lg : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨y,hy,hlog⟩ := ((eventually_ge_atTop (max (max b M₀) Y)).and
    (lg.eventually_ge_atTop (max C ((4/rho b)/(E/2))))).exists
  have hby : b≤y := (le_max_left b M₀).trans ((le_max_left ..).trans hy)
  have hy2 : 2≤y := hb.trans hby
  have hy' : (2:ℝ) ≤ y := by exact_mod_cast hy2
  have ly : 0<log y := log_pos (by linarith)
  have hy20 : y ≤ y^20 := Nat.le_self_pow (by decide) y
  have hmin := hY y ((le_max_right ..).trans hy)
  have hmax := (hY (y^20) (((le_max_right ..).trans hy).trans hy20)).2
  rw [Nat.cast_pow,Real.log_pow] at hmax
  have hsoft := (abs_le.mp (hc (y:ℝ) hy')).2
  rw [LeanClassics.MertensSecond.S_eq,Nat.floor_natCast] at hsoft
  have hsum : (∑ p ∈ primesTo y, log p/p) ≤ 2*log y := by
    dsimp only [primesTo]
    linarith [(le_max_left ..).trans hlog]
  have hbase := (div_le_iff₀ (by positivity : 0<E/2)).mp ((le_max_right ..).trans hlog)
  have rel : 4/rho b ≤ 1/rho y := le_trans (by linarith only [hbase]) hmin.1
  have lo := (div_le_div_iff₀ hbρ (rho_pos y)).mp rel
  rw [← factors_strip hby] at lo
  have small : Q ((Ioc b y).filter Nat.Prime) ≤ 1/4 := by
    apply le_of_mul_le_mul_right (a := rho b) _ hbρ
    linarith only [lo]
  have up : 1/rho (y^20) ≤ 80/rho y := by
    calc
      _ ≤ _ := hmax
      _ = 80*(E/2*log y) := by push_cast; ring
      _ ≤ 80*(1/rho y) := mul_le_mul_of_nonneg_left hmin.1 (by norm_num)
      _ = _ := by ring
  have ratio := (div_le_div_iff₀ (rho_pos (y^20)) (rho_pos y)).mp up
  rw [←factors_strip hby,←factors_strip (hby.trans hy20)] at ratio
  refine ⟨y,hby,(le_max_right b M₀).trans ((le_max_left ..).trans hy),ly,hsum,small,?_⟩
  apply le_of_mul_le_mul_right (a:=rho b) _ hbρ
  linarith only [ratio]

end Iso50

open Iso50 Filter Finset Real
open scoped Classical

theorem OMA.closed_composition_h1 : OMA.R_Erdos50_erdos_50_singular_R1_H2_R1_H2_R1.H1 := by
  classical
  refine ⟨1/320,by norm_num,by norm_num,?_⟩
  intro b hb
  obtain ⟨y,hby,hprod,hl,hlog,hsm,hr⟩ := choose_scale b hb (∏ p ∈ (range (b+1)).filter Nat.Prime,p)
  refine ⟨y,hby,hprod,?_⟩
  let M := (Ioc b y).filter Nat.Prime
  let U := (Ioc b (y^20)).filter Nat.Prime
  have mp (p) (hp:p∈M) : Nat.Prime p := (mem_filter.mp hp).2
  have up (p) (hp:p∈U) : Nat.Prime p := (mem_filter.mp hp).2
  have hmu : M ⊆ U := by
    intro p hp
    obtain ⟨h,prime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans
      (Nat.le_self_pow (by decide : 20 ≠ 0) y)⟩,prime⟩
  have hmy : M ⊆ primesTo y := by
    intro p hp
    obtain ⟨h,prime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ioc.mp h).2⟩,prime⟩
  have hmom : (∑ p ∈ M, log p/p) ≤ 2*log y :=
    (sum_le_sum_of_subset_of_nonneg hmy fun p _ _ => div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)).trans hlog
  let F := (M.powerset.filter (fun T => L T ≤ 4*log y)).erase ∅
  let G := U.powerset.filter fun T => T.Nonempty ∧ (∀ p ∈ T,p≤y) ∧ (∏ p ∈ T,p)≤y^4
  have sub : F ⊆ G := by
    intro T hT
    obtain ⟨hne,hT'⟩ := mem_erase.mp hT
    obtain ⟨hsub,hs⟩ := mem_filter.mp hT'
    have ht := mem_powerset.mp hsub
    have htp : ∀ p ∈ T, Nat.Prime p := fun p h => mp p (ht h)
    have bound := exp_le_exp.mpr hs
    have hy0 : (0:ℝ)<y := by exact_mod_cast (by omega : 0<y)
    rw [exp_L htp,show 4*log (y:ℝ) = (4:ℕ)*log (y:ℝ) by norm_num,exp_nat_mul,exp_log hy0] at bound
    rw [← Nat.cast_prod,←Nat.cast_pow] at bound
    exact mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hmu),nonempty_iff_ne_empty.mpr hne,
      fun p hp => (mem_Ioc.mp (mem_filter.mp (ht hp)).1).2,by exact_mod_cast bound⟩
  have mass : 1/(4*Q M) ≤ ∑ T ∈ F, 1/w T := mass_small_nonempty M mp hl hmom hsm
  have qM := Q_pos mp
  have qU := Q_pos up
  have cmp : (1/320:ℝ) ≤ Q U*(1/(4*Q M)) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    change Q M ≤ 80*Q U at hr
    linarith only [hr]
  have bigger : (∑ T ∈ F, 1/w T) ≤ ∑ T ∈ G, 1/w T :=
    sum_le_sum_of_subset_of_nonneg sub fun T ht _ =>
      one_div_nonneg.mpr (w_pos (fun p hp => up p (mem_powerset.mp (mem_filter.mp ht).1 hp))).le
  calc
    (1/320:ℝ) ≤ Q U * (∑ T ∈ G, 1/w T) := cmp.trans (mul_le_mul_of_nonneg_left (mass.trans bigger) qU.le)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr _ fun T ht => (weight_factor up (mem_powerset.mp (mem_filter.mp ht).1)).symm
      ext T
      simp only [G,U,mem_filter]



open Finset
open scoped BigOperators Function

private lemma cpc (Q T : Finset ℕ) (hQ : ∀ p ∈ Q, Nat.Prime p) (hT : T ⊆ Q) :
    ((range (∏ p ∈ Q, p)).filter (fun n => Q.filter (· ∣ n) = T)).card =
      ∏ p ∈ Q \ T, (p - 1) := by
  classical
  let q := ∏ p : Q, (p : ℕ)
  have hq : q = ∏ p ∈ Q, p := Q.prod_coe_sort id
  have hq₀ : q ≠ 0 := by
    rw [hq]
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (hQ p hp).ne_zero
  letI : NeZero q := ⟨hq₀⟩
  letI (p : Q) : NeZero (p : ℕ) := ⟨(hQ p p.property).ne_zero⟩
  have hc : Pairwise (Nat.Coprime on fun p : Q => (p : ℕ)) :=
    fun p r hpr => (Nat.coprime_primes (hQ p p.property) (hQ r r.property)).2
      (fun h => hpr (Subtype.ext h))
  let crt := ZMod.prodEquivPi (fun p : Q => (p : ℕ)) hc
  let dom := (range q).filter (fun n => Q.filter (· ∣ n) = T)
  let pt (p : Q) (z : ZMod (p : ℕ)) : Prop := z = 0 ↔ (p : ℕ) ∈ T
  let e : (range q : Finset ℕ) ≃ ZMod q :=
    { toFun := fun n => (n.val : ZMod q)
      invFun := fun z => ⟨z.val, mem_range.mpr z.val_lt⟩
      left_inv := fun n => Subtype.ext (ZMod.val_natCast_of_lt (mem_range.mp n.property))
      right_inv := ZMod.natCast_zmod_val }
  let enc : (range q : Finset ℕ) ≃ (∀ p : Q, ZMod (p : ℕ)) :=
    e.trans crt.toEquiv
  have hd (n : (range q : Finset ℕ)) (p : Q) : enc n p = (n.val : ZMod (p : ℕ)) := by
    change crt (n.val : ZMod q) p = _
    exact congrFun (map_natCast crt n.val) p
  have hm (n : (range q : Finset ℕ)) :
      Q.filter (· ∣ n.val) = T ↔ ∀ p : Q, pt p (enc n p) := by
    constructor
    · intro hn p
      change enc n p = 0 ↔ (p : ℕ) ∈ T
      rw [hd, ZMod.natCast_eq_zero_iff, ← hn, mem_filter]
      simp [p.property]
    · intro hn
      ext p
      by_cases hp : p ∈ Q
      · have h := hn ⟨p, hp⟩
        change enc n ⟨p, hp⟩ = 0 ↔ p ∈ T at h
        rw [hd, ZMod.natCast_eq_zero_iff] at h
        simpa [hp] using h
      · simp [hp, show p ∉ T from fun ht => hp (hT ht)]
  let ed : dom ≃ {n : (range q : Finset ℕ) // Q.filter (· ∣ n.val) = T} :=
    { toFun := fun n => ⟨⟨n.val, (mem_filter.mp n.property).1⟩, (mem_filter.mp n.property).2⟩
      invFun := fun n => ⟨n.val.val, mem_filter.mpr ⟨n.val.property, n.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let ep : dom ≃ (∀ p : Q, {z : ZMod (p : ℕ) // pt p z}) :=
    (ed.trans (enc.subtypeEquiv hm)).trans Equiv.subtypePiEquivPi
  have hk (p : Q) :
      Fintype.card {z : ZMod (p : ℕ) // pt p z} =
        if (p : ℕ) ∈ T then 1 else (p : ℕ) - 1 := by
    by_cases hp : (p : ℕ) ∈ T
    · rw [if_pos hp]
      let ez : {z : ZMod (p : ℕ) // pt p z} ≃ {z : ZMod (p : ℕ) // z = 0} :=
        Equiv.subtypeEquivRight (fun z => by simp [pt, hp])
      rw [Fintype.card_congr ez, Fintype.card_subtype_eq]
    · rw [if_neg hp]
      let ez : {z : ZMod (p : ℕ) // pt p z} ≃ {z : ZMod (p : ℕ) // z ≠ 0} :=
        Equiv.subtypeEquivRight (fun z => by simp [pt, hp])
      rw [Fintype.card_congr ez, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
  rw [← hq]
  change dom.card = _
  rw [← Fintype.card_coe, Fintype.card_congr ep, Fintype.card_pi]
  simp_rw [hk]
  rw [Finset.prod_coe_sort Q (fun p : ℕ => if p ∈ T then 1 else p - 1), Finset.prod_ite]
  simp [Finset.sdiff_eq_filter]

theorem OMA.closed_composition_h2 : OMA.R_Erdos50_erdos_50_singular_R1_H2_R1_H2_R1.H2 := by
  classical
  intro Q hQ R
  let q := ∏ p ∈ Q, p
  let sel := (range q).filter (fun n => R (Q.filter (· ∣ n)))
  let pats := Q.powerset.filter R
  change (sel.card : ℝ) / (q : ℝ) = _
  have hms : (sel : Set ℕ).MapsTo (fun n => Q.filter (· ∣ n)) pats := by
    intro n hn
    exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), (mem_filter.mp hn).2⟩
  rw [card_eq_sum_card_fiberwise hms, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro T hT
  have hs := (mem_filter.mp hT).1
  have hR := (mem_filter.mp hT).2
  have hsub := mem_powerset.mp hs
  have hfb : sel.filter (fun n => Q.filter (· ∣ n) = T) =
      (range q).filter (fun n => Q.filter (· ∣ n) = T) := by
    ext n
    simp only [sel, mem_filter]
    constructor
    · rintro ⟨⟨hn, _⟩, he⟩
      exact ⟨hn, he⟩
    · rintro ⟨hn, he⟩
      exact ⟨⟨hn, he.symm ▸ hR⟩, he⟩
  rw [hfb, cpc Q T hQ hsub]
  have hpf (p : ℕ) (hp : p ∈ Q \ T) :
      ((p - 1 : ℕ) : ℝ) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
    have hpprime := hQ p (mem_sdiff.mp hp).1
    have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpprime.ne_zero
    rw [Nat.cast_sub hpprime.one_lt.le, sub_div, div_self hp₀]
    norm_num
  unfold q
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_sdiff hsub (f := fun p : ℕ => (p : ℝ))]
  rw [div_mul_eq_div_div]
  rw [← Finset.prod_div_distrib, div_eq_mul_inv, mul_comm, ← Finset.prod_inv_distrib]
  simp_rw [← one_div]
  congr 1
  exact Finset.prod_congr rfl hpf
theorem subH2 : OMA.R_Erdos50_erdos_50_singular_R1_H2_R1.H2 := by
  exact OMA.R_Erdos50_erdos_50_singular_R1_H2_R1_H2_R1.main OMA.closed_composition_h1 OMA.closed_composition_h2

theorem OMA.solution : OMA.R_Erdos50_erdos_50_singular_R1.H2 := OMA.R_Erdos50_erdos_50_singular_R1_H2_R1.main subH1 subH2
