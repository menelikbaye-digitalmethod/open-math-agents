import OMAReductions.R_Erdos238_erdos_238_R1

/-!
# Prime counts in logarithm-squared windows

The first hypothesis is a dyadic prime-number estimate on the interior of the
range. Each of its primes contributes a full window of starts. The second
hypothesis bounds the average number of pairs of primes at distinct offsets.
Interchanging two finite sums identifies this correlation with the second
factorial moment. A finite lower-tail estimate then gives the parent step.
-/
-- Credit: @KagariLinghuasdo

open Finset Filter
namespace OMA.R_Erdos238_erdos_238_R1_H1_R1

/-- The interior prime number theorem in the required normalization. -/
def H1 : Prop := ∀ A > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
  let N := ⌊x⌋₊
  let T := ⌊A * (Real.log x)^2⌋₊
  (1 - η) * (A * Real.log x) * (Ico (N / 2) (N - T)).card ≤
    ((T + 1 : ℕ) : ℝ) * ((Ico (N / 2 + T) (N - T)).filter Nat.Prime).card

/-- Sharp upper estimate for the sum of the distinct-offset prime correlations.
The offsets are ordered, so the leading constant is one. -/
def H2 : Prop := ∀ A > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
  let N := ⌊x⌋₊
  let T := ⌊A * (Real.log x)^2⌋₊
  ((∑ ab ∈ (range (T + 1)).offDiag,
    ((Ico (N / 2) (N - T)).filter fun u => (u + ab.1).Prime ∧ (u + ab.2).Prime).card : ℕ) : ℝ) <
      (1 + η) * (A * Real.log x)^2 * (Ico (N / 2) (N - T)).card

lemma swap_counts {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [DecidableRel P] :
    ∑ i ∈ s, (t.filter (P i)).card = ∑ j ∈ t, (s.filter fun i => P i j).card := by
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

lemma hits_card (u T : ℕ) :
    ((range (T + 1)).filter (fun a => (u + a).Prime)).card =
      ((Icc u (u + T)).filter Nat.Prime).card := by
  apply card_bij (fun a _ => u + a)
  · intro a ha
    obtain ⟨ha, hp⟩ := mem_filter.mp ha
    change a ∈ range (T + 1) at ha
    have := mem_range.mp ha
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hp⟩
  · intro a _ b _ hab
    omega
  · intro p hp
    obtain ⟨hp, hpr⟩ := mem_filter.mp hp
    have ⟨hl, hr⟩ := mem_Icc.mp hp
    have he : u + (p - u) = p := by omega
    refine ⟨p-u, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, he⟩
    simpa only [he] using hpr

lemma interior_first (N T : ℕ) :
    (T + 1) * ((Ico (N / 2 + T) (N - T)).filter Nat.Prime).card ≤
      ∑ u ∈ Ico (N / 2) (N - T), ((range (T + 1)).filter (fun a => (u + a).Prime)).card := by
  rw [swap_counts]
  calc
    _ = ∑ _a ∈ range (T + 1), ((Ico (N / 2 + T) (N - T)).filter Nat.Prime).card := by simp
    _ ≤ _ := by
      refine sum_le_sum fun a ha => ?_
      apply card_le_card_of_injOn (fun p => p - a)
      · intro p hp
        obtain ⟨hp, hpr⟩ := mem_filter.mp hp
        have ⟨hl, hr⟩ := mem_Ico.mp hp
        have ht := mem_range.mp ha
        have he : p - a + a = p := by omega
        change p - a ∈ (Ico (N / 2) (N - T)).filter _
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, he.symm ▸ hpr⟩
      · intro p hp q hq he
        have hp' := (mem_Ico.mp (mem_filter.mp hp).1).1
        have hq' := (mem_Ico.mp (mem_filter.mp hq).1).1
        have ht := mem_range.mp ha
        dsimp at he
        omega

lemma pair_identity (N T : ℕ) :
    ((∑ ab ∈ (range (T + 1)).offDiag,
    ((Ico (N / 2) (N - T)).filter fun u => (u + ab.1).Prime ∧ (u + ab.2).Prime).card : ℕ) : ℝ) = ∑ u ∈ Ico (N / 2) (N - T),
      ((((range (T + 1)).filter (fun a => (u + a).Prime)).card : ℝ)^2 - ((range (T + 1)).filter (fun a => (u + a).Prime)).card) := by
  rw [swap_counts]
  push_cast
  refine sum_congr rfl fun u _ => ?_
  have he : ((range (T + 1)).offDiag.filter fun ab => (u + ab.1).Prime ∧ (u + ab.2).Prime)
      = ((range (T + 1)).filter (fun a => (u + a).Prime)).offDiag := by
    ext ⟨a,b⟩
    simp [and_assoc, and_left_comm, and_comm]
  rw [he, offDiag_card, Nat.cast_sub, Nat.cast_mul, sq]
  exact Nat.le_mul_self _

/-- A finite lower-tail bound using the first and second factorial moments.
Centering at μ + 1/2 cancels the linear term contributed by the factorial moment. -/
lemma lower_tail {ι : Type*} (U B : Finset ι) (f : ι → ℝ) {μ b η : ℝ}
    (hB : B ⊆ U) (hbad : ∀ i ∈ B, f i ≤ b) (hb : b ≤ μ)
    (hμ : 1 ≤ μ) (hη : 2 ≤ η * μ)
    (hfirst : (1 - η) * μ * U.card ≤ ∑ i ∈ U, f i)
    (hsecond : ∑ i ∈ U, ((f i)^2 - f i) < (1 + η) * μ^2 * U.card) :
    (B.card : ℝ) * (μ - b)^2 < 4 * η * μ^2 * U.card := by
  let z := μ + 1/2
  have hμ0 : 0 ≤ μ := by linarith
  have hrem : μ + 1/4 ≤ η * μ^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hη hμ0]
  have hid : ∑ i ∈ U, (f i - z)^2 =
      (∑ i ∈ U, ((f i)^2 - f i)) - 2*μ*(∑ i ∈ U, f i) + U.card*z^2 := by
    rw [mul_sum, ← sum_sub_distrib]
    have hconst : (U.card : ℝ)*z^2 = ∑ _i ∈ U, z^2 := by simp
    rw [hconst, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    dsimp [z]
    ring
  calc
    (B.card : ℝ) * (μ-b)^2 = ∑ _i ∈ B, (μ-b)^2 := by simp
    _ ≤ ∑ i ∈ B, (f i - z)^2 := by
      refine sum_le_sum fun i hi => ?_
      have h1 : 0 ≤ μ - b := sub_nonneg.mpr hb
      have h2 : μ - b ≤ z - f i := by dsimp [z]; linarith [hbad i hi]
      nlinarith [pow_le_pow_left₀ h1 h2 2]
    _ ≤ ∑ i ∈ U, (f i - z)^2 :=
      sum_le_sum_of_subset_of_nonneg hB fun i _ _ => sq_nonneg _
    _ < _ := by
      rw [hid]
      have hm := mul_le_mul_of_nonneg_left hfirst (by linarith : 0 ≤ 2*μ)
      have hr := mul_le_mul_of_nonneg_right hrem (Nat.cast_nonneg U.card : (0:ℝ) ≤ U.card)
      dsimp [z]
      nlinarith

theorem main : H1 → H2 → OMA.R_Erdos238_erdos_238_R1.H1 := by
  intro h1 h2 A hA c hc hca δ hδ
  let η := δ * (A-c)^2 / (4*A^2)
  have hη : 0 < η := by dsimp [η]; have := sub_pos.mpr hca; positivity
  have hg : Tendsto (fun x : ℝ => A * Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hA
  filter_upwards [h1 A hA η hη, h2 A hA η hη,
    hg.eventually_ge_atTop 1, hg.eventually_ge_atTop (2/η),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hfirst hsecond hlarge herr hlog
  let N := ⌊x⌋₊
  let T := ⌊A * (Real.log x)^2⌋₊
  let U := Ico (N / 2) (N - T)
  let B := U.filter (fun u =>
    ((Icc u (u+T)).filter Nat.Prime).card ≤ ⌊c * Real.log x⌋₊)
  let μ := A * Real.log x
  let b := c * Real.log x
  let f (u : ℕ) : ℝ := ((range (T + 1)).filter (fun a => (u + a).Prime)).card
  have hb : b < μ := mul_lt_mul_of_pos_right hca hlog
  have hcut : ∀ u ∈ B, f u ≤ b := by
    intro u hu
    dsimp [f]
    rw [hits_card]
    exact (Nat.cast_le.mpr (mem_filter.mp hu).2).trans (Nat.floor_le (mul_nonneg hc.le hlog.le))
  have hmass : (1-η)*μ*(U.card : ℝ) ≤ ∑ u ∈ U, f u := by
    have h := interior_first N T
    change (1-η)*μ*(U.card : ℝ) ≤ ((T+1 : ℕ) : ℝ) * ((Ico (N / 2 + T) (N - T)).filter Nat.Prime).card at hfirst
    exact hfirst.trans (by dsimp [f]; exact_mod_cast h)
  change ((∑ ab ∈ (range (T + 1)).offDiag,
    ((Ico (N / 2) (N - T)).filter fun u => (u + ab.1).Prime ∧ (u + ab.2).Prime).card : ℕ) : ℝ) < (1+η)*μ^2*U.card at hsecond
  rw [pair_identity] at hsecond
  have htail := lower_tail U B f
    (filter_subset _ _) hcut hb.le hlarge
    (by simpa only [mul_comm] using (div_le_iff₀ hη).mp herr) hmass hsecond
  have he : 4*η*μ^2 = δ*(μ-b)^2 := by
    dsimp [η, μ, b]
    field_simp [ne_of_gt hA]
  rw [he] at htail
  change (B.card : ℝ) < δ * U.card
  have hscaled : (B.card : ℝ) * (μ-b)^2 < (δ * U.card) * (μ-b)^2 := by
    simpa only [mul_right_comm δ] using htail
  exact lt_of_mul_lt_mul_right hscaled (sq_nonneg _)

end OMA.R_Erdos238_erdos_238_R1_H1_R1