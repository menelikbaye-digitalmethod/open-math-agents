import OMAStatements.S_mo_455774

open scoped Pointwise ENNReal Topology Classical
open Filter ExpGrowth

namespace OMA.S_mo_455774

variable {G : Type*} [Group G] (S : Finset G)

private theorem ball_mono : Monotone (wordBall S) := by
  classical
  intro m n h
  exact Finset.pow_subset_pow_right (Finset.mem_insert_self _ _) h

private theorem ball_succ (n : ℕ) :
    wordBall S (n + 1) = wordBall S n * insert 1 (directions S) := by
  classical
  exact pow_succ _ _

private theorem inv_mem_directions {a : G} (ha : a ∈ directions S) :
    a⁻¹ ∈ directions S := by
  classical
  simp only [directions, Finset.mem_erase, Finset.mem_union, Finset.mem_inv',
    inv_inv, inv_ne_one] at ha ⊢
  exact ⟨ha.1, ha.2.symm⟩

/-- The shell at distance exactly `n + 1`. -/
private noncomputable def shell (n : ℕ) : Finset G := by
  classical
  exact wordBall S (n + 1) \ wordBall S n

private theorem shell_zero : shell S 0 = directions S := by
  classical
  ext x
  simp [shell, wordBall, directions, Finset.mem_sdiff]
  tauto

/-- Every point of a positive-radius shell has a step leading back to the
preceding ball, so it contributes at most `d - 1` points to the next shell. -/
private theorem shell_step (n : ℕ) :
    (shell S (n + 1)).card ≤ (shell S n).card * ((directions S).card - 1) := by
  classical
  let forward (x : G) := ((directions S).image (x * ·)) \ wordBall S (n + 1)
  have cover : shell S (n + 1) ⊆ (shell S n).biUnion forward := by
    intro w hw
    obtain ⟨hwBall, hwOut⟩ := Finset.mem_sdiff.mp hw
    rw [ball_succ] at hwBall
    obtain ⟨x, hx, a, ha, rfl⟩ := Finset.mem_mul.mp hwBall
    have hxOut : x ∉ wordBall S n := by
      intro h
      exact hwOut ((ball_succ S n).symm ▸ Finset.mul_mem_mul h ha)
    have haDir : a ∈ directions S := by
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact False.elim (hwOut (by simpa using hx))
      · exact h
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxOut⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨a, haDir, rfl⟩, hwOut⟩⟩
  apply (Finset.card_le_card cover).trans
  apply Finset.card_biUnion_le_card_mul
  intro x hx
  obtain ⟨hxBall, hxOut⟩ := Finset.mem_sdiff.mp hx
  rw [ball_succ] at hxBall
  obtain ⟨y, hy, a, ha, rfl⟩ := Finset.mem_mul.mp hxBall
  have haDir : a ∈ directions S := by
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact False.elim (hxOut (by simpa using hy))
    · exact h
  let neighbors := (directions S).image (y * a * ·)
  have hyNeighbors : y ∈ neighbors :=
    Finset.mem_image.mpr ⟨a⁻¹, inv_mem_directions S haDir, by simp⟩
  have hyBall : y ∈ wordBall S (n + 1) := ball_mono S (Nat.le_succ n) hy
  have hsub : forward (y * a) ⊆ neighbors.erase y := by
    intro w hw
    obtain ⟨hmem, hout⟩ := Finset.mem_sdiff.mp hw
    exact Finset.mem_erase.mpr ⟨fun heq ↦ hout (heq ▸ hyBall), hmem⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_erase_of_mem hyNeighbors]
  exact Nat.sub_le_sub_right Finset.card_image_le 1

private theorem ball_count_bound (n : ℕ) :
    (wordBall S n).card ≤
      (1 + n * (directions S).card) * (max 1 ((directions S).card - 1)) ^ n := by
  classical
  let d := (directions S).card
  let b := max 1 (d - 1)
  have hb : 1 ≤ b := le_max_left _ _
  have hs (i : ℕ) : (shell S i).card ≤ d * b ^ i := by
    induction i with
    | zero => simp [shell_zero, d]
    | succ i ih =>
      calc
        _ ≤ (shell S i).card * (d - 1) := shell_step S i
        _ ≤ (d * b ^ i) * b := Nat.mul_le_mul ih (le_max_right _ _)
        _ = d * b ^ (i + 1) := by rw [pow_succ, Nat.mul_assoc]
  change (wordBall S n).card ≤ (1 + n * d) * b ^ n
  induction n with
  | zero => simp [wordBall]
  | succ n ih =>
    calc
      _ = (shell S n).card + (wordBall S n).card :=
        (Finset.card_sdiff_add_card_eq_card (ball_mono S (Nat.le_succ n))).symm
      _ ≤ d * b ^ n + (1 + n * d) * b ^ n := Nat.add_le_add (hs n) ih
      _ = (1 + (n + 1) * d) * b ^ n := by ring
      _ ≤ (1 + (n + 1) * d) * b ^ (n + 1) := by
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (Nat.le_succ n))

/-- A linear prefactor has logarithmic exponential rate zero. -/
private theorem linear_rate : expGrowthSup (fun n : ℕ ↦ (n : ℝ≥0∞)) = 0 := by
  have h : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' : Tendsto (fun n : ℕ ↦ ((Real.log n / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 0) := by
    simpa only [EReal.coe_zero] using EReal.tendsto_coe.mpr h
  apply Tendsto.limsup_eq
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [EReal.coe_div, ENNReal.log_pos_real (by exact_mod_cast hn.ne') (by simp)]
  simp

private theorem branching_rate :
    logRate (fun n ↦ (wordBall S n).card) ≤
      ENNReal.log (max 1 ((directions S).card - 1) : ℕ) := by
  let d := (directions S).card
  let b := max 1 (d - 1)
  let u := fun n : ℕ ↦ (n : ℝ≥0∞)
  let v := fun n : ℕ ↦ (b : ℝ≥0∞) ^ n
  have hu : expGrowthSup u = 0 := linear_rate
  have hv : expGrowthSup v = ENNReal.log (b : ℝ≥0∞) := expGrowthSup_pow
  calc
    _ ≤ expGrowthSup (u * v) := by
      apply expGrowthSup_le_of_eventually_le (b := ((d + 1 : ℕ) : ℝ≥0∞)) (by simp)
      filter_upwards [eventually_ge_atTop 1] with n hn
      change ((wordBall S n).card : ℝ≥0∞) ≤ (↑(d + 1 : ℕ) : ℝ≥0∞) * (n * (b : ℝ≥0∞) ^ n)
      exact_mod_cast calc
        (wordBall S n).card ≤ (1 + n * d) * b ^ n := ball_count_bound S n
        _ ≤ (n + n * d) * b ^ n := Nat.mul_le_mul_right _ (Nat.add_le_add_right hn _)
        _ = (d + 1) * (n * b ^ n) := by ring
    _ ≤ expGrowthSup u + expGrowthSup v :=
      expGrowthSup_mul_le (.inl (hu ▸ EReal.zero_ne_bot)) (.inl (hu ▸ EReal.zero_ne_top))
    _ = _ := by rw [hu, hv, zero_add]

private theorem block_rate (k : ℕ) (hk : 0 < k) :
    logRate (fun n ↦ (wordBall S n).card) ≤
      ENNReal.log ((wordBall S k).card : ℝ≥0∞) / (k : EReal) := by
  classical
  let u := fun n : ℕ ↦ ((wordBall S n).card : ℝ≥0∞)
  have hu : Monotone u := fun _ _ h ↦ by
    dsimp only [u]
    exact_mod_cast Finset.card_le_card (ball_mono S h)
  apply (EReal.le_div_iff_mul_le (by exact_mod_cast hk) (EReal.natCast_ne_top k)).mpr
  change expGrowthSup u * k ≤ _
  rw [mul_comm, ← hu.expGrowthSup_comp_mul hk.ne', ← expGrowthSup_pow]
  apply expGrowthSup_monotone
  intro n
  change ((wordBall S (k * n)).card : ℝ≥0∞) ≤ ((wordBall S k).card : ℝ≥0∞) ^ n
  have heq : wordBall S (k * n) = (wordBall S k) ^ n := pow_mul _ _ _
  rw [heq]
  exact_mod_cast Finset.card_pow_le

end OMA.S_mo_455774

open OMA.S_mo_455774 in
theorem OMA.solution : type_of% @OMA.S_mo_455774.main := by
  classical
  intro G _ S
  refine ⟨expGrowthSup_monotone (fun n ↦ ?_), branching_rate S, block_rate S⟩
  exact_mod_cast (Finset.card_image_le (s := wordBall S n) (f := ConjClasses.mk))
