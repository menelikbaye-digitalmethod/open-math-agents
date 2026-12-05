import OMAStatements.S_mo_272622
import Mathlib.Tactic.NormNum

open OMA.S_mo_272622

private theorem none_ne_some {α : Type*} (a : α) : (none : Option α) ≠ some a :=
  Ne.symm (Option.some_ne_none a)

private theorem weight_pos (s : State) : 0 < weight s := by
  rcases s with _ | ⟨n, b⟩
  · norm_num [weight]
  · unfold weight layerWeight
    positivity

private theorem layerWeight_succ (n : ℕ) : layerWeight (n + 1) = layerWeight n / 2 := by
  unfold layerWeight
  rw [pow_succ]
  ring

private theorem weight_normalized :
    weight base + (∑' n : ℕ, (weight (leaf n) + weight (hub n))) = 1 := by
  have h : (fun n : ℕ => weight (leaf n) + weight (hub n)) =
      fun n : ℕ => (1 / 4 : ℝ) * (1 / 2) ^ n := by
    funext n
    unfold weight leaf hub layerWeight
    ring
  rw [h, tsum_mul_left, hasSum_geometric_two.tsum_eq]
  norm_num [weight, base]

private theorem row_mass_mean (r : List (State × ℝ)) (f : State → ℝ) :
    HasSum (fun t => rowMass r t * f t) (rowMean r f) := by
  induction r with
  | nil => simp [rowMass, rowMean]
  | cons a r ih =>
    have h : HasSum (fun t : State => if t = a.1 then a.2 * f a.1 else 0) (a.2 * f a.1) :=
      hasSum_ite_eq _ _
    have heq : (fun t : State => rowMass (a :: r) t * f t) =
        fun t => (if t = a.1 then a.2 * f a.1 else 0) + rowMass r t * f t := by
      funext t
      by_cases ht : t = a.1
      · simp [rowMass, ht, add_mul]
      · simp [rowMass, ht]
    rw [heq]
    exact h.add ih

private theorem canon_rows (s : State) : HasSum (canon s) 1 := by
  have h := row_mass_mean (row s) (fun _ => (1 : ℝ))
  change HasSum (fun t => canon s t * 1) (canonMean (fun _ => 1) s) at h
  have h1 : canonMean (fun _ => 1) s = 1 := by
    rcases s with _ | ⟨n, b⟩
    · norm_num [canonMean, rowMean, row]
    · cases b <;> norm_num [canonMean, rowMean, row]
  simpa only [mul_one, h1] using h

private theorem canon_nonneg (s t : State) : 0 ≤ canon s t := by
  rcases s with _ | ⟨n, b⟩
  · simp only [canon, row, rowMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    split_ifs <;> norm_num
  · cases b <;>
      simp only [canon, row, rowMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] <;>
      split_ifs <;> norm_num

private theorem canon_hold (s : State) : 0 < canon s s := by
  rcases s with _ | ⟨n, b⟩
  · norm_num [canon, row, rowMass, base, hub, none_ne_some]
  · cases b
    · norm_num [canon, row, rowMass, leaf, hub]
    · cases n <;> norm_num [canon, row, rowMass, leaf, hub, down, base, Option.some_ne_none]

private theorem canon_hubs (n m : ℕ) :
    canon (hub n) (hub m) =
      (if m = n then 3 / 8 else 0) + (if m + 1 = n then 1 / 4 else 0) +
        (if m = n + 1 then 1 / 8 else 0) := by
  cases n with
  | zero => simp [canon, row, rowMass, hub, leaf, down, base]
  | succ n => simp [canon, row, rowMass, hub, leaf, down, add_assoc]

private theorem canon_balance (s t : State) : weight s * canon s t = weight t * canon t s := by
  rcases s with _ | ⟨n, a⟩ <;> rcases t with _ | ⟨m, b⟩
  · rfl
  · cases b
    · norm_num [canon, row, rowMass, leaf, hub, base, Option.some_ne_none, none_ne_some]
    · cases m <;> norm_num [canon, row, rowMass, leaf, hub, base, down, weight, layerWeight, Option.some_ne_none,
        none_ne_some]
  · cases a
    · norm_num [canon, row, rowMass, leaf, hub, base, Option.some_ne_none, none_ne_some]
    · cases n <;> norm_num [canon, row, rowMass, leaf, hub, base, down, weight, layerWeight, Option.some_ne_none,
        none_ne_some]
  · cases a <;> cases b
    · by_cases h : n = m
      · subst m
        rfl
      · simp [canon, row, rowMass, leaf, hub, h, Ne.symm h]
    · by_cases h : n = m
      · subst m
        cases n <;> norm_num [canon, row, rowMass, leaf, hub, base, down, weight, Option.some_ne_none]
      · cases m <;> simp_all [canon, row, rowMass, leaf, hub, down, base, eq_comm]
    · by_cases h : n = m
      · subst m
        cases n <;> norm_num [canon, row, rowMass, leaf, hub, base, down, weight, Option.some_ne_none]
      · cases n <;> simp_all [canon, row, rowMass, leaf, hub, down, base, eq_comm]
    · change weight (hub n) * canon (hub n) (hub m) = weight (hub m) * canon (hub m) (hub n)
      rw [canon_hubs, canon_hubs]
      simp only [weight, hub]
      by_cases h : m = n
      · subst m
        rfl
      · by_cases hNM : m = n + 1
        · subst m
          have ht : n + 1 + 1 ≠ n := by omega
          have hu : n ≠ n + 1 + 1 := by omega
          simp [ht, hu, layerWeight_succ]
          ring
        · by_cases hMN : n = m + 1
          · subst n
            have ht : m + 1 + 1 ≠ m := by omega
            have hu : m ≠ m + 1 + 1 := by omega
            simp [ht, hu, layerWeight_succ]
            ring
          · have hs : m + 1 ≠ n := Ne.symm hMN
            have ht : n + 1 ≠ m := Ne.symm hNM
            simp [h, Ne.symm h, hNM, hMN, hs, ht]

private theorem orient_involutive (V : State → ℝ) : Function.Involutive (orient V) := by
  rintro (_ | ⟨n, b⟩)
  · rfl
  · by_cases h : V (leaf n) ≤ V (hub n) <;> simp [orient, h]

private theorem orient_twice (V : State → ℝ) (s : State) : orient V (orient V s) = s :=
  orient_involutive V s

private noncomputable def orientationEquiv (V : State → ℝ) : State ≃ State where
  toFun := orient V
  invFun := orient V
  left_inv := orient_involutive V
  right_inv := orient_involutive V

private theorem orient_weight (V : State → ℝ) (s : State) : weight (orient V s) = weight s := by
  rcases s with _ | ⟨n, b⟩ <;> rfl

private theorem orient_layer (V : State → ℝ) (s : State) : layer (orient V s) = layer s := by
  rcases s with _ | ⟨n, b⟩ <;> rfl

private theorem orient_base_iff (V : State → ℝ) (s : State) : orient V s = base ↔ s = base := by
  rcases s with _ | ⟨n, b⟩ <;> simp [orient, base]

private theorem orient_order (V : State → ℝ) (n : ℕ) : V (orient V (leaf n)) ≤ V (orient V (hub n)) := by
  by_cases h : V (some (n, false)) ≤ V (some (n, true))
  · simp [orient, leaf, hub, h]
  · simpa only [orient, leaf, hub, if_neg h, Bool.not_false, Bool.not_true] using (le_of_not_ge h)

private theorem kernel_rows (V : State → ℝ) (s : State) : HasSum (kernel V s) 1 := by
  have h := (orientationEquiv V).hasSum_iff.mpr (canon_rows (orient V s))
  exact h

private theorem kernel_balance (V : State → ℝ) (s t : State) :
    weight s * kernel V s t = weight t * kernel V t s := by
  simpa only [orient_weight, kernel] using canon_balance (orient V s) (orient V t)

private theorem invariant_law (V : State → ℝ) (t : State) :
    HasSum (fun s => weight s * kernel V s t) (weight t) := by
  have h := (kernel_rows V t).mul_left (weight t)
  simpa only [← kernel_balance V, mul_one] using h

private theorem expected_value (V f : State → ℝ) (s : State) :
    HasSum (fun t => kernel V s t * f t) (kernelMean V f s) := by
  have h := row_mass_mean (row (orient V s)) (f ∘ orient V)
  have h' := (orientationEquiv V).hasSum_iff.mpr h
  change HasSum (fun t => canon (orient V s) (orient V t) * f (orient V (orient V t)))
    (kernelMean V f s) at h'
  simpa only [orient_twice V, kernel] using h'

private theorem canonW_down (n : ℕ) : canonW (down n) = (3 / 2 : ℝ) ^ n := by
  cases n <;> simp [canonW, down, hub, base]

private theorem canonW_ge_one (s : State) : 1 ≤ canonW s := by
  have h (n : ℕ) : 1 ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  rcases s with _ | ⟨n, b⟩
  · exact le_rfl
  · cases b
    · exact one_le_mul_of_one_le_of_one_le (by norm_num) (h _)
    · exact h _

private theorem canonW_hub_exact (n : ℕ) :
    canonMean canonW (hub n) = (191 / 192) * canonW (hub n) := by
  unfold canonMean
  simp only [hub, row, rowMean, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [canonW_down]
  simp only [leaf, canonW, pow_succ]
  ring

private theorem canonW_leaf_exact (n : ℕ) :
    canonMean canonW (leaf n) = (67 / 68) * canonW (leaf n) := by
  simp only [canonMean, row, rowMean, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    leaf, hub, canonW]
  ring

private theorem canonW_base_exact : canonMean canonW base = 33 / 32 := by
  norm_num [canonMean, row, rowMean, canonW, hub, base]

private theorem canonW_drift (s : State) :
    canonMean canonW s ≤ (191 / 192) * canonW s + if s = base then 7 / 192 else 0 := by
  rcases s with _ | ⟨n, b⟩
  · change canonMean canonW base ≤ (191 / 192) * canonW base + if base = base then 7 / 192 else 0
    rw [canonW_base_exact]
    norm_num [canonW, base]
  · cases b
    · change canonMean canonW (leaf n) ≤ (191 / 192) * canonW (leaf n) +
        if leaf n = base then 7 / 192 else 0
      rw [canonW_leaf_exact]
      simp only [leaf, base, Option.some_ne_none, if_false, add_zero]
      exact mul_le_mul_of_nonneg_right (by norm_num) ((zero_le_one : (0 : ℝ) ≤ 1).trans (canonW_ge_one _))
    · change canonMean canonW (hub n) ≤ (191 / 192) * canonW (hub n) +
        if hub n = base then 7 / 192 else 0
      rw [canonW_hub_exact]
      simp [hub, base]

private theorem witness_drift (V : State → ℝ) (s : State) :
    1 ≤ witnessW V s ∧
      kernelMean V (witnessW V) s ≤ (191 / 192) * witnessW V s + if s = base then 7 / 192 else 0 := by
  have hEq : witnessW V ∘ orient V = canonW := by
    funext t
    simp only [Function.comp_apply, witnessW, orient_twice V]
  refine ⟨canonW_ge_one _, ?_⟩
  simpa only [kernelMean, hEq, witnessW, orient_base_iff V s] using canonW_drift (orient V s)

private theorem leaf_no_drift (V : State → ℝ) (n : ℕ) :
    V (orient V (leaf n)) ≤ kernelMean V V (orient V (leaf n)) := by
  have h := orient_order V n
  unfold kernelMean
  rw [orient_twice]
  simp only [canonMean, leaf, row, rowMean, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, Function.comp_apply]
  change V (orient V (leaf n)) ≤ 3 / 4 * V (orient V (leaf n)) + 1 / 4 * V (orient V (hub n))
  linarith

private theorem row_layer (s : State) (a : State × ℝ) (h : a ∈ row s) :
    layer s ≤ layer a.1 + 1 := by
  rcases s with _ | ⟨n, b⟩
  · exact Nat.zero_le _
  · cases b
    · simp only [row, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [layer, leaf, hub]
    · simp only [row, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · simp [layer, hub]
      · simp [layer, leaf]
      · cases n <;> simp [layer, down, base, hub]
      · simp [layer, hub]

private theorem rowMass_zero_of_not (r : List (State × ℝ)) (t : State)
    (h : ∀ a ∈ r, t ≠ a.1) : rowMass r t = 0 := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    have ha := h a (List.mem_cons_self)
    have hr := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    change (if t = a.1 then a.2 else 0) + rowMass r t = 0
    simp [ha, hr]

private theorem canon_speed (s t : State) (h : canon s t ≠ 0) :
    layer s ≤ layer t + 1 := by
  by_contra! hFar
  apply h
  apply rowMass_zero_of_not
  intro a ha hEq
  have hReach := row_layer s a ha
  rw [← hEq] at hReach
  omega

private theorem kernel_speed (V : State → ℝ) (s t : State) (h : kernel V s t ≠ 0) :
    layer s ≤ layer t + 1 := by
  simpa only [orient_layer] using canon_speed (orient V s) (orient V t) h

private theorem power_zero_of_speed (K : State → State → ℝ)
    (hK : ∀ s t, K s t ≠ 0 → layer s ≤ layer t + 1)
    (k : ℕ) (s t : State) (hFar : layer t + k < layer s) : powered K k s t = 0 := by
  induction k generalizing s with
  | zero =>
    have hne : s ≠ t := by intro heq; subst s; omega
    simp [powered, hne]
  | succ k ih =>
    unfold powered
    have hzero (z : State) : K s z * powered K k z t = 0 := by
      by_cases h : K s z = 0
      · simp [h]
      · have hSpeed := hK s z h
        rw [ih z (by omega), mul_zero]
    simp only [hzero, tsum_zero]

private theorem powered_one (K : State → State → ℝ) (s t : State) : powered K 1 s t = K s t := by
  change (∑' z : State, K s z * (if z = t then 1 else 0)) = K s t
  have h : (fun z : State => K s z * (if z = t then 1 else 0)) =
      fun z : State => if z = t then K s t else 0 := by
    funext z
    by_cases hz : z = t <;> simp [hz]
  rw [h, (hasSum_ite_eq t (K s t)).tsum_eq]

private theorem base_small (V : State → ℝ) : KernelSmall (kernel V) {base} := by
  refine ⟨1, kernel V base, ⟨base, canon_hold base⟩, ?_⟩
  intro s hs z
  have h : s = base := hs
  subst s
  rw [powered_one]

private theorem small_bounded (V : State → ℝ) (C : Set State) (hC : KernelSmall (kernel V) C) :
    ∃ bound : ℕ, ∀ s ∈ C, layer s ≤ bound := by
  obtain ⟨k, mass, ⟨z, hz⟩, h⟩ := hC
  refine ⟨layer z + k, ?_⟩
  intro s hs
  by_contra! hFar
  have hzero := power_zero_of_speed (kernel V) (kernel_speed V) k s z hFar
  have hLower := h s hs z
  rw [hzero] at hLower
  exact (not_lt_of_ge hLower) hz

private theorem no_drift_from_law (V : State → ℝ) (hV : ∀ s, 1 ≤ V s) (rho b : ℝ) (hRho : rho < 1)
    (C : Set State) (hC : KernelSmall (kernel V) C) :
    ¬ ∀ s, kernelMean V V s ≤ rho * V s + C.indicator (fun _ => b) s := by
  intro hD
  obtain ⟨n, hn⟩ := small_bounded V C hC
  let s := orient V (leaf n)
  have hs : layer s = n + 1 := orient_layer V (leaf n)
  have hNotMem : s ∉ C := by
    intro hMem
    have hB := hn s hMem
    omega
  have hAt := hD s
  rw [Set.indicator_of_notMem hNotMem, add_zero] at hAt
  have hUp : V s ≤ kernelMean V V s := leaf_no_drift V n
  have hPos : 0 < V s := zero_lt_one.trans_le (hV s)
  have hStrict := mul_lt_mul_of_pos_right hRho hPos
  exact (not_lt_of_ge (hUp.trans hAt)) (by simpa only [one_mul] using hStrict)

private theorem reach_add (K : State → State → ℝ) (k l : ℕ) (s t u : State)
    (h : Reach K k s t) (h' : Reach K l t u) : Reach K (k + l) s u := by
  induction k generalizing s with
  | zero =>
    have hs : s = t := h
    subst s
    simpa using h'
  | succ k ih =>
    obtain ⟨z, hz, hTail⟩ := h
    rw [Nat.succ_add]
    exact ⟨z, hz, ih z hTail⟩

private theorem backwards_positive (s t : State) (h : 0 < canon s t) :
    0 < canon t s := by
  have hMul := mul_pos (weight_pos s) h
  rw [canon_balance] at hMul
  by_contra! ht
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (weight_pos t).le ht)) hMul

private theorem reverse_path (k : ℕ) (s t : State) (h : Reach canon k s t) :
    Reach canon k t s := by
  induction k generalizing s with
  | zero =>
    change s = t at h
    exact h.symm
  | succ k ih =>
    obtain ⟨z, hz, hTail⟩ := h
    have hStep : Reach canon 1 z s := ⟨s, backwards_positive s z hz, rfl⟩
    exact reach_add canon k 1 t z s (ih z hTail) hStep

private theorem hub_to_base (n : ℕ) : Reach canon (n + 1) (hub n) base := by
  induction n with
  | zero =>
    refine ⟨base, ?_, rfl⟩
    have hneq : (none : State) ≠ some (0, true) := Ne.symm (Option.some_ne_none _)
    have hneq' : (none : State) ≠ some (0, false) := Ne.symm (Option.some_ne_none _)
    have hneq'' : (none : State) ≠ some (1, true) := Ne.symm (Option.some_ne_none _)
    norm_num [canon, row, rowMass, hub, leaf, down, base, hneq, hneq', hneq'']
  | succ n ih =>
    refine ⟨hub n, ?_, ih⟩
    rw [canon_hubs]
    have h : n ≠ n + 1 + 1 := by omega
    norm_num [h]

private theorem base_reachable (s : State) : ∃ k, Reach canon k s base := by
  rcases s with _ | ⟨n, b⟩
  · exact ⟨0, rfl⟩
  · cases b
    · refine ⟨(n + 1) + 1, hub n, ?_, hub_to_base n⟩
      norm_num [canon, row, rowMass, hub, leaf]
    · exact ⟨n + 1, hub_to_base n⟩

private theorem orient_path (V : State → ℝ) (k : ℕ) (s t : State)
    (h : Reach canon k (orient V s) (orient V t)) : Reach (kernel V) k s t := by
  induction k generalizing s with
  | zero =>
    change orient V s = orient V t at h
    exact (orient_involutive V).injective h
  | succ k ih =>
    obtain ⟨z, hz, hTail⟩ := h
    refine ⟨orient V z, ?_, ?_⟩
    · simpa only [kernel, orient_twice V] using hz
    · apply ih
      simpa only [orient_twice V] using hTail

private theorem kernel_irreducible (V : State → ℝ) (s t : State) : ∃ k, Reach (kernel V) k s t := by
  obtain ⟨k, hk⟩ := base_reachable (orient V s)
  obtain ⟨l, hl⟩ := base_reachable (orient V t)
  exact ⟨k + l, orient_path V (k + l) s t
    (reach_add canon k l (orient V s) base (orient V t) hk (reverse_path l _ _ hl))⟩

theorem OMA.solution : type_of% @OMA.S_mo_272622.main := by
  refine ⟨weight_pos, weight_normalized, ?_⟩
  intro V
  exact ⟨fun s t => canon_nonneg (orient V s) (orient V t), kernel_rows V,
    kernel_balance V, invariant_law V, expected_value V, fun s => canon_hold (orient V s),
    kernel_irreducible V, base_small V, witness_drift V, small_bounded V, leaf_no_drift V,
    no_drift_from_law V⟩
