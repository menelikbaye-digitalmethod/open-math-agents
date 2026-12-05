import OMAStatements.S_mo_253576

open Filter OMA.S_mo_253576

open Classical in
private lemma N_eq_sum_s (n k a : ℕ) :
    N n k a = ∑ s : Fin n → Fin a,
      (Finset.univ.filter (fun t : Fin k → Fin a => IsSubstring t s)).card := by
  unfold N
  simp only [Finset.card_filter, Fintype.sum_prod_type]

open Classical in
private lemma N_eq_sum_t (n k a : ℕ) :
    N n k a = ∑ t : Fin k → Fin a,
      (Finset.univ.filter (fun s : Fin n → Fin a => IsSubstring t s)).card := by
  rw [N_eq_sum_s]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

open Classical in
private lemma part1_k1 (n a : ℕ) (_ha : 1 ≤ a) :
    N n 1 a = a * (a ^ n - (a - 1) ^ n) := by
  rw [N_eq_sum_t]
  have hcard_t : ∀ t : Fin 1 → Fin a,
      (Finset.univ.filter (fun s : Fin n → Fin a => IsSubstring t s)).card =
        a ^ n - (a - 1) ^ n := by
    intro t
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Fin a))) (p := fun s => IsSubstring t s)
    have huniv : (Finset.univ : Finset (Fin n → Fin a)).card = a ^ n := by simp
    have hnot : (Finset.univ.filter (fun s : Fin n → Fin a => ¬ IsSubstring t s)).card =
        (a - 1) ^ n := by
      have hset : Finset.univ.filter (fun s : Fin n → Fin a => ¬ IsSubstring t s) =
          Finset.univ.filter (fun s : Fin n → Fin a => ∀ j : Fin n, s j ≠ t 0) := by
        ext s
        rw [Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro ⟨_, hs⟩
          refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
          apply hs
          refine ⟨j.1, by omega, fun i => ?_⟩
          fin_cases i
          exact hj.symm
        · rintro ⟨_, hs⟩
          refine ⟨Finset.mem_univ _, ?_⟩
          rintro ⟨j, hj, hmatch⟩
          exact hs ⟨j, by omega⟩ (hmatch 0).symm
      rw [hset]
      let e : {s : Fin n → Fin a // ∀ j : Fin n, s j ≠ t 0} ≃ (Fin n → {x : Fin a // x ≠ t 0}) :=
        { toFun := fun s j => ⟨s.1 j, s.2 j⟩
          invFun := fun f => ⟨fun j => (f j).1, fun j => (f j).2⟩
          left_inv := fun s => rfl
          right_inv := fun f => rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
      congr 1
      rw [Fintype.card_subtype_compl]
      simp
    omega
  simp_rw [hcard_t, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    pow_one, smul_eq_mul]

open Classical in
private lemma part2_kn (n a : ℕ) (_hn : 1 ≤ n) (_ha : 1 ≤ a) :
    N n n a = a ^ n := by
  rw [N_eq_sum_s]
  have hcard_s : ∀ s : Fin n → Fin a,
      (Finset.univ.filter (fun t : Fin n → Fin a => IsSubstring t s)).card = 1 := by
    intro s
    have hset : Finset.univ.filter (fun t : Fin n → Fin a => IsSubstring t s) = {s} := by
      ext t
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, ⟨j, hj, hmatch⟩⟩
        funext i
        have hj0 : j = 0 := by omega
        subst hj0
        simpa using hmatch i
      · rintro rfl
        exact ⟨Finset.mem_univ _, ⟨0, by omega, fun i => by simp⟩⟩
    rw [hset, Finset.card_singleton]
  simp_rw [hcard_s, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul, mul_one]

open Classical in
private lemma part3_upper (n k a : ℕ) (_hk : 1 ≤ k) (hkn : k ≤ n) :
    N n k a ≤ a ^ n * min (a ^ k) (n - k + 1) := by
  have h1 : N n k a ≤ a ^ n * a ^ k := by
    unfold N
    calc (Finset.univ.filter (fun p : (Fin n → Fin a) × (Fin k → Fin a) => IsSubstring p.2 p.1)).card
      _ ≤ (Finset.univ : Finset ((Fin n → Fin a) × (Fin k → Fin a))).card :=
        Finset.card_filter_le _ _
      _ = a ^ n * a ^ k := by simp
  have h2 : N n k a ≤ a ^ n * (n - k + 1) := by
    rw [N_eq_sum_s]
    have hs : ∀ s : Fin n → Fin a,
        (Finset.univ.filter (fun t : Fin k → Fin a => IsSubstring t s)).card ≤ n - k + 1 := by
      intro s
      let f : Fin (n - k + 1) → (Fin k → Fin a) := fun j i =>
        s ⟨j.1 + i.1, by omega⟩
      have hsub : Finset.univ.filter (fun t : Fin k → Fin a => IsSubstring t s) ⊆
          Finset.univ.image f := by
        intro t ht
        rw [Finset.mem_filter] at ht
        rcases ht with ⟨_, ⟨j, hj, hmatch⟩⟩
        rw [Finset.mem_image]
        refine ⟨⟨j, by omega⟩, Finset.mem_univ _, ?_⟩
        funext i
        exact (hmatch i).symm
      calc (Finset.univ.filter (fun t : Fin k → Fin a => IsSubstring t s)).card
        _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (n - k + 1))).card := Finset.card_image_le
        _ = n - k + 1 := by simp
    calc ∑ s : Fin n → Fin a, (Finset.univ.filter (fun t => IsSubstring t s)).card
      _ ≤ ∑ _s : Fin n → Fin a, (n - k + 1) := Finset.sum_le_sum fun s _ => hs s
      _ = a ^ n * (n - k + 1) := by simp
  rcases le_total (a ^ k) (n - k + 1) with hm | hm
  · rwa [min_eq_left hm]
  · rwa [min_eq_right hm]

open Classical in
private lemma part4_lower (n k a : ℕ) (hk : 1 ≤ k) (_hkn : k ≤ n) (_ha : 1 ≤ a) :
    a ^ (n + k) - a ^ (k + n % k) * (a ^ k - 1) ^ (n / k) ≤ N n k a := by
  rw [N_eq_sum_t]
  let q := n / k
  let r := n % k
  have hdiv : q * k + r = n := by
    simpa [q, r, Nat.mul_comm] using Nat.div_add_mod n k
  have hcard_t : ∀ t : Fin k → Fin a,
      a ^ n - a ^ r * (a ^ k - 1) ^ q ≤
        (Finset.univ.filter (fun s : Fin n → Fin a => IsSubstring t s)).card := by
    intro t
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Fin a))) (p := fun s => IsSubstring t s)
    have huniv : (Finset.univ : Finset (Fin n → Fin a)).card = a ^ n := by simp
    have hnot : (Finset.univ.filter (fun s : Fin n → Fin a => ¬ IsSubstring t s)).card ≤
        a ^ r * (a ^ k - 1) ^ q := by
      let φ : {s : Fin n → Fin a // ¬ IsSubstring t s} →
          (Fin r → Fin a) × (Fin q → {u : Fin k → Fin a // u ≠ t}) := fun s =>
        (fun m => s.1 ⟨q * k + m.1, by omega⟩,
         fun b => ⟨fun i => s.1 ⟨b.1 * k + i.1, by
             have hb : b.1 * k + k ≤ q * k := by nlinarith [b.2]
             omega⟩, by
           intro hEq
           apply s.2
           have hb : b.1 * k + k ≤ q * k := by nlinarith [b.2]
           refine ⟨b.1 * k, by omega, fun i => ?_⟩
           have := congrFun hEq i
           exact this.symm⟩)
      have hinj : Function.Injective φ := by
        intro s₁ s₂ hφ
        apply Subtype.ext
        funext x
        by_cases hx : x.1 < q * k
        · have hxk : x.1 / k < q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
          have hxr : x.1 % k < k := Nat.mod_lt x.1 hk
          have hblock := congrFun (Subtype.ext_iff.mp (congrFun (congrArg Prod.snd hφ) ⟨x.1 / k, hxk⟩)) ⟨x.1 % k, hxr⟩
          have heq : (x.1 / k) * k + x.1 % k = x.1 := by
            simpa [Nat.mul_comm] using Nat.div_add_mod x.1 k
          simpa [φ, heq] using hblock
        · have hrem : x.1 - q * k < r := by omega
          have htail := congrFun (congrArg Prod.fst hφ) ⟨x.1 - q * k, hrem⟩
          have heq : q * k + (x.1 - q * k) = x.1 := by omega
          simpa [φ, heq] using htail
      have hle := Fintype.card_le_of_injective φ hinj
      simp only [Fintype.card_subtype, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hle
      have hsub_u : (Finset.univ.filter (fun u : Fin k → Fin a => u ≠ t)).card = a ^ k - 1 := by
        simp [Finset.filter_ne']
      rwa [hsub_u] at hle
    omega
  calc a ^ (n + k) - a ^ (k + n % k) * (a ^ k - 1) ^ (n / k)
    _ = a ^ k * (a ^ n - a ^ r * (a ^ k - 1) ^ q) := by
      rw [Nat.mul_sub]
      congr 1
      · rw [pow_add, mul_comm]
      · rw [← mul_assoc, pow_add]
    _ = ∑ _t : Fin k → Fin a, (a ^ n - a ^ r * (a ^ k - 1) ^ q) := by
      simp [Finset.sum_const]
    _ ≤ ∑ t : Fin k → Fin a, (Finset.univ.filter (fun s : Fin n → Fin a => IsSubstring t s)).card :=
      Finset.sum_le_sum fun t _ => hcard_t t

private lemma part5_asymp (k a : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ a) :
    Tendsto (fun n : ℕ => (N n k a : ℝ) / (a : ℝ) ^ n) atTop (nhds ((a : ℝ) ^ k)) := by
  have ha_pos : (0 : ℝ) < a := by positivity
  have hupper : ∀ᶠ n : ℕ in atTop, (N n k a : ℝ) / (a : ℝ) ^ n ≤ (a : ℝ) ^ k := by
    refine Filter.eventually_atTop.2 ⟨k, fun n hn => ?_⟩
    have hle : (N n k a : ℝ) ≤ (a : ℝ) ^ n * (a : ℝ) ^ k := by
      have h := le_trans (part3_upper n k a hk hn) (Nat.mul_le_mul_left _ (min_le_left _ _))
      exact_mod_cast h
    exact (div_le_iff₀ (pow_pos ha_pos n)).2 (by linarith)
  have hlower : ∀ᶠ n : ℕ in atTop,
      (a : ℝ) ^ k * (1 - (1 - ((a : ℝ) ^ k)⁻¹) ^ (n / k)) ≤ (N n k a : ℝ) / (a : ℝ) ^ n := by
    refine Filter.eventually_atTop.2 ⟨k, fun n hn => ?_⟩
    have hN := part4_lower n k a hk hn ha
    have hdiv_nat : k * (n / k) + n % k = n := Nat.div_add_mod n k
    have hsub_nat : a ^ (k + n % k) * (a ^ k - 1) ^ (n / k) ≤ a ^ (n + k) := by
      calc a ^ (k + n % k) * (a ^ k - 1) ^ (n / k)
        _ ≤ a ^ (k + n % k) * (a ^ k) ^ (n / k) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
        _ = a ^ (k + n % k + k * (n / k)) := by rw [← pow_mul, ← pow_add]
        _ = a ^ (n + k) := by congr 1; omega
    have hR : ((a : ℝ) ^ (n + k) - (a : ℝ) ^ (k + n % k) * ((a : ℝ) ^ k - 1) ^ (n / k)) ≤
        (N n k a : ℝ) := by
      have hcast : ((a ^ (n + k) - a ^ (k + n % k) * (a ^ k - 1) ^ (n / k) : ℕ) : ℝ) ≤
          (N n k a : ℝ) := by exact_mod_cast hN
      have hak1 : 1 ≤ a ^ k := Nat.one_le_pow k a ha
      rw [Nat.cast_sub hsub_nat, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_sub hak1, Nat.cast_pow, Nat.cast_one] at hcast
      exact hcast
    have han_pos : (0 : ℝ) < (a : ℝ) ^ n := pow_pos ha_pos n
    have hak_pos : (0 : ℝ) < (a : ℝ) ^ k := pow_pos ha_pos k
    have hid : ((a : ℝ) ^ (n + k) - (a : ℝ) ^ (k + n % k) * ((a : ℝ) ^ k - 1) ^ (n / k)) /
        (a : ℝ) ^ n = (a : ℝ) ^ k * (1 - (1 - ((a : ℝ) ^ k)⁻¹) ^ (n / k)) := by
      have han_eq : (a : ℝ) ^ n = (a : ℝ) ^ (n % k) * ((a : ℝ) ^ k) ^ (n / k) := by
        conv_lhs => rw [← hdiv_nat, pow_add, pow_mul, mul_comm]
      rw [sub_div, pow_add, mul_div_cancel_left₀ _ han_pos.ne']
      rw [pow_add, mul_assoc, mul_div_assoc, han_eq, mul_div_mul_left _ _ (pow_pos ha_pos _).ne']
      rw [← div_pow, sub_div, div_self hak_pos.ne', one_div, mul_one_sub]
    rw [← hid]
    exact div_le_div_of_nonneg_right hR han_pos.le
  have hlim_pow : Tendsto (fun n : ℕ => (1 - ((a : ℝ) ^ k)⁻¹) ^ (n / k)) atTop (nhds 0) := by
    have h0 : 0 ≤ 1 - ((a : ℝ) ^ k)⁻¹ := by
      have h1 : (1 : ℝ) ≤ (a : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast ha)
      rw [sub_nonneg]
      exact inv_le_one_of_one_le₀ h1
    have h1 : 1 - ((a : ℝ) ^ k)⁻¹ < 1 := by
      have hak_pos : (0 : ℝ) < (a : ℝ) ^ k := pow_pos ha_pos k
      linarith [inv_pos.mpr hak_pos]
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
    have hdiv_top : Tendsto (fun n : ℕ => n / k) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro m
      refine ⟨m * k, fun n hn => ?_⟩
      exact (Nat.le_div_iff_mul_le hk).2 hn
    exact hpow.comp hdiv_top
  have hlim_lo : Tendsto (fun n : ℕ => (a : ℝ) ^ k * (1 - (1 - ((a : ℝ) ^ k)⁻¹) ^ (n / k)))
      atTop (nhds ((a : ℝ) ^ k)) := by
    have h := (tendsto_const_nhds (x := (a : ℝ) ^ k)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_pow)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlower hupper

theorem OMA.solution : type_of% @OMA.S_mo_253576.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact part1_k1
  · exact part2_kn
  · exact fun n k a hk hkn _ => part3_upper n k a hk hkn
  · exact part4_lower
  · exact part5_asymp
