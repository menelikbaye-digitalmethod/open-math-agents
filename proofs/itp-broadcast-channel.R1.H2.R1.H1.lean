import OMAReductions.R_itp_broadcast_channel_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `itp-broadcast-channel.R1.H2.R1.H1`

1. Empty alphabets: if `kY₁ = 0` or `kY₂ = 0`, stochasticity `∑ y, W x y = 1` forces `kX = 0`;
   when `kX = 0`, no encoder into `Fin 0` exists at blocklength `n ≥ 1`.
2. Zero-rate feasibility: choosing `kQ = kU = kV = 1` and a deterministic input distribution
   concentrated on `x₀ = ⟨0, hkX⟩`, subsingleton entropy cancellation (`ent = 0` on subsingletons
   and `ent (push Prod.snd q) = ent q` when the first factor is a subsingleton) makes all five
   mutual information terms vanish, giving `(0, 0) ∈ martonInnerBound W`.
3. Single-input converse (`kX = 1`): every codeword is identically `0 : Fin 1`, so the output
   distribution is independent of `(m₁, m₂)` and sums to `1` by `Fintype.sum_pow`, forcing exact
   average error probability `1 - 1 / (M₁ * M₂) ≥ 1 / 2 > 1 / 4` whenever `0 < R₁ ∨ 0 < R₂`.
-/

theorem OMA.solution : OMA.R_itp_broadcast_channel_R1_H2_R1.H1 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro kX kY₁ kY₂ W hW h0 R₁ R₂ hach
    have hkX0 : kX = 0 := by
      rcases h0 with rfl | rfl | rfl
      · rfl
      · by_contra hk
        let x0 : Fin kX := ⟨0, Nat.pos_of_ne_zero hk⟩
        have h1 := hW.2 x0
        rw [Fintype.sum_empty] at h1
        exact zero_ne_one h1
      · by_contra hk
        let x0 : Fin kX := ⟨0, Nat.pos_of_ne_zero hk⟩
        have h1 := hW.2 x0
        rw [Fintype.sum_empty] at h1
        exact zero_ne_one h1
    subst hkX0
    obtain ⟨N, hN⟩ := hach.2.2 1 zero_lt_one
    obtain ⟨enc, _, _, _⟩ := hN (max N 1) (le_max_left N 1)
    have hM1 : 0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ (((max N 1 : ℕ) : ℝ) * R₁))) :=
      lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
    have hM2 : 0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ (((max N 1 : ℕ) : ℝ) * R₂))) :=
      lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
    have hn : 0 < max N 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
    exact Fin.elim0 (enc ⟨0, hM1⟩ ⟨0, hM2⟩ ⟨0, hn⟩)
  · intro kX kY₁ kY₂ W hW hkX
    have hent_sub : ∀ {α : Type} [Fintype α] [Subsingleton α] (a₀ : α) (p : α → ℝ),
        (∑ a : α, p a) = 1 → OMA.S_itp_broadcast_channel.ent p = 0 := by
      intro α _ _ a₀ p hsum
      have hp1 : p a₀ = 1 := by
        rw [Fintype.sum_subsingleton p a₀] at hsum
        exact hsum
      unfold OMA.S_itp_broadcast_channel.ent
      rw [Fintype.sum_subsingleton _ a₀, hp1, Real.negMulLog_one, zero_div]
    have hpush_sum : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α → β) (p : α → ℝ),
        (∑ b : β, OMA.S_itp_broadcast_channel.push f p b) = ∑ a : α, p a := by
      intro α β _ _ f p
      unfold OMA.S_itp_broadcast_channel.push
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (f a)]
      · simp
      · intro b _ hb
        exact if_neg (Ne.symm hb)
      · intro hnot
        exact absurd (Finset.mem_univ (f a)) hnot
    have hent_snd : ∀ {α β : Type} [Fintype α] [Subsingleton α] (a₀ : α) [Fintype β]
        (p : α × β → ℝ),
        OMA.S_itp_broadcast_channel.ent (OMA.S_itp_broadcast_channel.push Prod.snd p) =
          OMA.S_itp_broadcast_channel.ent p := by
      intro α β _ _ a₀ _ p
      have hval : ∀ b : β, OMA.S_itp_broadcast_channel.push Prod.snd p b = p (a₀, b) := by
        intro b
        unfold OMA.S_itp_broadcast_channel.push
        rw [Fintype.sum_prod_type_right]
        have hinner : ∀ y : β, (∑ a : α, if (a, y).2 = b then p (a, y) else 0) =
            if y = b then p (a₀, y) else 0 := fun y => Fintype.sum_subsingleton _ a₀
        simp_rw [hinner]
        rw [Finset.sum_eq_single b]
        · simp
        · intro y _ hy
          exact if_neg hy
        · intro hnot
          exact absurd (Finset.mem_univ b) hnot
      unfold OMA.S_itp_broadcast_channel.ent
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hval b, Fintype.sum_subsingleton _ a₀]
    unfold OMA.S_itp_broadcast_channel.martonInnerBound
    apply subset_closure
    let P : Fin 1 × Fin 1 × Fin 1 × Fin kX → ℝ := fun t => if t.2.2.2 = ⟨0, hkX⟩ then 1 else 0
    have hPsum : ∑ t, P t = 1 := by
      dsimp only [P]
      rw [Fintype.sum_prod_type, Fintype.sum_subsingleton _ (0 : Fin 1),
        Fintype.sum_prod_type, Fintype.sum_subsingleton _ (0 : Fin 1),
        Fintype.sum_prod_type, Fintype.sum_subsingleton _ (0 : Fin 1)]
      rw [Finset.sum_eq_single (⟨0, hkX⟩ : Fin kX)]
      · simp
      · intro x _ hx
        exact if_neg hx
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    refine ⟨le_rfl, le_rfl, 1, 1, 1, P, ?_, hPsum, ?_⟩
    · intro t
      dsimp only [P]
      split_ifs <;> norm_num
    · let joint : (Fin 1 × Fin 1 × Fin 1 × Fin kX) × (Fin kY₁ × Fin kY₂) → ℝ :=
        fun z => P z.1 * W z.1.2.2.2 z.2
      have hjsum : ∑ z, joint z = 1 := by
        dsimp only [joint]
        rw [Fintype.sum_prod_type]
        have h1 : (∑ t, ∑ y, P t * W t.2.2.2 y) = ∑ t, P t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.mul_sum, hW.2 t.2.2.2, mul_one]
        rw [h1, hPsum]
      have hIQU : OMA.S_itp_broadcast_channel.mi
          (OMA.S_itp_broadcast_channel.push (fun z => ((z.1.1, z.1.2.1), z.2.1)) joint) = 0 := by
        unfold OMA.S_itp_broadcast_channel.mi
        rw [hent_sub ((0 : Fin 1), (0 : Fin 1)) _ (by rw [hpush_sum, hpush_sum, hjsum]),
          hent_snd ((0 : Fin 1), (0 : Fin 1)) _]
        ring
      have hIQV : OMA.S_itp_broadcast_channel.mi
          (OMA.S_itp_broadcast_channel.push (fun z => ((z.1.1, z.1.2.2.1), z.2.2)) joint) = 0 := by
        unfold OMA.S_itp_broadcast_channel.mi
        rw [hent_sub ((0 : Fin 1), (0 : Fin 1)) _ (by rw [hpush_sum, hpush_sum, hjsum]),
          hent_snd ((0 : Fin 1), (0 : Fin 1)) _]
        ring
      have hIUQ : OMA.S_itp_broadcast_channel.cmi
          (OMA.S_itp_broadcast_channel.push (fun z => (z.1.2.1, z.2.1, z.1.1)) joint) = 0 := by
        unfold OMA.S_itp_broadcast_channel.cmi
        have h1 := hent_sub ((0 : Fin 1), (0 : Fin 1))
          (OMA.S_itp_broadcast_channel.push (fun t : Fin 1 × Fin kY₁ × Fin 1 => (t.1, t.2.2))
            (OMA.S_itp_broadcast_channel.push (fun z => (z.1.2.1, z.2.1, z.1.1)) joint))
          (by rw [hpush_sum, hpush_sum, hjsum])
        have h2 := hent_snd (0 : Fin 1)
          (OMA.S_itp_broadcast_channel.push (fun z => (z.1.2.1, z.2.1, z.1.1)) joint)
        have h3 := hent_sub (0 : Fin 1)
          (OMA.S_itp_broadcast_channel.push (fun t : Fin 1 × Fin kY₁ × Fin 1 => t.2.2)
            (OMA.S_itp_broadcast_channel.push (fun z => (z.1.2.1, z.2.1, z.1.1)) joint))
          (by rw [hpush_sum, hpush_sum, hjsum])
        have hsnd_eq :
            (fun t : Fin 1 × Fin kY₁ × Fin 1 => (t.2.1, t.2.2)) =
              (Prod.snd : Fin 1 × (Fin kY₁ × Fin 1) → Fin kY₁ × Fin 1) := rfl
        rw [hsnd_eq, h1, h2, h3]
        ring
      have hIVQ : OMA.S_itp_broadcast_channel.cmi
          (OMA.S_itp_broadcast_channel.push (fun z => (z.1.2.2.1, z.2.2, z.1.1)) joint) = 0 := by
        unfold OMA.S_itp_broadcast_channel.cmi
        have h1 := hent_sub ((0 : Fin 1), (0 : Fin 1))
          (OMA.S_itp_broadcast_channel.push (fun t : Fin 1 × Fin kY₂ × Fin 1 => (t.1, t.2.2))
            (OMA.S_itp_broadcast_channel.push (fun z => (z.1.2.2.1, z.2.2, z.1.1)) joint))
          (by rw [hpush_sum, hpush_sum, hjsum])
        have h2 := hent_snd (0 : Fin 1)
          (OMA.S_itp_broadcast_channel.push (fun z => (z.1.2.2.1, z.2.2, z.1.1)) joint)
        have h3 := hent_sub (0 : Fin 1)
          (OMA.S_itp_broadcast_channel.push (fun t : Fin 1 × Fin kY₂ × Fin 1 => t.2.2)
            (OMA.S_itp_broadcast_channel.push (fun z => (z.1.2.2.1, z.2.2, z.1.1)) joint))
          (by rw [hpush_sum, hpush_sum, hjsum])
        have hsnd_eq :
            (fun t : Fin 1 × Fin kY₂ × Fin 1 => (t.2.1, t.2.2)) =
              (Prod.snd : Fin 1 × (Fin kY₂ × Fin 1) → Fin kY₂ × Fin 1) := rfl
        rw [hsnd_eq, h1, h2, h3]
        ring
      have hIUV : OMA.S_itp_broadcast_channel.cmi
          (OMA.S_itp_broadcast_channel.push (fun t => (t.2.1, t.2.2.1, t.1)) P) = 0 := by
        unfold OMA.S_itp_broadcast_channel.cmi
        have h1 := hent_sub ((0 : Fin 1), (0 : Fin 1))
          (OMA.S_itp_broadcast_channel.push (fun t : Fin 1 × Fin 1 × Fin 1 => (t.1, t.2.2))
            (OMA.S_itp_broadcast_channel.push (fun t => (t.2.1, t.2.2.1, t.1)) P))
          (by rw [hpush_sum, hpush_sum, hPsum])
        have h2 := hent_sub ((0 : Fin 1), (0 : Fin 1))
          (OMA.S_itp_broadcast_channel.push (fun t : Fin 1 × Fin 1 × Fin 1 => (t.2.1, t.2.2))
            (OMA.S_itp_broadcast_channel.push (fun t => (t.2.1, t.2.2.1, t.1)) P))
          (by rw [hpush_sum, hpush_sum, hPsum])
        have h3 := hent_sub ((0 : Fin 1), ((0 : Fin 1), (0 : Fin 1)))
          (OMA.S_itp_broadcast_channel.push (fun t => (t.2.1, t.2.2.1, t.1)) P)
          (by rw [hpush_sum, hPsum])
        have h4 := hent_sub (0 : Fin 1)
          (OMA.S_itp_broadcast_channel.push (fun t : Fin 1 × Fin 1 × Fin 1 => t.2.2)
            (OMA.S_itp_broadcast_channel.push (fun t => (t.2.1, t.2.2.1, t.1)) P))
          (by rw [hpush_sum, hpush_sum, hPsum])
        rw [h1, h2, h3, h4]
        ring
      dsimp only
      dsimp only [joint] at hIQU hIQV hIUQ hIVQ
      rw [hIQU, hIQV, hIUQ, hIVQ, hIUV]
      norm_num
  · intro kY₁ kY₂ W hW R₁ R₂ hach
    by_contra hne
    have hpos : 0 < R₁ ∨ 0 < R₂ := by
      rcases eq_or_lt_of_le hach.1 with h1 | h1
      · rcases eq_or_lt_of_le hach.2.1 with h2 | h2
        · exact absurd ⟨h1.symm, h2.symm⟩ hne
        · exact Or.inr h2
      · exact Or.inl h1
    obtain ⟨N, hN⟩ := hach.2.2 (1 / 4) (by norm_num)
    have hbig_floor : ∀ R : ℝ, 0 < R →
        ∃ n : ℕ, N ≤ n ∧ 2 ≤ Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) := by
      intro R hR
      let n : ℕ := max N (Nat.ceil (1 / R) + 1)
      refine ⟨n, le_max_left _ _, ?_⟩
      have hceil : 1 / R ≤ (n : ℝ) := by
        have h1 : 1 / R ≤ (Nat.ceil (1 / R) : ℝ) := Nat.le_ceil (1 / R)
        have h2 : (Nat.ceil (1 / R) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right N _))
        exact le_trans h1 h2
      have h1le : (1 : ℝ) ≤ (n : ℝ) * R := by
        have hmul := mul_le_mul_of_nonneg_right hceil hR.le
        rwa [one_div_mul_cancel hR.ne'] at hmul
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1le
        simpa using h
      have hfl : 2 ≤ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) := Nat.le_floor (by exact_mod_cast hpow)
      exact le_trans hfl (Nat.le_max_right _ _)
    have hex_n : ∃ n : ℕ, N ≤ n ∧
        2 ≤ Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) *
          Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) := by
      rcases hpos with hR1 | hR2
      · obtain ⟨n, hn, hM1⟩ := hbig_floor R₁ hR1
        have hM2 : 1 ≤ Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) := Nat.le_max_left _ _
        exact ⟨n, hn, by nlinarith⟩
      · obtain ⟨n, hn, hM2⟩ := hbig_floor R₂ hR2
        have hM1 : 1 ≤ Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) := Nat.le_max_left _ _
        exact ⟨n, hn, by nlinarith⟩
    obtain ⟨n, hn, hMge2⟩ := hex_n
    have hN' := hN n hn
    set M₁ : ℕ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set M₂ : ℕ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    obtain ⟨enc, dec₁, dec₂, herr⟩ := hN'
    let p : (Fin n → Fin kY₁ × Fin kY₂) → ℝ := fun y => ∏ i : Fin n, W 0 (y i)
    have hp_sum : ∑ y : Fin n → Fin kY₁ × Fin kY₂, p y = 1 := by
      dsimp only [p]
      rw [← Fintype.sum_pow, hW.2 0, one_pow]
    have henc0 : ∀ m₁ m₂ i, enc m₁ m₂ i = 0 := fun m₁ m₂ i => Subsingleton.elim _ 0
    have hinner : ∀ y : Fin n → Fin kY₁ × Fin kY₂,
        (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
          if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂ then p y else 0) =
        (((M₁ * M₂ : ℕ) : ℝ) - 1) * p y := by
      intro y
      let a₁ : Fin M₁ := dec₁ (fun i => (y i).1)
      let a₂ : Fin M₂ := dec₂ (fun i => (y i).2)
      have htot :
          (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, if a₁ ≠ m₁ ∨ a₂ ≠ m₂ then p y else 0) +
          (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, if a₁ = m₁ ∧ a₂ = m₂ then p y else 0) =
          ∑ _m₁ : Fin M₁, ∑ _m₂ : Fin M₂, p y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        by_cases h1 : a₁ = m₁ <;> by_cases h2 : a₂ = m₂ <;> simp [h1, h2]
      have hone : (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, if a₁ = m₁ ∧ a₂ = m₂ then p y else 0) = p y := by
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single a₂]
          · simp
          · intro m₂ _ hm₂
            exact if_neg (fun h => hm₂ h.2.symm)
          · intro hnot
            exact absurd (Finset.mem_univ a₂) hnot
        · intro m₁ _ hm₁
          refine Finset.sum_eq_zero fun m₂ _ => ?_
          exact if_neg (fun h => hm₁ h.1.symm)
        · intro hnot
          exact absurd (Finset.mem_univ a₁) hnot
      have hall : (∑ _m₁ : Fin M₁, ∑ _m₂ : Fin M₂, p y) = ((M₁ * M₂ : ℕ) : ℝ) * p y := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul, mul_assoc]
      linarith
    have htriple :
        (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Fin kY₁ × Fin kY₂,
          if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
          then ∏ i : Fin n, W (enc m₁ m₂ i) (y i) else 0) =
        ((M₁ * M₂ : ℕ) : ℝ) - 1 := by
      have hswap1 :
          (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Fin kY₁ × Fin kY₂,
            if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
            then ∏ i : Fin n, W (enc m₁ m₂ i) (y i) else 0) =
          ∑ m₁ : Fin M₁, ∑ y : Fin n → Fin kY₁ × Fin kY₂, ∑ m₂ : Fin M₂,
            if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂ then p y else 0 := by
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun m₂ _ => ?_
        simp only [p, henc0]
      rw [hswap1, Finset.sum_comm]
      have h2 :
          (∑ y : Fin n → Fin kY₁ × Fin kY₂, ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
            if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂ then p y else 0) =
          ∑ y : Fin n → Fin kY₁ × Fin kY₂, (((M₁ * M₂ : ℕ) : ℝ) - 1) * p y :=
        Finset.sum_congr rfl fun y _ => hinner y
      rw [h2, ← Finset.mul_sum, hp_sum, mul_one]
    have hMge2R : (2 : ℝ) ≤ ((M₁ * M₂ : ℕ) : ℝ) := by exact_mod_cast hMge2
    have hMpos : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by linarith
    have herr' : (1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ) * (((M₁ * M₂ : ℕ) : ℝ) - 1) ≤ 1 / 4 := by
      rwa [htriple] at herr
    have hmul := mul_le_mul_of_nonneg_left herr' hMpos.le
    rw [← mul_assoc, mul_one_div_cancel hMpos.ne', one_mul] at hmul
    linarith
