import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2

-- Step opg-subgroup-formed-by-elements-of-order-dividing-n.R1.H2.R2.H1
-- Credit: @dhruvpendharkar

theorem OMA.solution : OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2.H1 := by
  intro G _ _ K _ n hn hcop
  constructor
  · -- Every root of `y ^ n = 1` in `G ⧸ K` lifts to a root in `G`: if `(gK) ^ n = 1` then
    -- `g ^ (n * |K|) = 1`, and `x = g ^ (|K| * c)` with `|K| * c ≡ 1 [MOD n]` works.
    have hsub : {y : G ⧸ K | y ^ n = 1} ⊆
        (QuotientGroup.mk' K) '' {x : G | x ^ n = 1} := by
      intro y hy
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K y
      have hy' : (QuotientGroup.mk' K g) ^ n = 1 := hy
      have hgn : g ^ n ∈ K := by
        rw [← map_pow] at hy'
        exact (QuotientGroup.eq_one_iff _).mp hy'
      have hk : g ^ (n * Nat.card K) = 1 := by
        have h : (⟨g ^ n, hgn⟩ : K) ^ Nat.card K = 1 := pow_card_eq_one'
        rw [pow_mul]
        simpa only [SubgroupClass.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val h
      rcases Nat.lt_or_ge 1 n with hn1 | hn1
      · obtain ⟨c, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hn1
        refine ⟨g ^ (Nat.card K * c), ?_, ?_⟩
        · show (g ^ (Nat.card K * c)) ^ n = 1
          rw [← pow_mul, show Nat.card K * c * n = n * Nat.card K * c by ring, pow_mul, hk,
            one_pow]
        · rw [map_pow, ← Nat.div_add_mod (Nat.card K * c) n, hc.2, pow_add, pow_mul, hy', one_pow,
            one_mul, pow_one]
      · have : n = 1 := by omega
        subst this
        refine ⟨1, by simp, ?_⟩
        simpa using hy'.symm
    calc {y : G ⧸ K | y ^ n = 1}.ncard
        ≤ ((QuotientGroup.mk' K) '' {x : G | x ^ n = 1}).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ {x : G | x ^ n = 1}.ncard := Set.ncard_image_le (Set.toFinite _)
  · -- Lift `J` through the coprime kernel: in the preimage `P` of `J`, the subgroup `K` is normal
    -- with order coprime to its index `n`, so Schur–Zassenhaus gives a complement of order `n`.
    intro J hJ
    let P : Subgroup G := J.comap (QuotientGroup.mk' K)
    have hKP : K ≤ P := by
      intro k hk
      show QuotientGroup.mk' K k ∈ J
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff k).mpr hk]
      exact J.one_mem
    have hidx : P.index = J.index :=
      Subgroup.index_comap_of_surjective J (QuotientGroup.mk'_surjective K)
    have hJidx : 0 < J.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hcardP : Nat.card P = n * Nat.card K := by
      have h : Nat.card P * J.index = n * Nat.card K * J.index := by
        calc Nat.card P * J.index = Nat.card P * P.index := by rw [hidx]
          _ = Nat.card G := P.card_mul_index
          _ = Nat.card (G ⧸ K) * Nat.card K := Subgroup.card_eq_card_quotient_mul_card_subgroup K
          _ = Nat.card J * J.index * Nat.card K := by rw [J.card_mul_index]
          _ = n * Nat.card K * J.index := by rw [hJ]; ring
      exact Nat.eq_of_mul_eq_mul_right hJidx h
    let K' : Subgroup P := K.subgroupOf P
    have hK'card : Nat.card K' = Nat.card K :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKP).toEquiv
    have hKpos : 0 < Nat.card K := Nat.card_pos
    have hK'idx : K'.index = n := by
      have h := K'.card_mul_index
      rw [hK'card, hcardP] at h
      exact Nat.eq_of_mul_eq_mul_left hKpos (by rw [h]; ring)
    obtain ⟨H0, hH0⟩ :=
      Subgroup.exists_right_complement'_of_coprime (N := K') (by rw [hK'card, hK'idx]; exact hcop)
    have hH0card : Nat.card H0 = n := by
      have h := hH0.card_mul_card
      rw [hK'card, hcardP] at h
      exact Nat.eq_of_mul_eq_mul_left hKpos (by rw [h]; ring)
    refine ⟨H0.map P.subtype, ?_⟩
    rw [Subgroup.card_map_of_injective P.subtype_injective, hH0card]
