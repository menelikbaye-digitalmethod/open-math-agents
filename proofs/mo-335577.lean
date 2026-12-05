import OMAStatements.S_mo_335577

open OMA.S_mo_335577

private lemma sigma_eq_list_sum {G : Type} [Group G]
    (L : List {N : Subgroup G // N.Normal})
    (hnd : L.Nodup)
    (hcov : ∀ N : {N : Subgroup G // N.Normal}, N ∈ L) :
    σ G = (L.map (fun N => Nat.card N.1)).sum := by
  let _ : Fintype {N : Subgroup G // N.Normal} := ⟨⟨L, hnd⟩, hcov⟩
  rw [σ, finsum_eq_sum_of_fintype]
  rfl

/-! ### Part 1: `H = DihedralGroup 16` (`|H| = 32`, `σ(H) = 95`) -/

private abbrev H := DihedralGroup 16

private def H_rot (d : ℕ) (hd : d ∣ 16) : Subgroup H where
  carrier := {x | match x with | .r k => d ∣ k.val | .sr _ => False}
  one_mem' := by change d ∣ (0 : ZMod 16).val; simp
  mul_mem' := by
    rintro (a | a) (b | b) ha hb
    · change d ∣ (a + b).val
      change d ∣ a.val at ha
      change d ∣ b.val at hb
      rw [ZMod.val_add]
      exact (Nat.dvd_mod_iff hd).mpr (Nat.dvd_add ha hb)
    · exact hb.elim
    · exact ha.elim
    · exact ha.elim
  inv_mem' := by
    rintro (a | a) ha
    · change d ∣ (-a).val
      change d ∣ a.val at ha
      rcases eq_or_ne a 0 with rfl | hne
      · simp
      · have hsum : (a.val + (-a).val) % 16 = 0 := by
          rw [← ZMod.val_add, add_neg_cancel]
          simp
        have ha0 : a.val ≠ 0 := by
          intro h0
          apply hne
          rw [← ZMod.natCast_zmod_val a, h0]
          simp
        have hlt1 : a.val < 16 := ZMod.val_lt a
        have hlt2 : (-a).val < 16 := ZMod.val_lt (-a)
        have hval : (-a).val = 16 - a.val := by omega
        rw [hval]
        exact Nat.dvd_sub hd ha
    · exact ha.elim

private lemma H_rot_normal (d : ℕ) (hd : d ∣ 16) : (H_rot d hd).Normal where
  conj_mem := by
    rintro (a | a) ha (g | g)
    · change d ∣ (g + a + -g).val
      change d ∣ a.val at ha
      rw [show g + a + -g = a by ring]
      exact ha
    · change d ∣ (g - (g + a)).val
      rw [show g - (g + a) = -a by ring]
      exact (H_rot d hd).inv_mem ha
    · exact ha.elim
    · exact ha.elim

private def H_even : Subgroup H where
  carrier := {x | match x with | .r k => 2 ∣ k.val | .sr k => 2 ∣ k.val}
  one_mem' := by change 2 ∣ (0 : ZMod 16).val; simp
  mul_mem' := by
    have hsub : ∀ a b : ZMod 16, 2 ∣ a.val → 2 ∣ b.val → 2 ∣ (a - b).val := by decide
    have hadd : ∀ a b : ZMod 16, 2 ∣ a.val → 2 ∣ b.val → 2 ∣ (a + b).val := by decide
    rintro (a | a) (b | b) ha hb
    · exact hadd a b ha hb
    · exact hsub b a hb ha
    · exact hadd a b ha hb
    · exact hsub b a hb ha
  inv_mem' := by
    have hneg : ∀ a : ZMod 16, 2 ∣ a.val → 2 ∣ (-a).val := by decide
    rintro (a | a) ha
    · exact hneg a ha
    · exact ha

private lemma H_even_normal : H_even.Normal where
  conj_mem := by
    have hadd_sub : ∀ a g : ZMod 16, 2 ∣ a.val → 2 ∣ (a - g - g).val := by decide
    have hsub_add : ∀ a g : ZMod 16, 2 ∣ a.val → 2 ∣ (g + g - a).val := by decide
    have hneg : ∀ a : ZMod 16, 2 ∣ a.val → 2 ∣ (-a).val := by decide
    rintro (a | a) ha (g | g)
    · change 2 ∣ (g + a + -g).val
      change 2 ∣ a.val at ha
      rw [show g + a + -g = a by ring]; exact ha
    · change 2 ∣ (g - (g + a)).val
      rw [show g - (g + a) = -a by ring]; exact hneg a ha
    · change 2 ∣ (a - g + -g).val
      rw [← sub_eq_add_neg]; exact hadd_sub a g ha
    · change 2 ∣ (g - (a - g)).val
      have : g - (a - g) = g + g - a := by ring
      rw [this]; exact hsub_add a g ha

private def H_odd : Subgroup H where
  carrier := {x | match x with | .r k => 2 ∣ k.val | .sr k => k.val % 2 = 1}
  one_mem' := by change 2 ∣ (0 : ZMod 16).val; simp
  mul_mem' := by
    have h1 : ∀ a b : ZMod 16, 2 ∣ a.val → 2 ∣ b.val → 2 ∣ (a + b).val := by decide
    have h2 : ∀ a b : ZMod 16, 2 ∣ a.val → b.val % 2 = 1 → (b - a).val % 2 = 1 := by decide
    have h3 : ∀ a b : ZMod 16, a.val % 2 = 1 → 2 ∣ b.val → (a + b).val % 2 = 1 := by decide
    have h4 : ∀ a b : ZMod 16, a.val % 2 = 1 → b.val % 2 = 1 → 2 ∣ (b - a).val := by decide
    rintro (a | a) (b | b) ha hb
    · exact h1 a b ha hb
    · exact h2 a b ha hb
    · exact h3 a b ha hb
    · exact h4 a b ha hb
  inv_mem' := by
    have hneg : ∀ a : ZMod 16, 2 ∣ a.val → 2 ∣ (-a).val := by decide
    rintro (a | a) ha
    · exact hneg a ha
    · exact ha

private lemma H_odd_normal : H_odd.Normal where
  conj_mem := by
    have h1 : ∀ a g : ZMod 16, a.val % 2 = 1 → (a - g - g).val % 2 = 1 := by decide
    have h2 : ∀ a g : ZMod 16, a.val % 2 = 1 → (g + g - a).val % 2 = 1 := by decide
    have hneg : ∀ a : ZMod 16, 2 ∣ a.val → 2 ∣ (-a).val := by decide
    rintro (a | a) ha (g | g)
    · change 2 ∣ (g + a + -g).val
      change 2 ∣ a.val at ha
      rw [show g + a + -g = a by ring]; exact ha
    · change 2 ∣ (g - (g + a)).val
      rw [show g - (g + a) = -a by ring]; exact hneg a ha
    · change (a - g + -g).val % 2 = 1
      rw [← sub_eq_add_neg]; exact h1 a g ha
    · change (g - (a - g)).val % 2 = 1
      have : g - (a - g) = g + g - a := by ring
      rw [this]; exact h2 a g ha

private lemma zmod16_pow_r (N : Subgroup H) (k : ZMod 16) (m : ℕ)
    (hk : DihedralGroup.r k ∈ N) : DihedralGroup.r ((m : ZMod 16) * k) ∈ N := by
  have hpow : (DihedralGroup.r k) ^ m = DihedralGroup.r ((m : ZMod 16) * k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih]
      change DihedralGroup.r ((m : ZMod 16) * k + k) = DihedralGroup.r (((m + 1 : ℕ) : ZMod 16) * k)
      push_cast; ring_nf
  rw [← hpow]
  exact N.pow_mem hk m

private lemma zmod16_gcd_mem (N : Subgroup H) (k : ZMod 16) (hk : DihedralGroup.r k ∈ N) :
    DihedralGroup.r ((Nat.gcd k.val 16 : ℕ) : ZMod 16) ∈ N := by
  have hex : ∀ x : ZMod 16, ∃ m : Fin 16, (m.1 : ZMod 16) * x = ((Nat.gcd x.val 16 : ℕ) : ZMod 16) := by
    decide
  obtain ⟨m, hm⟩ := hex k
  rw [← hm]
  exact zmod16_pow_r N k m.1 hk

private lemma H_rot_eq_of_dvd (N : Subgroup H) (d : ℕ) (hd : d ∣ 16)
    (hno_sr : ∀ k, DihedralGroup.sr k ∉ N)
    (hmem : DihedralGroup.r (d : ZMod 16) ∈ N)
    (hmin : ∀ k : ZMod 16, DihedralGroup.r k ∈ N → d ∣ k.val) :
    N = H_rot d hd := by
  ext x
  cases x with
  | r k =>
    constructor
    · exact hmin k
    · intro hdk
      obtain ⟨q, hq⟩ := hdk
      have hkq : k = (q : ZMod 16) * (d : ZMod 16) := by
        rw [← ZMod.natCast_zmod_val k, hq, Nat.cast_mul, mul_comm]
      rw [hkq]
      exact zmod16_pow_r N (d : ZMod 16) q hmem
  | sr k =>
    simp [H_rot, hno_sr k]

private lemma H_normal_mem_list (N : {N : Subgroup H // N.Normal}) :
    N ∈ [⟨H_rot 16 (by decide), H_rot_normal 16 (by decide)⟩,
         ⟨H_rot 8 (by decide), H_rot_normal 8 (by decide)⟩,
         ⟨H_rot 4 (by decide), H_rot_normal 4 (by decide)⟩,
         ⟨H_rot 2 (by decide), H_rot_normal 2 (by decide)⟩,
         ⟨H_rot 1 (by decide), H_rot_normal 1 (by decide)⟩,
         ⟨H_even, H_even_normal⟩,
         ⟨H_odd, H_odd_normal⟩,
         ⟨⊤, Subgroup.normal_top⟩] := by
  rcases N with ⟨N, hN⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.mk.injEq]
  by_cases hsr : ∃ k : ZMod 16, DihedralGroup.sr k ∈ N
  · obtain ⟨k₀, hk₀⟩ := hsr
    have hconj : DihedralGroup.r 1 * DihedralGroup.sr k₀ * (DihedralGroup.r 1)⁻¹ ∈ N :=
      hN.conj_mem _ hk₀ (DihedralGroup.r 1)
    have hconj' : DihedralGroup.sr (k₀ - 2) ∈ N := by
      have heq : DihedralGroup.r 1 * DihedralGroup.sr k₀ * (DihedralGroup.r 1)⁻¹ =
          DihedralGroup.sr (k₀ - 2) := by
        change DihedralGroup.sr (k₀ - 1 + -(1 : ZMod 16)) = DihedralGroup.sr (k₀ - 2)
        congr 1; ring
      rwa [heq] at hconj
    have hr2 : DihedralGroup.r 2 ∈ N := by
      have hmul := N.mul_mem hconj' hk₀
      have heq : DihedralGroup.sr (k₀ - 2) * DihedralGroup.sr k₀ = DihedralGroup.r 2 := by
        change DihedralGroup.r (k₀ - (k₀ - 2)) = DihedralGroup.r 2
        congr 1; ring
      rwa [heq] at hmul
    have hr_even : ∀ k : ZMod 16, 2 ∣ k.val → DihedralGroup.r k ∈ N := by
      intro k hk
      obtain ⟨q, hq⟩ := hk
      have hkq : k = (q : ZMod 16) * (2 : ZMod 16) := by
        rw [← ZMod.natCast_zmod_val k, hq, Nat.cast_mul, mul_comm]; norm_num
      rw [hkq]
      exact zmod16_pow_r N 2 q hr2
    by_cases hr1 : DihedralGroup.r 1 ∈ N
    · right; right; right; right; right; right; right
      rw [eq_top_iff]
      intro x _
      cases x with
      | r k =>
        have : k = (k.val : ZMod 16) * 1 := by simp
        rw [this]; exact zmod16_pow_r N 1 k.val hr1
      | sr k =>
        have heq : DihedralGroup.sr k = DihedralGroup.sr k₀ * DihedralGroup.r (k - k₀) := by
          change DihedralGroup.sr k = DihedralGroup.sr (k₀ + (k - k₀))
          congr 1; ring
        rw [heq]
        refine N.mul_mem hk₀ ?_
        have : k - k₀ = ((k - k₀).val : ZMod 16) * 1 := by simp
        rw [this]; exact zmod16_pow_r N 1 (k - k₀).val hr1
    · have hno_odd_r : ∀ k : ZMod 16, DihedralGroup.r k ∈ N → 2 ∣ k.val := by
        intro k hk
        by_contra hodd
        have hgcd : Nat.gcd k.val 16 = 1 :=
          (by decide : ∀ x : ZMod 16, ¬2 ∣ x.val → Nat.gcd x.val 16 = 1) k hodd
        have := zmod16_gcd_mem N k hk
        rw [hgcd, Nat.cast_one] at this
        exact hr1 this
      have hpar : ∀ k₁ k₂ : ZMod 16, DihedralGroup.sr k₁ ∈ N → DihedralGroup.sr k₂ ∈ N →
          2 ∣ (k₂ - k₁).val := by
        intro k₁ k₂ h1 h2
        have hmul : DihedralGroup.sr k₁ * DihedralGroup.sr k₂ ∈ N := N.mul_mem h1 h2
        exact hno_odd_r (k₂ - k₁) hmul
      by_cases hk0_even : 2 ∣ k₀.val
      · right; right; right; right; right; left
        ext x
        cases x with
        | r k => exact ⟨hno_odd_r k, hr_even k⟩
        | sr k =>
          constructor
          · intro hk
            have hd := hpar k₀ k hk₀ hk
            exact (by decide : ∀ a b : ZMod 16, 2 ∣ a.val → 2 ∣ (b - a).val → 2 ∣ b.val)
              k₀ k hk0_even hd
          · intro hk
            have hdiff : 2 ∣ (k - k₀).val :=
              (by decide : ∀ a b : ZMod 16, 2 ∣ a.val → 2 ∣ b.val → 2 ∣ (b - a).val)
                k₀ k hk0_even hk
            have heq : DihedralGroup.sr k = DihedralGroup.sr k₀ * DihedralGroup.r (k - k₀) := by
              change DihedralGroup.sr k = DihedralGroup.sr (k₀ + (k - k₀)); congr 1; ring
            rw [heq]
            exact N.mul_mem hk₀ (hr_even (k - k₀) hdiff)
      · right; right; right; right; right; right; left
        have hk0_odd : k₀.val % 2 = 1 := by omega
        ext x
        cases x with
        | r k => exact ⟨hno_odd_r k, hr_even k⟩
        | sr k =>
          constructor
          · intro hk
            have hd := hpar k₀ k hk₀ hk
            exact (by decide : ∀ a b : ZMod 16, a.val % 2 = 1 → 2 ∣ (b - a).val → b.val % 2 = 1)
              k₀ k hk0_odd hd
          · intro hk
            have hdiff : 2 ∣ (k - k₀).val :=
              (by decide : ∀ a b : ZMod 16, a.val % 2 = 1 → b.val % 2 = 1 → 2 ∣ (b - a).val)
                k₀ k hk0_odd hk
            have heq : DihedralGroup.sr k = DihedralGroup.sr k₀ * DihedralGroup.r (k - k₀) := by
              change DihedralGroup.sr k = DihedralGroup.sr (k₀ + (k - k₀)); congr 1; ring
            rw [heq]
            exact N.mul_mem hk₀ (hr_even (k - k₀) hdiff)
  · have hno_sr : ∀ k, DihedralGroup.sr k ∉ N := fun k hk => hsr ⟨k, hk⟩
    by_cases h1 : DihedralGroup.r 1 ∈ N
    · right; right; right; right; left
      exact H_rot_eq_of_dvd N 1 (by decide) hno_sr h1 (fun _ _ => one_dvd _)
    · by_cases h2 : DihedralGroup.r 2 ∈ N
      · right; right; right; left
        refine H_rot_eq_of_dvd N 2 (by decide) hno_sr h2 fun k hk => ?_
        by_contra hndvd
        have hgcd : Nat.gcd k.val 16 = 1 :=
          (by decide : ∀ x : ZMod 16, ¬2 ∣ x.val → Nat.gcd x.val 16 = 1) k hndvd
        have := zmod16_gcd_mem N k hk
        rw [hgcd, Nat.cast_one] at this
        exact h1 this
      · by_cases h4 : DihedralGroup.r 4 ∈ N
        · right; right; left
          refine H_rot_eq_of_dvd N 4 (by decide) hno_sr h4 fun k hk => ?_
          by_contra hndvd
          have hgcd : Nat.gcd k.val 16 = 1 ∨ Nat.gcd k.val 16 = 2 :=
            (by decide : ∀ x : ZMod 16, ¬4 ∣ x.val → Nat.gcd x.val 16 = 1 ∨ Nat.gcd x.val 16 = 2)
              k hndvd
          have := zmod16_gcd_mem N k hk
          rcases hgcd with hg | hg <;> rw [hg] at this
          · exact h1 (by simpa using this)
          · exact h2 (by simpa using this)
        · by_cases h8 : DihedralGroup.r 8 ∈ N
          · right; left
            refine H_rot_eq_of_dvd N 8 (by decide) hno_sr h8 fun k hk => ?_
            by_contra hndvd
            have hgcd : Nat.gcd k.val 16 = 1 ∨ Nat.gcd k.val 16 = 2 ∨ Nat.gcd k.val 16 = 4 :=
              (by decide : ∀ x : ZMod 16, ¬8 ∣ x.val →
                Nat.gcd x.val 16 = 1 ∨ Nat.gcd x.val 16 = 2 ∨ Nat.gcd x.val 16 = 4) k hndvd
            have := zmod16_gcd_mem N k hk
            rcases hgcd with hg | hg | hg <;> rw [hg] at this
            · exact h1 (by simpa using this)
            · exact h2 (by simpa using this)
            · exact h4 (by simpa using this)
          · left
            have hr16 : DihedralGroup.r (16 : ZMod 16) ∈ N := by
              have : (16 : ZMod 16) = 0 := by decide
              rw [this]; exact N.one_mem
            refine H_rot_eq_of_dvd N 16 (by decide) hno_sr hr16 fun k hk => ?_
            by_contra hndvd
            have hgcd : Nat.gcd k.val 16 = 1 ∨ Nat.gcd k.val 16 = 2 ∨
                Nat.gcd k.val 16 = 4 ∨ Nat.gcd k.val 16 = 8 :=
              (by decide : ∀ x : ZMod 16, ¬16 ∣ x.val →
                Nat.gcd x.val 16 = 1 ∨ Nat.gcd x.val 16 = 2 ∨
                Nat.gcd x.val 16 = 4 ∨ Nat.gcd x.val 16 = 8) k hndvd
            have := zmod16_gcd_mem N k hk
            rcases hgcd with hg | hg | hg | hg <;> rw [hg] at this
            · exact h1 (by simpa using this)
            · exact h2 (by simpa using this)
            · exact h4 (by simpa using this)
            · exact h8 (by simpa using this)

private lemma card_H_sub (N : Subgroup H) [DecidablePred (· ∈ N)] :
    Nat.card N = (Finset.univ.filter (· ∈ N)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma sigma_H : σ H = 95 := by
  let L : List {N : Subgroup H // N.Normal} :=
    [⟨H_rot 16 (by decide), H_rot_normal 16 (by decide)⟩,
     ⟨H_rot 8 (by decide), H_rot_normal 8 (by decide)⟩,
     ⟨H_rot 4 (by decide), H_rot_normal 4 (by decide)⟩,
     ⟨H_rot 2 (by decide), H_rot_normal 2 (by decide)⟩,
     ⟨H_rot 1 (by decide), H_rot_normal 1 (by decide)⟩,
     ⟨H_even, H_even_normal⟩,
     ⟨H_odd, H_odd_normal⟩,
     ⟨⊤, Subgroup.normal_top⟩]
  have ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ :
      Nat.card (H_rot 16 ⟨1, rfl⟩) = 1 ∧
      Nat.card (H_rot 8 ⟨2, rfl⟩) = 2 ∧
      Nat.card (H_rot 4 ⟨4, rfl⟩) = 4 ∧
      Nat.card (H_rot 2 ⟨8, rfl⟩) = 8 ∧
      Nat.card (H_rot 1 ⟨16, rfl⟩) = 16 ∧
      Nat.card H_even = 16 ∧
      Nat.card H_odd = 16 ∧
      Nat.card (⊤ : Subgroup H) = 32 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · let _ : DecidablePred (· ∈ H_rot 16 (by decide)) :=
        fun | .r k => decidable_of_iff (16 ∣ k.val) Iff.rfl | .sr _ => decidable_of_iff False Iff.rfl
      rw [card_H_sub]; decide
    · let _ : DecidablePred (· ∈ H_rot 8 (by decide)) :=
        fun | .r k => decidable_of_iff (8 ∣ k.val) Iff.rfl | .sr _ => decidable_of_iff False Iff.rfl
      rw [card_H_sub]; decide
    · let _ : DecidablePred (· ∈ H_rot 4 (by decide)) :=
        fun | .r k => decidable_of_iff (4 ∣ k.val) Iff.rfl | .sr _ => decidable_of_iff False Iff.rfl
      rw [card_H_sub]; decide
    · let _ : DecidablePred (· ∈ H_rot 2 (by decide)) :=
        fun | .r k => decidable_of_iff (2 ∣ k.val) Iff.rfl | .sr _ => decidable_of_iff False Iff.rfl
      rw [card_H_sub]; decide
    · let _ : DecidablePred (· ∈ H_rot 1 (by decide)) :=
        fun | .r k => decidable_of_iff (1 ∣ k.val) Iff.rfl | .sr _ => decidable_of_iff False Iff.rfl
      rw [card_H_sub]; decide
    · let _ : DecidablePred (· ∈ H_even) :=
        fun | .r k => decidable_of_iff (2 ∣ k.val) Iff.rfl | .sr k => decidable_of_iff (2 ∣ k.val) Iff.rfl
      rw [card_H_sub]; decide
    · let _ : DecidablePred (· ∈ H_odd) :=
        fun | .r k => decidable_of_iff (2 ∣ k.val) Iff.rfl | .sr k => decidable_of_iff (k.val % 2 = 1) Iff.rfl
      rw [card_H_sub]; decide
    · let _ : DecidablePred (· ∈ (⊤ : Subgroup H)) := fun _ => isTrue trivial
      rw [card_H_sub]; decide
  have hnd : L.Nodup := by
    have hne_card : ∀ A B : Subgroup H, Nat.card A ≠ Nat.card B → A ≠ B :=
      fun _ _ h hab => h (congrArg (fun S : Subgroup H => Nat.card S) hab)
    have h16_1 : H_rot 1 (by decide) ≠ H_even := by
      intro h
      have : DihedralGroup.sr 0 ∈ H_rot 1 (by decide) := by
        rw [h]; change 2 ∣ (0 : ZMod 16).val; simp
      exact this
    have h16_2 : H_rot 1 (by decide) ≠ H_odd := by
      intro h
      have : DihedralGroup.sr 1 ∈ H_rot 1 (by decide) := by
        rw [h]; change (1 : ZMod 16).val % 2 = 1; decide
      exact this
    have h16_3 : H_even ≠ H_odd := by
      intro h
      have : DihedralGroup.sr 0 ∈ H_odd := by
        rw [← h]; change 2 ∣ (0 : ZMod 16).val; simp
      change (0 : ZMod 16).val % 2 = 1 at this
      revert this; decide
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
            ⟨?_, ?_, ?_, ?_⟩, ⟨h16_1, h16_2, ?_⟩, ⟨h16_3, ?_⟩, ?_⟩ <;>
      (apply hne_card; omega)
  rw [sigma_eq_list_sum L hnd H_normal_mem_list]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-! ### Part 2: `K = ZMod 7 ⋊ ZMod 9` (`|K| = 63`, `σ(K) = 95`) -/

private structure K where
  a : ZMod 7
  b : ZMod 9
deriving DecidableEq

private lemma K.ext {x y : K} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only at ha hb; subst ha; subst hb; rfl

private instance : Fintype K :=
  Fintype.ofEquiv (ZMod 7 × ZMod 9)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.a, x.b)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma pow2_add (b c : ZMod 9) :
    (2 : ZMod 7) ^ (b + c).val = (2 : ZMod 7) ^ b.val * (2 : ZMod 7) ^ c.val := by
  revert b c; decide

private instance : Group K where
  mul x y := ⟨x.a + (2 : ZMod 7) ^ x.b.val * y.a, x.b + y.b⟩
  one := ⟨0, 0⟩
  inv x := ⟨-((2 : ZMod 7) ^ (-x.b).val * x.a), -x.b⟩
  mul_assoc x y z := by
    apply K.ext
    · change (x.a + (2 : ZMod 7) ^ x.b.val * y.a) + (2 : ZMod 7) ^ (x.b + y.b).val * z.a =
          x.a + (2 : ZMod 7) ^ x.b.val * (y.a + (2 : ZMod 7) ^ y.b.val * z.a)
      rw [pow2_add]
      ring
    · exact add_assoc x.b y.b z.b
  one_mul x := by
    apply K.ext
    · change (0 : ZMod 7) + (2 : ZMod 7) ^ (0 : ZMod 9).val * x.a = x.a
      simp
    · exact zero_add x.b
  mul_one x := by
    apply K.ext
    · change x.a + (2 : ZMod 7) ^ x.b.val * 0 = x.a
      simp
    · exact add_zero x.b
  inv_mul_cancel x := by
    apply K.ext
    · change -((2 : ZMod 7) ^ (-x.b).val * x.a) + (2 : ZMod 7) ^ (-x.b).val * x.a = 0
      ring
    · exact neg_add_cancel x.b

private lemma K_pow2_dvd3 (b : ZMod 9) (hb : 3 ∣ b.val) : (2 : ZMod 7) ^ b.val = 1 := by
  revert b hb; decide

private lemma K_conj_a (g x : K) :
    (g * x * g⁻¹).a =
      g.a * (1 - (2 : ZMod 7) ^ x.b.val) + (2 : ZMod 7) ^ g.b.val * x.a := by
  change (g.a + (2 : ZMod 7) ^ g.b.val * x.a) +
      (2 : ZMod 7) ^ (g.b + x.b).val * (-((2 : ZMod 7) ^ (-g.b).val * g.a)) = _
  rw [pow2_add g.b x.b]
  have hcancel : (2 : ZMod 7) ^ g.b.val * (2 : ZMod 7) ^ (-g.b).val = 1 := by
    rw [← pow2_add, add_neg_cancel]; decide
  calc (g.a + (2 : ZMod 7) ^ g.b.val * x.a) +
        (2 : ZMod 7) ^ g.b.val * (2 : ZMod 7) ^ x.b.val * (-((2 : ZMod 7) ^ (-g.b).val * g.a))
      = g.a + (2 : ZMod 7) ^ g.b.val * x.a -
        ((2 : ZMod 7) ^ g.b.val * (2 : ZMod 7) ^ (-g.b).val) * (2 : ZMod 7) ^ x.b.val * g.a := by
        ring
    _ = g.a * (1 - (2 : ZMod 7) ^ x.b.val) + (2 : ZMod 7) ^ g.b.val * x.a := by
        rw [hcancel]; ring

private lemma K_conj_b (g x : K) : (g * x * g⁻¹).b = x.b := by
  change g.b + x.b + -g.b = x.b; ring

private def K3 : Subgroup K where
  carrier := {x | x.a = 0 ∧ 3 ∣ x.b.val}
  one_mem' := ⟨rfl, by decide⟩
  mul_mem' := by
    have hadd : ∀ b₁ b₂ : ZMod 9, 3 ∣ b₁.val → 3 ∣ b₂.val → 3 ∣ (b₁ + b₂).val := by decide
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨rfl, hb₁⟩ ⟨rfl, hb₂⟩
    exact ⟨by change (0 : ZMod 7) + (2 : ZMod 7) ^ b₁.val * 0 = 0; simp, hadd b₁ b₂ hb₁ hb₂⟩
  inv_mem' := by
    have hneg : ∀ b : ZMod 9, 3 ∣ b.val → 3 ∣ (-b).val := by decide
    rintro ⟨a, b⟩ ⟨rfl, hb⟩
    exact ⟨by change -((2 : ZMod 7) ^ (-b).val * 0) = 0; simp, hneg b hb⟩

private lemma K3_normal : K3.Normal where
  conj_mem := by
    rintro x ⟨ha, hb⟩ g
    refine ⟨?_, ?_⟩
    · rw [K_conj_a, K_pow2_dvd3 x.b hb, ha]; ring
    · rw [K_conj_b]; exact hb

private def K7 : Subgroup K where
  carrier := {x | x.b = 0}
  one_mem' := rfl
  mul_mem' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h₁ h₂
    change b₁ = 0 at h₁; change b₂ = 0 at h₂
    change b₁ + b₂ = 0; rw [h₁, h₂, add_zero]
  inv_mem' := by
    rintro ⟨a, b⟩ h
    change b = 0 at h
    change -b = 0; rw [h, neg_zero]

private lemma K7_normal : K7.Normal where
  conj_mem := by
    intro x hx g
    change (g * x * g⁻¹).b = 0
    rw [K_conj_b]; exact hx

private def K21 : Subgroup K where
  carrier := {x | 3 ∣ x.b.val}
  one_mem' := by change 3 ∣ (0 : ZMod 9).val; decide
  mul_mem' := by
    have hadd : ∀ b₁ b₂ : ZMod 9, 3 ∣ b₁.val → 3 ∣ b₂.val → 3 ∣ (b₁ + b₂).val := by decide
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h₁ h₂
    exact hadd b₁ b₂ h₁ h₂
  inv_mem' := by
    have hneg : ∀ b : ZMod 9, 3 ∣ b.val → 3 ∣ (-b).val := by decide
    rintro ⟨a, b⟩ h
    exact hneg b h

private lemma K21_normal : K21.Normal where
  conj_mem := by
    intro x hx g
    change 3 ∣ (g * x * g⁻¹).b.val
    rw [K_conj_b]; exact hx

private lemma K_pow_zero_b (N : Subgroup K) (a : ZMod 7) (m : ℕ)
    (ha : (⟨a, 0⟩ : K) ∈ N) : (⟨(m : ZMod 7) * a, 0⟩ : K) ∈ N := by
  have hpow : (⟨a, 0⟩ : K) ^ m = ⟨(m : ZMod 7) * a, 0⟩ := by
    induction m with
    | zero => simp; rfl
    | succ m ih =>
      rw [pow_succ, ih]
      apply K.ext
      · change (m : ZMod 7) * a + (2 : ZMod 7) ^ (0 : ZMod 9).val * a = ((m + 1 : ℕ) : ZMod 7) * a
        push_cast; simp; ring
      · change (0 : ZMod 9) + 0 = 0; simp
  rw [← hpow]
  exact N.pow_mem ha m

private lemma K_all_a_of_ne_zero (N : Subgroup K) (a : ZMod 7) (ha0 : a ≠ 0)
    (ha : (⟨a, 0⟩ : K) ∈ N) : ∀ x : ZMod 7, (⟨x, 0⟩ : K) ∈ N := by
  have hex : ∀ u : ZMod 7, u ≠ 0 → ∀ v : ZMod 7, ∃ m : Fin 7, (m.1 : ZMod 7) * u = v := by
    decide
  intro x
  obtain ⟨m, hm⟩ := hex a ha0 x
  rw [← hm]
  exact K_pow_zero_b N a m.1 ha

private lemma K_pow_dvd3 (N : Subgroup K) (a : ZMod 7) (b : ZMod 9) (hb : 3 ∣ b.val) (m : ℕ)
    (hx : (⟨a, b⟩ : K) ∈ N) : (⟨(m : ZMod 7) * a, (m : ZMod 9) * b⟩ : K) ∈ N := by
  have hpow : (⟨a, b⟩ : K) ^ m = ⟨(m : ZMod 7) * a, (m : ZMod 9) * b⟩ := by
    induction m with
    | zero => simp; rfl
    | succ m ih =>
      rw [pow_succ, ih]
      have hmb : 3 ∣ ((m : ZMod 9) * b).val := by
        have h1 : ∀ c : ZMod 9, ∀ k : ZMod 9, 3 ∣ c.val → 3 ∣ (k * c).val := by decide
        exact h1 b (m : ZMod 9) hb
      apply K.ext
      · change (m : ZMod 7) * a + (2 : ZMod 7) ^ ((m : ZMod 9) * b).val * a =
            ((m + 1 : ℕ) : ZMod 7) * a
        rw [K_pow2_dvd3 _ hmb]; push_cast; ring
      · change (m : ZMod 9) * b + b = ((m + 1 : ℕ) : ZMod 9) * b
        push_cast; ring
  rw [← hpow]
  exact N.pow_mem hx m

private lemma K_normal_mem_list (N : {N : Subgroup K // N.Normal}) :
    N ∈ [⟨⊥, Subgroup.normal_bot⟩,
         ⟨K3, K3_normal⟩,
         ⟨K7, K7_normal⟩,
         ⟨K21, K21_normal⟩,
         ⟨⊤, Subgroup.normal_top⟩] := by
  rcases N with ⟨N, hN⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.mk.injEq]
  by_cases hndvd : ∃ x ∈ N, ¬ (3 ∣ x.b.val)
  · right; right; right; right
    obtain ⟨x, hx, hxb⟩ := hndvd
    -- Commutator with (1, 0) gives (1 - 2^x.b, 0) ∈ N with 1 - 2^x.b ≠ 0.
    have hcomm : (⟨1, 0⟩ : K) * x * (⟨1, 0⟩ : K)⁻¹ * x⁻¹ ∈ N :=
      N.mul_mem (hN.conj_mem x hx ⟨1, 0⟩) (N.inv_mem hx)
    have hcomm_eq : (⟨1, 0⟩ : K) * x * (⟨1, 0⟩ : K)⁻¹ * x⁻¹ = ⟨1 - (2 : ZMod 7) ^ x.b.val, 0⟩ := by
      apply K.ext
      · have hca := K_conj_a ⟨1, 0⟩ x
        have hcb := K_conj_b ⟨1, 0⟩ x
        change ((⟨1, 0⟩ : K) * x * (⟨1, 0⟩ : K)⁻¹).a +
            (2 : ZMod 7) ^ ((⟨1, 0⟩ : K) * x * (⟨1, 0⟩ : K)⁻¹).b.val *
              (-((2 : ZMod 7) ^ (-x.b).val * x.a)) = 1 - (2 : ZMod 7) ^ x.b.val
        rw [hca, hcb]
        have hcancel : (2 : ZMod 7) ^ x.b.val * (2 : ZMod 7) ^ (-x.b).val = 1 := by
          rw [← pow2_add, add_neg_cancel]; decide
        have h0 : (2 : ZMod 7) ^ (0 : ZMod 9).val = 1 := by decide
        rw [h0]
        calc (1 : ZMod 7) * (1 - (2 : ZMod 7) ^ x.b.val) + 1 * x.a +
              (2 : ZMod 7) ^ x.b.val * (-((2 : ZMod 7) ^ (-x.b).val * x.a))
            = 1 - (2 : ZMod 7) ^ x.b.val + x.a -
              ((2 : ZMod 7) ^ x.b.val * (2 : ZMod 7) ^ (-x.b).val) * x.a := by ring
          _ = 1 - (2 : ZMod 7) ^ x.b.val := by rw [hcancel]; ring
      · change (0 : ZMod 9) + x.b + -(0 : ZMod 9) + -x.b = 0; ring
    rw [hcomm_eq] at hcomm
    have hne : (1 : ZMod 7) - (2 : ZMod 7) ^ x.b.val ≠ 0 := by
      have h : ∀ b : ZMod 9, ¬ (3 ∣ b.val) → (1 : ZMod 7) - (2 : ZMod 7) ^ b.val ≠ 0 := by decide
      exact h x.b hxb
    have hall_a := K_all_a_of_ne_zero N _ hne hcomm
    have h0b : (⟨0, x.b⟩ : K) ∈ N := by
      have hmul := N.mul_mem (hall_a (-x.a)) hx
      have heq : (⟨-x.a, 0⟩ : K) * x = ⟨0, x.b⟩ := by
        apply K.ext
        · change -x.a + (2 : ZMod 7) ^ (0 : ZMod 9).val * x.a = 0; simp
        · change (0 : ZMod 9) + x.b = x.b; simp
      rwa [heq] at hmul
    have hall_b : ∀ b : ZMod 9, (⟨0, b⟩ : K) ∈ N := by
      have hex : ∀ c : ZMod 9, ¬ (3 ∣ c.val) → ∀ d : ZMod 9, ∃ m : Fin 9, (m.1 : ZMod 9) * c = d := by
        decide
      have hpow0 : ∀ m : ℕ, (⟨0, x.b⟩ : K) ^ m = ⟨0, (m : ZMod 9) * x.b⟩ := by
        intro m
        induction m with
        | zero => simp; rfl
        | succ m ih =>
          rw [pow_succ, ih]
          apply K.ext
          · change (0 : ZMod 7) + (2 : ZMod 7) ^ ((m : ZMod 9) * x.b).val * 0 = 0; simp
          · change (m : ZMod 9) * x.b + x.b = ((m + 1 : ℕ) : ZMod 9) * x.b; push_cast; ring
      intro b
      obtain ⟨m, hm⟩ := hex x.b hxb b
      rw [← hm, ← hpow0 m.1]
      exact N.pow_mem h0b m.1
    rw [eq_top_iff]
    intro y _
    have heq : y = (⟨y.a, 0⟩ : K) * ⟨0, y.b⟩ := by
      apply K.ext
      · change y.a = y.a + (2 : ZMod 7) ^ (0 : ZMod 9).val * 0; simp
      · change y.b = 0 + y.b; simp
    rw [heq]
    exact N.mul_mem (hall_a y.a) (hall_b y.b)
  · have hdvd3 : ∀ x ∈ N, 3 ∣ x.b.val := fun x hx => by
      by_contra h; exact hndvd ⟨x, hx, h⟩
    by_cases ha_ex : ∃ x ∈ N, x.a ≠ 0
    · obtain ⟨x, hx, hxa⟩ := ha_ex
      have h3a : (⟨(3 : ZMod 7) * x.a, 0⟩ : K) ∈ N := by
        have h := K_pow_dvd3 N x.a x.b (hdvd3 x hx) 3 hx
        have h3b : (3 : ZMod 9) * x.b = 0 := by
          have hb : ∀ b : ZMod 9, 3 ∣ b.val → (3 : ZMod 9) * b = 0 := by decide
          exact hb x.b (hdvd3 x hx)
        simpa [h3b] using h
      have h3a_ne : (3 : ZMod 7) * x.a ≠ 0 := by
        have h : ∀ a : ZMod 7, a ≠ 0 → (3 : ZMod 7) * a ≠ 0 := by decide
        exact h x.a hxa
      have hall_a := K_all_a_of_ne_zero N _ h3a_ne h3a
      by_cases hb_ex : ∃ y ∈ N, y.b ≠ 0
      · right; right; right; left
        obtain ⟨y, hy, hyb⟩ := hb_ex
        have h0b : (⟨0, y.b⟩ : K) ∈ N := by
          have hmul := N.mul_mem (hall_a (-y.a)) hy
          have heq : (⟨-y.a, 0⟩ : K) * y = ⟨0, y.b⟩ := by
            apply K.ext
            · change -y.a + (2 : ZMod 7) ^ (0 : ZMod 9).val * y.a = 0; simp
            · change (0 : ZMod 9) + y.b = y.b; simp
          rwa [heq] at hmul
        have hall_b3 : ∀ b : ZMod 9, 3 ∣ b.val → (⟨0, b⟩ : K) ∈ N := by
          have hex : ∀ c : ZMod 9, 3 ∣ c.val → c ≠ 0 →
              ∀ d : ZMod 9, 3 ∣ d.val → ∃ m : Fin 3, (m.1 : ZMod 9) * c = d := by decide
          intro b hb
          obtain ⟨m, hm⟩ := hex y.b (hdvd3 y hy) hyb b hb
          have h := K_pow_dvd3 N 0 y.b (hdvd3 y hy) m.1 h0b
          simpa [hm] using h
        ext z
        constructor
        · exact hdvd3 z
        · intro hz
          have heq : z = (⟨z.a, 0⟩ : K) * ⟨0, z.b⟩ := by
            apply K.ext
            · change z.a = z.a + (2 : ZMod 7) ^ (0 : ZMod 9).val * 0; simp
            · change z.b = 0 + z.b; simp
          rw [heq]
          exact N.mul_mem (hall_a z.a) (hall_b3 z.b hz)
      · right; right; left
        ext z
        constructor
        · intro hz
          by_contra hzb
          exact hb_ex ⟨z, hz, hzb⟩
        · intro hz
          have : z = ⟨z.a, 0⟩ := K.ext rfl hz
          rw [this]
          exact hall_a z.a
    · have ha0 : ∀ x ∈ N, x.a = 0 := fun x hx => by
        by_contra h; exact ha_ex ⟨x, hx, h⟩
      by_cases hb_ex : ∃ y ∈ N, y.b ≠ 0
      · right; left
        obtain ⟨y, hy, hyb⟩ := hb_ex
        have hy_eq : y = ⟨0, y.b⟩ := K.ext (ha0 y hy) rfl
        have h0b : (⟨0, y.b⟩ : K) ∈ N := hy_eq ▸ hy
        ext z
        constructor
        · intro hz; exact ⟨ha0 z hz, hdvd3 z hz⟩
        · rintro ⟨hza, hzb⟩
          have hex : ∀ c : ZMod 9, 3 ∣ c.val → c ≠ 0 →
              ∀ d : ZMod 9, 3 ∣ d.val → ∃ m : Fin 3, (m.1 : ZMod 9) * c = d := by decide
          obtain ⟨m, hm⟩ := hex y.b (hdvd3 y hy) hyb z.b hzb
          have h := K_pow_dvd3 N 0 y.b (hdvd3 y hy) m.1 h0b
          have hz_eq : z = ⟨0, z.b⟩ := K.ext hza rfl
          rw [hz_eq, ← hm]
          simpa using h
      · left
        rw [eq_bot_iff]
        intro z hz
        rw [Subgroup.mem_bot]
        have hzb : z.b = 0 := by by_contra h; exact hb_ex ⟨z, hz, h⟩
        exact K.ext (ha0 z hz) hzb

private lemma card_K_sub (N : Subgroup K) [DecidablePred (· ∈ N)] :
    Nat.card N = (Finset.univ.filter (· ∈ N)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma sigma_K : σ K = 95 := by
  let L : List {N : Subgroup K // N.Normal} :=
    [⟨⊥, Subgroup.normal_bot⟩,
     ⟨K3, K3_normal⟩,
     ⟨K7, K7_normal⟩,
     ⟨K21, K21_normal⟩,
     ⟨⊤, Subgroup.normal_top⟩]
  have ⟨c1, c2, c3, c4, c5⟩ :
      Nat.card (⊥ : Subgroup K) = 1 ∧
      Nat.card K3 = 3 ∧
      Nat.card K7 = 7 ∧
      Nat.card K21 = 21 ∧
      Nat.card (⊤ : Subgroup K) = 63 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · let _ : DecidablePred (· ∈ (⊥ : Subgroup K)) := fun x =>
        decidable_of_iff (x = 1) Subgroup.mem_bot.symm
      rw [card_K_sub]; decide
    · let _ : DecidablePred (· ∈ K3) := fun x =>
        decidable_of_iff (x.a = 0 ∧ 3 ∣ x.b.val) Iff.rfl
      rw [card_K_sub]; decide
    · let _ : DecidablePred (· ∈ K7) := fun x =>
        decidable_of_iff (x.b = 0) Iff.rfl
      rw [card_K_sub]; decide
    · let _ : DecidablePred (· ∈ K21) := fun x =>
        decidable_of_iff (3 ∣ x.b.val) Iff.rfl
      rw [card_K_sub]; decide
    · let _ : DecidablePred (· ∈ (⊤ : Subgroup K)) := fun _ => isTrue trivial
      rw [card_K_sub]; decide
  have hnd : L.Nodup := by
    have hne_card : ∀ A B : Subgroup K, Nat.card A ≠ Nat.card B → A ≠ B :=
      fun _ _ h hab => h (congrArg (fun S : Subgroup K => Nat.card S) hab)
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Subtype.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      (apply hne_card; omega)
  rw [sigma_eq_list_sum L hnd K_normal_mem_list]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_335577.main := by
  refine ⟨H, K, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · have hH : Nat.card H = 32 := by rw [Nat.card_eq_fintype_card]; decide
    rw [hH]; exact ⟨16, rfl⟩
  · have hK : Nat.card K = 63 := by rw [Nat.card_eq_fintype_card]; decide
    rw [hK]; exact ⟨31, rfl⟩
  · have hH : Nat.card H = 32 := by rw [Nat.card_eq_fintype_card]; decide
    have hK : Nat.card K = 63 := by rw [Nat.card_eq_fintype_card]; decide
    rw [sigma_H, hH, hK]
  · have hH : Nat.card H = 32 := by rw [Nat.card_eq_fintype_card]; decide
    have hK : Nat.card K = 63 := by rw [Nat.card_eq_fintype_card]; decide
    rw [sigma_K, hH, hK]
