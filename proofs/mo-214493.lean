import OMAStatements.S_mo_214493

open OMA.S_mo_214493

namespace OMA_Proof_214493

private def encode (σ : Finset (Fin 8)) : Nat :=
  (if (0 : Fin 8) ∈ σ then 1 else 0) +
  2 * ((if (1 : Fin 8) ∈ σ then 1 else 0) +
  2 * ((if (2 : Fin 8) ∈ σ then 1 else 0) +
  2 * ((if (3 : Fin 8) ∈ σ then 1 else 0) +
  2 * ((if (4 : Fin 8) ∈ σ then 1 else 0) +
  2 * ((if (5 : Fin 8) ∈ σ then 1 else 0) +
  2 * ((if (6 : Fin 8) ∈ σ then 1 else 0) +
  2 * (if (7 : Fin 8) ∈ σ then 1 else 0)))))))

private def decode (m : Nat) : Finset (Fin 8) :=
  Finset.univ.filter (fun i : Fin 8 => m.testBit i.val)

private def toComplex (C : Nat) : Finset (Finset (Fin 8)) :=
  Finset.univ.filter (fun σ => C.testBit (encode σ))

private def all256 (f : Nat → Bool) : Bool :=
  (List.range 16).all (fun a => (List.range 16).all (fun b => f (16 * a + b)))

private lemma all256_spec {f : Nat → Bool} (h : all256 f = true) {m : Nat} (hm : m < 256) :
    f m = true := by
  simp only [all256, List.all_eq_true, List.mem_range] at h
  have h1 := h (m / 16) (by omega) (m % 16) (by omega)
  have h2 : 16 * (m / 16) + m % 16 = m := by omega
  rwa [h2] at h1

private lemma bit_le (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by
  split_ifs <;> omega

private lemma encode_lt (σ : Finset (Fin 8)) : encode σ < 256 := by
  have h0 := bit_le ((0 : Fin 8) ∈ σ)
  have h1 := bit_le ((1 : Fin 8) ∈ σ)
  have h2 := bit_le ((2 : Fin 8) ∈ σ)
  have h3 := bit_le ((3 : Fin 8) ∈ σ)
  have h4 := bit_le ((4 : Fin 8) ∈ σ)
  have h5 := bit_le ((5 : Fin 8) ∈ σ)
  have h6 := bit_le ((6 : Fin 8) ∈ σ)
  have h7 := bit_le ((7 : Fin 8) ∈ σ)
  simp only [encode]
  omega

private lemma testBit_bit_add_two_mul_zero (p : Prop) [Decidable p] (b : Nat) :
    ((if p then 1 else 0) + 2 * b).testBit 0 = decide p := by
  by_cases h : p <;> simp [h, Nat.testBit_zero]

private lemma testBit_bit_add_two_mul_succ (p : Prop) [Decidable p] (b k : Nat) :
    ((if p then 1 else 0) + 2 * b).testBit (k + 1) = b.testBit k := by
  rw [Nat.testBit_succ]
  have hdiv : ((if p then 1 else 0) + 2 * b) / 2 = b := by split_ifs <;> omega
  rw [hdiv]

private lemma testBit_encode (σ : Finset (Fin 8)) (i : Fin 8) :
    (encode σ).testBit i.val = decide (i ∈ σ) := by
  rcases i with ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact testBit_bit_add_two_mul_zero _ _
  | 1, _ =>
    change (encode σ).testBit (0 + 1) = _
    simp only [encode, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_zero]; rfl
  | 2, _ =>
    change (encode σ).testBit (1 + 1) = _
    simp only [encode, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_zero]; rfl
  | 3, _ =>
    change (encode σ).testBit (2 + 1) = _
    simp only [encode, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_zero]; rfl
  | 4, _ =>
    change (encode σ).testBit (3 + 1) = _
    simp only [encode, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_zero]; rfl
  | 5, _ =>
    change (encode σ).testBit (4 + 1) = _
    simp only [encode, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_zero]; rfl
  | 6, _ =>
    change (encode σ).testBit (5 + 1) = _
    simp only [encode, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_zero]; rfl
  | 7, _ =>
    change (encode σ).testBit (6 + 1) = _
    simp only [encode, testBit_bit_add_two_mul_succ]
    by_cases h : (7 : Fin 8) ∈ σ <;> simp [h, Nat.testBit_zero]
  | n + 8, h => omega

private lemma testBit_encode_ge (σ : Finset (Fin 8)) {k : Nat} (hk : 8 ≤ k) :
    (encode σ).testBit k = false := by
  apply Nat.testBit_lt_two_pow
  have h1 : encode σ < 2 ^ 8 := encode_lt σ
  have h2 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

private lemma encode_inj {σ τ : Finset (Fin 8)} (h : encode σ = encode τ) : σ = τ := by
  ext i
  have h1 : (encode σ).testBit i.val = (encode τ).testBit i.val := by rw [h]
  rw [testBit_encode, testBit_encode] at h1
  exact decide_eq_decide.mp h1

private lemma encode_decode {m : Nat} (hm : m < 256) : encode (decode m) = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · have h := testBit_encode (decode m) ⟨k, hk⟩
    simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and, Bool.decide_eq_true] at h
    exact h
  · have hk' : 8 ≤ k := by omega
    rw [testBit_encode_ge _ hk']
    symm
    apply Nat.testBit_lt_two_pow
    have h2 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk'
    omega

private lemma encode_empty : encode (∅ : Finset (Fin 8)) = 0 := by
  simp [encode]

private lemma encode_eq_zero_iff (σ : Finset (Fin 8)) : encode σ = 0 ↔ σ = ∅ := by
  constructor
  · intro h; exact encode_inj (h.trans encode_empty.symm)
  · rintro rfl; exact encode_empty

private lemma encode_insert (σ : Finset (Fin 8)) (v : Fin 8) :
    encode (insert v σ) = encode σ ||| 2 ^ v.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hk : k < 8
  · have h1 := testBit_encode (insert v σ) ⟨k, hk⟩
    have h2 := testBit_encode σ ⟨k, hk⟩
    rw [h1, h2]
    by_cases hv : v.val = k
    · have hveq : (⟨k, hk⟩ : Fin 8) = v := Fin.ext hv.symm
      simp [hv, hveq]
    · have hvne : (⟨k, hk⟩ : Fin 8) ≠ v := fun heq => hv (congrArg Fin.val heq).symm
      simp [hv, hvne]
  · have hk' : 8 ≤ k := by omega
    rw [testBit_encode_ge _ hk', testBit_encode_ge _ hk']
    have hne : v.val ≠ k := by omega
    simp [hne]

private lemma encode_erase (σ : Finset (Fin 8)) (v : Fin 8) (hv : v ∈ σ) :
    encode (σ.erase v) = encode σ ^^^ 2 ^ v.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hk : k < 8
  · have h1 := testBit_encode (σ.erase v) ⟨k, hk⟩
    have h2 := testBit_encode σ ⟨k, hk⟩
    rw [h1, h2]
    by_cases heq : v.val = k
    · have hveq : (⟨k, hk⟩ : Fin 8) = v := Fin.ext heq.symm
      simp [heq, hveq, hv]
    · have hvne : (⟨k, hk⟩ : Fin 8) ≠ v := fun h => heq (congrArg Fin.val h).symm
      simp [heq, hvne]
  · have hk' : 8 ≤ k := by omega
    rw [testBit_encode_ge _ hk', testBit_encode_ge _ hk']
    have hne : v.val ≠ k := by omega
    simp [hne]

private lemma elemCollapse_preserves {n : ℕ} {K K' : Finset (Finset (Fin (n + 1)))}
    (hK : IsSimplicialComplex K) (hc : ElemCollapse K K') : IsSimplicialComplex K' := by
  obtain ⟨σ, τ, hσK, hτK, hστ, _, huniq, rfl⟩ := hc
  constructor
  · intro α hα
    exact hK.1 α (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hα))
  · intro α hα β hβne hβα
    have hα_ne_σ : α ≠ σ := (Finset.mem_erase.mp hα).1
    have hα_er : α ∈ K.erase τ := (Finset.mem_erase.mp hα).2
    have hα_ne_τ : α ≠ τ := (Finset.mem_erase.mp hα_er).1
    have hαK : α ∈ K := (Finset.mem_erase.mp hα_er).2
    have hβK : β ∈ K := hK.2 α hαK β hβne hβα
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hβK⟩⟩
    · intro hβσ
      rw [hβσ] at hβα
      have hss : σ ⊂ α := lt_of_le_of_ne hβα (Ne.symm hα_ne_σ)
      exact hα_ne_τ (huniq α hαK hss)
    · intro hβτ
      rw [hβτ] at hβα
      have hss : σ ⊂ α := lt_of_lt_of_le hστ hβα
      exact hα_ne_τ (huniq α hαK hss)

private lemma collapsesTo_preserves {n : ℕ} {K K' : Finset (Finset (Fin (n + 1)))}
    (hK : IsSimplicialComplex K) (hc : CollapsesTo K K') : IsSimplicialComplex K' := by
  induction hc with
  | refl => exact hK
  | tail _ hstep ih => exact elemCollapse_preserves ih hstep

private lemma fullSimplex_isSC (n : ℕ) : IsSimplicialComplex (fullSimplex n) := by
  constructor
  · intro σ hσ
    exact (Finset.mem_filter.mp hσ).2
  · intro _ _ τ hτ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩

private def checkSC (C : Nat) : Bool :=
  !(C.testBit 0) &&
  all256 (fun m =>
    !(C.testBit m) ||
    (List.finRange 8).all (fun i =>
      !(m.testBit i.val) ||
      decide (m ^^^ 2 ^ i.val == 0) ||
      C.testBit (m ^^^ 2 ^ i.val)))

private lemma checkSC_sound (C : Nat) (h : checkSC C = true) :
    IsSimplicialComplex (toComplex C) := by
  simp only [checkSC, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨h0, hall256⟩
  have h1 : ∀ σ ∈ toComplex C, σ.Nonempty := by
    intro σ hσ
    rw [Finset.nonempty_iff_ne_empty]
    intro heq
    subst heq
    have hmem : C.testBit (encode (∅ : Finset (Fin 8))) = true := (Finset.mem_filter.mp hσ).2
    rw [encode_empty, h0] at hmem
    exact Bool.false_ne_true hmem
  have h_erase : ∀ σ ∈ toComplex C, ∀ v ∈ σ, (σ.erase v).Nonempty → σ.erase v ∈ toComplex C := by
    intro σ hσ v hv hne
    have hCσ : C.testBit (encode σ) = true := (Finset.mem_filter.mp hσ).2
    have hspec := all256_spec hall256 (encode_lt σ)
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_finRange,
      decide_eq_true_iff, beq_iff_eq, true_implies] at hspec
    rcases hspec with hfalse | hall
    · rw [hCσ] at hfalse; exact Bool.noConfusion hfalse
    · have hvi := hall v
      have hbit : (encode σ).testBit v.val = true := by rw [testBit_encode]; exact decide_eq_true hv
      rcases hvi with (hnb | hez) | hok
      · rw [hbit] at hnb; exact Bool.noConfusion hnb
      · rw [← encode_erase σ v hv, encode_eq_zero_iff] at hez
        exact absurd hez (Finset.nonempty_iff_ne_empty.mp hne)
      · rw [← encode_erase σ v hv] at hok
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hok⟩
  refine ⟨h1, ?_⟩
  intro σ hσ τ hτ hτσ
  suffices ∀ k : Nat, ∀ σ ∈ toComplex C, ∀ τ : Finset (Fin 8),
      τ.Nonempty → τ ⊆ σ → (σ \ τ).card = k → τ ∈ toComplex C by
    exact this (σ \ τ).card σ hσ τ hτ hτσ rfl
  intro k
  induction k with
  | zero =>
    intro σ hσ τ _ hτσ hcard
    have hempty : σ \ τ = ∅ := Finset.card_eq_zero.mp hcard
    have hστ : σ ⊆ τ := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have heq : σ = τ := Finset.Subset.antisymm hστ hτσ
    rwa [← heq]
  | succ k ih =>
    intro σ hσ τ hτ hτσ hcard
    have hne_diff : (σ \ τ).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hne_diff
    have hvσ : v ∈ σ := (Finset.mem_sdiff.mp hv).1
    have hvτ : v ∉ τ := (Finset.mem_sdiff.mp hv).2
    have hsub : τ ⊆ σ.erase v := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, hτσ hx⟩
      intro hxv; subst hxv; exact hvτ hx
    have hne_er : (σ.erase v).Nonempty := hτ.mono hsub
    have her_mem : σ.erase v ∈ toComplex C := h_erase σ hσ v hvσ hne_er
    have hdiff_eq : (σ.erase v) \ τ = (σ \ τ).erase v := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hcard' : ((σ.erase v) \ τ).card = k := by
      rw [hdiff_eq, Finset.card_erase_of_mem hv, hcard]; omega
    exact ih (σ.erase v) her_mem τ hτ hsub hcard'

private def checkStep (C : Nat) (s : Nat) (v : Fin 8) : Bool :=
  decide (0 < s) && decide (s < 256) &&
  !(s.testBit v.val) &&
  C.testBit s &&
  C.testBit (s ||| 2 ^ v.val) &&
  (List.finRange 8).all (fun w =>
    s.testBit w.val || decide (w = v) || !(C.testBit (s ||| 2 ^ w.val)))

private def applyStep (C : Nat) (s : Nat) (v : Fin 8) : Nat :=
  (C ^^^ 2 ^ (s ||| 2 ^ v.val)) ^^^ 2 ^ s

private lemma checkStep_sound (C s : Nat) (v : Fin 8)
    (hSC : IsSimplicialComplex (toComplex C)) (h : checkStep C s v = true) :
    ElemCollapse (toComplex C) (toComplex (applyStep C s v)) := by
  simp only [checkStep, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff,
    List.all_eq_true, List.mem_finRange, Bool.or_eq_true, true_implies] at h
  rcases h with ⟨⟨⟨⟨⟨hs0, hs256⟩, hnv⟩, hCs⟩, hCt⟩, hall⟩
  let σ : Finset (Fin 8) := decode s
  let τ : Finset (Fin 8) := insert v σ
  have hσ_enc : encode σ = s := encode_decode hs256
  have hv_not : v ∉ σ := by
    simp only [σ, decode, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hnv]; decide
  have hτ_enc : encode τ = s ||| 2 ^ v.val := by
    rw [encode_insert, hσ_enc]
  have hσ_mem : σ ∈ toComplex C := by
    simp only [toComplex, Finset.mem_filter, Finset.mem_univ, true_and, hσ_enc]; exact hCs
  have hτ_mem : τ ∈ toComplex C := by
    simp only [toComplex, Finset.mem_filter, Finset.mem_univ, true_and, hτ_enc]; exact hCt
  have hστ : σ ⊂ τ := Finset.ssubset_insert hv_not
  have hcard : τ.card = σ.card + 1 := Finset.card_insert_of_notMem hv_not
  have huniq : ∀ ρ ∈ toComplex C, σ ⊂ ρ → ρ = τ := by
    intro ρ hρ hσρ
    have hsub : ρ ⊆ τ := by
      intro w hwρ
      by_cases hwσ : w ∈ σ
      · exact Finset.mem_insert_of_mem hwσ
      · by_cases hwv : w = v
        · subst hwv; exact Finset.mem_insert_self w σ
        · exfalso
          have hins_sub : insert w σ ⊆ ρ := Finset.insert_subset hwρ hσρ.1
          have hins_mem : insert w σ ∈ toComplex C :=
            hSC.2 ρ hρ (insert w σ) (Finset.insert_nonempty w σ) hins_sub
          have hCins : C.testBit (s ||| 2 ^ w.val) = true := by
            have := (Finset.mem_filter.mp hins_mem).2
            rwa [encode_insert, hσ_enc] at this
          have hwbit : s.testBit w.val = false := by
            by_contra hnb
            have hbt : s.testBit w.val = true := by cases h' : s.testBit w.val <;> simp_all
            exact hwσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt⟩)
          rcases hall w with (hb | heq) | hnf
          · rw [hwbit] at hb; exact Bool.false_ne_true hb
          · exact hwv heq
          · rw [hCins] at hnf; exact Bool.noConfusion hnf
    have hvρ : v ∈ ρ := by
      obtain ⟨w, hwρ, hwσ⟩ := Finset.exists_of_ssubset hσρ
      have hwτ := hsub hwρ
      rcases Finset.mem_insert.mp hwτ with rfl | hw'
      · exact hwρ
      · exact absurd hw' hwσ
    exact Finset.Subset.antisymm hsub (Finset.insert_subset hvρ hσρ.1)
  have heq_set : toComplex (applyStep C s v) = ((toComplex C).erase τ).erase σ := by
    ext ρ
    simp only [toComplex, applyStep, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Nat.testBit_xor, Nat.testBit_two_pow]
    have hst_ne : s ≠ s ||| 2 ^ v.val := by
      intro heq
      have h1 : s.testBit v.val = (s ||| 2 ^ v.val).testBit v.val := by rw [← heq]
      rw [hnv, Nat.testBit_or, Nat.testBit_two_pow] at h1
      simp at h1
    by_cases hρσ : ρ = σ
    · subst hρσ
      simp only [ne_eq, not_true_eq_false, false_and, iff_false, hσ_enc, hCs, hst_ne.symm,
        decide_false, decide_true, Bool.bne_false, Bool.bne_true, Bool.not_true]
      decide
    · by_cases hρτ : ρ = τ
      · subst hρτ
        simp only [hτ_enc, hCt, ne_eq, not_true_eq_false, false_and, and_false, iff_false,
          hst_ne, decide_true, decide_false, Bool.bne_true, Bool.not_true, Bool.bne_false]
        decide
      · have hne_s : s ≠ encode ρ := fun h => hρσ (encode_inj (h.symm.trans hσ_enc.symm))
        have hne_t : (s ||| 2 ^ v.val) ≠ encode ρ := fun h => hρτ (encode_inj (h.symm.trans hτ_enc.symm))
        simp [hρσ, hρτ, hne_s, hne_t]
  exact ⟨σ, τ, hσ_mem, hτ_mem, hστ, hcard, huniq, heq_set⟩

private def checkSeq : Nat → List (Nat × Fin 8) → Nat → Bool
  | C, [], target => C == target
  | C, (s, v) :: rest, target =>
      checkStep C s v && checkSeq (applyStep C s v) rest target

private lemma checkSeq_sound (steps : List (Nat × Fin 8)) (C target : Nat)
    (hSC : IsSimplicialComplex (toComplex C)) (h : checkSeq C steps target = true) :
    CollapsesTo (toComplex C) (toComplex target) := by
  induction steps generalizing C with
  | nil =>
    simp only [checkSeq, beq_iff_eq] at h
    subst h
    exact Relation.ReflTransGen.refl
  | cons hd tl ih =>
    rcases hd with ⟨s, v⟩
    simp only [checkSeq, Bool.and_eq_true] at h
    have hstep := checkStep_sound C s v hSC h.1
    have hSC' := elemCollapse_preserves hSC hstep
    exact Relation.ReflTransGen.head hstep (ih (applyStep C s v) hSC' h.2)

private def noElemCollapseTarget (C : Nat) : Bool :=
  all256 (fun t =>
    decide (t == 0) ||
    C.testBit t ||
    (List.finRange 8).all (fun v =>
      !(t.testBit v.val) ||
      decide (t ^^^ 2 ^ v.val == 0) ||
      C.testBit (t ^^^ 2 ^ v.val) ||
      (List.finRange 8).any (fun w =>
        t.testBit w.val && decide (w ≠ v) && !(C.testBit (t ^^^ 2 ^ w.val)))))

private lemma noElemCollapseTarget_sound (C : Nat) (h : noElemCollapseTarget C = true)
    (K : Finset (Finset (Fin 8))) (hK : IsSimplicialComplex K) :
    ¬ ElemCollapse K (toComplex C) := by
  intro hc
  obtain ⟨σ, τ, hσK, hτK, hστ, hcard, _, hS_eq⟩ := hc
  have hdiff_card : (τ \ σ).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hστ.1
    omega
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have hv_mem : v ∈ τ \ σ := by rw [hv_eq]; exact Finset.mem_singleton_self v
  have hvτ : v ∈ τ := (Finset.mem_sdiff.mp hv_mem).1
  have hvσ : v ∉ σ := (Finset.mem_sdiff.mp hv_mem).2
  have hσ_eq : σ = τ.erase v := by
    ext x
    simp only [Finset.mem_erase]
    constructor
    · intro hx
      refine ⟨fun hxv => hvσ (hxv ▸ hx), hστ.1 hx⟩
    · rintro ⟨hxv, hxτ⟩
      by_contra hxσ
      have hxs : x ∈ τ \ σ := Finset.mem_sdiff.mpr ⟨hxτ, hxσ⟩
      rw [hv_eq, Finset.mem_singleton] at hxs
      exact hxv hxs
  have hσ_notS : σ ∉ toComplex C := by rw [hS_eq]; exact Finset.notMem_erase _ _
  have hτ_notS : τ ∉ toComplex C := by
    rw [hS_eq]
    intro hmem
    exact Finset.notMem_erase τ K (Finset.mem_of_mem_erase hmem)
  have ht_lt : encode τ < 256 := encode_lt τ
  have ht_ne0 : encode τ ≠ 0 := by
    intro h0
    rw [encode_eq_zero_iff] at h0
    exact (Finset.nonempty_iff_ne_empty.mp (hK.1 τ hτK)) h0
  have hs_ne0 : encode τ ^^^ 2 ^ v.val ≠ 0 := by
    intro h0
    rw [← encode_erase τ v hvτ, ← hσ_eq, encode_eq_zero_iff] at h0
    exact (Finset.nonempty_iff_ne_empty.mp (hK.1 σ hσK)) h0
  have hCt : C.testBit (encode τ) = false := by
    by_contra h1
    have hbt : C.testBit (encode τ) = true := by cases h' : C.testBit (encode τ) <;> simp_all
    exact hτ_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt⟩)
  have hCs : C.testBit (encode τ ^^^ 2 ^ v.val) = false := by
    rw [← encode_erase τ v hvτ, ← hσ_eq]
    by_contra h1
    have hbt : C.testBit (encode σ) = true := by cases h' : C.testBit (encode σ) <;> simp_all
    exact hσ_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt⟩)
  have htv : (encode τ).testBit v.val = true := by rw [testBit_encode]; exact decide_eq_true hvτ
  have hspec := all256_spec h ht_lt
  simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_iff, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, true_implies, true_and] at hspec
  rcases hspec with (h0 | hbt) | hall
  · exact ht_ne0 h0
  · rw [hCt] at hbt; exact Bool.noConfusion hbt
  · rcases hall v with ((hnb | hsz) | hbs) | ⟨w, ⟨hwτ_bit, hwv⟩, hwnotC⟩
    · rw [htv] at hnb; exact Bool.noConfusion hnb
    · exact hs_ne0 hsz
    · rw [hCs] at hbs; exact Bool.noConfusion hbs
    · have hwτ : w ∈ τ := by
        rw [testBit_encode] at hwτ_bit
        exact of_decide_eq_true hwτ_bit
      let ρ : Finset (Fin 8) := τ.erase w
      have hvρ : v ∈ ρ := Finset.mem_erase.mpr ⟨Ne.symm hwv, hvτ⟩
      have hρK : ρ ∈ K := hK.2 τ hτK ρ ⟨v, hvρ⟩ (Finset.erase_subset w τ)
      have hρ_ne_τ : ρ ≠ τ := fun heq => Finset.notMem_erase w τ (by rw [show τ.erase w = τ from heq]; exact hwτ)
      have hρ_ne_σ : ρ ≠ σ := fun heq => hvσ (heq ▸ hvρ)
      have hρS : ρ ∈ toComplex C := by
        rw [hS_eq]
        exact Finset.mem_erase.mpr ⟨hρ_ne_σ, Finset.mem_erase.mpr ⟨hρ_ne_τ, hρK⟩⟩
      have hCρ : C.testBit (encode τ ^^^ 2 ^ w.val) = true := by
        rw [← encode_erase τ w hwτ]
        exact (Finset.mem_filter.mp hρS).2
      rw [hCρ] at hwnotC
      exact Bool.noConfusion hwnotC

private def S_mask : Nat :=
  461170999222559257434382731567412311392739618208920159908260727267119857662

private def C1 : Nat :=
  461170999219255392811503937926999384477335068753937917923971952837704777726

private def C2 : Nat :=
  1774369004710219024910163960567377860263378959415463495680154006848503678

private def C3 : Nat :=
  1774369004710168781460787566094547147619698055341558438855309260114827134

private def C4 : Nat :=
  26960359794601450457797969875725251076597134569497398734519866425622

private def steps1 : List (Nat × Fin 8) :=
  [(31, 6), (59, 6), (79, 5), (47, 7), (15, 7), (23, 6), (57, 6), (71, 5), (39, 7), (116, 0),
   (53, 7), (113, 1), (51, 7), (99, 3), (43, 7), (154, 0), (27, 6), (75, 7), (83, 7), (89, 2)]

private def steps2 : List (Nat × Fin 8) :=
  [(29, 7), (77, 5), (45, 7), (85, 7), (101, 7), (105, 7), (108, 1), (102, 7), (106, 4), (58, 2),
   (30, 6), (46, 7), (54, 7), (60, 7), (78, 7), (86, 7), (92, 7), (114, 7), (120, 7), (7, 7)]

private def steps3 : List (Nat × Fin 8) :=
  [(11, 7), (13, 7), (14, 7), (19, 7), (21, 7), (22, 7), (25, 7), (26, 6), (28, 7), (35, 7),
   (37, 7), (38, 7), (41, 7), (42, 7), (44, 7), (49, 7), (50, 7), (52, 7), (56, 7), (67, 7)]

private def steps4 : List (Nat × Fin 8) :=
  [(69, 7), (70, 7), (73, 7), (74, 7), (76, 7), (81, 7), (82, 7), (84, 7), (88, 7), (97, 7),
   (98, 7), (100, 7), (104, 7), (112, 7), (3, 7), (5, 7), (6, 7), (9, 7), (10, 7), (12, 7)]

private def steps5 : List (Nat × Fin 8) :=
  [(17, 7), (18, 7), (20, 7), (24, 7), (33, 7), (34, 7), (36, 7), (40, 7), (48, 7), (65, 7),
   (66, 7), (68, 7), (72, 7), (80, 7), (96, 7), (1, 7), (2, 7), (4, 7), (8, 7), (16, 7),
   (32, 7), (64, 7)]

private lemma S_checkSC : checkSC S_mask = true := by decide

private lemma S_checkSeq1 : checkSeq S_mask steps1 C1 = true := by decide
private lemma S_checkSeq2 : checkSeq C1 steps2 C2 = true := by decide
private lemma S_checkSeq3 : checkSeq C2 steps3 C3 = true := by decide
private lemma S_checkSeq4 : checkSeq C3 steps4 C4 = true := by decide
private lemma S_checkSeq5 : checkSeq C4 steps5 (2 ^ 128) = true := by decide

private lemma S_noTarget : noElemCollapseTarget S_mask = true := by decide

private lemma toComplex_singleton_seven :
    toComplex (2 ^ 128) = ({{(7 : Fin 8)}} : Finset (Finset (Fin 8))) := by
  ext σ
  simp only [toComplex, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_two_pow,
    decide_eq_true_iff, Finset.mem_singleton]
  have h7 : encode ({(7 : Fin 8)} : Finset (Fin 8)) = 128 := by simp [encode]
  constructor
  · intro h; exact encode_inj (h.symm.trans h7.symm)
  · rintro rfl; exact h7.symm

end OMA_Proof_214493

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214493.main) := by
  open OMA_Proof_214493 in
  intro h
  have hSC0 : IsSimplicialComplex (toComplex S_mask) := checkSC_sound S_mask S_checkSC
  have h1 : CollapsesTo (toComplex S_mask) (toComplex C1) :=
    checkSeq_sound steps1 S_mask C1 hSC0 S_checkSeq1
  have hSC1 : IsSimplicialComplex (toComplex C1) := collapsesTo_preserves hSC0 h1
  have h2 : CollapsesTo (toComplex C1) (toComplex C2) :=
    checkSeq_sound steps2 C1 C2 hSC1 S_checkSeq2
  have hSC2 : IsSimplicialComplex (toComplex C2) := collapsesTo_preserves hSC1 h2
  have h3 : CollapsesTo (toComplex C2) (toComplex C3) :=
    checkSeq_sound steps3 C2 C3 hSC2 S_checkSeq3
  have hSC3 : IsSimplicialComplex (toComplex C3) := collapsesTo_preserves hSC2 h3
  have h4 : CollapsesTo (toComplex C3) (toComplex C4) :=
    checkSeq_sound steps4 C3 C4 hSC3 S_checkSeq4
  have hSC4 : IsSimplicialComplex (toComplex C4) := collapsesTo_preserves hSC3 h4
  have h5 : CollapsesTo (toComplex C4) (toComplex (2 ^ 128)) :=
    checkSeq_sound steps5 C4 (2 ^ 128) hSC4 S_checkSeq5
  have hcoll : IsCollapsible (toComplex S_mask) := by
    refine ⟨(7 : Fin 8), ?_⟩
    rw [← toComplex_singleton_seven]
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have hfull : CollapsesTo (fullSimplex 7) (toComplex S_mask) := h 7 (toComplex S_mask) hSC0 hcoll
  cases Relation.ReflTransGen.cases_tail hfull with
  | inl heq =>
    have huniv : (Finset.univ : Finset (Fin 8)) ∈ fullSimplex 7 := by
      simp [fullSimplex]
    rw [← heq] at huniv
    have hbit : S_mask.testBit (encode (Finset.univ : Finset (Fin 8))) = true :=
      (Finset.mem_filter.mp huniv).2
    have h255 : encode (Finset.univ : Finset (Fin 8)) = 255 := by simp [encode]
    rw [h255] at hbit
    have hfalse : S_mask.testBit 255 = false := by decide
    rw [hfalse] at hbit
    exact Bool.noConfusion hbit
  | inr htail =>
    obtain ⟨K, hFK, hKS⟩ := htail
    have hKSC : IsSimplicialComplex K := collapsesTo_preserves (fullSimplex_isSC 7) hFK
    exact noElemCollapseTarget_sound S_mask S_noTarget K hKSC hKS
