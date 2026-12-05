import OMAStatements.S_mo_443459

open CategoryTheory Function Polynomial

namespace OMA.S_mo_443459

noncomputable section

lemma cofaceIdentity {m n : ℕ} {M : Type*} [Zero M] (v : Surjection m n → M) :
    coface (OrderHom.id : Ordinal m →o Ordinal m) v = v := by
  classical
  funext a
  have he : a.val.comp (OrderHom.id : Ordinal m →o Ordinal m) = a.val := by ext x; rfl
  simp [coface, he, a.property]

lemma cofaceComposition {m l r n : ℕ} {M : Type*} [Zero M]
    (f : Ordinal m →o Ordinal l) (g : Ordinal l →o Ordinal r) (v : Surjection m n → M) :
    coface g (coface f v) = coface (g.comp f) v := by
  classical
  funext a
  have he : (a.val.comp g).comp f = a.val.comp (g.comp f) := by ext x; rfl
  by_cases h : Surjective (a.val.comp g)
  · simp only [coface, dif_pos h, he]
  · have hn : ¬ Surjective (a.val.comp (g.comp f)) := by
      intro hs
      apply h
      intro y
      obtain ⟨x, hx⟩ := hs y
      exact ⟨f x, hx⟩
    simp only [coface, dif_neg h, dif_neg hn]

private lemma surjectionIndexLe {m n : ℕ} (a : Surjection m n) : n ≤ m := by
  have hc := Fintype.card_le_of_surjective a.val a.property
  simpa only [Fintype.card_fin, Nat.succ_le_succ_iff] using hc

lemma onlyIdentity {n : ℕ} (a : Surjection n n) : a = identity n := by
  have ha : StrictMono a.val :=
    a.val.monotone.strictMono_of_injective (Finite.injective_iff_surjective.mpr a.property)
  let e : Ordinal n ≃o Ordinal n :=
    ha.orderIsoOfSurjective a.val a.property
  have he : e = OrderIso.refl _ := Subsingleton.elim _ _
  apply Subtype.ext
  apply OrderHom.ext
  funext x
  exact congrArg (fun u : Ordinal n ≃o Ordinal n ↦ u x) he

lemma normalizedZeroOffDiagonal {m n : ℕ} {M : Type*} [Zero M] {v : Surjection m n → M}
    (h : m ≠ n) (hv : normalized v) : v = 0 := by
  classical
  funext a
  have hnm : n < m := lt_of_le_of_ne (surjectionIndexLe a) (Ne.symm h)
  have he : (identity n).val.comp a.val = a.val := by ext x; rfl
  have hzero := congrFun (hv n hnm a) (identity n)
  simpa [coface, he, a.property] using hzero

lemma normalizedOnDiagonal {n : ℕ} {M : Type*} [Zero M] (v : Surjection n n → M) :
    normalized v := by
  intro l hl q
  funext a
  exact False.elim ((not_le_of_gt hl) (surjectionIndexLe a))

lemma powerIsNonzeroAtItsIndex (n : ℕ) :
    Ideal.Quotient.mk (truncationIdeal n) (X ^ n) ≠ 0 := by
  intro h
  have hdvd : ((X : R) ^ (n + 1)) ∣ X ^ n :=
    Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hh := natDegree_le_of_dvd hdvd (pow_ne_zero _ X_ne_zero)
  rw [natDegree_X_pow, natDegree_X_pow] at hh
  omega

lemma totalVanishesOutsideZero (d : ℤ) (hd : d ≠ 0) (v : productTotal d)
    (q : Bidegree d) : v q = 0 := by
  have h := q.property
  apply Subtype.ext
  exact normalizedZeroOffDiagonal (by omega) (v q).property

lemma oneLevelPowerKills (m : ℕ) (v : (n : ℕ) → Surjection m n → Truncation n) :
    ((X : R) ^ (m + 1)) • v = 0 := by
  funext n a
  have hl : n + 1 ≤ m + 1 := Nat.succ_le_succ (surjectionIndexLe a)
  have hmk : Ideal.Quotient.mk (truncationIdeal n) (X ^ (m+1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (pow_dvd_pow _ hl))
  change Ideal.Quotient.mk (truncationIdeal n) (X ^ (m+1)) * v n a = 0
  rw [hmk, zero_mul]

lemma oneLevelLocalizesToZero (m : ℕ) (v : (n : ℕ) → Surjection m n → Truncation n) :
    LocalizedModule.mk (S := Submonoid.powers (X : R)) v 1 = 0 := by
  rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_eq_zero']
  exact ⟨⟨(X : R)^(m+1), ⟨m+1,rfl⟩⟩, oneLevelPowerKills m v⟩

def totalRepresentative : productTotal 0 := by
  rintro ⟨⟨m,n⟩, h⟩
  have he : n = m := by omega
  subst n
  exact ⟨fun _ ↦ 1, normalizedOnDiagonal _⟩

lemma totalLocalizationNonzero :
    LocalizedModule.mk (S := Submonoid.powers (X : R)) totalRepresentative 1 ≠ 0 := by
  intro h
  rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_eq_zero'] at h
  obtain ⟨s, hs⟩ := h
  obtain ⟨k, hk⟩ := s.property
  have hdiag := congrFun hs ⟨(k,k), sub_self (k : ℤ)⟩
  have ht := congrArg (fun v : normalizedSubmodule k k ↦ v.val (identity k)) hdiag
  change Ideal.Quotient.mk (truncationIdeal k) s.val * 1 = 0 at ht
  rw [mul_one, ← hk] at ht
  exact powerIsNonzeroAtItsIndex k ht

end

end OMA.S_mo_443459

open OMA.S_mo_443459

theorem OMA.solution : type_of% @OMA.S_mo_443459.main := by
  refine ⟨?_, ?_, oneLevelLocalizesToZero, ?_, totalRepresentative, totalLocalizationNonzero⟩
  · intro m n v
    exact cofaceIdentity v
  · intro m l r n f g v
    exact cofaceComposition f g v
  · intro d hd v
    funext q
    exact totalVanishesOutsideZero d hd v q
