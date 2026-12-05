import OMAStatements.S_mo_231873
import Mathlib

namespace OMA.P_mo_231873

open Polynomial OMA.S_mo_231873

variable {F : Type} [Field F] [Fintype F]

theorem mem_monicDivisors {f : F[X]} (hf : f ≠ 0) (d : F[X]) :
    d ∈ monicDivisors f ↔ d.Monic ∧ d ∣ f := by
  classical
  unfold monicDivisors
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · rintro ⟨hm, hd⟩
    refine ⟨⟨fun i => d.coeff i, ?_⟩, hm, hd⟩
    have hdeg : d.natDegree < f.natDegree + 1 := Nat.lt_succ_of_le (natDegree_le_of_dvd hd hf)
    rw [Fin.sum_univ_eq_sum_range (fun i => C (d.coeff i) * X ^ i)]
    exact (as_sum_range_C_mul_X_pow' d hdeg).symm

theorem card_quot {d : F[X]} (hd : d ≠ 0) :
    Nat.card (F[X] ⧸ Ideal.span {d}) = Fintype.card F ^ d.natDegree := by
  have : Module.Finite F (F[X] ⧸ Ideal.span {d}) := (AdjoinRoot.powerBasis hd).finite
  have : Finite (F[X] ⧸ Ideal.span {d}) := Module.finite_of_finite F
  let := Fintype.ofFinite (F[X] ⧸ Ideal.span {d})
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F),
    finrank_quotient_span_eq_natDegree]

theorem dvd_pow_card_sub {P : F[X]} (hP : Irreducible P) (a : F[X]) :
    P ∣ a ^ (Fintype.card F ^ P.natDegree) - a := by
  have := Fact.mk hP
  have : Module.Finite F (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite F
  let := Fintype.ofFinite (AdjoinRoot P)
  have hc : Fintype.card (AdjoinRoot P) = Fintype.card F ^ P.natDegree := by
    rw [Fintype.card_eq_nat_card]
    exact card_quot hP.ne_zero
  have h := FiniteField.pow_card (AdjoinRoot.mk P a)
  rw [hc, ← map_pow] at h
  exact AdjoinRoot.mk_eq_mk.1 h

theorem key {P : F[X]} (hP : Irreducible P) (a : F[X]) (E n : ℕ)
    (hn : P.natDegree * (E - 1) ≤ n) :
    P ^ E ∣ a ^ (Fintype.card F ^ (n + P.natDegree)) - a ^ (Fintype.card F ^ n) := by
  obtain ⟨p, hchar⟩ := CharP.exists F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨r, -, hr⟩ := FiniteField.card F p
  have h1 : a ^ (Fintype.card F ^ (n + P.natDegree)) - a ^ (Fintype.card F ^ n) =
      (a ^ (Fintype.card F ^ P.natDegree) - a) ^ (p ^ ((r : ℕ) * n)) := by
    rw [sub_pow_char_pow, pow_mul, ← hr, ← pow_mul, ← pow_add, add_comm]
  rw [h1]
  have hk : 0 < P.natDegree := hP.natDegree_pos
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hE : E ≤ p ^ ((r : ℕ) * n) := by
    rw [pow_mul, ← hr]
    have h2 : E - 1 ≤ n := by nlinarith
    have h3 : E ≤ 2 ^ (E - 1) := by
      rcases Nat.eq_zero_or_pos E with h | h
      · simp [h]
      · have := Nat.lt_two_pow_self (n := E - 1)
        omega
    calc E ≤ 2 ^ (E - 1) := h3
      _ ≤ Fintype.card F ^ (E - 1) := Nat.pow_le_pow_left hq _
      _ ≤ Fintype.card F ^ n := Nat.pow_le_pow_right (by omega) h2
  exact (pow_dvd_pow P hE).trans (pow_dvd_pow_of_dvd (dvd_pow_card_sub hP a) _)

omit [Fintype F] in
theorem mu_mul {P g : F[X]} (hP : Irreducible P) (hg : g ≠ 0) (hPg : ¬ P ∣ g) :
    mu (P * g) = - mu g := by
  have hsq : Squarefree (P * g) ↔ Squarefree g := by
    rw [squarefree_mul_iff]
    exact ⟨fun h => h.2.2, fun h => ⟨(hP.coprime_iff_not_dvd.2 hPg).isRelPrime, hP.squarefree, h⟩⟩
  classical
  unfold mu
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hP.ne_zero hg,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hP]
  by_cases h : Squarefree g
  · rw [if_pos (hsq.2 h), if_pos h, Multiset.card_add, Multiset.card_singleton, pow_add]
    ring
  · rw [if_neg (fun h' => h (hsq.1 h')), if_neg h]
    ring

omit [Fintype F] in
theorem mu_eq_zero {P g : F[X]} (hP : ¬ IsUnit P) (h : P * P ∣ g) : mu g = 0 := by
  classical
  unfold mu
  rw [if_neg]
  intro hs
  exact hP (hs P h)

theorem core {f P : F[X]} (a : F[X]) (hf : f ≠ 0) (hP : Irreducible P) (hPm : P.Monic) {E : ℕ}
    (hE0 : 0 < E) (hE : P ^ E ∣ f) (hE1 : ¬ P ^ (E + 1) ∣ f) :
    P ^ E ∣ ∑ d ∈ monicDivisors f, (mu (f / d) : F[X]) * a ^ (Fintype.card F ^ d.natDegree) := by
  classical
  have hP0 : P ≠ 0 := hP.ne_zero
  have hPu : ¬ IsUnit P := hP.not_isUnit
  have hmem := mem_monicDivisors hf
  have hne : ∀ d, d ∣ f → d ≠ 0 := fun d hd h => hf (by rw [h] at hd; exact zero_dvd_iff.1 hd)
  have hfd : ∀ d, d ∣ f → d * (f / d) = f := fun d hd => EuclideanDomain.mul_div_cancel' (hne d hd) hd
  have F3 : ∀ d, d ∣ f → P ^ E ∣ d → ¬ P ∣ f / d := by
    intro d hd hPd hc
    apply hE1
    rw [← hfd d hd, pow_succ]
    exact mul_dvd_mul hPd hc
  have F4 : ∀ d, d ∣ f → ¬ P ^ E ∣ d → P ∣ f / d := by
    intro d hd hPd
    by_contra hc
    apply hPd
    have hcop : IsCoprime (P ^ E) (f / d) := ((hP.coprime_iff_not_dvd).2 hc).pow_left
    have : P ^ E ∣ d * (f / d) := by rwa [hfd d hd]
    exact hcop.dvd_of_dvd_mul_right this
  have F5 : ∀ d, d ∣ f → ¬ P ^ E ∣ d * P → P * P ∣ f / d := by
    intro d hd hPd
    have hnd : ¬ P ^ E ∣ d := fun h => hPd (h.mul_right P)
    obtain ⟨h, hh⟩ := F4 d hd hnd
    have : P ∣ h := by
      by_contra hc
      apply hPd
      have hcop : IsCoprime (P ^ E) h := ((hP.coprime_iff_not_dvd).2 hc).pow_left
      apply hcop.dvd_of_dvd_mul_right
      have : P ^ E ∣ d * (f / d) := by rwa [hfd d hd]
      rwa [hh, ← mul_assoc] at this
    rw [hh]
    exact mul_dvd_mul_left P this
  have hdPf : ∀ d, d ∣ f → ¬ P ^ E ∣ d → d * P ∣ f := by
    intro d hd hnd
    obtain ⟨h, hh⟩ := F4 d hd hnd
    exact ⟨h, by rw [mul_assoc, ← hh, hfd d hd]⟩
  set q := Fintype.card F with hq
  set t : F[X] → F[X] := fun d => (mu (f / d) : F[X]) * a ^ (q ^ d.natDegree) with ht
  have pair : ∀ d', d' * P ∣ f → P ^ E ∣ d' * P →
      Ideal.Quotient.mk (Ideal.span {P ^ E}) (t (d' * P)) +
        Ideal.Quotient.mk (Ideal.span {P ^ E}) (t d') = 0 := by
    intro d' hd hPd
    have hd'0 : d' ≠ 0 := fun h => hne _ hd (by rw [h, zero_mul])
    have hdiv : f / d' = P * (f / (d' * P)) := by
      obtain ⟨c, hc⟩ := hd
      rw [hc, mul_assoc, mul_div_cancel_left₀ _ hd'0, ← mul_assoc,
        mul_div_cancel_left₀ _ (mul_ne_zero hd'0 hP0)]
    have hc0 : f / (d' * P) ≠ 0 := by
      intro h
      have := hfd _ hd
      rw [h, mul_zero] at this
      exact hf this.symm
    have hmu : mu (f / d') = - mu (f / (d' * P)) := by
      rw [hdiv]
      exact mu_mul hP hc0 (F3 _ hd hPd)
    have hdeg : (d' * P).natDegree = d'.natDegree + P.natDegree := natDegree_mul hd'0 hP0
    have hlow : P.natDegree * (E - 1) ≤ d'.natDegree := by
      have h1 : P ^ (E - 1) ∣ d' := by
        have : P ^ (E - 1) * P ∣ d' * P := by rwa [← pow_succ, Nat.sub_add_cancel hE0]
        exact (mul_dvd_mul_iff_right hP0).1 this
      have := natDegree_le_of_dvd h1 hd'0
      rw [natDegree_pow] at this
      linarith [mul_comm (E - 1) P.natDegree]
    have K := key hP a E d'.natDegree hlow
    have heq : t (d' * P) + t d' = (mu (f / (d' * P)) : F[X]) *
        (a ^ (q ^ (d'.natDegree + P.natDegree)) - a ^ (q ^ d'.natDegree)) := by
      simp only [ht, hmu, hdeg]
      push_cast
      ring
    rw [← map_add, heq, Ideal.Quotient.eq_zero_iff_dvd]
    exact dvd_mul_of_dvd_right K _
  rw [← Ideal.Quotient.eq_zero_iff_dvd, map_sum]
  show ∑ d ∈ monicDivisors f, Ideal.Quotient.mk (Ideal.span {P ^ E}) (t d) = 0
  have hPdvd : ∀ d, P ^ E ∣ d → P ∣ d := fun d h => (dvd_pow_self P hE0.ne').trans h
  have hdP : ∀ d, P ^ E ∣ d → d / P * P = d := fun d h => by
    rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' hP0 (hPdvd d h)
  have hnot : ∀ d, d ∣ f → P ^ E ∣ d → ¬ P ^ E ∣ d / P := by
    intro d hd h1 h2
    apply hE1
    rw [pow_succ]
    exact (mul_dvd_mul_right h2 P).trans ((hdP d h1).symm ▸ hd)
  have ht0 : ∀ d, d ∣ f → ¬ P ^ E ∣ d * P → t d = 0 := by
    intro d hd h2
    simp only [ht, mu_eq_zero hPu (F5 d hd h2), Int.cast_zero, zero_mul]
  refine Finset.sum_involution
    (fun d _ => if P ^ E ∣ d then d / P else if P ^ E ∣ d * P then d * P else d) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hdm, hdf⟩ := (hmem d).1 hd
    by_cases h1 : P ^ E ∣ d
    · simp only [if_pos h1]
      have := pair (d / P) (by rwa [hdP d h1]) (by rwa [hdP d h1])
      rw [hdP d h1] at this
      exact this
    · by_cases h2 : P ^ E ∣ d * P
      · simp only [if_neg h1, if_pos h2]
        rw [add_comm]
        exact pair d (hdPf d hdf h1) h2
      · simp only [if_neg h1, if_neg h2, ht0 d hdf h2, map_zero, add_zero]
  · intro d hd hnz
    obtain ⟨hdm, hdf⟩ := (hmem d).1 hd
    have hd0 := hne d hdf
    by_cases h1 : P ^ E ∣ d
    · simp only [if_pos h1]
      intro h
      have := hdP d h1
      rw [h] at this
      exact hPu (by rw [(mul_eq_left₀ hd0).1 this]; exact isUnit_one)
    · by_cases h2 : P ^ E ∣ d * P
      · simp only [if_neg h1, if_pos h2]
        intro h
        exact hPu (by rw [(mul_eq_left₀ hd0).1 h]; exact isUnit_one)
      · exact absurd (by rw [ht0 d hdf h2, map_zero]) hnz
  · intro d hd
    obtain ⟨hdm, hdf⟩ := (hmem d).1 hd
    rw [hmem]
    by_cases h1 : P ^ E ∣ d
    · simp only [if_pos h1]
      refine ⟨hPm.of_mul_monic_right (by rw [hdP d h1]; exact hdm), ?_⟩
      exact (Dvd.intro _ (hdP d h1)).trans hdf
    · by_cases h2 : P ^ E ∣ d * P
      · simp only [if_neg h1, if_pos h2]
        exact ⟨hdm.mul hPm, hdPf d hdf h1⟩
      · simp only [if_neg h1, if_neg h2]
        exact ⟨hdm, hdf⟩
  · intro d hd
    obtain ⟨hdm, hdf⟩ := (hmem d).1 hd
    by_cases h1 : P ^ E ∣ d
    · simp only [if_pos h1]
      rw [if_neg (hnot d hdf h1), if_pos (by rw [hdP d h1]; exact h1)]
      exact hdP d h1
    · by_cases h2 : P ^ E ∣ d * P
      · simp only [if_neg h1, if_pos h2]
        exact mul_div_cancel_right₀ d hP0
      · simp only [if_neg h1, if_neg h2]

theorem solution' : ∀ (F : Type) [Field F] [Fintype F] (f a : F[X]), f ≠ 0 →
    f ∣ ∑ d ∈ monicDivisors f,
      (mu (f / d) : F[X]) * a ^ Nat.card (F[X] ⧸ Ideal.span {d}) := by
  intro F _ _ f a hf
  classical
  rw [Finset.sum_congr rfl (fun d hd => by
    rw [card_quot ((mem_monicDivisors hf d).1 hd).1.ne_zero])]
  set N := UniqueFactorizationMonoid.normalizedFactors f with hN
  have hirr : ∀ x ∈ N, Irreducible x := fun x hx =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor x hx
  have hmon : ∀ x ∈ N, x.Monic := fun x hx => by
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor x hx]
    exact monic_normalize (hirr x hx).ne_zero
  refine (UniqueFactorizationMonoid.prod_normalizedFactors hf).symm.dvd.trans ?_
  rw [Finset.prod_multiset_count]
  apply Finset.prod_dvd_of_coprime
  · intro P hP Q hQ hPQ
    rw [Finset.mem_coe, Multiset.mem_toFinset] at hP hQ
    apply IsCoprime.pow
    refine ((hirr P hP).coprime_iff_not_dvd).2 (fun h => hPQ ?_)
    exact eq_of_monic_of_associated (hmon P hP) (hmon Q hQ)
      ((hirr P hP).associated_of_dvd (hirr Q hQ) h)
  · intro P hP
    rw [Multiset.mem_toFinset] at hP
    have hpos : 0 < N.count P := Multiset.count_pos.2 hP
    have hm := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors (hirr P hP) hf
    rw [UniqueFactorizationMonoid.normalize_normalized_factor P hP] at hm
    refine core a hf (hirr P hP) (hmon P hP) hpos ?_ ?_
    · rw [pow_dvd_iff_le_emultiplicity, hm]
    · have hlt : ¬ ((N.count P + 1 : ℕ) : ℕ∞) ≤ (N.count P : ℕ∞) := by
        norm_cast
        omega
      rw [pow_dvd_iff_le_emultiplicity, hm]
      exact hlt

end OMA.P_mo_231873

theorem OMA.solution : type_of% @OMA.S_mo_231873.main := OMA.P_mo_231873.solution'
