import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3

/-! Two successive shifted-prime divisibilities give a map from non-Mersenne primes
to odd prime divisors. Bounds on its image and fibers control their total number. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R1

/-- Bound a family of paths from q through distinct p to distinct odd primes. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
    ∀ T ⊆ (1 + q).primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
    ∀ f : ℕ → ℕ, Set.InjOn f T →
    (∀ p ∈ T, f p ∈ (1 + p).primeFactors.erase 2) → T.card ≤ A

/-- Bound the multiplicity with which paths from q can reach one odd prime r. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
    ∀ r : ℕ, r.Prime → r ≠ 2 →
    ((1 + q).primeFactors.filter
      (fun p => (p ≠ 2 ∧ n.factorization p = 1) ∧ r ∣ 1 + p)).card ≤ B

/-- Bound the exceptional Mersenne prime divisors among the children of q. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
    ((1 + q).primeFactors.filter
      (fun p => (p ≠ 2 ∧ n.factorization p = 1) ∧ (1 + p).primeFactors.erase 2 = ∅)).card ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨B * A + C, ?_⟩
  intro n hn q hq hodd hsimple
  let S := (1 + q).primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let P := fun p : ℕ => (1 + p).primeFactors.erase 2
  let T := S.filter (fun p => (P p).Nonempty)
  let f := fun p => if h : (P p).Nonempty then h.choose else 0
  have hf (p) (hp : p ∈ T) : f p ∈ P p := by
    have h := (Finset.mem_filter.mp hp).2
    simpa [f, h] using h.choose_spec
  have hsurj : (T : Set ℕ).SurjOn f (T.image f) := by
    rw [Finset.coe_image]
    exact (T : Set ℕ).surjOn_image f
  obtain ⟨U, hUT, hInj, hImg⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hsurj
  have himage : (T.image f).card ≤ A := by
    rw [← hImg, Finset.card_image_of_injOn hInj]
    exact hA n hn q hq hodd hsimple U
      (fun p hp => (Finset.mem_filter.mp (hUT hp)).1) f hInj
      (fun p hp => hf p (hUT hp))
  have hT : T.card ≤ B * A := by
    apply le_trans (Finset.card_le_mul_card_image T B ?_) (Nat.mul_le_mul_left B himage)
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hne, hfac⟩ := Finset.mem_erase.mp (hf p hp)
    apply le_trans (Finset.card_le_card ?_)
      (hB n hn q hq hodd hsimple _ (Nat.prime_of_mem_primeFactors hfac) hne)
    intro x hx
    obtain ⟨hxT, heq⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxq, hxs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hxT).1
    exact Finset.mem_filter.mpr ⟨hxq, hxs, heq ▸
      Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (hf x hxT)).2⟩
  have hrest : (S.filter (fun p => ¬ (P p).Nonempty)).card ≤ C := by
    simpa [S, P, Finset.filter_filter, Finset.not_nonempty_iff_eq_empty] using
      hC n hn q hq hodd hsimple
  have hsum := Finset.card_filter_add_card_filter_not (s := S) (fun p => (P p).Nonempty)
  change S.card ≤ B * A + C
  rw [← hsum]
  exact Nat.add_le_add hT hrest

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R1
