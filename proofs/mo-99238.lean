import OMAStatements.S_mo_99238

namespace OMA.P99238

open Finset in
/-- Key step: if `p, b` lie in a proper ideal `P`, `p` is prime and `p` does not divide `b`, then
no form `∑ g i * b ^ i * p ^ (N - i)` (homogeneous of degree `N`) equals `p ^ k` with `k < N`. -/
theorem key {R : Type} [CommRing R] [IsDomain R] (P : Ideal R) (hP : P ≠ ⊤) {p b : R}
    (hpP : p ∈ P) (hbP : b ∈ P) (hp : Prime p) (hpb : ¬ p ∣ b) :
    ∀ N k : ℕ, k < N → ∀ g : ℕ → R,
      ∑ i ∈ range (N + 1), g i * b ^ i * p ^ (N - i) = p ^ k → False := by
  intro N
  induction N with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk g hsum
    cases k with
    | zero =>
      apply hP
      rw [Ideal.eq_top_iff_one, ← pow_zero p, ← hsum]
      apply Ideal.sum_mem
      intro i hi
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h
        exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem P hpP _ (by omega))
      · exact Ideal.mul_mem_right _ _
          (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem P hbP _ h))
    | succ k' =>
      have hA : ∑ i ∈ range (n + 1), g i * b ^ i * p ^ (n + 1 - i) =
          p * ∑ i ∈ range (n + 1), g i * b ^ i * p ^ (n - i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        have hin : i ≤ n := by simp at hi; omega
        rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]
        ring
      rw [sum_range_succ, hA, Nat.sub_self, pow_zero, mul_one] at hsum
      set A := ∑ i ∈ range (n + 1), g i * b ^ i * p ^ (n - i) with hAdef
      have hdvd : p ∣ g (n + 1) * b ^ (n + 1) := by
        refine ⟨p ^ k' - A, ?_⟩
        have : g (n + 1) * b ^ (n + 1) = p ^ (k' + 1) - p * A := by
          rw [← hsum]; ring
        rw [this, pow_succ]; ring
      rcases hp.dvd_or_dvd hdvd with h | h
      · obtain ⟨h0, hh⟩ := h
        have hcan : p * (A + h0 * b ^ (n + 1)) = p * p ^ k' := by
          rw [← pow_succ', ← hsum, hh]; ring
        have h2 := mul_left_cancel₀ hp.ne_zero hcan
        have hn : 0 < n := by omega
        apply ih k' (by omega) (fun i => if i = n then g n + h0 * b else g i)
        rw [← h2, sum_range_succ, if_pos rfl, Nat.sub_self, pow_zero, mul_one, hAdef,
          sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        have hrest : ∑ x ∈ range n, (if x = n then g n + h0 * b else g x) * b ^ x * p ^ (n - x)
            = ∑ x ∈ range n, g x * b ^ x * p ^ (n - x) := by
          apply sum_congr rfl
          intro x hx
          have : x ≠ n := by simp at hx; omega
          rw [if_neg this]
        rw [hrest]
        ring
      · exact hpb (hp.dvd_of_dvd_pow h)

end OMA.P99238

open OMA.S_mo_99238 OMA.P99238 in
theorem OMA.solution : type_of% @OMA.S_mo_99238.main := by
  intro R _ _ _ hS
  refine IsPrincipalIdealRing.of_prime (fun P hP => ?_)
  by_contra hnp
  have hne : P ≠ ⊥ := by
    rintro rfl
    exact hnp bot_isPrincipal
  obtain ⟨p, hpP, hp⟩ := hP.exists_mem_prime_of_ne_bot hne
  have hex : ∃ b ∈ P, ¬ p ∣ b := by
    by_contra h
    push_neg at h
    apply hnp
    refine ⟨⟨p, le_antisymm (fun x hx => Ideal.mem_span_singleton.2 (h x hx)) ?_⟩⟩
    exact (Ideal.span_singleton_le_iff_mem _).2 hpP
  obtain ⟨b, hbP, hpb⟩ := hex
  have hinj := IsFractionRing.injective R (FractionRing R)
  have hp0 : algebraMap R (FractionRing R) p ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 hp.ne_zero
  set t : FractionRing R := algebraMap R (FractionRing R) b / algebraMap R (FractionRing R) p
    with ht
  have hSne : Algebra.adjoin R {t} ≠ ⊥ := by
    intro h
    have hmem : t ∈ (⊥ : Subalgebra R (FractionRing R)) :=
      h ▸ Algebra.subset_adjoin (Set.mem_singleton t)
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 hmem
    apply hpb
    refine ⟨c, ?_⟩
    apply hinj
    rw [map_mul, hc, ht]
    field_simp
  obtain ⟨r, hr, hru⟩ := hS _ hSne
  obtain ⟨s, hs⟩ := hru.exists_right_inv
  have hs' : algebraMap R (FractionRing R) r * (s : FractionRing R) = 1 := by
    have := congrArg Subtype.val hs
    simpa using this
  have hsmem : (s : FractionRing R) ∈ (Polynomial.aeval (R := R) t).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact s.2
  obtain ⟨g, hg0⟩ := hsmem
  have hg : Polynomial.aeval t g = (s : FractionRing R) := hg0
  set N := g.natDegree with hN
  set v : R := ∑ i ∈ Finset.range (N + 1), g.coeff i * b ^ i * p ^ (N - i) with hvdef
  have hv : algebraMap R (FractionRing R) v =
      (s : FractionRing R) * algebraMap R (FractionRing R) p ^ N := by
    rw [← hg, Polynomial.aeval_eq_sum_range, Finset.sum_mul, hvdef, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hiN : i ≤ N := by simp at hi; omega
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, ht, div_pow,
      show N = i + (N - i) by omega, pow_add]
    rw [show i + (N - i) - i = N - i by omega]
    field_simp
  have hrv : r * v = p ^ N := by
    apply hinj
    rw [map_mul, hv, ← mul_assoc, hs', one_mul, map_pow]
  obtain ⟨i, hiN, hassoc⟩ := (dvd_prime_pow hp N).1 ⟨v, hrv.symm⟩
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hassoc
    exact hr (associated_one_iff_isUnit.1 hassoc)
  obtain ⟨u, hu⟩ := hassoc
  have h1 : p ^ i * (v * ↑u⁻¹) = p ^ i * p ^ (N - i) := by
    calc p ^ i * (v * ↑u⁻¹) = (r * ↑u) * v * ↑u⁻¹ := by rw [hu]; ring
      _ = (r * v) * (↑u * ↑u⁻¹) := by ring
      _ = p ^ N := by rw [hrv, Units.mul_inv, mul_one]
      _ = p ^ i * p ^ (N - i) := by rw [← pow_add, Nat.add_sub_cancel' hiN]
  have h2 := mul_left_cancel₀ (pow_ne_zero i hp.ne_zero) h1
  apply key P hP.ne_top hpP hbP hp hpb N (N - i) (by omega) (fun j => g.coeff j * ↑u⁻¹)
  rw [← h2, hvdef, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring
