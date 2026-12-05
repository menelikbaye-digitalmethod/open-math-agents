import OMAStatements.S_arxiv_2502_02143

/-!
Proof (Doğa Özden and Claude) of Lemma 4.2 of arXiv:2502.02143 (R. Zhang).

Following the paper: for `r = 0` take `t = 0`. Otherwise write `ℓ = gcd(r, k)`, `r = ℓ r'`,
`k = ℓ k'` with `gcd(k', r') = 1`, and use Dirichlet's theorem
(`Nat.forall_exists_prime_gt_and_eq_mod`) to pick `t` with `p = k' + r' t` a prime larger than
`|k^2 d − r s| + |r^2 − 1|`. Then `k + r t = ℓ p`; `ℓ` is coprime to `r^2 − 1` and to
`s + 2ktd + rt^2 d ≡ s (mod ℓ)`, `p` does not divide `r^2 − 1`, and if `p` divided
`X = s + 2ktd + rt^2 d` then from `r X = d (k + r t)^2 − (k^2 d − r s)` it would divide
`0 < k^2 d − r s < p`.
-/

namespace OMA.P2502_02143

theorem main_proof : ∀ r k s d : ℤ, Int.gcd (Int.gcd r k : ℤ) s = 1 → r ≠ 1 → r ≠ -1 →
    0 < k ^ 2 * d - r * s →
    ∃ t : ℤ, Int.gcd ((r ^ 2 - 1) * (s + 2 * k * t * d + r * t ^ 2 * d)) (k + r * t) = 1 := by
  intro r k s d hg hr1 hr2 hm
  have hgc : IsCoprime ((Int.gcd r k : ℤ)) s := Int.isCoprime_iff_gcd_eq_one.mpr hg
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨0, ?_⟩
    have h0 : IsCoprime |k| s := by simpa using hgc
    have : IsCoprime k s := by
      rcases abs_choice k with h | h <;> rw [h] at h0
      · exact h0
      · exact (IsCoprime.neg_left_iff _ _).mp h0
    rw [← Int.isCoprime_iff_gcd_eq_one]
    simpa using this.symm.neg_left
  set ℓ : ℤ := (Int.gcd r k : ℤ) with hℓ
  have hℓpos : 0 < ℓ := by
    rw [hℓ]; exact_mod_cast Int.gcd_pos_of_ne_zero_left k hr0
  obtain ⟨r', hr'⟩ : ℓ ∣ r := Int.gcd_dvd_left r k
  obtain ⟨k', hk'⟩ : ℓ ∣ k := Int.gcd_dvd_right r k
  have hr'0 : r' ≠ 0 := by rintro rfl; simp at hr'; exact hr0 hr'
  have hcop : IsCoprime k' r' := by
    have h1 := Int.gcd_div_gcd_div_gcd (i := r) (j := k) (Int.gcd_pos_of_ne_zero_left k hr0)
    have e1 : r / ℓ = r' := by rw [hr']; exact Int.mul_ediv_cancel_left _ hℓpos.ne'
    have e2 : k / ℓ = k' := by rw [hk']; exact Int.mul_ediv_cancel_left _ hℓpos.ne'
    rw [hℓ] at e1 e2
    rw [e1, e2] at h1
    exact (Int.isCoprime_iff_gcd_eq_one.mpr h1).symm
  set m := k ^ 2 * d - r * s with hmdef
  set q : ℕ := r'.natAbs with hq
  have hq0 : q ≠ 0 := by simpa [hq] using hr'0
  have : NeZero q := ⟨hq0⟩
  have hr'q : ((r' : ℤ) : ZMod q) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hq]
  have hunit : IsUnit ((k' : ZMod q)) := by
    obtain ⟨u, v, huv⟩ := hcop
    have := congrArg (fun x : ℤ => (x : ZMod q)) huv
    simp only [Int.cast_add, Int.cast_mul, hr'q, mul_zero, add_zero, Int.cast_one] at this
    exact IsUnit.of_mul_eq_one (u : ZMod q) (by rw [mul_comm]; exact this)
  obtain ⟨p, hpN, hp, hpk⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (m.natAbs + (r ^ 2 - 1).natAbs)
  have hdv : (q : ℤ) ∣ (p : ℤ) - k' := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simpa using hpk.symm
  have hdv' : r' ∣ (p : ℤ) - k' := by
    have : (q : ℤ) = |r'| := by simp [hq]
    rw [this] at hdv; exact (abs_dvd _ _).mp hdv
  obtain ⟨t, ht⟩ := hdv'
  refine ⟨t, ?_⟩
  have hB : k + r * t = ℓ * p := by rw [hk', hr']; linear_combination (-ℓ) * ht
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpgt : (m.natAbs + (r ^ 2 - 1).natAbs : ℤ) < p := by exact_mod_cast hpN
  have hmabs : (m.natAbs : ℤ) = m := by rw [Int.natAbs_of_nonneg hm.le]
  have hA1 : IsCoprime (r ^ 2 - 1) (k + r * t) := by
    rw [hB]
    apply IsCoprime.mul_right
    · exact ⟨-1, r' * r, by rw [hr']; ring⟩
    · apply IsCoprime.symm
      rw [Prime.coprime_iff_not_dvd hpZ]
      intro hd
      have hne : r ^ 2 - 1 ≠ 0 := by
        intro h
        have : (r - 1) * (r + 1) = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h | h
        · exact hr1 (by linarith)
        · exact hr2 (by linarith)
      have := Int.natAbs_le_of_dvd_ne_zero hd hne
      have h2 : ((r ^ 2 - 1).natAbs : ℤ) < p := by omega
      simp at this
      omega
  have hA2 : IsCoprime (s + 2 * k * t * d + r * t ^ 2 * d) (k + r * t) := by
    rw [hB]
    apply IsCoprime.mul_right
    · have : s + 2 * k * t * d + r * t ^ 2 * d = s + ℓ * (2 * k' * t * d + r' * t ^ 2 * d) := by
        rw [hk', hr']; ring
      rw [this]
      exact (IsCoprime.add_mul_left_left_iff).mpr hgc.symm
    · apply IsCoprime.symm
      rw [Prime.coprime_iff_not_dvd hpZ]
      intro hd
      have key : r * (s + 2 * k * t * d + r * t ^ 2 * d) = d * (k + r * t) ^ 2 - m := by
        rw [hmdef]; ring
      have h1 : (p : ℤ) ∣ d * (k + r * t) ^ 2 := by
        rw [hB]; exact ⟨d * ℓ ^ 2 * p, by ring⟩
      have h2 : (p : ℤ) ∣ m := by
        have := (Dvd.dvd.mul_left hd r)
        rw [key] at this
        have := (Int.dvd_sub h1 this)
        simpa using this
      have := Int.le_of_dvd hm h2
      omega
  rw [← Int.isCoprime_iff_gcd_eq_one]
  exact hA1.mul_left hA2

end OMA.P2502_02143

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02143.main := OMA.P2502_02143.main_proof
