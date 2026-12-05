import OMAStatements.S_oeis_a391282

-- Reduction oeis-a391282.R1 of A391282: Primitive e-semiproper perfect numbers: powerful numbers k for which A323309(k) = 2*k.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a391282_R1

open OMA.S_oeis_a391282

/-- Multiplication by the radical scales the unitary divisor sum into the
exponential semiproper divisor sum. -/
def H1 : Prop := ∀ m : ℕ, m ≠ 0 →
    eSemiproperSigma (m * rad m) =
      (∑ d ∈ m.divisors.filter (fun d => Nat.gcd d (m / d) = 1), d) * rad m

/-- The radical transform preserves the relative order of unitary perfect numbers. -/
def H2 : Prop := StrictMonoOn (fun m => m * rad m) (Set.ofPred UnitaryPerfect)

lemma rad_pos (k : ℕ) : 0 < rad k :=
  Finset.prod_pos (fun _ hp => Nat.pos_of_mem_primeFactors hp)

lemma rad_sq_dvd {k : ℕ} (h : Powerful k) : rad k ^ 2 ∣ k := by
  unfold rad
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    apply Nat.coprime_iff_isRelPrime.mp
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).2 hpq
  · exact fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

lemma rad_quotient {k : ℕ} (hk : 0 < k) (h : Powerful k) : rad (k / rad k) = rad k := by
  have hd : rad k ∣ k := Nat.prod_primeFactors_dvd k
  have hr₂ : rad k ∣ k / rad k :=
    Nat.dvd_div_of_mul_dvd (by simpa [sq] using rad_sq_dvd h)
  have hq : 0 < k / rad k := Nat.div_pos (Nat.le_of_dvd hk hd) (rad_pos k)
  have hs : (k / rad k).primeFactors = k.primeFactors := by
    apply Finset.Subset.antisymm
    · exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hk.ne'
    · simpa only [rad, Nat.primeFactors_prod_primeFactors] using Nat.primeFactors_mono hr₂ hq.ne'
  exact congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) hs

lemma scaled_powerful {u : ℕ} (hu : 0 < u) : Powerful (u * rad u) := by
  intro p hp hpu
  have hu' : p ∣ u := (hp.dvd_mul.mp hpu).elim id (fun h => h.trans (Nat.prod_primeFactors_dvd u))
  have hr : p ∣ rad u := Finset.dvd_prod_of_mem id (hp.mem_primeFactors hu' hu.ne')
  simpa [sq] using mul_dvd_mul hu' hr

lemma powerful_eq_scaled {k : ℕ} (hk : 0 < k) (h : Powerful k) : k / rad k * rad (k / rad k) = k := by
  rw [rad_quotient hk h]
  exact Nat.div_mul_cancel (Nat.prod_primeFactors_dvd k)

lemma term_iff_image (h : H1) (k : ℕ) :
    IsTerm k ↔ ∃ m, UnitaryPerfect m ∧ m * rad m = k := by
  constructor
  · rintro ⟨hk, hpow, hs⟩
    let m := k / rad k
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hk (Nat.prod_primeFactors_dvd k)) (rad_pos k)
    have heq : m * rad m = k := powerful_eq_scaled hk hpow
    refine ⟨m, ⟨hm, ?_⟩, heq⟩
    rw [← heq, h m hm.ne', ← Nat.mul_assoc] at hs
    exact Nat.eq_of_mul_eq_mul_right (rad_pos m) hs
  · rintro ⟨m, ⟨hm, hs⟩, rfl⟩
    exact ⟨Nat.mul_pos hm (rad_pos m), scaled_powerful hm, by
      rw [h m hm.ne', hs, Nat.mul_assoc]⟩

theorem nth_of_ordered_image {P Q : ℕ → Prop} {f : ℕ → ℕ} (h0 : f 0 = 0)
    (hImage : Set.ofPred Q = f '' Set.ofPred P) (hMono : StrictMonoOn f (Set.ofPred P))
    (n : ℕ) : Nat.nth Q n = f (Nat.nth P n) := by
  classical
  have hfin : (Set.ofPred Q).Finite ↔ (Set.ofPred P).Finite := by
    rw [hImage, Set.finite_image_iff hMono.injOn]
  have hcard (hq : (Set.ofPred Q).Finite) (hp : (Set.ofPred P).Finite) :
      hq.toFinset.card = hp.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hq, ← Set.ncard_eq_toFinset_card _ hp, hImage,
      hMono.injOn.ncard_image]
  have valid (k : ℕ) :
      (∀ hq : (Set.ofPred Q).Finite, k < hq.toFinset.card) ↔
        ∀ hp : (Set.ofPred P).Finite, k < hp.toFinset.card := by
    constructor
    · intro hk hp
      rw [← hcard (hfin.mpr hp) hp]
      exact hk (hfin.mpr hp)
    · intro hk hq
      rw [hcard hq (hfin.mp hq)]
      exact hk (hfin.mp hq)
  by_cases hn : ∀ hq : (Set.ofPred Q).Finite, n < hq.toFinset.card
  · symm
    apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (fun k => f (Nat.nth P k)) _ _ _ hn
    · intro y hy
      rw [hImage] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨k, hk, he⟩ := Nat.exists_lt_card_nth_eq (p := P) hx
      exact ⟨k, (valid k).mpr hk, congrArg f he⟩
    · intro k hk
      rw [hImage]
      exact ⟨_, Nat.nth_mem k ((valid k).mp hk), rfl⟩
    · intro i hi j hj hij
      exact hMono (Nat.nth_mem i ((valid i).mp hi)) (Nat.nth_mem j ((valid j).mp hj))
        (Nat.nth_lt_nth' hij ((valid j).mp hj))
  · push Not at hn
    obtain ⟨hq, hn⟩ := hn
    have hp := hfin.mp hq
    rw [Nat.nth_of_card_le hq hn, Nat.nth_of_card_le hp ((hcard hq hp) ▸ hn), h0]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391282.main := by
  intro hsum hmono n
  apply nth_of_ordered_image (f := fun m => m * rad m) (by simp) _ hmono
  ext k
  exact term_iff_image hsum k

end OMA.R_oeis_a391282_R1
