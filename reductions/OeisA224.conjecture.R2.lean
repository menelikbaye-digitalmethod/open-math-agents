import FormalConjectures.OEIS.«224»
import Mathlib

/-!
A collision in the first half of the square-residue inputs puts every
odd composite candidate below the prime square count. Its quotient
must then exceed four. The quotient determines a quadratic congruence
modulo the square of every divisor of the input. The hypotheses separate
prime-power square counts or predecessors and the two types of remaining input.

The odd-prime and even-input arguments are from the merged R1 reduction.
-/

namespace OMA.R_OeisA224_conjecture_R2

open OeisA224 Finset

lemma two_le_a (n : ℕ) (hn : 2 ≤ n) : 2 ≤ OeisA224.a n := by
  unfold OeisA224.a
  rw [if_neg (by omega)]
  have h0 : 0 ∈ (Finset.range n).image (fun k : ℕ => k ^ 2 % n) :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have h1 : 1 ∈ (Finset.range n).image (fun k : ℕ => k ^ 2 % n) :=
    Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by
      simp only [one_pow]; exact Nat.mod_eq_of_lt (by omega)⟩
  have hsub : ({0, 1} : Finset ℕ) ⊆ (Finset.range n).image (fun k : ℕ => k ^ 2 % n) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h0
    · exact h1
  have := Finset.card_le_card hsub
  simpa using this

lemma even_fails (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    ¬ n ^ 2 ≡ 1 [MOD OeisA224.a n * (OeisA224.a n - 1)] := by
  intro h
  have h2 : 2 ∣ OeisA224.a n * (OeisA224.a n - 1) := by
    have := Nat.even_mul_pred_self (OeisA224.a n)
    exact even_iff_two_dvd.mp this
  have h' : n ^ 2 ≡ 1 [MOD 2] := Nat.ModEq.of_dvd h2 h
  obtain ⟨r, rfl⟩ := he
  unfold Nat.ModEq at h'
  have : (r + r) ^ 2 % 2 = 0 := by
    have : (r + r) ^ 2 = 2 * (2 * r * r) := by ring
    rw [this]; simp
  omega

lemma card_squares_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    OeisA224.a p = (p + 1) / 2 := by
  have := Fact.mk hp
  have hp3 : 3 ≤ p := by
    have := hp.two_le; rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact ⟨p / 2, by omega⟩
  unfold OeisA224.a
  rw [if_neg (by omega)]
  have key : ∀ x y : ℕ, x ^ 2 % p = y ^ 2 % p ↔ ((x : ZMod p)) ^ 2 = ((y : ZMod p)) ^ 2 := by
    intro x y
    rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
    push_cast; rfl
  have himg : (Finset.range p).image (fun k : ℕ => k ^ 2 % p) =
      (Finset.range (m + 1)).image (fun k : ℕ => k ^ 2 % p) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hk
      by_cases hkm : k ≤ m
      · exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      · refine Finset.mem_image.mpr ⟨p - k, Finset.mem_range.mpr (by omega), ?_⟩
        rw [key]
        rw [Nat.cast_sub hk.le, ZMod.natCast_self]
        ring
    · apply Finset.image_subset_image
      intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
  rw [himg, Finset.card_image_of_injOn, Finset.card_range]
  · omega
  · intro x hx y hy hxy
    simp only [Finset.coe_range, Set.mem_Iio] at hx hy
    have h := (key x y).mp hxy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · have := (ZMod.natCast_eq_natCast_iff' x y p).mp h
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    · have h' : ((x + y : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
        push_cast; rw [h]; ring
      have := (ZMod.natCast_eq_natCast_iff' (x + y) 0 p).mp h'
      rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at this
      omega

lemma prime_holds (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    p ^ 2 ≡ 1 [MOD OeisA224.a p * (OeisA224.a p - 1)] := by
  rw [card_squares_prime p hp hp2]
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact ⟨p / 2, by omega⟩
  subst hm
  have e1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [e1, Nat.add_sub_cancel]
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (by nlinarith)]
  refine ⟨4, ?_⟩
  have : (2 * m + 1) ^ 2 = 4 * ((m + 1) * m) + 1 := by ring
  rw [this, Nat.add_sub_cancel]
  ring

private lemma composite_count_bound (n : ℕ) (hn : 2 ≤ n) (ho : Odd n)
    (hcomposite : ¬ n.Prime) : 2 * a n + 1 ≤ n := by
  obtain ⟨m, hm⟩ := ho
  let f (k : ℕ) := k^2 % n
  let half := Finset.range (m + 1)
  have half_image : (Finset.range n).image f = half.image f := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_range] at hk
      by_cases hkm : k ≤ m
      · exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      · refine Finset.mem_image.mpr ⟨n - k, Finset.mem_range.mpr (by omega), ?_⟩
        change (n-k)^2 ≡ k^2 [MOD n]
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast [hk.le]
        rw [ZMod.natCast_self]
        ring
    · apply Finset.image_subset_image
      intro k hk
      change k ∈ Finset.range (m + 1) at hk
      rw [Finset.mem_range] at hk ⊢
      omega
  obtain ⟨p, q, hp, hq, hpq⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hcomposite
  have hp2 : 2 ≤ p := by
    by_contra! h
    interval_cases p <;> simp_all
  have hq2 : 2 ≤ q := by
    by_contra! h
    interval_cases q <;> simp_all
  have hpqOdd : Odd (p*q) := by rw [hpq]; exact ⟨m, hm⟩
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := Nat.odd_mul.mp hpqOdd
  have huv : (2*u+1)*(2*v+1) = n := by
    have eu : p = 2*u+1 := by omega
    have ev : q = 2*v+1 := by omega
    rwa [← eu, ← ev]
  have collision (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s)
      (product : (2*r+1)*(2*s+1) = n) :
      ∃ x y : ℕ, x ≤ m ∧ y ≤ m ∧ x ≠ y ∧ x^2 = y^2 + n := by
    have hmval : m = 2*r*s+r+s := by nlinarith only [product, hm]
    have hsize : r+s+1 ≤ m := by nlinarith only [hmval, Nat.mul_pos hr hs]
    refine ⟨r+s+1, s-r, hsize, by omega, by omega, ?_⟩
    zify [hrs] at product ⊢
    linear_combination product
  obtain ⟨x, y, hx, hy, hne, hsq⟩ :
      ∃ x y : ℕ, x ≤ m ∧ y ≤ m ∧ x ≠ y ∧ x^2 = y^2 + n := by
    rcases le_total u v with h | h
    · exact collision u v (by omega) (by omega) h huv
    · exact collision v u (by omega) (by omega) h (by simpa [mul_comm] using huv)
  have hxmem : x ∈ half := Finset.mem_range.mpr (by omega)
  have hymem : y ∈ half := Finset.mem_range.mpr (by omega)
  have same : f x = f y := by simp [f, hsq]
  have erase_image : half.image f ⊆ (half.erase x).image f := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    by_cases htx : t = x
    · subst t
      exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hne.symm, hymem⟩, same.symm⟩
    · exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨htx, ht⟩, rfl⟩
  have ha : a n ≤ m := by
    rw [a, if_neg (by omega)]
    change ((Finset.range n).image f).card ≤ m
    rw [half_image]
    calc
      (half.image f).card ≤ ((half.erase x).image f).card := Finset.card_le_card erase_image
      _ ≤ (half.erase x).card := Finset.card_image_le
      _ = m := by rw [Finset.card_erase_of_mem hxmem]; simp [half]
  omega

private lemma square_quotient_filters {n k : ℕ} (hn : 2 ≤ n) (ho : Odd n)
    (hcomposite : ¬ n.Prime) (equation : n^2 = a n*(a n-1)*k+1) :
    4 < k ∧ n.Coprime k ∧
      (k*(2*a n-1))^2 ≡ k*(k-4) [MOD n^2] := by
  have ha := two_le_a n hn
  have size := composite_count_bound n hn ho hcomposite
  have hk : 4 < k := by
    by_contra! h
    have hb : a n*(a n-1)*k ≤ a n*a n*4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) h
    have hc := Nat.pow_le_pow_left size 2
    nlinarith only [equation, hb, hc, ha]
  have hcop : n.Coprime k := by
    change n.gcd k = 1
    apply Nat.dvd_one.mp
    have hd : n.gcd k ∣ n^2 := (Nat.gcd_dvd_left n k).trans (by
      rw [pow_two]
      exact dvd_mul_right n n)
    rw [equation] at hd
    have hprod : n.gcd k ∣ a n*(a n-1)*k :=
      (Nat.gcd_dvd_right n k).trans (dvd_mul_left _ _)
    exact (Nat.dvd_add_iff_right hprod).mpr hd
  refine ⟨hk, hcop, ?_⟩
  have ha1 : 1 ≤ a n := by omega
  have hatwo : 1 ≤ 2*a n := by omega
  have hk4 : 4 ≤ k := by omega
  have normEq : (k*(2*a n-1))^2 = k*(k-4) + 4*k*n^2 := by
    zify [ha1, hatwo, hk4] at equation ⊢
    linear_combination (-4*(k:ℤ)) * equation
  rw [normEq]
  have hterm : 4*k*n^2 ≡ 0 [MOD n^2] := Nat.modEq_zero_iff_dvd.mpr ⟨4*k, by ring⟩
  simpa only [add_zero] using (Nat.ModEq.refl (k*(k-4))).add hterm

/-- The square count is a power of one prime. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → Odd n → ¬ n.Prime → IsPrimePow (a n) →
    4 < k → n.Coprime k → ((k*(2*a n-1))^2 ≡ k*(k-4) [MOD n^2]) →
    n^2 ≠ a n*(a n-1)*k+1

/-- The predecessor of the square count is a prime power. -/
def H2 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → Odd n → ¬ n.Prime → IsPrimePow (a n-1) →
    4 < k → n.Coprime k → ((k*(2*a n-1))^2 ≡ k*(k-4) [MOD n^2]) →
    n^2 ≠ a n*(a n-1)*k+1

/-- The remaining squarefree moduli, for which the square count is a product
of the factors (p+1)/2. -/
def H3 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → Odd n → ¬ n.Prime → ¬ IsPrimePow (a n) → ¬ IsPrimePow (a n-1) →
    Squarefree n →
    4 < k → n.Coprime k → ((k*(2*a n-1))^2 ≡ k*(k-4) [MOD n^2]) →
    n^2 ≠ a n*(a n-1)*k+1

/-- Moduli with repeated prime factors and square counts with mixed prime support. -/
def H4 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → Odd n → ¬ n.Prime → ¬ IsPrimePow (a n) → ¬ IsPrimePow (a n-1) →
    ¬ Squarefree n →
    4 < k → n.Coprime k → ((k*(2*a n-1))^2 ≡ k*(k-4) [MOD n^2]) →
    n^2 ≠ a n*(a n-1)*k+1

theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA224.conjecture := by
  intro powers predecessorPowers squarefree repeated n hn
  constructor
  · rintro ⟨hp, hp2⟩
    exact prime_holds n hp hp2
  · intro congruence
    by_cases hp : n.Prime
    · refine ⟨hp, ?_⟩
      rintro rfl
      exact even_fails 2 le_rfl even_two congruence
    exfalso
    rcases Nat.even_or_odd n with he | ho
    · exact even_fails n hn he congruence
    · have hpos : 1 ≤ n^2 := Nat.succ_le_of_lt (pow_pos (by omega) _)
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hpos).mp congruence.symm
      have equation : n^2 = a n*(a n-1)*k+1 := by omega
      obtain ⟨hlarge, hcop, hmod⟩ := square_quotient_filters hn ho hp equation
      by_cases ha : IsPrimePow (a n)
      · exact powers n k hn ho hp ha hlarge hcop hmod equation
      by_cases haPred : IsPrimePow (a n-1)
      · exact predecessorPowers n k hn ho hp haPred hlarge hcop hmod equation
      by_cases hs : Squarefree n
      · exact squarefree n k hn ho hp ha haPred hs hlarge hcop hmod equation
      · exact repeated n k hn ho hp ha haPred hs hlarge hcop hmod equation

end OMA.R_OeisA224_conjecture_R2
