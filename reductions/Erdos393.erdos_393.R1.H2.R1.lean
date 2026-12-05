import OMAReductions.R_Erdos393_erdos_393_R1

/-! Reduction of the fixed-shift factorial equation to bounds for radicals and primorials. -/

-- Reduction Erdos393.erdos_393.R1.H2.R1 of step Erdos393.erdos_393.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos393_erdos_393_R1_H2_R1

open scoped Nat
open UniqueFactorizationMonoid (radical)

/-- For three positive integers with fixed gaps, the radical of their product
controls the largest integer up to a fixed power. -/
def H1 : Prop :=
  ∀ d e : ℕ, 0 < d → d < e → ∃ k : ℕ, ∀ b : ℕ, 0 < b →
    b + e ≤ (radical (b * (b + d) * (b + e))) ^ k

/-- The factorial eventually exceeds every fixed power of the primorial. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → primorial n ^ k < n !

private theorem three_shifts (T : Finset ℕ) (hT : 3 ≤ T.card) :
    ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x < y ∧ y < z ∧ ∀ i ∈ T, i ≤ z := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  let z := T.max' hne
  have hz : z ∈ T := T.max'_mem hne
  have hc : 1 < (T.erase z).card := by
    rw [Finset.card_erase_of_mem hz]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hc
  obtain ⟨hxz, hx⟩ := Finset.mem_erase.mp hx
  obtain ⟨hyz, hy⟩ := Finset.mem_erase.mp hy
  have hmax : ∀ i ∈ T, i ≤ z := fun i hi => T.le_max' i hi
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact ⟨x, hx, y, hy, z, hz, hlt, lt_of_le_of_ne (hmax y hy) hyz, hmax⟩
  · exact ⟨y, hy, x, hx, z, hz, hlt, lt_of_le_of_ne (hmax x hx) hxz, hmax⟩

private theorem radical_dvd_primorial {m n : ℕ} (h : m ∣ n !) :
    radical m ∣ primorial n := by
  rw [Nat.radical_dvd_iff (primorial_ne_zero n), primeFactors_primorial]
  intro p hp
  obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primesLE.mpr ⟨(hpPrime.dvd_factorial).mp (hpDvd.trans h), hpPrime⟩

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_R1.H2 := by
  intro hrad hgrowth T hT
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hmax⟩ := three_shifts T hT
  obtain ⟨k, hk⟩ := hrad (y - x) (z - x) (by omega) (by omega)
  obtain ⟨N, hN⟩ := hgrowth (k * T.card)
  refine (Set.finite_Iio N).subset ?_
  rintro n ⟨a, ha⟩
  change n < N
  by_contra! hn
  have hsub : ({x, y, z} : Finset ℕ) ⊆ T := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have htriple : (a + x) * (a + y) * (a + z) ∣ n ! := by
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun i => a + i) hsub
    simpa [Finset.prod_insert, Finset.prod_pair hyz.ne, hxy.ne, (hxy.trans hyz).ne,
      ← mul_assoc, ha] using hd
  have hb : 0 < a + x := by
    apply Nat.pos_of_dvd_of_pos _ (Nat.factorial_pos n)
    exact (dvd_mul_right (a + x) (a + y)).trans
      ((dvd_mul_right _ (a + z)).trans htriple)
  have hbound : a + z ≤ primorial n ^ k := by
    have h := hk (a + x) hb
    rw [show a + x + (y - x) = a + y by omega,
      show a + x + (z - x) = a + z by omega] at h
    exact h.trans (Nat.pow_le_pow_left
      (Nat.le_of_dvd (primorial_pos n) (radical_dvd_primorial htriple)) k)
  have hprod : (∏ i ∈ T, (a + i)) ≤ ∏ _i ∈ T, primorial n ^ k :=
    Finset.prod_le_prod' fun i hi => (Nat.add_le_add_left (hmax i hi) a).trans hbound
  rw [ha, Finset.prod_const, ← pow_mul] at hprod
  exact (not_lt_of_ge hprod) (hN n hn)

end OMA.R_Erdos393_erdos_393_R1_H2_R1
