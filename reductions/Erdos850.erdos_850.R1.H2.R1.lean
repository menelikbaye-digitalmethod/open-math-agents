import OMAReductions.R_Erdos850_erdos_850_R1

/-!
# Radical de la terna mayor y descenso en sus predecesores
-/

-- Reduction Erdos850.erdos_850.R1.H2.R1 of step Erdos850.erdos_850.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos850_erdos_850_R1_H2_R1

private def triple (n : ℕ) : ℕ :=
  n * (n + 1) * (n + 2)

private def tripleRad (n : ℕ) : ℕ :=
  ∏ p ∈ (triple n).primeFactors, p

private def extraPrimes (x y : ℕ) : Finset ℕ :=
  (triple x).primeFactors \ (triple y).primeFactors

def H1 : Prop :=
  ∃ y : ℕ, tripleRad y + 2 ≤ y

def H2 : Prop :=
  ∀ y x p : ℕ, 2 ≤ x → x < y → tripleRad y ∣ y - x →
    p ∈ extraPrimes x y →
    ∃ u : ℕ, 2 ≤ u ∧ u < y ∧ tripleRad y ∣ y - u ∧
      extraPrimes u y ⊆ extraPrimes x y ∧ p ∉ extraPrimes u y

theorem main : H1 → H2 → OMA.R_Erdos850_erdos_850_R1.H2 := by
  classical
  intro h₁ h₂
  obtain ⟨y, hy⟩ := h₁
  let r := tripleRad y
  have hr : 0 < r := Nat.pos_of_ne_zero <|
    Finset.prod_ne_zero_iff.mpr fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hx₀ : 2 ≤ y - r := by omega
  have hlt₀ : y - r < y := by omega
  have hseed : tripleRad y ∣ y - (y - r) := by
    have hgap : y - (y - r) = r := by omega
    exact hgap.symm ▸ dvd_rfl
  have hex : ∃ m : ℕ, ∃ x : ℕ, 2 ≤ x ∧ x < y ∧
      tripleRad y ∣ y - x ∧ (extraPrimes x y).card = m :=
    ⟨_, y - r, hx₀, hlt₀, hseed, rfl⟩
  obtain ⟨x, hx, hxy, hrad, hcard⟩ := Nat.find_spec hex
  have hempty : extraPrimes x y = ∅ := by
    by_contra hne
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨u, hu, huy, hrad', hsub, hp'⟩ := h₂ y x p hx hxy hrad hp
    have hstrict : extraPrimes u y ⊂ extraPrimes x y :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hp' (h.symm ▸ hp)⟩
    have hlt := Finset.card_lt_card hstrict
    have hmin := Nat.find_min' hex ⟨u, hu, huy, hrad', rfl⟩
    omega
  have hleft : (triple x).primeFactors ⊆ (triple y).primeFactors :=
    Finset.sdiff_eq_empty_iff_subset.mp hempty
  let d := y - x
  have hd : 1 ≤ d := by omega
  have hd₀ : d ≠ 0 := by omega
  have hright : (triple y).primeFactors ⊆ d.primeFactors := by
    intro p hp
    have hpd : p ∣ d := (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp).trans hrad
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpd, hd₀⟩
  have hleft₀ : triple x ≠ 0 := by
    unfold triple
    positivity
  have hright₀ : triple y ≠ 0 := by
    have hy₀ : 0 < y := by omega
    unfold triple
    positivity
  have hsub : (triple x * triple y).primeFactors ⊆ d.primeFactors := by
    rw [Nat.primeFactors_mul hleft₀ hright₀]
    exact Finset.union_subset (hleft.trans hright) hright
  obtain ⟨k, hk⟩ := (Nat.exists_dvd_pow_iff (Nat.mul_ne_zero hleft₀ hright₀) hd₀).mpr hsub
  have hy' : x + d = y := by omega
  refine ⟨x, d, k, hx, hd, ?_⟩
  simpa only [hy', triple, Nat.mul_assoc] using hk

end OMA.R_Erdos850_erdos_850_R1_H2_R1
