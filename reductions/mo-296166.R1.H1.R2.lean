import OMAReductions.R_mo_296166_R1

-- Reduction mo-296166.R1.H1.R2 of step mo-296166.R1.H1
-- Credit: @saphitv

/-!
For an odd prime exponent d, each prime divisor of the outer number has
multiplicative order d for the base 2 and is 1 modulo 2d. A composite
outer number with least factor larger than 2d+1 is at least (4d+1)^2.
If its least factor is 2d+1, then 2(2d+1) divides u-1 since u is odd.
Both alternatives exclude the entire window u ≤ 4d+1.
-/

namespace OMA.R_mo_296166_R1_H1_R2

lemma prime_window {d u c : ℕ} (hd : d.Prime) (od : Odd d) (hu : 3 ≤ u)
    (ou : Odd u) (bound : u ≤ 4*d+1)
    (eqn : 2^d-1 = (2*(d*u)+1)*c) : (2*(d*u)+1).Prime := by
  let n := 2*(d*u)+1
  change n.Prime
  by_contra hc
  let p := n.minFac
  have hn : 1 < n := by dsimp [n]; nlinarith [hd.two_le]
  have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hp2 : p ≠ 2 := by
    rintro e
    rw [e] at hpn
    dsimp [n] at hpn
    omega
  have hpodd := hp.odd_of_ne_two hp2
  have hpd : p ∣ 2^d-1 := eqn ▸ dvd_mul_of_dvd_left hpn c
  have pos : 0 < (2:ℕ)^d := by positivity
  have hg : (2:ℕ)^d ≡ 1 [MOD p] :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ (2:ℕ)^d)).mpr hpd |>.symm
  have : Fact p.Prime := ⟨hp⟩
  have : Fact d.Prime := ⟨hd⟩
  have hz : (2 : ZMod p)^d = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hg
  have hne : (2 : ZMod p) ≠ 1 := by
    intro e
    have : (1 : ZMod p) = 0 := by linear_combination e
    exact one_ne_zero this
  have hnonzero : (2 : ZMod p) ≠ 0 := by
    intro e
    rw [e, zero_pow hd.pos.ne'] at hz
    exact zero_ne_one hz
  have horder := ZMod.orderOf_dvd_card_sub_one hnonzero
  rw [orderOf_eq_prime hz hne] at horder
  have htwod : 2*d ∣ p-1 := by
    apply (Nat.coprime_two_left.mpr od).mul_dvd_of_dvd_of_dvd _ horder
    obtain ⟨v,hv⟩ := hpodd
    omega
  obtain ⟨k,hk⟩ := htwod
  have pp := hp.two_le
  have pk : p = 2*d*k+1 := by omega
  have sq : p*p ≤ n := by simpa [p,pow_two] using Nat.minFac_sq_le_self (by omega : 0<n) hc
  change p*p ≤ 2*(d*u)+1 at sq
  have kpos : 0 < k := by
    cases k with
    | zero => simp at pk; omega
    | succ k => omega
  by_cases kle : 2 ≤ k
  · have hlarge : 4*d+1 ≤ p := by nlinarith [Nat.mul_le_mul_left (2*d) kle]
    nlinarith [Nat.mul_le_mul hlarge hlarge, Nat.mul_le_mul_left (2*d) bound, hd.two_le]
  · have hk1 : k=1 := by omega
    simp [hk1] at pk
    have hu' : p ∣ u-1 := by
      have he : p*u - n = u-1 := by dsimp [n]; rw [pk]; simp only [Nat.add_mul, one_mul, Nat.mul_assoc]; omega
      rw [← he]
      exact Nat.dvd_sub (dvd_mul_right _ _) hpn
    have hdbl : 2*p ∣ u-1 := by
      apply (Nat.coprime_two_left.mpr hpodd).mul_dvd_of_dvd_of_dvd _ hu'
      obtain ⟨v,hv⟩ := ou
      omega
    have := Nat.le_of_dvd (by omega : 0 < u-1) hdbl
    omega

/-- Composite exponents. -/
def H1 : Prop := ∀ d u c : ℕ, 1 < d → ¬ d.Prime → Odd d → 3 ≤ u → Odd u → 3 ≤ c →
    2^d - 1 = (2*(d*u)+1)*c →
    OMA.S_mo_296166.StrongProbablePrime (d*u) → (2*(d*u)+1).Prime

/-- Prime exponents beyond the proved window. -/
def H2 : Prop := ∀ d u c : ℕ, d.Prime → Odd d → 4*d+3 ≤ u → Odd u → 3 ≤ c →
    2^d - 1 = (2*(d*u)+1)*c →
    OMA.S_mo_296166.StrongProbablePrime (d*u) → (2*(d*u)+1).Prime

theorem main : H1 → H2 → OMA.R_mo_296166_R1.H1 := by
  intro composite large d u c hd od hu ou hc he hs
  by_cases prime : d.Prime
  · by_cases small : u ≤ 4*d+1
    · exact prime_window prime od hu ou small he
    · obtain ⟨v,hv⟩ := ou
      exact large d u c prime od (by omega) ⟨v,hv⟩ hc he hs
  · exact composite d u c hd prime od hu ou hc he hs

end OMA.R_mo_296166_R1_H1_R2
