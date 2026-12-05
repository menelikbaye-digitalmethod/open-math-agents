import OMAStatements.S_oeis_a078611

-- Credit: @Aranduil
-- Sieve the complements 2*p-q as q runs over primes below p. The cases
-- with lower endpoint 3 or 5 are settled directly in the proof.
namespace OMA.R_oeis_a078611_R3

/-- Some complement survives division by all primes through the cube root of 2*p. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → ¬ (2 * p - 3).Prime → ¬ (2 * p - 5).Prime →
    ∃ q < p, q.Prime ∧ 2 * p < (2 * p - q).minFac ^ 3

/-- From a surviving product of two primes a ≤ b, find a complement with
least prime factor strictly larger than a. The new complement can be composite. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → ¬ (2 * p - 3).Prime → ¬ (2 * p - 5).Prime →
    ∀ q a b : ℕ, q < p → q.Prime → a.Prime → b.Prime → a ≤ b →
      2 * p - q = a * b → 2 * p < a ^ 3 →
      ∃ s < p, s.Prime ∧ a < (2 * p - s).minFac

lemma composite_below_cube {n : ℕ} (hn : 1 < n) (hcomp : ¬ n.Prime)
    (hcube : n < n.minFac ^ 3) :
    ∃ b, b.Prime ∧ n.minFac ≤ b ∧ n = n.minFac * b := by
  let a := n.minFac
  let b := n / a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hab : n = a * b := by
    simpa [a, b, Nat.mul_comm] using (Nat.div_mul_cancel (Nat.minFac_dvd n)).symm
  have hle : a ≤ b := Nat.minFac_le_div (by omega) hcomp
  refine ⟨b, ?_, hle, hab⟩
  by_contra hb
  have hb2 : 2 ≤ b := ha.two_le.trans hle
  have hbn : b ∣ n := ⟨a, hab.trans (Nat.mul_comm a b)⟩
  have hleast : a ≤ b.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b ≠ 1)).two_le
      ((Nat.minFac_dvd b).trans hbn)
  have hsquare : a ^ 2 ≤ b :=
    (Nat.pow_le_pow_left hleast 2).trans (Nat.minFac_sq_le_self (by omega) hb)
  have hthree : a ^ 3 ≤ n := calc
    a ^ 3 = a * (a ^ 2) := by ring
    _ ≤ a * b := Nat.mul_le_mul_left a hsquare
    _ = n := hab.symm
  exact (not_lt_of_ge hthree) hcube

lemma radius_of_left {p q : ℕ} (hqp : q < p) (hq : q.Prime)
    (hr : (2 * p - q).Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  have := hq.two_le
  refine ⟨p - q, by omega, by omega, ?_, ?_⟩
  · rwa [show p - (p - q) = q by omega]
  · rwa [show p + (p - q) = 2 * p - q by omega]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078611.main := by
  intro seed improve p hp hp3
  by_cases h3 : (2 * p - 3).Prime
  · exact radius_of_left hp3 Nat.prime_three h3
  have hp5 : 5 < p := by
    by_contra! h
    interval_cases p <;> norm_num at *
  by_cases h5 : (2 * p - 5).Prime
  · exact radius_of_left hp5 (by decide) h5
  obtain ⟨q, hqp, hq, hseed⟩ := seed p hp hp5 h3 h5
  let candidates := (Finset.range p).filter Nat.Prime
  have mem_iff (s : ℕ) : s ∈ candidates ↔ s < p ∧ s.Prime := by
    simp [candidates]
  have hmem := (mem_iff q).mpr ⟨hqp, hq⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image candidates
    (fun s => (2 * p - s).minFac) ⟨q, hmem⟩
  obtain ⟨hxp, hxprime⟩ := (mem_iff x).mp hx
  have hc : 2 * p < (2 * p - x).minFac ^ 3 :=
    hseed.trans_le (Nat.pow_le_pow_left (hmax q hmem) 3)
  apply radius_of_left hxp hxprime
  by_contra hcomp
  obtain ⟨b, hb, hab, hfac⟩ := composite_below_cube (by omega : 1 < 2 * p - x)
    hcomp (lt_of_le_of_lt (Nat.sub_le _ _) hc)
  have ha : (2 * p - x).minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨s, hsp, hs, hbetter⟩ :=
    improve p hp hp5 h3 h5 x _ b hxp hxprime ha hb hab hfac hc
  exact (not_lt_of_ge (hmax s ((mem_iff s).mpr ⟨hsp, hs⟩))) hbetter

/-- A prime complement also supplies both sieve steps. Thus no uniform
lower bound on the number of representations is required. -/
lemma steps_necessary (sol : type_of% @OMA.S_oeis_a078611.main) : H1 ∧ H2 := by
  have partner (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
      ∃ q < p, q.Prime ∧ (2 * p - q).Prime := by
    obtain ⟨k, hk, hkp, hleft, hright⟩ := sol p hp (by omega)
    exact ⟨p - k, by omega, hleft, by rwa [show 2 * p - (p - k) = p + k by omega]⟩
  constructor
  · intro p hp hp5 _ _
    obtain ⟨q, hqp, hq, hr⟩ := partner p hp hp5
    refine ⟨q, hqp, hq, ?_⟩
    rw [hr.minFac_eq]
    let r := 2 * p - q
    have hpr : p < r := by dsimp [r]; omega
    change 2 * p < r ^ 3
    calc
      2 * p < 2 * r := by omega
      _ ≤ r ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right r hr.two_le
      _ ≤ r ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  · intro p hp hp5 _ _ q a b hqp hq ha hb hab hfac hc
    obtain ⟨s, hsp, hs, hr⟩ := partner p hp hp5
    have hbound : 2 * a ≤ 2 * p := calc
      2 * a = a * 2 := Nat.mul_comm _ _
      _ ≤ a * b := Nat.mul_le_mul_left a hb.two_le
      _ = 2 * p - q := hfac.symm
      _ ≤ 2 * p := Nat.sub_le _ _
    exact ⟨s, hsp, hs, by rw [hr.minFac_eq]; omega⟩

end OMA.R_oeis_a078611_R3
