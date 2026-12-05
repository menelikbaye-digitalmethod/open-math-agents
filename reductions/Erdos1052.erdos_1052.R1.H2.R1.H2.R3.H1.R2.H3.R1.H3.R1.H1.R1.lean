import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1

/-! A chain from one Fermat divisor to another forces a gap growing with the
exponent, including chains with arbitrarily many intermediate primes. When
the seed has more than these two distinct divisors, its remaining cofactor
has its own prime of the Fermat congruence class. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R2.H3.R1.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R2.H3.R1.H3.R1.H1
-- Credit: @TinyTigerPan

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1_H1_R1

-- Each edge x | y+1 exports a multiplier and a nonnegative remainder.
-- A first multiplier of at least four makes the remainder strictly positive.
theorem gap {z p q M : ℕ} {E : ℕ → ℕ → Prop}
    (hz : 0 < z) (hfirst : z ∣ p+1) (hfloor : 4*z-1 ≤ p)
    (hedge : ∀ {x y}, E x y → x ∣ y+1 ∧ 2*x ≤ y+1)
    (hpath : Relation.ReflTransGen E p q)
    (hzmod : M ∣ z-1) (hqmod : M ∣ q-1) :
    (M+2)*z ≤ q+1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
  obtain ⟨k, hk⟩ := hfirst
  have hk4 : 4 ≤ k := by
    by_contra! hlt
    have := Nat.mul_le_mul_left (t+1) (show k ≤ 3 by omega)
    change p+1 = (t+1)*k at hk
    omega
  have init : ∃ m d : ℕ, 0 < d ∧ d+2 ≤ m ∧ p = m*t+d+1 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk4
    refine ⟨k, j+2, by omega, by omega, ?_⟩
    rw [hj] at hk ⊢
    nlinarith
  have propAux : ∀ {v}, Relation.ReflTransGen E p v → ∃ m d : ℕ, 0 < d ∧ d+2 ≤ m ∧ v = m*t+d+1 := by
    intro v path
    induction path with
    | refl => exact init
    | @tail x y hprev hxy ih =>
      obtain ⟨m, d, hd, hm, hx⟩ := ih
      obtain ⟨⟨k, hk⟩, hdouble⟩ := hedge hxy
      have hk2 : 2 ≤ k := by
        by_contra! hlt
        have hk1 := Nat.mul_le_mul_left x (show k ≤ 1 by omega)
        rw [← hk, Nat.mul_one] at hk1
        omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk2
      refine ⟨k*m, k*d+j, by nlinarith, ?_, ?_⟩
      · have hmul := Nat.mul_le_mul_left k hm
        nlinarith
      · rw [hx] at hk
        nlinarith
  obtain ⟨m,d,hd,hm,hq⟩ := propAux hpath
  have hMt : M ∣ t := by simpa using hzmod
  have hMd : M ∣ d := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hMt m)).mpr
    simpa [hq] using hqmod
  have hlarge := Nat.le_of_dvd hd hMd
  have hmul := Nat.mul_le_mul_right t (show M+2 ≤ m by omega)
  nlinarith

-- Fermat congruence argument from @proxical in the parent reduction.
lemma fermat_source_congruence {a q : ℕ} (ha : 64 ≤ a) (ha2 : ordCompl[2] a = 1)
    (hq : q.Prime) (hd : q ∣ 2 ^ a + 1) : 4 * a ∣ q - 1 := by
  let k := a.factorization 2
  have he : a = 2 ^ k := LTS1052S4E.power_two_exponent ha2
  have hk : 1 < k := by
    by_contra! hsmall
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hsmall
    rw [← he] at hle
    omega
  have hf : q ∣ Nat.fermatNumber k := by
    simpa only [Nat.fermatNumber, ← he] using hd
  obtain ⟨u, hu⟩ := Nat.fermat_primeFactors_one_lt k q hk hq hf
  refine ⟨u, ?_⟩
  rw [hu, Nat.add_sub_cancel, pow_add, ← he]
  ring

lemma seed_cofactor {F z q : ℕ} (hpos : 0 < F)
    (hz : z.Prime) (hq : q.Prime) (hne : z ≠ q)
    (hdz : z ∣ F) (hdq : q ∣ F) (vz : F.factorization z = 1) (vq : F.factorization q = 1) :
    F = z * q ∨ ∃ r : ℕ, r.Prime ∧ r ≠ z ∧ r ≠ q ∧ r ∣ F := by
  obtain ⟨k, hk⟩ := Nat.Prime.dvd_mul_of_dvd_ne hne hz hq hdz hdq
  by_cases h1 : k = 1
  · left
    simpa [h1] using hk
  · right
    let r := k.minFac
    have hr := Nat.minFac_prime h1
    have hrk : r ∣ k := Nat.minFac_dvd k
    obtain ⟨w, hw⟩ := hrk
    have hrf : r ∣ F := ⟨z*q*w, by rw [hk, hw]; ring⟩
    refine ⟨r, hr, ?_, ?_, hrf⟩
    · intro he
      have hd : z^2 ∣ F := ⟨q*w, by rw [hk, hw, he]; ring⟩
      have := (hz.pow_dvd_iff_le_factorization hpos.ne').mp hd
      omega
    · intro he
      have hd : q^2 ∣ F := ⟨z*w, by rw [hk, hw, he]; ring⟩
      have := (hq.pow_dvd_iff_le_factorization hpos.ne').mp hd
      omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let a := padicValNat 2 n
    let P := n.primeFactors.erase 2
    let F := 2 ^ a + 1
    let E := fun u v : ℕ => v ∈ P ∧ n.factorization v = 1 ∧ u ∣ v + 1 ∧ 2 * u ≤ v + 1
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ≤ a → 4 ∣ a → ordCompl[2] a = 1 → n.factorization 3 = 1 →
    a + 1 = ∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2 →
    64 ≤ a →
    (∀ z ∈ S, 6299 + 2101 * S.card ≤ 4 * z ∧ 2100 ≤ z) →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ F ∧
      2 * a ∣ z - 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1 ∧ 2 * a + 1 ≤ z ∧
      n.factorization z = F.factorization z + ∑ p ∈ P, (1 + p ^ n.factorization p).factorization z ∧
      F.factorization z = 1 ∧
      ∃ p ∈ P, p ∉ S ∧ n.factorization p = 1 ∧ z ∣ p + 1 ∧ 4 * z - 1 ≤ p ∧
      ∃ q ∈ P, p ≤ q ∧ n.factorization q = 1 ∧ Relation.ReflTransGen E p q ∧
        F.factorization q = 1 ∧ 4 * a ∣ q - 1 ∧ (4 * a + 2) * z ≤ q + 1 ∧
        (Nat.gcd (z-1) (q-1) + 2) * z ≤ q + 1 ∧
        F = z * q) → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let a := padicValNat 2 n
    let P := n.primeFactors.erase 2
    let F := 2 ^ a + 1
    let E := fun u v : ℕ => v ∈ P ∧ n.factorization v = 1 ∧ u ∣ v + 1 ∧ 2 * u ≤ v + 1
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ≤ a → 4 ∣ a → ordCompl[2] a = 1 → n.factorization 3 = 1 →
    a + 1 = ∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2 →
    64 ≤ a →
    (∀ z ∈ S, 6299 + 2101 * S.card ≤ 4 * z ∧ 2100 ≤ z) →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ F ∧
      2 * a ∣ z - 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1 ∧ 2 * a + 1 ≤ z ∧
      n.factorization z = F.factorization z + ∑ p ∈ P, (1 + p ^ n.factorization p).factorization z ∧
      F.factorization z = 1 ∧
      ∃ p ∈ P, p ∉ S ∧ n.factorization p = 1 ∧ z ∣ p + 1 ∧ 4 * z - 1 ≤ p ∧
      ∃ q ∈ P, p ≤ q ∧ n.factorization q = 1 ∧ Relation.ReflTransGen E p q ∧
        F.factorization q = 1 ∧ 4 * a ∣ q - 1 ∧ (4 * a + 2) * z ≤ q + 1 ∧
        (Nat.gcd (z-1) (q-1) + 2) * z ≤ q + 1 ∧
        (∃ r : ℕ, r.Prime ∧ r ≠ z ∧ r ≠ q ∧ r ∣ F ∧ 4 * a ∣ r - 1)) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hsq S hs
  dsimp only
  intro hadm hw h4 h4d hpure h3 hledger h64 hsize branch
  obtain ⟨z, hzS, hz, hzmin, hz24, hzF, hzord, heven, hunit, hzlow, hval, hvz,
    p, hpP, hpS, hpe, hpz, hfloor, q, hqP, hpq, hqe, hpath, hvq, hqord⟩ := branch
  have hqpr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hqP).2
  have hqd : q ∣ 2 ^ padicValNat 2 n + 1 :=
    Nat.dvd_of_factorization_pos (by omega : (2 ^ padicValNat 2 n + 1).factorization q ≠ 0)
  have hzmod := fermat_source_congruence h64 hpure hz hzF
  let E := fun x y : ℕ => y ∈ n.primeFactors.erase 2 ∧ n.factorization y = 1 ∧
    x ∣ y + 1 ∧ 2*x ≤ y+1
  have hedge : ∀ {x y}, E x y → x ∣ y+1 ∧ 2*x ≤ y+1 := fun h => h.2.2
  have hgap := gap hz.pos hpz hfloor hedge hpath hzmod hqord
  have hgcd := gap hz.pos hpz hfloor hedge hpath
    (Nat.gcd_dvd_left (z-1) (q-1)) (Nat.gcd_dvd_right (z-1) (q-1))
  have hne : z ≠ q := by omega
  rcases seed_cofactor (Nat.succ_pos _) hz hqpr hne hzF hqd hvz hvq with heq | hthird
  · refine (hA n hn hsq S hs hadm hw h4 h4d hpure h3 hledger h64 hsize ?_).trans (le_max_left A B)
    exact ⟨z, hzS, hz, hzmin, hz24, hzF, hzord, heven, hunit, hzlow, hval, hvz,
      p, hpP, hpS, hpe, hpz, hfloor, q, hqP, hpq, hqe, hpath, hvq, hqord, hgap, hgcd, heq⟩
  · obtain ⟨r, hr, hrz, hrq, hrd⟩ := hthird
    refine (hB n hn hsq S hs hadm hw h4 h4d hpure h3 hledger h64 hsize ?_).trans (le_max_right A B)
    exact ⟨z, hzS, hz, hzmin, hz24, hzF, hzord, heven, hunit, hzlow, hval, hvz,
      p, hpP, hpS, hpe, hpz, hfloor, q, hqP, hpq, hqe, hpath, hvq, hqord, hgap, hgcd,
      r, hr, hrz, hrq, hrd, fermat_source_congruence h64 hpure hr hrd⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1_H1_R1
