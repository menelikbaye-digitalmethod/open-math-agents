import OMAReductions.R_Erdos366_erdos_366_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

/-! An equivalent integral-point search on curves of j-invariant 1728.
The forward map supplies a curve for every mixed-full witness. -/

namespace OMA.R_Erdos366_erdos_366_R1_H1_R1

/-- Find a positive integral point on a twist of the cubic U³ − bU,
with squarefree coefficients and abscissa divisible by b. -/
def H1 : Prop :=
  ∃ b d u v : ℕ, Squarefree b ∧ Squarefree d ∧ 0 < u ∧ 0 < v ∧ b ∣ u ∧
    u ^ 3 = b * u + b * d ^ 3 * v ^ 2

/-- Combine the two endpoint tests into one squarefullness test. -/
def H2 : Prop :=
  ∀ n b q : ℕ, 0 < n → Squarefree b → q ≠ 0 → n + 1 = b * q ^ 2 →
    (((2 : ℕ).Full n ∧ (3 : ℕ).Full (n + 1)) ↔ (2 : ℕ).Full (n * (b * q)))

section Details

private theorem full_mul {k a b : ℕ} (ha : k.Full a) (hb : k.Full b)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) : k.Full (a * b) := by
  intro p hp
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  rcases hprime.dvd_mul.mp hd with hd | hd
  · exact dvd_mul_of_dvd_left (ha p (hprime.mem_primeFactors hd ha0)) _
  · exact dvd_mul_of_dvd_right (hb p (hprime.mem_primeFactors hd hb0)) _

private theorem full_of_coprime_mul {k a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hc : a.Coprime b) (hf : k.Full (a * b)) : k.Full a := by
  intro p hp
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hpc := (hc.coprime_dvd_left hd).pow_left k
  exact hpc.dvd_of_dvd_mul_right (hf p (hprime.mem_primeFactors
    (dvd_mul_of_dvd_left hd b) (mul_ne_zero ha0 hb0)))

private theorem full_iff_valuation {e a : ℕ} (ha : a ≠ 0) :
    e.Full a ↔ ∀ p, 0 < a.factorization p → e ≤ a.factorization p := by
  have hmem (p : ℕ) : p ∈ a.primeFactors ↔ 0 < a.factorization p := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]
  constructor
  · intro h p hp
    have hm := (hmem p).mpr hp
    exact ((Nat.prime_of_mem_primeFactors hm).pow_dvd_iff_le_factorization ha).mp (h p hm)
  · intro h p hp
    exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization ha).mpr
      (h p ((hmem p).mp hp))

/-- For squarefree b, the upper endpoint is cubefull exactly when bq is squarefull. -/
theorem twist_upper_full_iff {b q : ℕ} (hb : Squarefree b) (hq : q ≠ 0) :
    (3 : ℕ).Full (b * q ^ 2) ↔ (2 : ℕ).Full (b * q) := by
  rw [full_iff_valuation (mul_ne_zero hb.ne_zero (pow_ne_zero 2 hq)),
      full_iff_valuation (mul_ne_zero hb.ne_zero hq)]
  simp only [Nat.factorization_mul hb.ne_zero (pow_ne_zero 2 hq),
    Nat.factorization_mul hb.ne_zero hq, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, nsmul_eq_mul]
  constructor <;> intro h p hp
  · have hb1 := hb.natFactorization_le_one p
    have h' := h p (by omega)
    omega
  · have hb1 := hb.natFactorization_le_one p
    have h' := h p (by omega)
    omega

/-- Coprimality combines the two endpoint conditions into one squarefull product. -/
theorem twist_mixed_full_iff {n b q : ℕ} (hn : 0 < n) (hb : Squarefree b)
    (hq : q ≠ 0) (he : n + 1 = b * q ^ 2) :
    ((2 : ℕ).Full n ∧ (3 : ℕ).Full (n + 1)) ↔
      (2 : ℕ).Full (n * (b*q)) := by
  have hn0 : n ≠ 0 := by omega
  have hu0 : b*q ≠ 0 := mul_ne_zero hb.ne_zero hq
  have hu : b*q ∣ n+1 := by
    rw [he]
    exact ⟨q, by ring⟩
  have hc : n.Coprime (b*q) := by
    have hh : n.Coprime (n+1) := by
      simp
    exact hh.coprime_dvd_right hu
  rw [he, twist_upper_full_iff hb hq]
  constructor
  · rintro ⟨hnf, huf⟩
    exact full_mul hnf huf hn0 hu0
  · intro h
    exact ⟨full_of_coprime_mul hn0 hu0 hc h,
      full_of_coprime_mul hu0 hn0 hc.symm (mul_comm n (b*q) ▸ h)⟩

/-- The quartic-twist fullness condition is equivalent to the two endpoint tests. -/
theorem twist_endpoint_reconstruction : H2 := by
  intro n b q hn hb hq he
  exact twist_mixed_full_iff hn hb hq he

/-- For a squarefree coefficient and nonzero root, squarefullness of the
product means every prime of that coefficient divides the root. -/
theorem twist_squarefree_mul_sq_full_iff {d y : ℕ} (hd : Squarefree d) (hy : y ≠ 0) :
    (2 : ℕ).Full (d * y ^ 2) ↔ d ∣ y := by
  rw [full_iff_valuation (mul_ne_zero hd.ne_zero (pow_ne_zero 2 hy)),
    ← Nat.factorization_le_iff_dvd hd.ne_zero hy]
  simp only [Nat.factorization_mul hd.ne_zero (pow_ne_zero 2 hy),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul,
    Finsupp.le_def]
  constructor
  · intro h p
    have hf : d.factorization p ≤ 1 := hd.natFactorization_le_one p
    by_cases hp : 0 < d.factorization p
    · have := h p (by omega)
      omega
    · omega
  · intro h p hp
    have := h p
    omega



/-- Every positive mixed-full pair occurs in the integral-point search. -/
theorem twist_point_of_witness {n : ℕ} (hn : 0 < n)
    (hf : (2 : ℕ).Full n ∧ (3 : ℕ).Full (n+1)) : H1 := by
  obtain ⟨b, q, he, hb⟩ := Nat.sq_mul_squarefree (n+1)
  have he' : n+1 = b*q^2 := by rw [← he, mul_comm]
  have hq : q ≠ 0 := by rintro rfl; simp at he'
  have hu := mul_pos (Nat.pos_of_ne_zero hb.ne_zero) (Nat.pos_of_ne_zero hq)
  obtain ⟨d, y, hp, hd⟩ := Nat.sq_mul_squarefree (n*(b*q))
  have hp' : n*(b*q) = d*y^2 := by rw [← hp, mul_comm]
  have hy : y ≠ 0 := by
    rintro rfl
    have hpos := mul_pos hn hu
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hp'
    omega
  have hfull := (twist_endpoint_reconstruction n b q hn hb hq he').mp hf
  rw [hp'] at hfull
  obtain ⟨v, hv⟩ := (twist_squarefree_mul_sq_full_iff hd hy).mp hfull
  have hv0 : v ≠ 0 := right_ne_zero_of_mul (hv ▸ hy)
  refine ⟨b, d, b*q, v, hb, hd, hu, Nat.pos_of_ne_zero hv0, dvd_mul_right .., ?_⟩
  calc
    (b*q)^3 = b*(b*q)*(b*q^2) := by ring
    _ = b*(b*q)*(n+1) := by rw [he']
    _ = b*(b*q) + b*(n*(b*q)) := by ring
    _ = b*(b*q) + b*d^3*v^2 := by rw [hp', hv]; ring

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_R1.H1 := by
  rintro ⟨b, d, _, v, hb, hd, hu, hv, ⟨q, rfl⟩, hcurve⟩ hlocal
  have hq : q ≠ 0 := right_ne_zero_of_mul hu.ne'
  have hfactor : (b*q)*(b*q^2) = b*q + d^3*v^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hb.ne_zero)
    calc
      b*((b*q)*(b*q^2)) = (b*q)^3 := by ring
      _ = b*q*b + b*d^3*v^2 := by simpa only [mul_comm (b*q) b] using hcurve
      _ = b*(b*q+d^3*v^2) := by ring
  have hterm : 0 < d^3*v^2 :=
    mul_pos (pow_pos (Nat.pos_of_ne_zero hd.ne_zero) _) (pow_pos hv _)
  have hgt : 1 < b*q^2 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (b*q) h
    rw [mul_one, hfactor] at hh
    omega
  let n := b*q^2 - 1
  have hn : 0 < n := by dsimp [n]; omega
  have he : n+1 = b*q^2 := by dsimp [n]; omega
  rw [← he, Nat.mul_add, mul_one] at hfactor
  have hprod : n*(b*q) = d*(d*v)^2 := by
    calc
      n*(b*q) = (b*q)*n := by ring
      _ = d^3*v^2 := by omega
      _ = d*(d*v)^2 := by ring
  have hf : (2 : ℕ).Full (n*(b*q)) := by
    rw [hprod]
    exact (twist_squarefree_mul_sq_full_iff hd (mul_ne_zero hd.ne_zero hv.ne')).mpr
      (dvd_mul_right ..)
  obtain ⟨h₂, h₃⟩ := (hlocal n b q hn hb hq he).mpr hf
  exact OMA.R_Erdos366_erdos_366_R1.point_of_witness hn h₂ h₃

end Details

end OMA.R_Erdos366_erdos_366_R1_H1_R1
