import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1

/-!
# Counting smooth windows with pairs of medium primes

For each of the eighteen offsets choose two prime divisors in `(2t², t³]`.
Assign the 36 choices distinct nonzero residues modulo 37. On `[t⁶, 2t⁶)`
the cofactor at each offset is at most `t²`. Consequently all prime factors
satisfy the required bound, and the window uniquely determines its 36 choices.

The two remaining estimates concern reciprocal prime sums in individual residue
classes and the average count of simultaneous divisibilities on a dyadic interval.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

/-- A uniform reciprocal prime sum in each of the nonzero residue classes modulo 37. -/
def H1 : Prop :=
  ∃ A T : ℕ, ∀ t ≥ T, ∀ a : ℕ, 1 ≤ a → a ≤ 36 →
    (1 : ℚ) ≤ A * ∑ p ∈ (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p % 37 = a), (p : ℚ)⁻¹

/-- Across the assignments of primes to the 36 slots, the interval contains a positive
fraction of the number of hits predicted by the reciprocals of the CRT periods. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ L : ℕ, ∃ t ≥ L,
    let P (j : Fin 18 × Fin 2) := (Ioc (2*t^2) (t^3)).filter
      (fun p => p.Prime ∧ p % 37 = 2*j.1.val + j.2.val + 1)
    let C (f : Fin 18 × Fin 2 → ℕ) := (Ico (t^6) (2*t^6)).filter
      (fun m => ∀ j : Fin 18 × Fin 2, f j ∣ m - 8 + j.1.val)
    (t : ℚ)^6 * (∑ f ∈ Fintype.piFinset P, ∏ j, (f j : ℚ)⁻¹) ≤
      K * ((∑ f ∈ Fintype.piFinset P, (C f).card : ℕ) : ℚ)

section

private theorem residue_injective :
    Function.Injective (fun j : Fin 18 × Fin 2 => 2*j.1.val + j.2.val + 1) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  change 2*i.val + a.val + 1 = 2*j.val + b.val + 1 at h
  exact Prod.ext (Fin.ext (by change i.val = j.val; omega))
    (Fin.ext (by change a.val = b.val; omega))

/-- After removing two distinct medium primes, every prime in the cofactor is at most `t²`. -/
private theorem factors_of_pair {t x p q : ℕ} (hx : 0 < x) (hsize : x ≤ 3*t^6)
    (hp : 2*t^2 < p) (hq : 2*t^2 < q) (pp : p.Prime) (pq : q.Prime) (hne : p ≠ q)
    (hpdiv : p ∣ x) (hqdiv : q ∣ x) {v : ℕ} (hv : v.Prime) (hd : v ∣ x) :
    v = p ∨ v = q ∨ v ≤ t^2 := by
  obtain ⟨r, hr⟩ := ((Nat.coprime_primes pp pq).mpr hne).mul_dvd_of_dvd_of_dvd hpdiv hqdiv
  have hrpos : 0 < r := by
    by_contra! hz
    have : r = 0 := by omega
    rw [this, Nat.mul_zero] at hr
    omega
  have hrle : r ≤ t^2 := by
    by_contra! hlarge
    have lower : 4*t^6 ≤ p*q*t^2 := calc
      4*t^6 = (2*t^2)*(2*t^2)*t^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hp.le hq.le)
    have inc := Nat.mul_lt_mul_of_pos_left hlarge (Nat.mul_pos pp.pos pq.pos)
    omega
  rw [hr, hv.dvd_mul, hv.dvd_mul] at hd
  rcases hd with (h | h) | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hv pp).mp h)
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hv pq).mp h))
  · exact Or.inr (Or.inr ((Nat.le_of_dvd hrpos h).trans hrle))

/-- Different assignments account for disjoint sets of centers, all of which give smooth windows. -/
private theorem count_le_good {t : ℕ} (ht : 18 ≤ t)
    (P : Fin 18 × Fin 2 → Finset ℕ) (C : (Fin 18 × Fin 2 → ℕ) → Finset ℕ)
    (hP : ∀ j p, p ∈ P j → 2*t^2 < p ∧ p ≤ t^3 ∧ p.Prime ∧
      p % 37 = 2*j.1.val + j.2.val + 1)
    (hC : ∀ f m, m ∈ C f → t^6 ≤ m ∧ m < 2*t^6 ∧ ∀ j : Fin 18 × Fin 2, f j ∣ m-8+j.1.val) :
    ∑ f ∈ Fintype.piFinset P, (C f).card ≤ ((range (2*t^6)).filter (fun m => 9 ≤ m ∧
      ∀ x ∈ Icc (m-8) (m+9), ∀ p ∈ x.primeFactors, 17 < p → p^2 ≤ 2*x)).card := by
  have ht6 := ht.trans (Nat.le_self_pow (by decide : 6 ≠ 0) t)
  have slot_eq {j k p} (hj : p ∈ P j) (hk : p ∈ P k) : j = k :=
    residue_injective ((hP j p hj).2.2.2.symm.trans (hP k p hk).2.2.2)
  have options {f m} (hf : f ∈ Fintype.piFinset P) (hm : m ∈ C f) (i : Fin 18)
      {v : ℕ} (hv : v.Prime) (hd : v ∣ m-8+i.val) : v = f (i, 0) ∨ v = f (i, 1) ∨ v ≤ t^2 := by
    obtain ⟨hlo, hhi, hdiv⟩ := hC f m hm
    have h0 := Fintype.mem_piFinset.mp hf (i, 0)
    have h1 := Fintype.mem_piFinset.mp hf (i, 1)
    obtain ⟨hp, _, pp, _⟩ := hP _ _ h0
    obtain ⟨hq, _, pq, _⟩ := hP _ _ h1
    have hne : f (i, 0) ≠ f (i, 1) := by
      intro he
      exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (slot_eq (he ▸ h0) h1))
    exact factors_of_pair (by omega) (by omega) hp hq pp pq hne
      (hdiv (i, 0)) (hdiv (i, 1)) hv hd
  have disj : (Fintype.piFinset P : Set (Fin 18 × Fin 2 → ℕ)).PairwiseDisjoint C := by
    intro f hf g hg hne
    refine disjoint_left.mpr fun m hmf hmg => hne (funext fun j => ?_)
    have hj := Fintype.mem_piFinset.mp hf j
    obtain ⟨lo, _, prime, _⟩ := hP _ _ hj
    rcases options hg hmg j.1 prime ((hC f m hmf).2.2 j) with he | he | hs
    · exact he.trans (congrArg g (slot_eq (he ▸ hj) (Fintype.mem_piFinset.mp hg _)).symm)
    · exact he.trans (congrArg g (slot_eq (he ▸ hj) (Fintype.mem_piFinset.mp hg _)).symm)
    · omega
  rw [← card_biUnion disj]
  apply card_le_card
  intro m hm
  obtain ⟨f, hf, hmf⟩ := mem_biUnion.mp hm
  obtain ⟨hlo, hhi, _⟩ := hC f m hmf
  refine mem_filter.mpr ⟨mem_range.mpr hhi, by omega, ?_⟩
  intro x hx p hpf _
  obtain ⟨hxl, hxu⟩ := mem_Icc.mp hx
  let i : Fin 18 := ⟨x - (m-8), by omega⟩
  have hxi : m-8+i.val = x := by dsimp [i]; omega
  have hd : p ∣ m-8+i.val := hxi ▸ Nat.dvd_of_mem_primeFactors hpf
  have hu : p ≤ t^3 := by
    rcases options hf hmf i (Nat.prime_of_mem_primeFactors hpf) hd with he | he | hs
    · exact he ▸ (hP _ _ (Fintype.mem_piFinset.mp hf (i, 0))).2.1
    · exact he ▸ (hP _ _ (Fintype.mem_piFinset.mp hf (i, 1))).2.1
    · exact hs.trans (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 2 ≤ 3))
  calc
    p^2 ≤ (t^3)^2 := Nat.pow_le_pow_left hu 2
    _ = t^6 := by ring
    _ ≤ 2*x := by omega

private theorem mass_bound {A : ℕ} (P : Fin 18 × Fin 2 → Finset ℕ)
    (h : ∀ j, (1 : ℚ) ≤ A * ∑ p ∈ P j, (p : ℚ)⁻¹) :
    (1 : ℚ) ≤ (A : ℚ)^36 * (∑ f ∈ Fintype.piFinset P, ∏ j, (f j : ℚ)⁻¹) := by
  have bound := Finset.prod_le_prod (s := (univ : Finset (Fin 18 × Fin 2)))
    (fun _ _ => (zero_le_one : (0 : ℚ) ≤ 1)) (fun j _ => h j)
  simpa [prod_mul_distrib, Fintype.card_prod, prod_univ_sum] using bound

end

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  rintro ⟨A, T, localMass⟩ ⟨K, distribution⟩
  refine ⟨2 * (A^36 * K) + 1, fun L => ?_⟩
  obtain ⟨t, ht, hits⟩ := distribution (max 18 (max L T))
  have ht18 : 18 ≤ t := by omega
  have htL : L ≤ t := by omega
  let P (j : Fin 18 × Fin 2) := (Ioc (2*t^2) (t^3)).filter
    (fun p => p.Prime ∧ p % 37 = 2*j.1.val + j.2.val + 1)
  let C (f : Fin 18 × Fin 2 → ℕ) := (Ico (t^6) (2*t^6)).filter
    (fun m => ∀ j : Fin 18 × Fin 2, f j ∣ m-8+j.1.val)
  let mass := ∑ f ∈ Fintype.piFinset P, ∏ j, (f j : ℚ)⁻¹
  let count := ∑ f ∈ Fintype.piFinset P, (C f).card
  let good := (range (2*t^6)).filter fun m => 9 ≤ m ∧
    ∀ x ∈ Icc (m-8) (m+9), ∀ p ∈ x.primeFactors, 17 < p → p^2 ≤ 2*x
  change (t : ℚ)^6 * mass ≤ K * count at hits
  have lower : (1 : ℚ) ≤ (A : ℚ)^36 * mass := by
    apply mass_bound P
    intro j
    exact localMass t (by omega) _ (by omega) (by omega)
  have qbound : (t : ℚ)^6 ≤ (A : ℚ)^36 * K * count := calc
    (t : ℚ)^6 = (t : ℚ)^6 * 1 := by ring
    _ ≤ (t : ℚ)^6 * ((A : ℚ)^36 * mass) := mul_le_mul_of_nonneg_left lower (by positivity)
    _ = (A : ℚ)^36 * ((t : ℚ)^6 * mass) := by ring
    _ ≤ (A : ℚ)^36 * (K * count) := mul_le_mul_of_nonneg_left hits (by positivity)
    _ = _ := by ring
  have nbound : t^6 ≤ A^36 * K * count := by exact_mod_cast qbound
  have hcount : count ≤ good.card := by
    apply count_le_good ht18 P C
    · intro j p hp
      obtain ⟨hi, hprime, hres⟩ := mem_filter.mp hp
      exact ⟨(mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2, hprime, hres⟩
    · intro f m hm
      obtain ⟨hi, hd⟩ := mem_filter.mp hm
      exact ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2, hd⟩
  have goodBound := nbound.trans (Nat.mul_le_mul_left (A^36 * K) hcount)
  have ht6 := Nat.le_self_pow (by decide : 6 ≠ 0) t
  refine ⟨2*t^6, by omega, ?_⟩
  change 2*t^6 < (2*(A^36 * K) + 1) * good.card
  have hpos : 0 < good.card := by
    by_contra! hz
    have : good.card = 0 := by omega
    rw [this, mul_zero] at goodBound
    omega
  rw [add_mul, one_mul, mul_assoc]
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1
