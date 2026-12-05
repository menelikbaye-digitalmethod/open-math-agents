import OMAStatements.S_oeis_a279862

namespace OMA.S_oeis_a279862

/-- Small primes see the same residues at every point of the progression. -/
private theorem noSmallDivisor (k : ℤ) (i : ℕ) (hi : i ∈ offsets)
    (p : ℕ) (hp : p.Prime) (hlt : p < 50) : ¬ (p : ℤ) ∣ (base k + i) := by
  have sieve : ∀ q : Fin 50, q.val.Prime → (q.val : ℤ) ∣ R ∧
      ∀ j : Fin offsets.length, ¬ (q.val : ℤ) ∣ ((Q : ℤ) + offsets.get j) := by decide
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hi
  obtain ⟨step, residue⟩ := sieve ⟨p, hlt⟩ hp
  rw [base, add_right_comm, dvd_add_left (step.mul_left k)]
  exact residue j

private def productAt (k : ℕ) : ℕ :=
  ∏ i ∈ offsets.toFinset, (R * k + (Q + i))

private theorem admissible (p : ℕ) (hp : p.Prime) :
    ∃ t : ℤ, ∀ j : Fin offsets.length,
      ¬ (p : ℤ) ∣ ((R : ℤ) * t + ((Q : ℤ) + offsets.get j)) := by
  have witness : ∃ t : ℕ, ¬ p ∣ productAt t := by
    by_contra! h
    have hd := Nat.dvd_gcd (h 0) (h 2)
    rw [show (productAt 0).gcd (productAt 2) = 1 by decide] at hd
    exact hp.not_dvd_one hd
  obtain ⟨t, ht⟩ := witness
  refine ⟨t, ?_⟩
  intro j hj
  have factor : p ∣ R * t + (Q + offsets.get j) := by exact_mod_cast hj
  apply ht (factor.trans ?_)
  exact Finset.dvd_prod_of_mem (fun i : ℕ => R * t + (Q + i))
    (List.mem_toFinset.mpr (List.get_mem ..))

/-- The primes up to 13 already exclude every other position in this window. -/
private theorem exactWindow (k : ℕ)
    (hk : ∀ i ∈ offsets, Nat.Prime (base (k : ℤ) + i).toNat) :
    primeCount (base (k : ℤ)) = 23 := by
  have wheel : ∀ j : Fin 100, Nat.Coprime 30030 (Q + j.val) ↔ j.val ∈ offsets := by decide
  have inside : ∀ j : Fin offsets.length, offsets.get j ∈ Finset.Ioo (0 : ℕ) 100 := by decide
  suffices (Finset.Ioo (0 : ℕ) 100).filter (fun i : ℕ => Nat.Prime (base (k : ℤ) + i).toNat)
      = offsets.toFinset by rw [primeCount, this]; decide
  ext i
  simp only [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hi, prime⟩
    apply (wheel ⟨i, (Finset.mem_Ioo.mp hi).2⟩).1
    have prime' : Nat.Prime (Q + i + k * R) := by
      have cast : base (k : ℤ) + i = (↑(Q + i + k * R) : ℤ) := by
        simp [base, add_right_comm]
      rwa [cast, Int.toNat_natCast] at prime
    have cop : Nat.Coprime 30030 (Q + i + k * R) := by
      apply Nat.Coprime.symm
      apply prime'.coprime_iff_not_dvd.mpr
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 30030) h
      have : 30030 < Q := by decide
      omega
    rw [show R = (R / 30030) * 30030 by decide, ← Nat.mul_assoc,
      Nat.coprime_add_mul_right_right] at cop
    exact cop
  · intro hi
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hi
    exact ⟨inside j, hk _ (List.get_mem ..)⟩

end OMA.S_oeis_a279862

open OMA.S_oeis_a279862 in
theorem OMA.solution : type_of% @OMA.S_oeis_a279862.main := by
  refine ⟨by decide, by decide, noSmallDivisor, fun dickson => ?_⟩
  have inf := dickson offsets.length (fun _ => (R : ℤ))
    (fun j => (Q : ℤ) + offsets.get j) (by decide) (fun _ => by decide) admissible
  suffices good : {k : ℕ | (∀ i ∈ offsets, Nat.Prime (base (k : ℤ) + i).toNat) ∧
      primeCount (base (k : ℤ)) = 23}.Infinite by
    obtain ⟨k, _, count⟩ := good.nonempty
    have aligned : base (k : ℤ) = 10 * ((Q/10 + k*(R/10) : ℕ) : ℤ) := by
      push_cast
      norm_num [base, Q, R]
      ring
    rw [aligned] at count
    have hex : ∃ j : ℕ, primeCount (10 * (j : ℤ)) = 23 := ⟨_, count⟩
    exact ⟨⟨Nat.find hex, dif_pos hex⟩, good⟩
  apply inf.mono
  intro k h
  suffices allPrime : ∀ i ∈ offsets, Nat.Prime (base (k : ℤ) + i).toNat from
    ⟨allPrime, exactWindow k allPrime⟩
  intro i hi
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hi
  simpa only [base, mul_comm, add_left_comm, add_comm, add_assoc] using h j
