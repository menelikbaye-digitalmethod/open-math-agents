import OMAReductions.R_mo_504693_R1

-- Step mo-504693.R1.H1 of Strings of noncototients
-- Credit: @a847778751-sys

open Nat

-- Add one odd prime at a time to the progression. Each pair (i, y)
-- requires a prime modulo which 2*(x+i) has residue y.
private lemma congruence_block (M : ℕ) (hM : 0 < M) (s : Finset (ℕ × ℕ)) :
    ∃ P C r : ℕ, 0 < P ∧ M ∣ P ∧ r ≡ 0 [MOD M] ∧
      ∀ x : ℕ, x ≡ r [MOD P] → C < x →
        ∀ t ∈ s, ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧
          2 * (x + t.1) ≡ t.2 [MOD q] ∧ (q + 1) * t.2 < x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨M, 0, 0, hM, dvd_rfl, Nat.ModEq.refl _, by simp⟩
  | @insert t s ht ih =>
    obtain ⟨P, C, r, hP, hMP, hr, hold⟩ := ih
    obtain ⟨q, hqbound, hq⟩ := Nat.exists_infinite_primes (P + 2)
    have hq₂ : q ≠ 2 := by omega
    have hco : P.Coprime q := by
      apply Nat.Coprime.symm
      apply (hq.coprime_iff_not_dvd).mpr
      intro h
      have := Nat.le_of_dvd hP h
      omega
    obtain ⟨u, hu⟩ := hq.odd_of_ne_two hq₂
    let b := (u + 1) * t.2 + t.1 * (q - 1)
    have hbi : b + t.1 = (u + 1) * t.2 + t.1 * q := by
      dsimp [b]
      have hsucc : (q - 1).succ = q := by omega
      rw [Nat.add_assoc, ← Nat.mul_succ, hsucc]
    have htwo : 2 * (u + 1) = q + 1 := by omega
    have hb : 2 * (b + t.1) ≡ t.2 [MOD q] := by
      have he : 2 * (b + t.1) = q * (t.2 + 2 * t.1) + t.2 := by
        rw [hbi, Nat.mul_add, ← Nat.mul_assoc, htwo]
        ring
      rw [he]
      exact Nat.ModEq.modulus_mul_add
    let r' := Nat.chineseRemainder hco r b
    refine ⟨P * q, max C ((q + 1) * t.2), r', Nat.mul_pos hP hq.pos,
      hMP.trans (dvd_mul_right P q), ?_, ?_⟩
    · exact (r'.property.1.of_dvd hMP).trans hr
    intro x hx hlarge v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · have hxq : x ≡ b [MOD q] :=
        (hx.of_dvd (dvd_mul_left q P)).trans r'.property.2
      exact ⟨q, hq, hq₂, ((hxq.add_right v.1).mul_left 2).trans hb,
        lt_of_le_of_lt (le_max_right _ _) hlarge⟩
    · exact hold x ((hx.of_dvd (dvd_mul_right P q)).trans r'.property.1)
        (lt_of_le_of_lt (le_max_left _ _) hlarge) v hv

theorem OMA.solution : OMA.R_mo_504693_R1.H1 := by
  intro k
  let s : Finset (ℕ × ℕ) :=
    Finset.Icc 1 k ×ˢ insert 0 ((Finset.range (k + 1)).image fun a => 2 ^ a)
  obtain ⟨P, C, r, hP, hMP, hr, hblock⟩ :=
    congruence_block (2 ^ k) (by positivity) s
  refine ⟨r + P * (C + 1), ?_⟩
  intro z
  let x := r + P * (z / P + (C + 1))
  have hdiv := Nat.mod_add_div z P
  have hmod := Nat.mod_lt z hP
  have hPlo : C + 1 ≤ P * (C + 1) := Nat.le_mul_of_pos_left _ hP
  have hZ : z ≤ x := by
    dsimp [x]
    rw [Nat.mul_add]
    have hP' : P ≤ P * (C + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hB : x ≤ z + (r + P * (C + 1)) := by
    dsimp [x]
    rw [Nat.mul_add]
    omega
  have hC : C < x := by
    dsimp [x]
    rw [Nat.mul_add]
    omega
  have hx : x ≡ r [MOD P] := by
    dsimp [x]
    rw [Nat.add_comm]
    exact Nat.ModEq.modulus_mul_add
  have hxM : 2 ^ k ∣ x := Nat.modEq_zero_iff_dvd.mp ((hx.of_dvd hMP).trans hr)
  refine ⟨x, hZ, hB, ?_⟩
  intro m hmlo hmhi hme a
  obtain ⟨v, hv⟩ := hme
  let i := v - x
  have hi : 1 ≤ i ∧ i ≤ k := by dsimp [i]; omega
  have hmi : m = 2 * (x + i) := by dsimp [i]; omega
  have hi_mem : i ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr hi
  constructor
  · have ht : (i, 0) ∈ s := by simp [s, hi_mem]
    obtain ⟨q, hq, hq₂, hmodq, _⟩ := hblock x hx hC (i, 0) ht
    intro he
    have hd : q ∣ 2 := hq.dvd_of_dvd_pow (m := 2) (n := a) (by
      rw [← he, hmi]
      exact Nat.modEq_zero_iff_dvd.mp hmodq)
    exact hq₂ ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  intro p hp _ hmp
  have ha : a < k + 1 := by
    by_contra! hlarge
    have hd : 2 ^ (k + 1) ∣ m :=
      (Nat.pow_dvd_pow 2 hlarge).trans (hmp.symm ▸ dvd_mul_right (2 ^ a) (p + 1))
    rw [pow_succ', hmi] at hd
    have hs := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (2 : ℕ)) hd
    have hi_dvd : 2 ^ k ∣ i := (Nat.dvd_add_iff_right hxM).mpr hs
    have hle := Nat.le_of_dvd (by omega : 0 < i) hi_dvd
    have hlt := k.lt_two_pow_self
    omega
  have ht : (i, 2 ^ a) ∈ s := by
    apply Finset.mem_product.mpr
    exact ⟨hi_mem, Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨a, Finset.mem_range.mpr ha, rfl⟩)⟩
  obtain ⟨q, hq, hq₂, hmodq, hqbound⟩ := hblock x hx hC (i, 2 ^ a) ht
  have hmodm : m ≡ 2 ^ a [MOD q] := by simpa only [hmi] using hmodq
  have hd : q ∣ 2 ^ a * p := by
    apply Nat.add_modEq_left_iff.mp
    simpa only [hmp, Nat.mul_add, Nat.mul_one, Nat.add_comm] using hmodm
  have hqp : q ∣ p := (hq.dvd_mul.mp hd).resolve_left fun h =>
    hq₂ ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  have hqeq : q = p := (Nat.dvd_prime_two_le hp hq.two_le).mp hqp
  have hmul : (q + 1) * 2 ^ a < m := by
    rw [hmi]
    exact (show (q + 1) * 2 ^ a < x from hqbound).trans_le (by omega)
  rw [hqeq, hmp, Nat.mul_comm (p + 1)] at hmul
  exact (lt_irrefl _ hmul)
