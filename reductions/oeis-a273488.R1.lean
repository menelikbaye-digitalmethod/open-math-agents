import OMAStatements.S_oeis_a273488

namespace OMA.R_oeis_a273488_R1

private theorem consecutiveCubes (n : ℕ) (hn : 512 ≤ n) :
    ∃ t : ℕ, n ≤ t ^ 3 ∧ (t + 1) ^ 3 < 2 * n := by
  by_cases h : n = 512
  · subst n
    exact ⟨8, by decide, by decide⟩
  have hex : ∃ t : ℕ, n ≤ t ^ 3 := ⟨n, le_self_pow₀ (by omega) (by decide)⟩
  let t := Nat.find hex
  have ht : n ≤ t ^ 3 := Nat.find_spec hex
  have ht9 : 9 ≤ t := by
    by_contra hh
    have h8 : t ≤ 8 := by omega
    have hc : t ^ 3 ≤ (8 : ℕ) ^ 3 := Nat.pow_le_pow_left h8 _
    omega
  have hp : (t - 1) ^ 3 < n := by
    exact Nat.lt_of_not_ge (Nat.find_min hex (by omega : t - 1 < t))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht9
  refine ⟨t, ht, ?_⟩
  rw [hk] at hp ⊢
  have hm : 9 + k - 1 = 8 + k := by omega
  rw [hm] at hp
  have hpoly : (9 + k + 1) ^ 3 ≤ 2 * (8 + k) ^ 3 := by
    nlinarith [Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 2)]
  omega

private theorem cardUnitsCoprime (p a : ℕ) (hp : p.Prime) (hmod : p % 3 = 2)
    (ha : 0 < a) : (Nat.card (ZMod (p ^ a))ˣ).Coprime 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ hp]
  apply Nat.Coprime.mul_left
  · exact ((Nat.prime_three.coprime_iff_not_dvd).2 (by omega : ¬ 3 ∣ p)).symm.pow_left _
  · exact ((Nat.prime_three.coprime_iff_not_dvd).2
      (by have := hp.two_le; omega : ¬ 3 ∣ p - 1)).symm

private theorem cubeInjective (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 2) :
    Function.Injective (fun x : ZMod p => x ^ 3) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : (Nat.card (ZMod p)ˣ).Coprime 3 := by
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    exact ((Nat.prime_three.coprime_iff_not_dvd).2
      (by have := hp.two_le; omega : ¬ 3 ∣ p - 1)).symm
  intro x y hxy
  by_cases hx : x = 0
  · subst x
    exact (eq_zero_of_pow_eq_zero (by simpa using hxy.symm : y ^ 3 = 0)).symm
  by_cases hy : y = 0
  · subst y
    exact eq_zero_of_pow_eq_zero (by simpa using hxy : x ^ 3 = 0)
  have h := (powCoprime hcard).injective
    (a₁ := Units.mk0 x hx) (a₂ := Units.mk0 y hy) (Units.ext (by simpa using hxy))
  exact congrArg Units.val h

private theorem unitOfReduction (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (u : ZMod (p ^ a)) (h : ZMod.castHom (dvd_pow_self p ha.ne') (ZMod p) u ≠ 0) :
    IsUnit u := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val u] at h ⊢
  simpa only [map_natCast, ne_eq, ZMod.natCast_eq_zero_iff,
    ZMod.isUnit_natCast_iff_not_dvd_pow hp ha] using h

private theorem primePowerTwoLarge (p a : ℕ) (hp : p.Prime) (hmod : p % 3 = 2)
    (ha : 0 < a) (hn : 512 ≤ p ^ a) (r : ℕ) (hr : r < p ^ a) :
    ∃ x y z : ℕ, x < p ^ a ∧ y < p ^ a ∧ z < p ^ a ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧
      (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % p ^ a = r := by
  let n := p ^ a
  have : NeZero n := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let red : ZMod n →+* ZMod p := ZMod.castHom (dvd_pow_self p ha.ne') _
  have hn_p : (n : ZMod p) = 0 := by
    exact (ZMod.natCast_eq_zero_iff n p).mpr (dvd_pow_self p ha.ne')
  have h19 : IsUnit (-(19 : ZMod n)) := by
    apply unitOfReduction p a hp ha
    change red (-(19 : ZMod n)) ≠ 0
    rw [map_neg, neg_ne_zero, map_ofNat]
    change ((19 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd
    have he := (Nat.dvd_prime (by decide : Nat.Prime 19)).1 hd
    rcases he with he | he <;> simp_all
  obtain ⟨t, ht, ht'⟩ := consecutiveCubes n hn
  have hmon : t ^ 3 ≤ (t + 1) ^ 3 := Nat.pow_le_pow_left (by omega) _
  have pick : ∀ s : ℕ, n ≤ s ^ 3 → s ^ 3 < 2 * n →
      (s : ZMod p) ^ 9 ≠ (r : ZMod p) →
      ∃ x y z : ℕ, x < n ∧ y < n ∧ z < n ∧
        (∃ t : ℕ, x + y + z = t ^ 3) ∧
        (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % n = r := by
    intro s hs hs' hsr
    let x := s ^ 3 - n
    have hx_lt : x < n := by dsimp [x]; omega
    have hsum : x + n = s ^ 3 := Nat.sub_add_cancel hs
    have hxp : (x : ZMod p) = (s : ZMod p) ^ 3 := by
      have h := congrArg (fun k : ℕ => (k : ZMod p)) hsum
      simpa [hn_p] using h
    have hu : IsUnit ((r : ZMod n) - (x : ZMod n) ^ 3) := by
      apply unitOfReduction p a hp ha
      change red ((r : ZMod n) - (x : ZMod n) ^ 3) ≠ 0
      rw [map_sub, map_pow, map_natCast, map_natCast, hxp, ← pow_mul, sub_ne_zero]
      exact hsr.symm
    obtain ⟨u, hu⟩ := hu
    obtain ⟨v, hv⟩ := h19
    obtain ⟨w, hw⟩ := (powCoprime (cardUnitsCoprime p a hp hmod ha)).surjective (v⁻¹ * u)
    have hw' : w ^ 3 = v⁻¹ * u := hw
    have he := congrArg Units.val (show v * w ^ 3 = u by rw [hw', ← mul_assoc, mul_inv_cancel, one_mul])
    change (v : ZMod n) * (w : ZMod n) ^ 3 = (u : ZMod n) at he
    rw [hv, hu] at he
    let y := (w : ZMod n).val
    have hy : (y : ZMod n) = w := ZMod.natCast_zmod_val _
    have hy_lt : y < n := ZMod.val_lt _
    have : Fact (1 < n) := ⟨by omega⟩
    have hy0 : 0 < y := by
      by_contra hh
      have hz : y = 0 := by omega
      exact w.ne_zero (by simpa [hz] using hy.symm)
    let z := n - y
    have hz_lt : z < n := by dsimp [z]; omega
    have hyz : y + z = n := by dsimp [z]; omega
    have hz : (z : ZMod n) = -(y : ZMod n) := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, Nat.add_comm z y, hyz, ZMod.natCast_self]
    refine ⟨x, y, z, hx_lt, hy_lt, hz_lt, ⟨s, by rwa [Nat.add_assoc, hyz]⟩, ?_⟩
    have hf : ((x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3 : ℕ) : ZMod n) = (r : ZMod n) := by
      push_cast
      rw [hz, hy]
      linear_combination he
    have hr' : r < n := hr
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hr'] using congrArg ZMod.val hf
  by_cases htr : (t : ZMod p) ^ 9 = (r : ZMod p)
  · apply pick (t + 1) (ht.trans hmon) ht'
    intro h
    rw [← htr, Nat.cast_add, Nat.cast_one] at h
    have hc := cubeInjective p hp hmod
    have hh : (((t : ZMod p) + 1) ^ 3) ^ 3 = ((t : ZMod p) ^ 3) ^ 3 := by
      simpa only [← pow_mul] using h
    have hlin := hc (hc hh)
    exact one_ne_zero (add_left_cancel (hlin.trans (add_zero _).symm))
  · exact pick t ht (hmon.trans_lt ht') htr

def H1 : Prop := ∀ p a : ℕ, p.Prime → 0 < a → (p % 3 ≠ 2 ∨ p ^ a < 512) →
  ∀ r : ℕ, r < p ^ a →
  ∃ x y z : ℕ, x < p ^ a ∧ y < p ^ a ∧ z < p ^ a ∧
    (∃ t : ℕ, x + y + z = t ^ 3) ∧
    (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % (p ^ a) = r

def H2 : Prop := ∀ n p q : ℕ, 0 < n → p.Prime → q.Prime → p ≠ q →
  p ∣ n → q ∣ n → ∀ r : ℕ, r < n →
  ∃ x y z : ℕ, x < n ∧ y < n ∧ z < n ∧
    (∃ t : ℕ, x + y + z = t ^ 3) ∧
    (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % n = r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273488.main := by
  intro hpowers hmixed n hn r hr
  by_cases h1 : n = 1
  · subst n
    have hr0 : r = 0 := by omega
    subst r
    exact ⟨0, 0, 0, by decide, by decide, by decide, ⟨0, by decide⟩, by decide⟩
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
    by_cases h : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ≠ p
    · obtain ⟨q, hq, hqn, hqp⟩ := h
      exact hmixed n p q hn hp hq hqp.symm hpn hqn r hr
    · have ha := Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' (p := p)
        (fun hq hqn => by_contra fun hqp => h ⟨_, hq, hqn, hqp⟩)
      generalize n.primeFactorsList.length = a at ha
      have ha0 : 0 < a := by
        by_contra han
        have : a = 0 := by omega
        exact h1 (by simpa [this] using ha)
      rw [ha] at hr ⊢
      by_cases hmod : p % 3 = 2
      · by_cases hsize : 512 ≤ p ^ a
        · exact primePowerTwoLarge p a hp hmod ha0 hsize r hr
        · exact hpowers p a hp ha0 (Or.inr (by omega)) r hr
      · exact hpowers p a hp ha0 (Or.inl hmod) r hr

end OMA.R_oeis_a273488_R1
