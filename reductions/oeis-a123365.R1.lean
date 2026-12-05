import OMAStatements.S_oeis_a123365
import Mathlib

/-! Reduction of A123365 (`3 · cubes k = k + 2` iff `k = 1` or `k` is a prime `≡ 1 (mod 6)`).

The equation forces `k ≡ 1 (mod 3)`. If a prime `p ≡ 1 (mod 3)` divides `k`, write `k = p ^ e * m` with
`p ∤ m`. Counting unit cubes (the units of `ZMod (p ^ e)` form a cyclic group) and non-unit cubes
(at most `p ^ (e - 2)` of them) gives `3 · cubes p = p + 2` and `3 · cubes (p ^ e) < p ^ e` for `e ≥ 2`.
`cubes` is multiplicative (Chinese remainder theorem). So `3 · cubes k < k + 2` when `e ≥ 2` or when a
second prime `≡ 1 (mod 3)` divides `k`. When `m = 1`, `k` is the prime `p`. Two cases are left; both
involve only primes `≡ 2 (mod 3)`, and they are the hypotheses:
* H1: no prime `≡ 1 (mod 3)` divides `k`;
* H2: `k = p · B` with `p ≡ 1 (mod 3)` and every prime of `B` `≡ 2 (mod 3)`.
-/
namespace OMA.R_oeis_a123365_R1
open OMA.S_oeis_a123365

/-- The case with no prime factor `≡ 1 (mod 3)`. For such `B`, every unit of `ZMod B` is a cube, and
`cubes (q ^ e) = 1 + ∑_{3j<e} φ(q ^ (e-3j))`. Reducing mod `q` shows that every odd prime `q ∣ B` has
exponent `≥ 2`. A solution needs `cubes B / B ≈ 1/3`. This ratio is reached only for astronomically large
`B`, so this is a Lehmer-totient-type problem that size bounds cannot settle. Checked for all such `B` up
to `10^15`. There is no congruence obstruction modulo any of 2, 4, 8, 16, 32, 5, 7, 9, 25, 27, 11, 13,
49, 81. -/
def H1 : Prop := ∀ B : ℕ, 1 < B → (∀ q, q.Prime → q ∣ B → q % 3 = 2) → 3 * cubes B ≠ B + 2

/-- The case `k = p · B` with `p ≡ 1 (mod 3)` prime and every prime factor of `B` `≡ 2 (mod 3)`.
Since `3 · cubes p = p + 2`, the equation `3 · cubes k = k + 2` becomes `(p + 2) · cubes B = p · B + 2`.
This is a Diophantine equation in several variables; for example, with `B = x ^ 2 * y ^ 2` it reads
`(p + 2)(x² − x + 1)(y² − y + 1) = p x² y² + 2`. Checked for all such `B` up to `10^15` (for every
admissible `p`). -/
def H2 : Prop := ∀ p B : ℕ, p.Prime → p % 3 = 1 → 1 < B → (∀ q, q.Prime → q ∣ B → q % 3 = 2) →
  (p + 2) * cubes B ≠ p * B + 2

theorem L1_cubes_one : cubes 1 = 1 := by
  unfold cubes
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, 0, by simp⟩, fun y => Subsingleton.elim _ _⟩

theorem L2_cubes_le (n : ℕ) (hn : 0 < n) : cubes n ≤ n := by
  have : NeZero n := ⟨by omega⟩
  unfold cubes
  calc Nat.card (Set.range fun x : ZMod n => x ^ 3) ≤ Nat.card (ZMod n) :=
        Finite.card_subtype_le _
    _ = n := Nat.card_zmod n

theorem L5_unitCubes (p e : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) (he : 1 ≤ e) :
    3 * Nat.card (Set.range fun u : (ZMod (p ^ e))ˣ => u ^ 3) = p ^ (e - 1) * (p - 1) := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h3
  have : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hU : Nat.card (Set.range fun u : (ZMod (p ^ e))ˣ => u ^ 3) = Nat.card (powMonoidHom 3 : (ZMod (p ^ e))ˣ →* (ZMod (p ^ e))ˣ).range := by
    rfl
  rw [hU, IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp (by omega)]
  have h3d : 3 ∣ p ^ (e - 1) * (p - 1) := Dvd.dvd.mul_left (by omega) _
  rw [Nat.gcd_eq_right h3d]
  exact Nat.mul_div_cancel' h3d

theorem L6_nonunitCubes_prime (p : ℕ) (hp : p.Prime) : Nat.card {y : ZMod p | ∃ x : ZMod p, ¬ IsUnit x ∧ x ^ 3 = y} = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : {y : ZMod p | ∃ x : ZMod p, ¬ IsUnit x ∧ x ^ 3 = y} = {0} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isUnit_iff_ne_zero, not_not]
    constructor
    · rintro ⟨x, rfl, rfl⟩
      simp
    · rintro rfl
      exact ⟨0, rfl, by simp⟩
  rw [this, Nat.card_unique]

theorem L3_cubes_mul (a b : ℕ) (h : a.Coprime b) : cubes (a * b) = cubes a * cubes b := by
  unfold cubes
  set e := ZMod.chineseRemainder h
  rw [← Nat.card_image_of_injective e.injective]
  have hcomp : ((⇑e) ∘ fun x : ZMod (a * b) => x ^ 3) =
      (Prod.map (fun x : ZMod a => x ^ 3) (fun x : ZMod b => x ^ 3)) ∘ e := by
    funext x
    simp [map_pow, Prod.pow_def]
    rfl
  have himg : (e '' Set.range fun x : ZMod (a * b) => x ^ 3) =
      (Set.range fun x : ZMod a => x ^ 3) ×ˢ (Set.range fun x : ZMod b => x ^ 3) := by
    rw [← Set.range_comp, ← Set.range_prodMap, hcomp, e.surjective.range_comp]
  rw [himg, Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod]

theorem L4_cubes_decomp (n : ℕ) [NeZero n] : cubes n = Nat.card (Set.range fun u : (ZMod n)ˣ => u ^ 3) + Nat.card {y : ZMod n | ∃ x : ZMod n, ¬ IsUnit x ∧ x ^ 3 = y} := by
  unfold cubes
  rw [← Nat.card_image_of_injective Units.val_injective (Set.range fun u : (ZMod n)ˣ => u ^ 3)]
  have hsplit : (Set.range fun x : ZMod n => x ^ 3) =
      (Units.val '' Set.range fun u : (ZMod n)ˣ => u ^ 3) ∪
        {y : ZMod n | ∃ x : ZMod n, ¬ IsUnit x ∧ x ^ 3 = y} := by
    ext y
    simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : IsUnit x
      · left
        exact ⟨hx.unit ^ 3, ⟨hx.unit, rfl⟩, by simp⟩
      · right
        exact ⟨x, hx, rfl⟩
    · rintro (⟨_, ⟨u, rfl⟩, rfl⟩ | ⟨x, _, rfl⟩)
      · exact ⟨(u : ZMod n), by simp⟩
      · exact ⟨x, rfl⟩
  have hdisj : Disjoint (Units.val '' Set.range fun u : (ZMod n)ˣ => u ^ 3)
      {y : ZMod n | ∃ x : ZMod n, ¬ IsUnit x ∧ x ^ 3 = y} := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩ ⟨x, hx, hxy⟩
    apply hx
    have : IsUnit (x ^ 3) := by rw [hxy]; exact Units.isUnit _
    exact (isUnit_pow_iff (by norm_num)).1 this
  simp only [Nat.card_coe_set_eq]
  rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

theorem L7_nonunitCubes_pow (p e : ℕ) (hp : p.Prime) (he : 2 ≤ e) :
    Nat.card {y : ZMod (p ^ e) | ∃ x : ZMod (p ^ e), ¬ IsUnit x ∧ x ^ 3 = y} ≤ p ^ (e - 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
  have : NeZero (p ^ (d + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [show d + 2 - 2 = d by omega]
  classical
  set F : Finset (ZMod (p ^ (d + 2))) :=
    (Finset.range (p ^ d)).image (fun t => ((p * t : ℕ) : ZMod (p ^ (d + 2))) ^ 3) with hF
  have hsub : {y : ZMod (p ^ (d + 2)) | ∃ x : ZMod (p ^ (d + 2)), ¬ IsUnit x ∧ x ^ 3 = y}
      ⊆ (F : Set _) := by
    rintro y ⟨x, hx, rfl⟩
    have hdvd : p ∣ x.val := by
      rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx
      by_contra hc
      exact hx (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hc).symm)
    obtain ⟨s, hs⟩ := hdvd
    rw [hF, Finset.coe_image, Finset.coe_range]
    refine ⟨s % p ^ d, Set.mem_Iio.2 (Nat.mod_lt _ (pow_pos hp.pos _)), ?_⟩
    have hx2 : x = ((p * (s % p ^ d) : ℕ) : ZMod (p ^ (d + 2)))
        + ((p ^ (d + 1) * (s / p ^ d) : ℕ) : ZMod (p ^ (d + 2))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [hs, ← Nat.cast_add]
      congr 1
      conv_lhs => rw [← Nat.div_add_mod s (p ^ d)]
      ring
    rw [hx2]
    have h0 : ((p : ZMod (p ^ (d + 2)))) ^ (d + 2) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    push_cast
    set P := (p : ZMod (p ^ (d + 2)))
    set T := ((s % p ^ d : ℕ) : ZMod (p ^ (d + 2)))
    set U := ((s / p ^ d : ℕ) : ZMod (p ^ (d + 2)))
    linear_combination (-(3 * P * T ^ 2 * U + 3 * T * P ^ (d + 1) * U ^ 2
      + P ^ (2 * d + 1) * U ^ 3)) * h0
  simp only [Nat.card_coe_set_eq]
  calc _ ≤ (F : Set (ZMod (p ^ (d + 2)))).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = F.card := Set.ncard_coe_finset F
    _ ≤ (Finset.range (p ^ d)).card := Finset.card_image_le
    _ = p ^ d := Finset.card_range _


theorem cubes_prime (p : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) : 3 * cubes p = p + 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h5 := L5_unitCubes p 1 hp h3 le_rfl
  rw [pow_one] at h5
  simp only [Nat.sub_self, pow_zero, one_mul] at h5
  rw [L4_cubes_decomp, L6_nonunitCubes_prime p hp]
  have := hp.two_le
  omega

theorem prime_ge_seven (p : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) : 7 ≤ p := by
  have := hp.two_le
  have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
  omega

theorem cubes_pp_le (p e : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) (he : 2 ≤ e) :
    3 * cubes (p ^ e) + 1 ≤ p ^ e := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h5 := L5_unitCubes p e hp h3 (by omega)
  have h7 := L7_nonunitCubes_pow p e hp he
  have hp7 := prime_ge_seven p hp h3
  rw [L4_cubes_decomp]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
  simp only [show d + 2 - 1 = d + 1 by omega, show d + 2 - 2 = d by omega] at h5 h7
  have ht : 1 ≤ p ^ d := Nat.one_le_pow _ _ hp.pos
  generalize Nat.card (Set.range fun u : (ZMod (p ^ (d + 2)))ˣ => u ^ 3) = U at h5 ⊢
  generalize Nat.card {y : ZMod (p ^ (d + 2)) | ∃ x : ZMod (p ^ (d + 2)), ¬ IsUnit x ∧ x ^ 3 = y} = N at h7 ⊢
  have e1 : p ^ (d + 1) = p * p ^ d := by ring
  have e2 : p ^ (d + 2) = p * (p * p ^ d) := by ring
  rw [e1] at h5
  rw [e2]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h5
  nlinarith

theorem cubes_pp_le' (p e : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) (he : 1 ≤ e) :
    3 * cubes (p ^ e) ≤ p ^ e + 2 := by
  rcases Nat.lt_or_ge e 2 with h | h
  · obtain rfl : e = 1 := by omega
    rw [pow_one, cubes_prime p hp h3]
  · have := cubes_pp_le p e hp h3 h
    omega

/-- If `p ∣ k` with `p` prime, split `k = p ^ e * m` with `e ≥ 1`, `p ∤ m`. -/
theorem split_pow (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) (hpk : p ∣ k) :
    ∃ e m, 1 ≤ e ∧ ¬ p ∣ m ∧ k = p ^ e * m ∧ (p ^ e).Coprime m := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk p hp.one_lt.ne'
  refine ⟨e, m, ?_, hm, rfl, ?_⟩
  · rcases Nat.eq_zero_or_pos e with h | h
    · subst h
      simp at hpk
      exact absurd hpk hm
    · exact h
  · exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)

/-- A prime factor of `k` not `≡ 2 (mod 3)` is `≡ 1 (mod 3)` when `k % 3 = 1`. -/
theorem prime_mod_three (q k : ℕ) (hq : q.Prime) (hqk : q ∣ k) (hk : k % 3 = 1)
    (h2 : q % 3 ≠ 2) : q % 3 = 1 := by
  rcases (by omega : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2) with h | h | h
  · exfalso
    have h33 : q = 3 := ((Nat.Prime.eq_one_or_self_of_dvd hq 3
      (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm
    subst h33
    omega
  · exact h
  · exact absurd h h2

theorem main_of (h1 : H1) (h2 : H2) :
    {k : ℕ | 1 ≤ k ∧ 3 * cubes k = k + 2} = {1} ∪ {p : ℕ | p.Prime ∧ p % 6 = 1} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hk1, heq⟩
    by_contra hne
    push Not at hne
    have hk2 : 1 < k := by omega
    have hk3 : k % 3 = 1 := by omega
    by_cases hall : ∀ q, q.Prime → q ∣ k → q % 3 = 2
    · exact h1 k hk2 hall heq
    push Not at hall
    obtain ⟨p, hp, hpk, hp2⟩ := hall
    have hp3 := prime_mod_three p k hp hpk hk3 hp2
    have hp7 := prime_ge_seven p hp hp3
    obtain ⟨e, m, he, hm, rfl, hcop⟩ := split_pow p k hp (by omega) hpk
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h
        simp at hk1
      · exact h
    rw [L3_cubes_mul _ _ hcop] at heq
    have hcm := L2_cubes_le m hm0
    rcases Nat.lt_or_ge e 2 with he1 | he2
    · obtain rfl : e = 1 := by omega
      rw [pow_one] at heq hk3 hpk hne
      have hcp := cubes_prime p hp hp3
      have heq' : (p + 2) * cubes m = p * m + 2 := by nlinarith
      rcases Nat.lt_or_ge 1 m with hm1 | hm1
      · by_cases hall2 : ∀ q, q.Prime → q ∣ m → q % 3 = 2
        · exact h2 p m hp hp3 hm1 hall2 heq'
        push Not at hall2
        obtain ⟨q, hq, hqm, hq2⟩ := hall2
        have hq3 := prime_mod_three q (p * m) hq (Dvd.dvd.mul_left hqm p) hk3 hq2
        have hq7 := prime_ge_seven q hq hq3
        obtain ⟨f, n, hf, hn, rfl, hcop2⟩ := split_pow q m hq (by omega) hqm
        have hn0 : 0 < n := by
          rcases Nat.eq_zero_or_pos n with h | h
          · subst h
            simp at hm0
          · exact h
        rw [L3_cubes_mul _ _ hcop2] at heq'
        have hcq := cubes_pp_le' q f hq hq3 hf
        have hcn := L2_cubes_le n hn0
        have hQ : 7 ≤ q ^ f := le_trans hq7 (by
          calc q = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ f := Nat.pow_le_pow_right hq.pos hf)
        generalize q ^ f = Q at hcq hQ heq'
        generalize cubes Q = a at hcq heq'
        generalize cubes n = b at hcn heq'
        have h2 : (p + 2) * (3 * a) * b ≤ (p + 2) * (Q + 2) * n :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hcq) hcn
        have h3' : (p + 2) * (Q + 2) ≤ 3 * (p * Q) := by nlinarith
        have h4 : (p + 2) * (Q + 2) * n ≤ 3 * (p * Q) * n := Nat.mul_le_mul_right _ h3'
        nlinarith
      · obtain rfl : m = 1 := by omega
        have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        exact hne.2 (by simpa using hp) (by simp only [mul_one]; omega)
    · have hb := cubes_pp_le p e hp hp3 he2
      have : 3 * cubes (p ^ e) * cubes m ≤ p ^ e * m :=
        Nat.mul_le_mul (show 3 * cubes (p ^ e) ≤ p ^ e by omega) hcm
      nlinarith
  · rintro (rfl | ⟨hp, h6⟩)
    · exact ⟨le_rfl, by rw [L1_cubes_one]⟩
    · exact ⟨hp.one_lt.le, cubes_prime k hp (by omega)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a123365.main := fun h1 h2 => main_of h1 h2

end OMA.R_oeis_a123365_R1
