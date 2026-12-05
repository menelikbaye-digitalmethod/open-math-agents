import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1
-- Credit: @UlteriorAI
-- H1 := ∃ A : ℕ, ∀ a s F G : ℕ, 4≤a → 266<s → Odd s → (¬3∣s) → (¬5∣s) → (¬7∣s) →     (∀d∈({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797}:Finset ℕ),(3*s)%(2*d)≠d) →     (∀d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157}:Finset ℕ),a%(2*d)≠d) →     4*G=3^s+1 → 7*F+3^s=3^(2*s)+1 →     let i := F.log2+1     i≤a-4 → F<2^i → 24*2^i<35*F →     ∀ U V : Finset ℕ, Disjoint U V → 5∈V →     (∀r∈U∪V,r.Prime ∧ 3<r ∧ r≠7 ∧ ¬7∣r+1) →     (∀v : ℕ,v∣s → 1<v → ∃p∈V,∃q∈U,p∣G ∧ q∣F ∧       orderOf (3:ZMod p)=2*v ∧ orderOf (3:ZMod q)=6*v ∧ 2*v∣p-1 ∧ 6*v∣q-1) →     (∀q : ℕ,q.Prime → q∣F → 6∣q-1) →     s.divisors.card≤F.primeFactors.card+1 →     (∃ H : Finset ℕ, (∀h∈H,h.Prime ∧ 5≤h ∧ 2^h-1∈U) ∧       F.primeFactors.card≤H.card ∧ H.card*(H.card+4) ≤ i) →     (∀r∈U,r%3=1) →     F*(∏r∈U,(r+1))=2^i*(∏r∈U,r) →     (2^a+1)*G*(∏r∈V,(r+1))=2^(a-4-i)*3^(3*s)*(∏r∈V,r) →     let D := 2^i-F     4 ≤ i-D.log2 → i-D.log2 ≤ 5 → 31∈U → (∀ q∈U, 31≤q) →     2^i ≤ 32*D → 45*D ≤ 4*2^i → a≤A

/-!
The Aurifeuillean factors of the sixth cyclotomic polynomial at an odd
power of three are almost equal. Removing the factor seven from one of
them puts their ratio strictly between 5 and 36/5. Each factor must attain at least nine tenths of its assigned power of
two, which rules out this interval for the ratio.

For the classical factorization see S. S. Wagstaff Jr., “Algebraic factors
of b^n − 1 and b^n + 1,” p. 16. We use the seed splitting lemmas of
@intellicoins1 from PR #65707.
-/

namespace UnitaryPerfectBinarySeed

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1 (split_seed complementary)

/-- Each of the two unnormalized factors lies within a factor 36/35
of the other. Dividing one of them by seven gives the stated gap. -/
private lemma ternary_factors {s F : ℕ} (hs : 9 ≤ s) (odd : Odd s)
    (seed : 7 * F + 3 ^ s = 3 ^ (2 * s) + 1) :
    ∃ L S : ℕ, F = L * S ∧ 5 * S < L ∧ 5 * L < 36 * S := by
  obtain ⟨k, hk⟩ := odd
  let t : ℕ := 3 ^ k
  have large : 81 ≤ t := Nat.pow_le_pow_right (n := 3) (by decide) (show 4 ≤ k by omega)
  have mass : 81 * t ≤ t * t := Nat.mul_le_mul_right t large
  have power : 3 ^ s = 3 * t * t := by
    rw [hk, show 2 * k + 1 = k + k + 1 by omega, pow_succ, pow_add]
    dsimp only [t]
    ring
  rw [show 2 * s = s + s by omega, pow_add, power] at seed
  let lo := 3 * t * t + 1 - 3 * t
  let hi := 3 * t * t + 1 + 3 * t
  have lo_eq : lo + 3 * t = 3 * t * t + 1 :=
    Nat.sub_add_cancel (by nlinarith only [mass])
  have hi_eq : hi = 3 * t * t + 1 + 3 * t := rfl
  have ordered : lo ≤ hi := by omega
  have close : 35 * hi < 36 * lo := by nlinarith only [lo_eq, hi_eq, mass, large]
  have product : lo * hi + (3 * t) * (3 * t) = (3 * t * t + 1) * (3 * t * t + 1) := by
    calc
      _ = (lo + 3 * t) * (lo + 3 * t) := by
        rw [show hi = lo + 3 * t + 3 * t by omega]
        ring
      _ = _ := by rw [lo_eq]
  have eq : 7 * F = lo * hi := by nlinarith only [seed, product]
  have divides : 7 ∣ lo * hi := ⟨F, eq.symm⟩
  rcases (show Nat.Prime 7 by decide).dvd_mul.mp divides with h | h
  · obtain ⟨z, hz⟩ := h
    refine ⟨hi, z, ?_, by omega, by omega⟩
    rw [hz] at eq
    nlinarith only [eq]
  · obtain ⟨z, hz⟩ := h
    refine ⟨lo, z, ?_, by omega, by omega⟩
    rw [hz] at eq
    nlinarith only [eq]

/-- Every seed factor is at most the power of two assigned to its subproduct. -/
private lemma seed_le_power {X j : ℕ} {T : Finset ℕ} (pos : ∀ r ∈ T, 0 < r)
    (bal : X * (∏ r ∈ T, (r + 1)) = 2 ^ j * (∏ r ∈ T, r)) : X ≤ 2 ^ j := by
  have cmp : (∏ r ∈ T, r) ≤ ∏ r ∈ T, (r + 1) :=
    Finset.prod_le_prod' (fun r _ => Nat.le_succ r)
  by_contra! h
  have strict := Nat.mul_lt_mul_of_pos_right h (Finset.prod_pos pos)
  have weak := Nat.mul_le_mul_left X cmp
  omega

/-- If both factors are at most their respective powers of two and
their product attains nine tenths, each attains nine tenths. -/
private lemma factor_lower {X Y m n : ℕ} (hy : Y ≤ 2 ^ n)
    (density : 9 * (2 ^ m * 2 ^ n) ≤ 10 * (X * Y)) : 9 * 2 ^ m ≤ 10 * X := by
  by_contra! h
  have strict := Nat.mul_lt_mul_of_pos_right h (show 0 < (2 : ℕ) ^ n by positivity)
  have weak := Nat.mul_le_mul_left (10 * X) hy
  nlinarith only [strict, weak, density]

/-- Split the given prime product and retain the density bound on both factors. -/
private lemma binary_factor_windows {L S i : ℕ} {U : Finset ℕ}
    (pr : ∀ r ∈ U, r.Prime ∧ 3 < r)
    (bal : L * S * (∏ r ∈ U, (r + 1)) = 2 ^ i * (∏ r ∈ U, r))
    (density : 9 * 2 ^ i ≤ 10 * (L * S)) :
    ∃ m n : ℕ, L ≤ 2 ^ m ∧ 9 * 2 ^ m ≤ 10 * L ∧ S ≤ 2 ^ n ∧ 9 * 2 ^ n ≤ 10 * S := by
  have full : L * S * (∏ r ∈ U, (r + 1)) = 2 ^ i * 3 ^ 0 * (∏ r ∈ U, r) := by
    simpa only [pow_zero, mul_one] using bal
  obtain ⟨T, sub, m, hm, j, hj, left⟩ := split_seed U pr L S i 0 full
  have zero : j = 0 := by omega
  subst j
  have pos (r : ℕ) (hr : r ∈ U) : 0 < r := (pr r hr).1.pos
  have right := complementary sub pos hm hj left full
  simp only [Nat.sub_self, pow_zero, mul_one] at left right
  have lmax := seed_le_power (fun r hr => pos r (sub hr)) left
  have smax := seed_le_power (fun r hr => pos r (Finset.mem_sdiff.mp hr).1) right
  have add : m + (i - m) = i := by omega
  rw [← add, pow_add] at density
  refine ⟨m, i - m, lmax, factor_lower smax density, smax, factor_lower lmax ?_⟩
  calc
    9 * (2 ^ (i - m) * 2 ^ m) = 9 * (2 ^ m * 2 ^ (i - m)) := by ring
    _ ≤ 10 * (L * S) := density
    _ = 10 * (S * L) := by ring

/-- The order-six seed cannot admit a pure binary product whose normalized
defect is at most one tenth, for any odd exponent at least nine. -/
theorem no_dense_binary_seed {s F i : ℕ} {U : Finset ℕ} (hs : 9 ≤ s) (odd : Odd s)
    (seed : 7 * F + 3 ^ s = 3 ^ (2 * s) + 1)
    (pr : ∀ r ∈ U, r.Prime ∧ 3 < r)
    (bal : F * (∏ r ∈ U, (r + 1)) = 2 ^ i * (∏ r ∈ U, r))
    (density : 9 * 2 ^ i ≤ 10 * F) : False := by
  obtain ⟨L, S, fac, apart, near⟩ := ternary_factors hs odd seed
  rw [fac] at bal density
  obtain ⟨m, n, lmax, lmin, smax, smin⟩ := binary_factor_windows pr bal density
  by_cases ex : m ≤ n + 2
  · have bound : (2 : ℕ) ^ m ≤ 4 * 2 ^ n := calc
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) ex
      _ = _ := by rw [pow_add]; ring
    omega
  · have bound : 8 * (2 : ℕ) ^ n ≤ 2 ^ m := calc
      _ = 2 ^ (n + 3) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    omega

end UnitaryPerfectBinarySeed

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro a s F G _ hs odd _ _ _ _ _ _ seed
  dsimp only
  intro _ low _ U V _ _ allowed _ _ _ _ _ bal _ _ _ _ _ _ defect
  have pr (r : ℕ) (hr : r ∈ U) : r.Prime ∧ 3 < r := by
    obtain ⟨hp, gt, _, _⟩ := allowed r (Finset.mem_union_left V hr)
    exact ⟨hp, gt⟩
  exact (UnitaryPerfectBinarySeed.no_dense_binary_seed (by omega) odd seed pr bal (by omega)).elim
