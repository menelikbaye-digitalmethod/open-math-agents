import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Credit: @UlteriorAI
/-!
Write the binary exponent as `a = 2^t * u` with `u` odd and put `x = 2^(2^t)`.
A prime divisor of the Fermat number `x+1` that is 2 modulo 3 bounds the
dyadic level in terms of the repeated-prime cutoff. For each odd prime power
`p^(j+1) ∣ u` above that cutoff, the quotient of `x^(p^(j+1))+1` by
`x^(p^j)+1` is squarefree. Every prime other than the possible factor `p`
has exact order `p^(j+1)` for `-x` and occurs among the isolated seed primes.

The two inputs concern prime indices at a fixed Fermat level and higher
powers of one fixed prime at that level. Finite maxima give the uniform
estimate. The large-prime classification is from @yuka30240. The Fermat
witness adapts @jaredsaintaubin's argument in PR #39881. The alternating
quotient and order argument follow @AlfredMelson's CommonBinaryPrime in PR #54264.
Mathlib supplies odd-prime LTE and Lucas's Fermat-factor congruence.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

/-- The cutoff bounds the dyadic level and captures a residue-two prime of its Fermat number. -/
theorem fermat_cutoff {n B t u : ℕ} {S : Finset ℕ}
    (hu : Odd u) (ha : padicValNat 2 n = 2 ^ t * u) (ha8 : 8 ∣ padicValNat 2 n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (cut : ∀ p ∈ S, p ∣ 2 ^ padicValNat 2 n + 1 → p ≤ B)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : ∃ q ∈ S, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ 5 ≤ n.factorization q ∧
      ∀ w ∈ n.primeFactors, w % 3 = 2 → n.factorization w % 2 = 1 → w = q) :
    3 ≤ t ∧ 2 ^ (t + 2) < B ∧
      ∃ r ∈ S, r ≤ B ∧ r % 3 = 2 ∧ r ∣ Nat.fermatNumber t := by
  have ht : 3 ≤ t := by
    by_contra! h
    obtain ⟨i, hi⟩ := hu
    rw [ha, hi] at ha8
    interval_cases t <;> norm_num at ha8 <;> omega
  have hm : Nat.fermatNumber t % 3 = 2 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    have e : (2 : ℕ) ^ (2 ^ (j+1)) % 3 = 1 := by
      rw [pow_succ', pow_mul, Nat.pow_mod]
      norm_num
    change (2 ^ 2 ^ (j+1) + 1) % 3 = 2
    rw [Nat.add_mod, e]
  obtain ⟨r, hr, hrF, hr3⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ hm
  have hseed : r ∣ 2 ^ padicValNat 2 n + 1 := by
    apply hrF.trans
    rw [ha, pow_mul]
    simpa [Nat.fermatNumber] using hu.nat_add_dvd_pow_add_pow (2 ^ 2 ^ t) 1
  obtain ⟨b, hb⟩ := Nat.fermat_primeFactors_one_lt t r (by omega) hr hrF
  have bpos : 1 ≤ b := by
    by_contra! h
    have : b = 0 := by omega
    simp [this] at hb
    exact hr.ne_one hb
  have le := Nat.mul_le_mul_right (2 ^ (t+2)) bpos
  simp only [one_mul] at le
  have hrbig : 2 ^ (t+2) < r := by omega
  obtain ⟨q, hqS, _, _, _, huniq⟩ := hq
  have hrn := hseed.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.seed_dvd_number hn)
  have hr2 : r ≠ 2 := (Nat.odd_fermatNumber t).ne_two_of_dvd_nat hrF
  have hrS : r ∈ S := by
    by_cases he : r = q
    · simpa [he] using hqS
    · exact (Erdos1052H3H2H2R1.mem_S_of_ne_q hn hS huniq hr hr2 hr3 he hrn).1
  have rB := cut r hrS hseed
  exact ⟨ht, hrbig.trans_le rB, r, hrS, rB, hr3, hrF⟩

/-- At every divisor of the old factor the alternating quotient equals the index modulo that divisor. -/
private theorem quotient_residue {x p : ℕ} (ho : Odd p) :
    ∃ Q : ℕ, x ^ p + 1 = (x + 1) * Q ∧ ∀ r, r ∣ x+1 → Q % r = p % r := by
  obtain ⟨Q, eq⟩ := (show x+1 ∣ x^p+1 by simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow x 1)
  refine ⟨Q, eq, ?_⟩
  have eqZ : (x : ℤ)^p + 1 = ((x : ℤ)+1)*Q := by exact_mod_cast eq
  have geom := geom_sum_mul_neg (-(x:ℤ)) p
  rw [ho.neg_pow] at geom
  have sum_eq : (Q:ℤ) = ∑ i ∈ Finset.range p, (-(x:ℤ))^i := by
    apply mul_right_cancel₀ (show (x:ℤ)+1 ≠ 0 by positivity)
    linear_combination -eqZ - geom
  intro r hr
  have hz := (ZMod.natCast_eq_zero_iff (x+1) r).mpr hr
  push_cast at hz
  have hh : -(x : ZMod r) = 1 := by linear_combination -hz
  have cast := congrArg (Int.castRingHom (ZMod r)) sum_eq
  exact (ZMod.natCast_eq_natCast_iff' Q p r).mp (by simpa [hh] using cast)

/-- The full quotient above the cutoff is squarefree, including its possible index prime. -/
theorem prime_power_quotient {n B x p j : ℕ} (hx : 3 ≤ x) (hp : p.Prime) (ho : Odd p)
    (high : B < p^(j+1))
    (seed : x^(p^(j+1))+1 ∣ 2 ^ padicValNat 2 n + 1)
    (large : ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors, B < r →
      (2 ^ padicValNat 2 n + 1).factorization r = 1 ∧ r % 12 = 1 ∧ n.factorization r = 1 ∧
      ∀ z ∈ n.primeFactors.erase 2, ¬ r ∣ 1 + z ^ n.factorization z) :
    let Q := (x^(p^(j+1))+1) / (x^(p^j)+1)
    p < Q ∧ Squarefree Q ∧ ∀ r ∈ Q.primeFactors,
      (r = p ∧ p ≤ B ∧ p ∣ x+1) ∨
      (B < r ∧ orderOf (-(x : ZMod r)) = p^(j+1) ∧ p^(j+1) ∣ r-1 ∧
       r % 12 = 1 ∧ n.factorization r = 1 ∧
       ∀ z ∈ n.primeFactors.erase 2, ¬ r ∣ 1 + z ^ n.factorization z) := by
  let y := x^(p^j)
  obtain ⟨Q, hQ, residue⟩ := quotient_residue (x := y) ho
  have step : x^(p^(j+1))+1 = (y+1)*Q := by
    rw [pow_succ p, pow_mul]
    exact hQ
  have qpos : Q ≠ 0 := by rintro rfl; simp at hQ
  have Qdvd : Q ∣ 2 ^ padicValNat 2 n + 1 := (step ▸ dvd_mul_left _ _).trans seed
  dsimp only
  rw [step, Nat.mul_div_cancel_left _ (Nat.succ_pos y)]
  have hy3 : 3 ≤ y := hx.trans (Nat.le_self_pow (pow_ne_zero _ hp.ne_zero) _)
  have lower (i : ℕ) : (i+2)*(y+1) ≤ y^(i+2) := by
    induction i with
    | zero =>
      simp only [zero_add, pow_two]
      nlinarith [Nat.mul_le_mul_right y hy3]
    | succ i ih =>
      rw [show i.succ+2 = i+2+1 by omega, pow_succ]
      calc
        (i+2+1)*(y+1) ≤ ((i+2)*y)*(y+1) :=
          Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_le_mul_left (i+2) hy3])
        _ = ((i+2)*(y+1))*y := by ac_rfl
        _ ≤ y^(i+2)*y := Nat.mul_le_mul_right _ ih
  refine ⟨?_, ?_⟩
  · have lo := lower (p-2)
    rw [Nat.sub_add_cancel hp.two_le] at lo
    by_contra! h
    have hi := Nat.mul_le_mul_left (y+1) h
    nlinarith only [hi, lo, hQ]
  have exception (h : p ∣ Q) : p ∣ y+1 ∧ p ∣ x+1 := by
    let : Fact p.Prime := ⟨hp⟩
    have hd : p ∣ x^(p^(j+1))+1 := step ▸ dvd_mul_of_dvd_right h _
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at hz
    rw [ZMod.pow_card_pow] at hz
    constructor
    · apply (ZMod.natCast_eq_zero_iff _ p).mp
      dsimp [y]
      push_cast
      rwa [ZMod.pow_card_pow]
    · exact (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact hz)
  have fresh (r : ℕ) (hr : r.Prime) (hd : r ∣ Q) (hneq : r ≠ p) :
      orderOf (-(x : ZMod r)) = p^(j+1) ∧ p^(j+1) ∣ r-1 := by
    let : Fact p.Prime := ⟨hp⟩
    let : Fact r.Prime := ⟨hr⟩
    have hnold : ¬ r ∣ y+1 := fun h => hneq ((Nat.prime_dvd_prime_iff_eq hr hp).mp
      (Nat.dvd_of_mod_eq_zero ((residue r h).symm.trans (Nat.mod_eq_zero_of_dvd hd))))
    have hnew : r ∣ x^(p^(j+1))+1 := step ▸ dvd_mul_of_dvd_right hd _
    have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hnew
    push_cast at hz
    have full : (-(x : ZMod r))^(p^(j+1)) = 1 := by
      rw [(ho.pow : Odd (p^(j+1))).neg_pow]
      linear_combination -hz
    have ord : orderOf (-(x : ZMod r)) = p^(j+1) := by
      apply orderOf_eq_prime_pow _ full
      intro hold
      rw [(ho.pow : Odd (p^j)).neg_pow] at hold
      apply hnold
      apply (ZMod.natCast_eq_zero_iff _ r).mp
      dsimp [y]
      push_cast
      linear_combination -hold
    have nz : -(x : ZMod r) ≠ 0 := by
      intro h
      rw [h, zero_pow (pow_ne_zero _ hp.ne_zero)] at full
      exact zero_ne_one full
    exact ⟨ord, ord ▸ ZMod.orderOf_dvd_card_sub_one nz⟩
  have above {r : ℕ} (hr : r.Prime) (dv : p^(j+1) ∣ r-1) : B < r := by
    have := Nat.le_of_dvd (show 0 < r-1 by have := hr.two_le; omega) dv
    omega
  have mem {r : ℕ} (hr : r.Prime) (h : r ∣ Q) :
      r ∈ (2 ^ padicValNat 2 n + 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, h.trans Qdvd, by positivity⟩
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hr hsq
    have hd : r ∣ Q := (dvd_mul_right r r).trans hsq
    by_cases he : r = p
    · subst r
      let : Fact p.Prime := ⟨hp⟩
      have hy := (exception hd).1
      have hpy : ¬ p ∣ y := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hy)
      have hlte := padicValNat.pow_add_pow (p := p) (x := y) (y := 1)
        ho hy hpy ho
      rw [one_pow, hQ, padicValNat.mul (Nat.succ_ne_zero _) qpos, padicValNat.self hp.one_lt] at hlte
      change padicValNat p (y+1) + padicValNat p Q = padicValNat p (y+1) + 1 at hlte
      have hpow : p^2 ∣ Q := by simpa [pow_two] using hsq
      have hv := (hp.pow_dvd_iff_le_factorization qpos).mp hpow
      rw [Nat.factorization_def Q hp] at hv
      omega
    · have hb := above hr (fresh r hr hd he).2
      have one := (large r (mem hr hd) hb).1
      have hpow : r^2 ∣ 2 ^ padicValNat 2 n + 1 := by simpa [pow_two] using hsq.trans Qdvd
      have := (hr.pow_dvd_iff_le_factorization (by positivity)).mp hpow
      omega
  · intro r hr
    obtain ⟨pr, hd, _⟩ := Nat.mem_primeFactors.mp hr
    by_cases he : r = p
    · subst r
      obtain ⟨hy, hx⟩ := exception hd
      refine Or.inl ⟨rfl, ?_, hx⟩
      by_contra! hb
      have one := (large p (mem pr hd) hb).1
      have sq : p^2 ∣ 2 ^ padicValNat 2 n + 1 := by
        apply Dvd.dvd.trans _ seed
        rw [step, pow_two]
        exact Nat.mul_dvd_mul hy hd
      have := (pr.pow_dvd_iff_le_factorization (by positivity)).mp sq
      omega
    · obtain ⟨ord, dv⟩ := fresh r pr hd he
      have hb := above pr dv
      exact Or.inr ⟨hb, ord, dv, (large r (mem pr hd) hb).2⟩

private theorem subseed_dvd {a t u d : ℕ} (hu : Odd u) (ha : a = 2^t*u) (hd : d ∣ u) :
    (2 ^ 2 ^ t)^d + 1 ∣ 2^a+1 := by
  obtain ⟨v, h⟩ := hd
  have hv := hu.of_dvd_nat (show v ∣ u from h ▸ dvd_mul_left v d)
  rw [ha, pow_mul, h, pow_mul]
  simpa only [one_pow] using hv.nat_add_dvd_pow_add_pow ((2 ^ 2 ^ t)^d) 1

/-- Bound prime indices at one fixed dyadic level using their isolated squarefree quotients. -/
def H1 : Prop :=
  ∀ B t : ℕ, ∃ L : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) →
    n.factorization 3 = 1 → 8 ∣ a → 8 ≤ a →
    (a % 48 = 24 → 97 ∣ n ∧ 673 ∣ n) →
    (a % 32 = 16 → 65537 ∈ S ∧ n.factorization 65537 % 2 = 0 ∧ 65537 ≤ B) →
    (∃ q ∈ S, q%3 = 2 ∧ n.factorization q % 2 = 1 ∧ 5 ≤ n.factorization q ∧
      ∀ z ∈ n.primeFactors, z%3 = 2 → n.factorization z % 2 = 1 → z = q) →
    (∀ z ∈ S, z^2 ∣ 2^a+1 ∨ ∃ w ∈ n.primeFactors, w ≠ 2 ∧ w ≠ z ∧ z ∣ 1+w^n.factorization w) →
    (∀ z ∈ S, z ∣ 2^a+1 → z ≤ B) →
    ∀ u : ℕ, Odd u → a = 2^t*u → 3 ≤ t → 2^(t+2) < B →
    (∃ z ∈ S, z ≤ B ∧ z%3 = 2 ∧ z ∣ Nat.fermatNumber t) →
    ∀ p : ℕ, p.Prime → p ∣ u → B < p →
    let x := 2 ^ 2 ^ t
    let Q := (x^p+1)/(x+1)
    (p < Q ∧ Squarefree Q ∧ ∀ r ∈ Q.primeFactors,
      B < r ∧ orderOf (-(x : ZMod r)) = p ∧ p ∣ r-1 ∧ r%12 = 1 ∧ n.factorization r = 1 ∧
      ∀ z ∈ n.primeFactors.erase 2, ¬ r ∣ 1+z^n.factorization z) →
    p ≤ L

/-- For a fixed prime and dyadic level, bound the higher powers with their isolated quotient factors. -/
def H2 : Prop :=
  ∀ B t p : ℕ, ∃ K : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) →
    n.factorization 3 = 1 → 8 ∣ a → 8 ≤ a →
    (a % 48 = 24 → 97 ∣ n ∧ 673 ∣ n) →
    (a % 32 = 16 → 65537 ∈ S ∧ n.factorization 65537 % 2 = 0 ∧ 65537 ≤ B) →
    (∃ q ∈ S, q%3 = 2 ∧ n.factorization q % 2 = 1 ∧ 5 ≤ n.factorization q ∧
      ∀ z ∈ n.primeFactors, z%3 = 2 → n.factorization z % 2 = 1 → z = q) →
    (∀ z ∈ S, z^2 ∣ 2^a+1 ∨ ∃ w ∈ n.primeFactors, w ≠ 2 ∧ w ≠ z ∧ z ∣ 1+w^n.factorization w) →
    (∀ z ∈ S, z ∣ 2^a+1 → z ≤ B) →
    ∀ u : ℕ, Odd u → a = 2^t*u → 3 ≤ t → 2^(t+2) < B →
    (∃ z ∈ S, z ≤ B ∧ z%3 = 2 ∧ z ∣ Nat.fermatNumber t) →
    p.Prime → ∀ j : ℕ, 0 < j → p^(j+1) ∣ u → B < p^(j+1) →
    let x := 2 ^ 2 ^ t
    let Q := (x^(p^(j+1))+1)/(x^(p^j)+1)
    (p < Q ∧ Squarefree Q ∧ ∀ r ∈ Q.primeFactors,
      (r = p ∧ p ≤ B ∧ p ∣ x+1) ∨ (B < r ∧ orderOf (-(x : ZMod r)) = p^(j+1) ∧
      p^(j+1) ∣ r-1 ∧ r%12 = 1 ∧ n.factorization r = 1 ∧
      ∀ z ∈ n.primeFactors.erase 2, ¬ r ∣ 1+z^n.factorization z)) →
    p^(j+1) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
  classical
  intro h1 h2 B
  let L (t : ℕ) := Classical.choose (h1 B t)
  let K (t p : ℕ) := Classical.choose (h2 B t p)
  let levels := Finset.range (B+1)
  let M := max B (levels.sup L)
  let primes := Finset.range (M+1)
  let N := max M (levels.sup fun t => primes.sup (K t))
  refine ⟨2^(B*N.factorial)+1, ?_⟩
  intro n hn S hS hc hsmall h3 h8 ha8 h97 h65 hq src cut
  let a := padicValNat 2 n
  obtain ⟨t, u, hu, ha⟩ := Nat.exists_eq_two_pow_mul_odd (show a ≠ 0 by dsimp [a]; omega)
  obtain ⟨ht, htB, wit⟩ := fermat_cutoff hu ha h8 hS cut hn hq
  have powB : 2^t ≤ B := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t ≤ t+2)).trans htB.le
  have tmem : t ∈ levels := Finset.mem_range.mpr (by have := t.lt_two_pow_self; omega)
  have qdata := hq
  obtain ⟨q, _, _, _, qe, uniq⟩ := qdata
  have large (r : ℕ) (hr : r ∈ (2^a+1).primeFactors) (high : B < r) :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.large_seed_prime
      hn hS (by omega) qe uniq cut hr high
  have hx : 3 ≤ 2 ^ 2 ^ t := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) ht
    exact (by decide : 3 ≤ 2^(2^3)).trans (Nat.pow_le_pow_right (by decide) hpow)
  have layer (p j : ℕ) (hp : p.Prime) (d : p^(j+1) ∣ u) (high : B < p^(j+1)) :=
    prime_power_quotient hx hp (hu.of_dvd_nat ((dvd_pow_self p (Nat.succ_ne_zero j)).trans d))
      high (subseed_dvd hu ha d) large
  have first (p : ℕ) (hp : p.Prime) (d : p ∣ u) : p ≤ M := by
    by_cases high : B < p
    · have data := layer p 0 hp (by simpa using d) (by simpa using high)
      simp only [zero_add, pow_one, pow_zero] at data
      obtain ⟨sz, sq, factors⟩ := data
      have bound : p ≤ L t := (Classical.choose_spec (h1 B t)) n S hn hS hc hsmall h3 h8 ha8
        h97 h65 hq src cut u hu ha ht htB wit p hp d high
        ⟨sz, sq, fun r hr => (factors r hr).resolve_left (fun e => high.not_ge e.2.1)⟩
      exact bound.trans ((Finset.le_sup (f := L) tmem).trans (le_max_right ..))
    · exact (le_of_not_gt high).trans (le_max_left ..)
  have uFac : u ∣ N.factorial := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hd
    cases k with
    | zero => simp
    | succ j =>
      apply Nat.dvd_factorial (pow_pos hp.pos _)
      have pm := first p hp ((dvd_pow_self p (Nat.succ_ne_zero j)).trans hd)
      have MN : M ≤ N := le_max_left ..
      by_cases high : B < p^(j+1)
      · cases j with
        | zero => simpa using pm.trans MN
        | succ i =>
          have bound : p^((i+1)+1) ≤ K t p := (Classical.choose_spec (h2 B t p)) n S hn hS hc
            hsmall h3 h8 ha8 h97 h65 hq src cut u hu ha ht htB wit hp (i+1) (by omega) hd high
            (layer p (i+1) hp hd high)
          have pmem : p ∈ primes := Finset.mem_range.mpr (by omega)
          exact bound.trans ((Finset.le_sup (f := K t) pmem).trans
            ((Finset.le_sup (f := fun t => primes.sup (K t)) tmem).trans (le_max_right ..)))
      · exact ((le_of_not_gt high).trans (le_max_left B (levels.sup L))).trans MN
  have cap : a ≤ B*N.factorial := ha ▸ Nat.mul_le_mul powB (Nat.le_of_dvd (Nat.factorial_pos _) uFac)
  have part (F : Finset ℕ) (sub : F ⊆ (2^a+1).primeFactors) : ∏ p ∈ F, p ≤ 2^a+1 :=
    Nat.le_of_dvd (by positivity) ((Finset.prod_dvd_prod_of_subset F _ (fun p : ℕ => p) sub).trans
      (Nat.prod_primeFactors_dvd _))
  exact (part _ (Finset.filter_subset ..)).trans
    ((Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) cap) 1).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

