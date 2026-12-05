import OMAReductions.R_Erdos1057_erdos_1057_variants_pomerance_R1

/-!
A reduction of the lower bound in Pomerance's conjecture, adapted from §5 of
Two methods in elementary analytic number theory (1989). Write u = log log x.
H1 counts primes with log x < p ≤ x^(1/k) and every prime divisor of p-1
at most z = log x / u^4. Repeated prime factors of p-1 are allowed. Set M
to the lcm of all the eligible predecessors. The largest power of each prime
q dividing M occurs in one predecessor and is at most x^(1/k). Hence
log M ≤ z log x / k = O(log x / u^2), below the loss allowed by H2.
H2 compares the identity class with the subsets passing the local quadratic
character tests (Legendre symbols at the odd primes dividing M and the signs
at 2 when 4 or 8 divides M).
For all sufficiently large x every eligible p is coprime to every tested modulus.
For these units, a product passes precisely when it is a square modulo M.
This follows from the prime-power criterion and the Chinese remainder theorem. The counting argument
works for every assignment of binary labels. Deleting at most floor(z)+2 elements
clears all labels, and the number of possible deletions costs exp(o(A)).
Thus the supply and the count after the quadratic tests imply the original lower
bound, with the costs of the floor, binomial coefficient, and modulus included.
The finite Korselt implication is from the project's reduction
Erdos1057.erdos_1057.variants.harman_lower_bound.R3 (Apache-2.0).
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_pomerance_R1_H2_R1

open Finset Filter Real
open scoped Classical

/-- Shifted-prime supply at Pomerance's scale. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
    let u := log (log x)
    let k : ℕ := max 2 ⌊log x / u ^ 2⌋₊
    let P : Finset ℕ := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ =>
      log x < p ∧ (p : ℝ) ≤ x ^ (1 / (k : ℝ)) ∧
        ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ log x / u ^ 4)
    exp (u ^ 2 - (1 + δ) * u * log u) ≤ (P.card : ℝ)

/-- Count products congruent to one relative to the products passing every quadratic test. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
    let u := log (log x)
    let k : ℕ := max 2 ⌊log x / u ^ 2⌋₊
    let P : Finset ℕ := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ =>
      log x < p ∧ (p : ℝ) ≤ x ^ (1 / (k : ℝ)) ∧
        ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ log x / u ^ 4)
    let M := P.lcm (fun p => p - 1)
    let A := log x * log u / u
    let G := P.powerset.filter (fun S => 2 ≤ S.card ∧ S.card ≤ k ∧ (∏ p ∈ S, p) ≡ 1 [MOD M])
    let d := ⌊log x / u ^ 4⌋₊ + 2
    let label (p : ℕ) (i : Fin d) : ZMod 2 :=
      if (i : ℕ) = 0 then (if 4 ∣ M ∧ p % 4 ≠ 1 then 1 else 0)
      else if (i : ℕ) = 1 then (if 8 ∣ M ∧ p % 8 ≠ 1 ∧ p % 8 ≠ 7 then 1 else 0)
      else let q := (i : ℕ) - 1
           if q ∣ M ∧ q.Prime ∧ q ≠ 2 ∧ p ^ ((q - 1) / 2) % q ≠ 1 then 1 else 0
    let Q := P.powerset.filter fun S => 2 ≤ S.card ∧ S.card ≤ k ∧ ∑ p ∈ S, label p = 0
    (Q.card : ℝ) * exp (-δ * A) ≤ (M : ℝ) * (G.card : ℝ)

theorem choose_lower {N k : ℕ} (hk : 0 < k) {B : ℝ} (hB : 0 < B)
    (supply : (k : ℝ) * (1 + B ^ (1 / (k : ℝ))) ≤ N) : B ≤ (N.choose k : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let z := B ^ (1 / (k : ℝ))
  have hz : 0 < z := Real.rpow_pos_of_pos hB _
  have supply' : (k : ℝ) * (1 + z) ≤ N := supply
  have hkN' : (k : ℝ) ≤ N := by nlinarith [mul_pos hk' hz]
  have hkN : k ≤ N + 1 := by exact_mod_cast (show (k : ℝ) ≤ (N : ℝ) + 1 by linarith)
  have hroom : (k : ℝ) * z ≤ ((N + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkN, Nat.cast_add, Nat.cast_one]
    linarith
  have hfact : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast k.factorial_le_pow
  have hzp : z ^ k = B := by
    rw [← Real.rpow_natCast z, ← Real.rpow_mul hB.le]
    rw [show (1 / (k : ℝ)) * (k : ℝ) = 1 by field_simp, Real.rpow_one]
  calc
    B = z ^ k := hzp.symm
    _ ≤ ((N + 1 - k : ℕ) : ℝ) ^ k / k.factorial := by
      apply (le_div_iff₀ (by exact_mod_cast k.factorial_pos)).mpr
      calc
        _ ≤ z ^ k * (k : ℝ) ^ k := mul_le_mul_of_nonneg_left hfact (by positivity)
        _ = ((k : ℝ) * z) ^ k := by rw [mul_pow, mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hroom k
    _ ≤ _ := by exact_mod_cast (Nat.pow_le_choose (α := ℝ) k N)

lemma product_carmichael {S : Finset ℕ} {M : ℕ} (two : 1 < S.card)
    (prime : ∀ p ∈ S, p.Prime) (divides : ∀ p ∈ S, p - 1 ∣ M)
    (oneMod : (∏ p ∈ S, p) ≡ 1 [MOD M]) : IsCarmichael (∏ p ∈ S, p) := by
  let N := ∏ p ∈ S, p
  have pos : 0 < N := Finset.prod_pos (fun p hp => (prime p hp).pos)
  obtain ⟨p, hp, q, hq, ne⟩ := Finset.one_lt_card.mp two
  have dp : p ∣ N := Finset.dvd_prod_of_mem _ hp
  have dq : q ∣ N := Finset.dvd_prod_of_mem _ hq
  have big : 1 < N := (prime p hp).one_lt.trans_le (Nat.le_of_dvd pos dp)
  have composite : ¬ N.Prime := by
    intro hn
    exact ne (((Nat.prime_dvd_prime_iff_eq (prime p hp) hn).mp dp).trans
      ((Nat.prime_dvd_prime_iff_eq (prime q hq) hn).mp dq).symm)
  have modDvd : M ∣ N - 1 := (Nat.modEq_iff_dvd' (show 1 ≤ N by omega)).mp oneMod.symm
  intro b hb cop
  refine ⟨?_, composite, big⟩
  unfold Nat.ProbablePrime
  apply Finset.prod_primes_dvd _ (fun r hr => (prime r hr).prime)
  intro r hr
  haveI : Fact r.Prime := ⟨prime r hr⟩
  have dr : r ∣ N := Finset.dvd_prod_of_mem _ hr
  have nz : (b : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact (prime r hr).not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd dr h)
  obtain ⟨j, hj⟩ := (divides r hr).trans modDvd
  change r ∣ b ^ (N - 1) - 1
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hb), Nat.cast_pow,
    hj, pow_mul, ZMod.pow_card_sub_one_eq_one nz, one_pow, Nat.cast_one, sub_self]

private theorem good_count {x : ℝ} (hx : 1 < x) (P : Finset ℕ) (M k : ℕ) (two : 2 ≤ k)
    (props : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ x ^ (1 / (k : ℝ)) ∧ p - 1 ∣ M) :
    (P.powerset.filter (fun S => 2 ≤ S.card ∧ S.card ≤ k ∧ (∏ p ∈ S, p) ≡ 1 [MOD M])).card ≤
    {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard := by
  classical
  let G := P.powerset.filter (fun S => 2 ≤ S.card ∧ S.card ≤ k ∧ (∏ p ∈ S, p) ≡ 1 [MOD M])
  let f (S : Finset ℕ) := ∏ p ∈ S, p
  have info {S : Finset ℕ} (hS : S ∈ G) :
      S ⊆ P ∧ 2 ≤ S.card ∧ S.card ≤ k ∧ f S ≡ 1 [MOD M] := by
    obtain ⟨h, hm⟩ := mem_filter.mp hS
    exact ⟨mem_powerset.mp h, hm⟩
  have hp {p : ℕ} (h : p ∈ P) : p.Prime :=
    (props p h).1
  have inj : Set.InjOn f (↑(G) : Set (Finset ℕ)) := by
    intro S hS T hT eqn
    have supp {U : Finset ℕ} (hU : U ∈ G) : (f U).primeFactors = U :=
      Nat.primeFactors_prod fun _ hi => hp ((info hU).1 hi)
    rw [← supp hS, eqn, supp hT]
  have cover : (↑((G).image f) : Set ℕ) ⊆ {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} := by
    intro n hn
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hn
    obtain ⟨sub, htwo, hsize, hm⟩ := info hS
    refine ⟨product_carmichael (by omega) (fun _ hi => hp (sub hi))
      (fun p hi => (props p (sub hi)).2.2) hm, ?_⟩
    change ((∏ p ∈ S, p : ℕ) : ℝ) ≤ x
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _p ∈ S, x ^ (1 / (k : ℝ)) := by
        first
        | exact Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) (fun p hi => (props p (sub hi)).2.1)
        | exact Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) (fun p hi => (props p (sub hi)).2.1)
      _ = (x ^ (1 / (k : ℝ))) ^ S.card := by simp
      _ ≤ (x ^ (1 / (k : ℝ))) ^ k := by
        exact pow_le_pow_right₀ (Real.one_le_rpow hx.le (by positivity)) hsize
      _ = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ x)]
        have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        rw [show (1 / (k : ℝ)) * (k : ℝ) = 1 by field_simp, Real.rpow_one]
  have fin : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset fun n hn => Nat.le_floor hn.2
  simpa only [Set.ncard_coe_finset, card_image_of_injOn inj] using Set.ncard_le_ncard cover fin

private theorem supply_of_estimate (N length : ℝ → ℕ) (scale : ℝ → ℝ)
    (lk : ∀ x, length x = max 2 ⌊log x / (log (log x)) ^ 2⌋₊)
    (sc : ∀ x, scale x = log x * log (log (log x)) / log (log x))
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
      let u := log (log x)
      exp (u ^ 2 - (1 + δ) * u * log u) ≤ (N x : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      (length x : ℝ) * (1 + (x * exp (-(1 + ε) * scale x)) ^ (1 / (length x : ℝ))) ≤ (N x : ℝ) := by
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hd1 : 0 < 1 + δ := by linarith
  have huTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have logSmall : ∀ᶠ u : ℝ in atTop, log u ≤ (1 / (2 * (1 + δ))) * u := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (show 0 < 1 / (2 * (1 + δ)) by positivity),
      eventually_ge_atTop (0 : ℝ)] with u H hu
    change ‖log u‖ ≤ _ * ‖u‖ at H
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg hu] using H)
  have cubic : ∀ᶠ u : ℝ in atTop, u ^ 3 ≤ exp u := by
    filter_upwards [(isLittleO_pow_exp_pos_mul_atTop 3 one_pos).bound one_pos,
      eventually_ge_atTop (0 : ℝ)] with u H hu
    simpa [Real.norm_eq_abs, abs_of_nonneg hu, abs_of_nonneg (pow_nonneg hu 3), abs_of_pos (exp_pos _)] using H
  filter_upwards [h δ hδ, huTop.eventually_ge_atTop 4, huTop.eventually logSmall,
    huTop.eventually cubic, (Real.tendsto_log_atTop.comp huTop).eventually_ge_atTop (3 / δ),
    Real.tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℝ)]
    with x hP hu4 hvSmall hcubic hvLarge ht0 hx
  simp only [Function.comp_apply] at hu4 hvSmall hcubic hvLarge
  let t := log x
  let u := log t
  let v := log u
  let k := length x
  have hu : 4 ≤ u := hu4
  have hu0 : 0 < u := by linarith
  have htu : exp u = t := Real.exp_log ht0
  have hex : exp t = x := Real.exp_log hx
  have ht : u ^ 3 ≤ t := htu ▸ hcubic
  have hv : 0 ≤ v := Real.log_nonneg (by linarith)
  have hv3 : 3 ≤ δ * v := by
    have := (div_le_iff₀ hδ).mp hvLarge
    change 3 ≤ v * δ at this
    linarith
  have hvu : (1 + δ) * v ≤ u / 2 := by
    calc
      _ ≤ (1 + δ) * ((1 / (2 * (1 + δ))) * u) := mul_le_mul_of_nonneg_left hvSmall hd1.le
      _ = _ := by field_simp
  have hscale : scale x = t * v / u := sc x
  have sqpos := sq_pos_of_pos hu0
  have hfloor : 2 ≤ ⌊t / u ^ 2⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by
    push_cast
    apply (le_div_iff₀ sqpos).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr (show 2 ≤ u by linarith)) sqpos.le])
  have hkfloor : k = ⌊t / u ^ 2⌋₊ := (lk x).trans (max_eq_right hfloor)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkupper : (k : ℝ) * u ^ 2 ≤ t := (le_div_iff₀ sqpos).mp (hkfloor ▸ Nat.floor_le (by positivity))
  have hklower : t ≤ ((k : ℝ) + 1) * u ^ 2 := by
    apply (div_le_iff₀ sqpos).mp
    rw [hkfloor]
    exact (Nat.lt_floor_add_one _).le
  have hkt : (k : ℝ) ≤ t := by
    nlinarith [mul_nonneg hk0.le (show 0 ≤ u ^ 2 - 1 by nlinarith)]
  let E := u ^ 2 - (1 + δ) * u * v - 2 * u
  have hE : 0 ≤ E := by
    dsimp [E]
    nlinarith [mul_le_mul_of_nonneg_left hvu hu0.le,
      mul_nonneg (sub_nonneg.mpr hu) hu0.le]
  have entropy : t - (1 + ε) * scale x ≤ (k : ℝ) * E := by
    rw [hscale]
    dsimp [E]
    apply (mul_le_mul_iff_of_pos_right hu0).mp
    have heps : ε = δ + δ := by dsimp [δ]; ring
    rw [heps]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hklower hu0.le,
      mul_le_mul_of_nonneg_right hkupper (mul_nonneg hd1.le hv),
      mul_le_mul_of_nonneg_right hkupper (show (0 : ℝ) ≤ 2 by norm_num),
      ht, mul_le_mul_of_nonneg_left hv3 (show 0 ≤ t from ht0.le)]
  have hroot : (x * exp (-(1 + ε) * scale x)) ^ (1 / (k : ℝ)) ≤ exp E := by
    rw [← hex, ← Real.exp_add, ← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    rw [← div_eq_mul_one_div, div_le_iff₀ hk0]
    rw [hex]
    linarith only [entropy]
  have h2t : 2 ≤ t := by linarith [Real.add_one_le_exp u, htu]
  have h2k : 2 * (k : ℝ) ≤ exp (2 * u) := by
    rw [show 2 * u = u + u by ring, Real.exp_add, htu]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2t) (show 0 ≤ t from ht0.le)]
  change (k : ℝ) * (1 + _) ≤ _
  calc
    _ ≤ (2 * (k : ℝ)) * exp E := by
      nlinarith [mul_le_mul_of_nonneg_left hroot hk0.le,
        mul_le_mul_of_nonneg_left (Real.one_le_exp hE) hk0.le]
    _ ≤ exp (2 * u) * exp E := mul_le_mul_of_nonneg_right h2k (Real.exp_pos _).le
    _ = exp (u ^ 2 - (1 + δ) * u * v) := by rw [← Real.exp_add]; dsimp [E]; ring_nf
    _ ≤ _ := hP

/-- Each full prime power in the least common multiple is present in some input.
This bounds the size of the modulus with no restriction on prime multiplicities. -/
private theorem lcm_log_bound {P : Finset ℕ} (w : ℕ → ℕ) {b z : ℝ} (hb : 1 ≤ b) (hz : 0 ≤ z)
    (h : ∀ p ∈ P, 0 < w p ∧ (w p : ℝ) ≤ b ∧ ∀ q ∈ (w p).primeFactors, (q : ℝ) ≤ z) :
    log ((P.lcm w : ℕ) : ℝ) ≤ z * log b := by
  classical
  by_cases he : P.Nonempty
  · let M := P.lcm w
    have hn (p : ℕ) (hp : p ∈ P) : w p ≠ 0 := (h p hp).1.ne'
    have hM : M ≠ 0 := lcm_ne_zero_iff.mpr hn
    have power {q : ℕ} (hq : q ∈ M.primeFactors) :
        (q : ℝ) ≤ z ∧ ((q ^ M.factorization q : ℕ) : ℝ) ≤ b := by
      obtain ⟨p, hp, hv⟩ := Finset.sup_mem_of_nonempty (f := fun a => (w a).factorization q) he
      have eqn : (w p).factorization q = M.factorization q := hv.trans (Finset.factorization_lcm hn q).symm
      have hqv : (w p).factorization q ≠ 0 := by
        rw [eqn]
        exact Finsupp.mem_support_iff.mp (by simpa using hq)
      have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
        Nat.dvd_of_factorization_pos hqv, hn p hp⟩
      refine ⟨(h p hp).2.2 q hmem, ?_⟩
      rw [← eqn]
      exact (show ((q ^ (w p).factorization q : ℕ) : ℝ) ≤ w p by
        exact_mod_cast Nat.le_of_dvd (h p hp).1 (Nat.ordProj_dvd (w p) q)).trans (h p hp).2.1
    have hsub : M.primeFactors ⊆ Icc 1 ⌊z⌋₊ := by
      intro q hq
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq).pos, (Nat.le_floor_iff hz).mpr (power hq).1⟩
    have hcard : (M.primeFactors.card : ℝ) ≤ z := by
      apply le_trans _ (Nat.floor_le hz)
      exact_mod_cast (show M.primeFactors.card ≤ ⌊z⌋₊ by simpa [Nat.card_Icc] using card_le_card hsub)
    have hprod := Nat.prod_factorization_pow_eq_self hM
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
    change log (M : ℝ) ≤ _
    nth_rw 1 [← hprod]
    rw [Nat.cast_prod, Real.log_prod (fun q hq => by
      exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    calc
      _ ≤ ∑ _q ∈ M.primeFactors, log b := sum_le_sum fun q hq =>
        Real.log_le_log (by exact_mod_cast pow_pos (Nat.prime_of_mem_primeFactors hq).pos _) (power hq).2
      _ = (M.primeFactors.card : ℝ) * log b := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hb)
  · rw [not_nonempty_iff_eq_empty.mp he]
    simp [mul_nonneg hz (Real.log_nonneg hb)]

private theorem modulus_budget (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      let u := log (log x)
      let k : ℕ := max 2 ⌊log x / u ^ 2⌋₊
      let P : Finset ℕ := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ =>
        log x < p ∧ (p : ℝ) ≤ x ^ (1 / (k : ℝ)) ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ log x / u ^ 4)
      ((P.lcm (fun p => p - 1) : ℕ) : ℝ) ≤ exp (δ * (log x * log u / u)) := by
  have huTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), huTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp huTop).eventually_ge_atTop (2 / δ)] with x hx hu1 hv2
  let t := log x
  let u := log t
  let k := max 2 ⌊t / u ^ 2⌋₊
  let P : Finset ℕ := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ =>
    t < p ∧ (p : ℝ) ≤ x ^ (1 / (k : ℝ)) ∧ ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ t / u ^ 4)
  have ht : 0 < t := Real.log_pos hx
  have hu : 1 ≤ u := hu1
  have hu0 : 0 < u := by linarith
  have hk : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_max_left ..) : 0 < k)
  have hb : 1 ≤ x ^ (1 / (k : ℝ)) := Real.one_le_rpow hx.le (by positivity)
  have hP (p : ℕ) (hp : p ∈ P) :
      0 < p - 1 ∧ ((p - 1 : ℕ) : ℝ) ≤ x ^ (1 / (k : ℝ)) ∧
        ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ t / u ^ 4 := by
    obtain ⟨hpp, -, cap, divisors⟩ := mem_filter.mp hp
    have two := (Nat.mem_primesLE.mp hpp).2.two_le
    exact ⟨by omega, (by exact_mod_cast Nat.sub_le p 1 : ((p - 1 : ℕ) : ℝ) ≤ p).trans cap, divisors⟩
  have logM := lcm_log_bound (fun p => p - 1) hb (by positivity) hP
  have hM : 0 < P.lcm (fun p => p - 1) := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne')
  change ((P.lcm (fun p => p - 1) : ℕ) : ℝ) ≤ _
  apply (Real.log_le_iff_le_exp (by exact_mod_cast hM)).mp
  rw [Real.log_rpow (by linarith : 0 < x)] at logM
  apply logM.trans
  change t / u ^ 4 * (1 / (k : ℝ) * t) ≤ δ * (t * log u / u)
  have hround : t / u ^ 2 ≤ (k : ℝ) + 1 := by
    apply (Nat.lt_floor_add_one (t / u ^ 2)).le.trans
    have H : ⌊t / u ^ 2⌋₊ ≤ k := Nat.le_max_right ..
    exact_mod_cast Nat.add_le_add_right H 1
  have hk2 : 2 ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k from Nat.le_max_left ..)
  have htk : t ≤ 2 * (k : ℝ) * u ^ 2 := (div_le_iff₀ (sq_pos_of_pos hu0)).mp (by linarith)
  have hδv : 2 ≤ δ * log u := by
    have hv : 2 / δ ≤ log u := hv2
    simpa [mul_comm] using (div_le_iff₀ hδ).mp hv
  calc
    _ ≤ t / u ^ 4 * (1 / (k : ℝ) * (2 * (k : ℝ) * u ^ 2)) := by gcongr
    _ = t / u ^ 2 * 2 := by field_simp
    _ ≤ t / u ^ 2 * (δ * log u) := mul_le_mul_of_nonneg_left hδv (by positivity)
    _ ≤ δ * (t * log u / u) := by
      have huv : 0 ≤ log u := Real.log_nonneg hu
      field_simp
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hδ.le ht.le) huv) (sub_nonneg.mpr hu)]



/-- Deleting at most d entries suffices to annihilate all binary character values
when their simultaneous image has at most 2^d elements. Choose a smallest deletion
set with the required label sum. All its subset sums are different, since a
collision would give a nonempty symmetric difference with sum zero. -/
private theorem parity_correction {α V : Type*} [DecidableEq α] [AddCommGroup V] [Fintype V]
    (two : ∀ a : V, a + a = 0) {d : ℕ} (size : Fintype.card V ≤ 2 ^ d)
    (f : α → V) (S : Finset α) :
    ∃ B ⊆ S, B.card ≤ d ∧ ∑ p ∈ S \ B, f p = 0 := by
  classical
  let C := S.powerset.filter fun T => ∑ p ∈ T, f p = ∑ p ∈ S, f p
  have hC : S ∈ C := by simp [C]
  obtain ⟨B,hB,hmin⟩ := C.exists_min_image Finset.card ⟨S,hC⟩
  obtain ⟨hBsub, hBsum⟩ := mem_filter.mp hB
  have sub := mem_powerset.mp hBsub
  have zero {U : Finset α} (hu : U ⊆ B) (hs : ∑ p ∈ U, f p = 0) : U = ∅ := by
    by_contra hn
    have hr : B \ U ∈ C := by
      exact mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans sub), by rw [sum_sdiff_eq_sub hu, hs, sub_zero, hBsum]⟩
    exact (Nat.not_lt_of_le (hmin _ hr)) (card_lt_card (sdiff_ssubset hu (nonempty_iff_ne_empty.mpr hn)))
  let total (T : Finset α) := ∑ p ∈ T, f p
  have inj : Set.InjOn total (↑B.powerset : Set (Finset α)) := by
    intro U hU W hW eqn
    have uB := mem_powerset.mp hU
    have wB := mem_powerset.mp hW
    have eqd : ∑ p ∈ U \ W, f p = ∑ p ∈ W \ U, f p := by
      change ∑ p ∈ U, f p = ∑ p ∈ W, f p at eqn
      have h₁ := Finset.sum_inter_add_sum_sdiff U W f
      have h₂ := Finset.sum_inter_add_sum_sdiff W U f
      rw [inter_comm W U] at h₂
      rw [← h₁, ← h₂] at eqn
      exact add_left_cancel eqn
    have dis : Disjoint (U \ W) (W \ U) := disjoint_left.mpr fun p hp hp' => (mem_sdiff.mp hp).2 (mem_sdiff.mp hp').1
    have bot := zero (U := (U \ W) ∪ (W \ U)) (union_subset (sdiff_subset.trans uB) (sdiff_subset.trans wB))
      (by rw [sum_union dis, eqd, two])
    apply Finset.Subset.antisymm
    · intro p hp
      by_contra hn
      have hm : p ∈ (U \ W) ∪ (W \ U) := mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hp, hn⟩))
      simp [bot] at hm
    · intro p hp
      by_contra hn
      have hm : p ∈ (U \ W) ∪ (W \ U) := mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hp, hn⟩))
      simp [bot] at hm
  have count : 2 ^ B.card ≤ 2 ^ d := by
    calc
      _ = (B.powerset.image total).card := by rw [card_image_of_injOn inj, card_powerset]
      _ ≤ Fintype.card V := card_le_univ _
      _ ≤ _ := size
  refine ⟨B, sub, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp count, ?_⟩
  rw [sum_sdiff_eq_sub sub, hBsum, sub_self]

/-- Count distinct corrected subsets, keeping their cardinalities close to k.
The bound counts possible deletions only once per output. -/
private theorem parity_count {α V : Type*} [DecidableEq α] [AddCommGroup V] [Fintype V]
    [DecidableEq V] (two : ∀ a : V, a + a = 0) {d : ℕ} (size : Fintype.card V ≤ 2 ^ d)
    (f : α → V) (P : Finset α) (k : ℕ) :
    let G := P.powerset.filter fun S => k - d ≤ S.card ∧ S.card ≤ k ∧ ∑ p ∈ S, f p = 0
    P.card.choose k ≤ G.card * ((d + 1) * (P.card + 1) ^ d) := by
  classical
  let G := P.powerset.filter fun S => k - d ≤ S.card ∧ S.card ≤ k ∧ ∑ p ∈ S, f p = 0
  let D := (range (d + 1)).biUnion fun i => P.powersetCard i
  have bound : D.card ≤ (d + 1) * (P.card + 1) ^ d := by
    calc
      _ ≤ ∑ i ∈ range (d + 1), (P.powersetCard i).card := card_biUnion_le
      _ ≤ ∑ i ∈ range (d + 1), (P.card + 1) ^ d := by
        apply sum_le_sum
        intro i hi
        rw [card_powersetCard]
        calc
          _ ≤ P.card ^ i := Nat.choose_le_pow _ _
          _ ≤ (P.card + 1) ^ i := Nat.pow_le_pow_left (by omega) _
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hi; omega)
      _ = _ := by simp
  let merge (z : Finset α × Finset α) := z.1 ∪ z.2
  have cover : P.powersetCard k ⊆ (G ×ˢ D).image merge := by
    intro S hS
    obtain ⟨sub, len⟩ := mem_powersetCard.mp hS
    obtain ⟨B,hB,short,hzero⟩ := parity_correction two size f S
    refine mem_image.mpr ⟨(S \ B, B), mem_product.mpr ⟨?_, ?_⟩, sdiff_union_of_subset hB⟩
    · apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (sdiff_subset.trans sub), ?_, ?_, hzero⟩ <;>
        rw [card_sdiff_of_subset hB, len] <;> omega
    · exact mem_biUnion.mpr ⟨B.card, mem_range.mpr (by omega), mem_powersetCard.mpr ⟨hB.trans sub, rfl⟩⟩
  change _ ≤ G.card * _
  calc
    _ = (P.powersetCard k).card := (card_powersetCard ..).symm
    _ ≤ _ := card_le_card cover
    _ ≤ _ := card_image_le
    _ = G.card * D.card := card_product ..
    _ ≤ _ := Nat.mul_le_mul_left _ bound


/-- The deletion patterns used to impose all quadratic character tests cost exp(o(A)). -/
private theorem correction_budget {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      let u := log (log x)
      let k : ℕ := max 2 ⌊log x / u ^ 2⌋₊
      let d : ℕ := ⌊log x / u ^ 4⌋₊ + 2
      ∀ P : Finset ℕ, (∀ p ∈ P, (p : ℝ) ≤ x ^ (1 / (k : ℝ))) →
        2 ≤ k - d ∧ (((d + 1) * (P.card + 1) ^ d : ℕ) : ℝ) ≤
          exp (δ * (log x * log u / u)) := by
  have huTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have ratio := ((tendsto_exp_div_rpow_atTop 4).comp huTop).eventually_ge_atTop 4
  filter_upwards [eventually_gt_atTop (1 : ℝ), huTop.eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp huTop).eventually_ge_atTop (8 / δ), ratio] with x hx hu4 hv8 hr
  let t := log x
  let u := log t
  let k := max 2 ⌊t / u ^ 2⌋₊
  let d := ⌊t / u ^ 4⌋₊ + 2
  let Y := x ^ (1 / (k : ℝ))
  have ht : 0 < t := Real.log_pos hx
  have hu : 4 ≤ u := hu4
  have hu0 : 0 < u := by linarith
  have hk2 : 2 ≤ k := Nat.le_max_left ..
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hy : 1 ≤ Y := Real.one_le_rpow hx.le (by positivity)
  have htz : 4 ≤ t / u ^ 4 := by
    change 4 ≤ exp u / u ^ (4 : ℝ) at hr
    simpa [Real.rpow_natCast, Real.rpow_ofNat, u, Real.exp_log ht] using hr
  have hd : (d : ℝ) ≤ t / u ^ 4 + 2 := by
    dsimp [d]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ t / u ^ 4 by positivity)]
  have hs : t / u ^ 2 ≤ (k : ℝ) + 1 := by
    apply (Nat.lt_floor_add_one (t / u ^ 2)).le.trans
    have H : ⌊t / u ^ 2⌋₊ ≤ k := Nat.le_max_right ..
    exact_mod_cast Nat.add_le_add_right H 1
  have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have htU : t ≤ 2 * (k : ℝ) * u ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hu0)).mp (by linarith)
  have refactor : t / u ^ 2 = t / u ^ 4 * u ^ 2 := by field_simp
  have sq : 4 ≤ u ^ 2 := by nlinarith
  have hdk : (d : ℝ) + 2 ≤ k := by
    rw [refactor] at hs
    nlinarith [mul_le_mul_of_nonneg_left sq (show 0 ≤ t / u ^ 4 by positivity)]
  have hdscale : (d : ℝ) ≤ 2 * (t / u ^ 4) := by linarith
  have budget : 8 ≤ δ * log u := by
    have H : 8 / δ ≤ log u := hv8
    simpa [mul_comm] using (div_le_iff₀ hδ).mp H
  change ∀ P : Finset ℕ, (∀ p ∈ P, (p : ℝ) ≤ Y) → 2 ≤ k - d ∧
    (((d + 1) * (P.card + 1) ^ d : ℕ) : ℝ) ≤ exp (δ * (t * log u / u))
  intro P cap
  refine ⟨?_, ?_⟩
  · have H : d + 2 ≤ k := by exact_mod_cast hdk
    change 2 ≤ k - d
    omega
  · have card : (P.card : ℝ) ≤ Y + 1 := by
      have sub : P ⊆ Iic ⌊Y⌋₊ := fun p hp => mem_Iic.mpr (Nat.le_floor (cap p hp))
      have c : P.card ≤ ⌊Y⌋₊ + 1 := by simpa using card_le_card sub
      have cc : (P.card : ℝ) ≤ (⌊Y⌋₊ : ℝ) + 1 := by exact_mod_cast c
      linarith [Nat.floor_le (show 0 ≤ Y by linarith)]
    have logY : log Y ≤ 2 * u ^ 2 := by
      rw [show log Y = 1 / (k : ℝ) * t from Real.log_rpow (by linarith : 0 < x) _]
      rw [one_div_mul_eq_div, div_le_iff₀ hk]
      linarith only [htU]
    have lc : log ((P.card : ℝ) + 1) ≤ 3 * u ^ 2 := by
      have H : (P.card : ℝ) + 1 ≤ 3 * Y := by linarith
      have F := Real.log_le_log (show 0 < (P.card : ℝ) + 1 by positivity) H
      rw [Real.log_mul (by norm_num) (by linarith : Y ≠ 0)] at F
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have lsum : log ((d : ℝ) + 1) ≤ d := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity)]
    change (((d + 1) * (P.card + 1) ^ d : ℕ) : ℝ) ≤ _
    push_cast
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    calc
      _ ≤ (d : ℝ) * (4 * u ^ 2) := by
        nlinarith only [lsum, mul_le_mul_of_nonneg_left lc (Nat.cast_nonneg d),
          mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg d)]
      _ ≤ (2 * (t / u ^ 4)) * (4 * u ^ 2) := mul_le_mul_of_nonneg_right hdscale (by positivity)
      _ = 8 * (t / u ^ 2) := by field_simp; ring
      _ ≤ (δ * log u) * (t / u ^ 2) := mul_le_mul_of_nonneg_right budget (by positivity)
      _ ≤ δ * (t * log u / u) := by
        have hlog := Real.log_nonneg (show 1 ≤ u by linarith)
        field_simp
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hδ.le ht.le) hlog) (show 0 ≤ u - 1 by linarith)]

/-- The shifted-prime estimate already supplies enough subsets passing *any*
floor(z)+2 binary tests. Choosing the two signs at 2 and the odd-prime Legendre
symbols supplies the quadratic residue conditions in H2. -/
theorem enough_binary_products (primeEstimate : H1) :
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    let u := log (log x)
    let k : ℕ := max 2 ⌊log x / u ^ 2⌋₊
    let P : Finset ℕ := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ =>
      log x < p ∧ (p : ℝ) ≤ x ^ (1 / (k : ℝ)) ∧
        ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ log x / u ^ 4)
    let d := ⌊log x / u ^ 4⌋₊ + 2
    ∀ label : ℕ → Fin d → ZMod 2,
      x * exp (-(1 + ε) * (log x * log u / u)) ≤
        ((P.powerset.filter fun S =>
          2 ≤ S.card ∧ S.card ≤ k ∧ ∑ p ∈ S, label p = 0).card : ℝ) := by
  intro ε hε
  classical
  let k (x : ℝ) : ℕ := max 2 ⌊log x / (log (log x)) ^ 2⌋₊
  let P (x : ℝ) : Finset ℕ := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ =>
    log x < p ∧ (p : ℝ) ≤ x ^ (1 / (k x : ℝ)) ∧
      ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ log x / (log (log x)) ^ 4)
  let A (x : ℝ) := log x * log (log (log x)) / log (log x)
  let d (x : ℝ) := ⌊log x / (log (log x)) ^ 4⌋₊ + 2
  have supply := supply_of_estimate (fun x => (P x).card) k A (fun _ => rfl) (fun _ => rfl) primeEstimate
  have hhalf : 0 < ε / 2 := by linarith
  filter_upwards [supply (ε / 2) hhalf, correction_budget hhalf, eventually_gt_atTop (1 : ℝ)]
    with x hP hc hx
  change ∀ label : ℕ → Fin (d x) → ZMod 2, x * exp (-(1 + ε) * A x) ≤
    (((P x).powerset.filter fun S => 2 ≤ S.card ∧ S.card ≤ k x ∧ ∑ p ∈ S, label p = 0).card : ℝ)
  intro label
  let Q := (P x).powerset.filter fun S => 2 ≤ S.card ∧ S.card ≤ k x ∧ ∑ p ∈ S, label p = 0
  have hk : 2 ≤ k x := Nat.le_max_left ..
  have hb := choose_lower (show 0 < k x by omega) (mul_pos (by linarith : 0 < x) (exp_pos _)) hP
  have cap (p : ℕ) (hp : p ∈ P x) : (p : ℝ) ≤ x ^ (1 / (k x : ℝ)) := (mem_filter.mp hp).2.2.1
  obtain ⟨hlength, hcost⟩ := hc (P x) cap
  change 2 ≤ k x - d x at hlength
  let cost := (d x + 1) * ((P x).card + 1) ^ d x
  change (cost : ℝ) ≤ exp (ε / 2 * A x) at hcost
  have two (v : Fin (d x) → ZMod 2) : v + v = 0 := by
    funext j
    change v j + v j = 0
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  have dim : Fintype.card (Fin (d x) → ZMod 2) ≤ 2 ^ d x := by simp
  have half := parity_count two dim label (P x) (k x)
  have incl : ((P x).powerset.filter fun S =>
      k x - d x ≤ S.card ∧ S.card ≤ k x ∧ ∑ p ∈ S, label p = 0) ⊆ Q := by
    intro S h
    obtain ⟨sub, lo, rest⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨sub, hlength.trans lo, rest⟩
  have cnt : (P x).card.choose (k x) ≤ Q.card * cost :=
    half.trans (Nat.mul_le_mul_right _ (card_le_card incl))
  have fromBin : ((P x).card.choose (k x) : ℝ) ≤ (Q.card : ℝ) * exp (ε / 2 * A x) :=
    (show ((P x).card.choose (k x) : ℝ) ≤ (Q.card : ℝ) * (cost : ℝ) by exact_mod_cast cnt).trans
      (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _))
  have H := hb.trans fromBin
  apply (mul_le_mul_iff_of_pos_right (exp_pos (ε / 2 * A x))).mp
  calc
    _ = x * exp (-(1 + ε / 2) * A x) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := H

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_pomerance_R1.H2 := by
  intro primeEstimate residues ε hε
  classical
  let k (x : ℝ) : ℕ := max 2 ⌊log x / (log (log x)) ^ 2⌋₊
  let P (x : ℝ) : Finset ℕ := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ =>
    log x < p ∧ (p : ℝ) ≤ x ^ (1 / (k x : ℝ)) ∧
      ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ log x / (log (log x)) ^ 4)
  let M (x : ℝ) := (P x).lcm (fun p => p - 1)
  let A (x : ℝ) := log x * log (log (log x)) / log (log x)
  let d (x : ℝ) := ⌊log x / (log (log x)) ^ 4⌋₊ + 2
  let label (x : ℝ) (p : ℕ) (i : Fin (d x)) : ZMod 2 :=
      if (i : ℕ) = 0 then (if 4 ∣ M x ∧ p % 4 ≠ 1 then 1 else 0)
      else if (i : ℕ) = 1 then (if 8 ∣ M x ∧ p % 8 ≠ 1 ∧ p % 8 ≠ 7 then 1 else 0)
      else let q := (i : ℕ) - 1
           if q ∣ M x ∧ q.Prime ∧ q ≠ 2 ∧ p ^ ((q - 1) / 2) % q ≠ 1 then 1 else 0
  let Q (x : ℝ) := (P x).powerset.filter fun S =>
    2 ≤ S.card ∧ S.card ≤ k x ∧ ∑ p ∈ S, label x p = 0
  have hthird : 0 < ε / 3 := by linarith
  filter_upwards [enough_binary_products primeEstimate (ε / 3) hthird, residues (ε / 3) hthird,
    modulus_budget (ε / 3) hthird, eventually_gt_atTop (1 : ℝ)] with x plentiful hR hM hx
  have hk : 2 ≤ k x := Nat.le_max_left ..
  have hQ : x * exp (-(1 + ε / 3) * A x) ≤ ((Q x).card : ℝ) := plentiful (label x)
  let G := (P x).powerset.filter (fun S => 2 ≤ S.card ∧ S.card ≤ k x ∧ (∏ p ∈ S, p) ≡ 1 [MOD M x])
  change ((Q x).card : ℝ) * exp (-(ε / 3) * A x) ≤ (M x : ℝ) * (G.card : ℝ) at hR
  change (M x : ℝ) ≤ exp ((ε / 3) * A x) at hM
  have hgood : G.card ≤ {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard := by
    apply good_count hx (P x) (M x) (k x) hk
    intro p hp
    obtain ⟨hp', -, cap, -⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp hp').2, cap, Finset.dvd_lcm hp⟩
  change x * exp (-(1 + ε) * A x) ≤ ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard : ℝ)
  have rhs := hR.trans (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg G.card))
  have result := (mul_le_mul_of_nonneg_right hQ (exp_pos (-(ε / 3) * A x)).le).trans rhs
  apply le_trans _ (show (G.card : ℝ) ≤ _ by exact_mod_cast hgood)
  apply (mul_le_mul_iff_right₀ (exp_pos ((ε / 3) * A x))).mp
  calc
    _ = x * exp (-(1 + ε / 3) * A x) * exp (-(ε / 3) * A x) := by
      rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := result

end OMA.R_Erdos1057_erdos_1057_variants_pomerance_R1_H2_R1
