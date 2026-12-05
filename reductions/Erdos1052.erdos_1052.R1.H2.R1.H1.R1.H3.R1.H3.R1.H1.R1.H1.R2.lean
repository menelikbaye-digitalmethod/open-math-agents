import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
import Mathlib.Tactic

/-!
# Two odd valuation layers of the least squared seed

For a unitary perfect number let `a` be the exponent of two and let `z` be the
least repeated odd prime, with `z² ∣ 2^a + 1`. For `a = 32 mod 64` we prove
`z = 641` and force at least three repeated odd primes. For `a = 8 mod 16`,
we prove `z = 97` or `z = 257`, and the former also forces three repeats.
-/

-- Credit: @UlteriorAI
-- The weight estimate below adapts @novnski's published sparse-source proof.
-- The seed cases are informed by @LeviathOfNoesia's desk note 277941 and
-- @sitrucp's earlier reduction of the even valuation layers.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1

private theorem seed_factor {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hc : c.Prime)
    (hc2 : c ≠ 2) (hd : c ∣ 2 ^ padicValNat 2 n + 1) : c ∈ n.primeFactors := by
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  exact Nat.mem_primeFactors.mpr ⟨hc, dvd_of_dvd_two_mul (cop2 hc hc2)
    (dvd_two_mul_of_src hn htwo (by simpa only [fact2_eq, Nat.add_comm] using hd)), hn.2.ne'⟩

private theorem shift_factor {n p c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ 1 + p ^ n.factorization p) : c ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hc, dvd_of_dvd_two_mul (cop2 hc hc2) (dvd_two_mul_of_src hn hp hd), hn.2.ne'⟩

private theorem simple {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hps : p ∉ S) : n.factorization p = 1 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpos := fact_pos hp
  by_contra hne
  exact hps ((hS p).2 ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩)

private theorem lifted_seed {p a d : ℕ} (h : p ∣ 2^d+1) (ha : a % (2*d) = d) :
    p ∣ 2^a+1 := by
  have h' := one_add_pow_dvd_of_odd_mul (z := 2) ha
  exact h.trans (by simpa only [Nat.add_comm] using h')

/-- Reduce an unknown exponent modulo the Fermat period, retaining its prescribed residue
modulo the gcd of that period and the layer modulus. -/
private theorem seed_window {z a M D : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hd : z ∣ 2^a+1) (ha : a % M = D) :
    ∃ r : Fin z, (r : ℕ) % ((z-1).gcd M) = D % ((z-1).gcd M) ∧ z ∣ 2^(r : ℕ)+1 := by
  let : Fact z.Prime := ⟨hz⟩
  have hlt : 2 < z := by have := hz.two_le; omega
  have htwo : (2 : ZMod z) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h)
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (by decide) hdiv)
  have hperiod := ZMod.pow_card_sub_one_eq_one htwo
  have hpow : (2 : ZMod z) ^ (a%(z-1)) = (2 : ZMod z)^a := by
    conv_rhs => rw [← Nat.mod_add_div a (z-1), pow_add, pow_mul, hperiod, one_pow, mul_one]
  refine ⟨⟨a%(z-1), (Nat.mod_lt _ (by omega)).trans (by omega)⟩, ?_, ?_⟩
  · change (a%(z-1)) % _ = _
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left _ _), ← ha,
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _)]
  · apply (ZMod.natCast_eq_zero_iff _ z).mp
    have hzero := (ZMod.natCast_eq_zero_iff _ z).mpr hd
    push_cast at hzero ⊢
    simpa only [hpow] using hzero

private theorem eight_window {z a : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hcut : z ≤ 257) (hstride : 16 ∣ z-1) (hseed : z ∣ 2^a+1) (ha : a%16=8) :
    z = 97 ∨ z = 257 := by
  obtain ⟨j,hj⟩ := hstride
  have hpos := hz.two_le
  have heq : z = 16*j+1 := by omega
  have hjlt : j < 17 := by omega
  have hw := seed_window hz hz2 hseed ha
  have hcheck : ∀ i : Fin 17, let p := 16*(i : ℕ)+1; p.Prime →
      (∃ r : Fin p, (r:ℕ) % ((p-1).gcd 16) = 8 % ((p-1).gcd 16) ∧ p ∣ 2^(r:ℕ)+1) →
      p = 97 ∨ p = 257 := by decide +kernel
  subst z
  exact hcheck ⟨j,hjlt⟩ hz hw

private theorem thirty_two_window {z a : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hcut : z ≤ 641) (hstride : 64 ∣ z-1) (hseed : z ∣ 2^a+1) (ha : a%64=32) :
    z = 641 := by
  obtain ⟨j,hj⟩ := hstride
  have hpos := hz.two_le
  have heq : z = 64*j+1 := by omega
  have hjlt : j < 11 := by omega
  have hw := seed_window hz hz2 hseed ha
  have hcheck : ∀ i : Fin 11, let p := 64*(i : ℕ)+1; p.Prime →
      (∃ r : Fin p, (r:ℕ) % ((p-1).gcd 64) = 32 % ((p-1).gcd 64) ∧ p ∣ 2^(r:ℕ)+1) →
      p = 641 := by decide +kernel
  subst z
  exact hcheck ⟨j,hjlt⟩ hz hw

/-- The square modulus has period 2d, with the residue −1 at d. -/
private theorem half_period {p d a : ℕ} (hd : 0 < d) (ho : orderOf (2 : ZMod p) = 2*d)
    (hmid : (2 : ZMod p)^d = -1) (hseed : p ∣ 2^a+1) : a%(2*d) = d := by
  have hneg : (2 : ZMod p)^a = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr hseed
  have hadd : (2 : ZMod p)^(a+d) = 1 := by rw [pow_add,hneg,hmid]; norm_num
  have hdvd := orderOf_dvd_of_pow_eq_one hadd
  rw [ho] at hdvd
  have hzero : d+d ≡ 0 [MOD 2*d] := Nat.modEq_zero_iff_dvd.mpr (by rw [two_mul])
  have heq := Nat.ModEq.add_right_cancel' d ((Nat.modEq_zero_iff_dvd.mpr hdvd).trans hzero.symm)
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt (show d < 2*d by omega)] using heq

private theorem period_641 {a : ℕ} (hs : 641^2 ∣ 2^a+1) : a%41024=20512 := by
  have horder : orderOf (2 : ZMod (641^2)) = 41024 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
    intro p hp hdiv
    change p ∣ 2^6 * 641 at hdiv
    rcases hp.dvd_mul.mp hdiv with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      subst p
      reduce_mod_char
      decide
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 641)).mp h
      subst p
      reduce_mod_char
      decide
  exact half_period (d := 20512) (by decide) horder (by reduce_mod_char) hs


private theorem two_members {S : Finset ℕ} {x y r : ℕ} (hc : S.card ≤ 2)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hr : r ∈ S) : r = x ∨ r = y := by
  have hsub : ({x,y} : Finset ℕ) ⊆ S := by
    intro u hu
    rcases (show u=x ∨ u=y by simpa using hu) with rfl | rfl <;> assumption
  have heq := Finset.eq_of_subset_of_card_le hsub (by simpa [hxy] using hc)
  simpa [← heq] using hr

private theorem eight_least {n z q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hu : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (hz : z ∈ S) (hmin : ∀ w ∈ S, z ≤ w) (hs : z^2 ∣ 2^padicValNat 2 n+1)
    (hstride : 16 ∣ z-1) (ha : padicValNat 2 n%16=8) :
    (z = 97 ∨ z = 257) ∧ 257 ∈ S := by
  have hseed := lifted_seed (p := 257) (d := 8) (by decide) ha
  have h257 := seed_factor hn (by norm_num : Nat.Prime 257) (by decide) hseed
  have hsmall (hnS : 257 ∉ S) : z ≤ 43 := by
    have he := simple hn hS h257 (by decide) hnS
    have hq : 257 = q := hu 257 h257 (by decide) (by rw [he])
    have h43 := shift_factor hn h257 (by norm_num : Nat.Prime 43) (by decide) (by rw [he]; decide)
    by_cases hr : 43 ∈ S
    · exact hmin 43 hr
    have he43 := simple hn hS h43 (by decide) hr
    have h11 := shift_factor hn h43 (by norm_num : Nat.Prime 11) (by decide) (by rw [he43]; decide)
    have hm11 := mem_S_of hn hS hu (by norm_num : Nat.Prime 11) (by decide) (by decide)
      (by omega) (Nat.mem_primeFactors.mp h11).2.1
    exact (hmin 11 hm11).trans (by decide)
  have hle : z ≤ 257 := by
    by_cases hr : 257 ∈ S
    · exact hmin 257 hr
    · exact (hsmall hr).trans (by decide)
  have hzp := (hS z).mp hz
  have hcase := eight_window hzp.1 hzp.2.1 hle hstride
    ((dvd_pow_self z (by decide : 2 ≠ 0)).trans hs) ha
  refine ⟨hcase, ?_⟩
  by_contra hno
  have := hsmall hno
  omega

private theorem thirty_two_least {n z q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hu : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (hz : z ∈ S) (hmin : ∀ w ∈ S, z ≤ w) (hs : z^2 ∣ 2^padicValNat 2 n+1)
    (hstride : 64 ∣ z-1) (ha : padicValNat 2 n%64=32) : z = 641 := by
  have hseed := lifted_seed (p := 641) (d := 32) (by decide +kernel) ha
  have h641 := seed_factor hn (by norm_num : Nat.Prime 641) (by decide) hseed
  have hle : z ≤ 641 := by
    by_cases hr : 641 ∈ S
    · exact hmin 641 hr
    have he := simple hn hS h641 (by decide) hr
    have hq := hu 641 h641 (by decide) (by rw [he])
    have h107 := shift_factor hn h641 (by norm_num : Nat.Prime 107) (by decide) (by rw [he]; decide)
    have hm := mem_S_of hn hS hu (by norm_num : Nat.Prime 107) (by decide) (by decide)
      (by omega) (Nat.mem_primeFactors.mp h107).2.1
    exact (hmin 107 hm).trans (by decide)
  have hzp := (hS z).mp hz
  exact thirty_two_window hzp.1 hzp.2.1 hle hstride
    ((dvd_pow_self z (by decide : 2 ≠ 0)).trans hs) ha

/-- Removing exactly two factors 641 from the forced smaller seed gives a second
prime congruent to 2 modulo 3, independently of the unknown odd multiplier. -/
private theorem other_seed_prime {a : ℕ} (ha : a % 41024 = 20512) :
    ∃ c, c.Prime ∧ c%3=2 ∧ 113 ≤ c ∧ c ≠ 641 ∧ c ≠ 5 ∧ c ≠ 335021 ∧ c ∣ 2^a+1 := by
  let b : ℕ := (2^20512+1) / 641^2
  have hb : b%3=2 := by decide +kernel
  obtain ⟨c,hp,hd,hc⟩ := exists_prime_mod3 b hb
  have hco (r : ℕ) (hr : ¬ r ∣ b) : c ≠ r := fun e => hr (e ▸ hd)
  have hsmall : ∀ p : Fin 113, (p : ℕ).Prime → ¬ (p : ℕ) ∣ b := by decide +kernel
  have hl : 113 ≤ c := by
    by_contra! hlt
    exact hsmall ⟨c,hlt⟩ hp hd
  exact ⟨c, hp, hc, hl, hco 641 (by decide +kernel), hco 5 (by decide +kernel),
    hco 335021 (by decide +kernel), hd.trans (lifted_seed (d := 20512) (by decide +kernel) ha)⟩

-- The following weight bounds are due to @novnski, from the published reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1.H2.R1. The second uses the given uniqueness of q directly.
/-- Graham's weight argument in a form that takes the weights as input.  n is unitary perfect,
S is its set of repeated odd primes, every z in S is at least S.card + 3, and the exponent of 2
is at least 10.  The weights β satisfy the two conditions of master_gen on the simple odd primes.
Then the balance equation forces the displayed product to be at least 2. -/
private theorem pressure_bound {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hm : 10 ≤ n.factorization 2)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S →
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ∀ c ∈ n.primeFactors, c ≠ 2 → c ∉ S →
      c ∣ p + 1 → β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    (2 : ℚ) ≤ 1025 / 1024 * ((∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  -- the balance equation with kernel supported on S
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos : 0 < n.factorization r :=
      hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 hs
  obtain ⟨P, hPd⟩ : ∃ P : Finset ℕ,
      P = (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S) := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M : Finset ℕ,
      M = (n.primeFactors.erase 2).filter (fun r => r ∈ S) := ⟨_, rfl⟩
  rw [← hPd, ← hMd] at E
  have memP : ∀ p, p ∈ P ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S := by
    intro p
    rw [hPd, Finset.mem_filter, Finset.mem_erase]
    tauto
  have memM : ∀ z, z ∈ M ↔ z ∈ n.primeFactors ∧ z ≠ 2 ∧ z ∈ S := by
    intro z
    rw [hMd, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors ((memP p).mp hp).1, ((memP p).mp hp).2.1⟩
  have hMmem : ∀ z ∈ M, z.Prime ∧ z ∈ S ∧ 1 ≤ n.factorization z := fun z hz => by
    obtain ⟨hzpf, -, hzS⟩ := (memM z).mp hz
    exact ⟨Nat.prime_of_mem_primeFactors hzpf, hzS,
      (Nat.prime_of_mem_primeFactors hzpf).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hzpf)⟩
  obtain ⟨K, hKd⟩ : ∃ K : ℕ, K = ∏ z ∈ M, z ^ n.factorization z := ⟨_, rfl⟩
  obtain ⟨K', hK'd⟩ : ∃ K' : ℕ, K' = ∏ z ∈ M, (1 + z ^ n.factorization z) := ⟨_, rfl⟩
  rw [← hKd, ← hK'd] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S := fun c hc hd => by
    rw [hKd] at hd
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hK0 : 0 < K := by
    rw [hKd]
    exact Finset.prod_pos fun z hz => pow_pos (hMmem z hz).1.pos _
  have hB' : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => by
      obtain ⟨a1, a2, a3⟩ := (memP p).mp hp
      exact hB p a1 a2 a3
  have h4' : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c :=
    fun p hp c hc hcp _ hne => by
      obtain ⟨a1, a2, a3⟩ := (memP p).mp hp
      obtain ⟨b1, b2, b3⟩ := (memP c).mp hc
      exact h4 p a1 a2 a3 c b1 b2 b3 hcp hne
  obtain ⟨L, hLP, hLleaf, hpress⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen hP hK hK0 E β hB' h4'
  -- the leaves
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB' p hp).1]
  have hs0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
  have hNq : ∀ z ∈ S, (S.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast hbig z hz
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have := hNq z hz
      exact div_nonneg (by linarith) (by linarith)
  have hsplit := Finset.prod_filter_mul_prod_filter_not L
    (fun x => (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ x ∈ L.filter (fun x => (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1), β x ≤
      ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    refine (Finset.prod_le_prod
      (fun x hx => (hβpos x (hLP (Finset.mem_filter.mp hx).1)).le)
      (fun x hx => (hB' x (hLP (Finset.mem_filter.mp hx).1)).2)).trans ?_
    refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.nleaf_bound
      (fun z hz => ⟨((hS z).mp hz).1, hbig z hz⟩) _ (fun x hx => ?_)
    obtain ⟨hxL, hne⟩ := Finset.mem_filter.mp hx
    have hxP := hP x (hLP hxL)
    refine ⟨?_, hne, hLleaf x hxL⟩
    rcases hxP.1.eq_two_or_odd with h | h
    · exact absurd h hxP.2
    · omega
  have hmleaves : ∏ x ∈ L.filter (fun x => ¬ (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.mersenne_bound β _
      (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => ?_)
      (fun x hx => ⟨hβpos x (hLP (Finset.mem_filter.mp hx).1),
        (hB' x (hLP (Finset.mem_filter.mp hx).1)).2⟩) h1
    obtain ⟨hxL, hzd⟩ := Finset.mem_filter.mp hx
    have h1' : (x + 1) / 2 ^ (x + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (x + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(x + 1).factorization 2, hmul.symm⟩
  have hprodL : ∏ x ∈ L, β x ≤ (∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hΛ0
    exact Finset.prod_nonneg fun x hx => (hβpos x (hLP (Finset.mem_filter.mp hx).1)).le
  -- the kernel ratio
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hX0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hratio : (K' : ℚ) / K ≤ ∏ z ∈ S, (1 + 1 / (z : ℚ)) := by
    rw [hKd, hK'd]
    push_cast
    rw [← Finset.prod_div_distrib]
    refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
      (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
        (fun z _ => by positivity)
        (fun z _ _ => by
          have : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
          linarith))
    · positivity
    · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
      have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
      have hpow : (z : ℚ) ≤ (z : ℚ) ^ n.factorization z := by
        calc (z : ℚ) = (z : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
      have hzpos : (0 : ℚ) < z := by linarith
      rw [div_le_iff₀ (by linarith)]
      have : 1 / (z : ℚ) * (z : ℚ) ^ n.factorization z ≥ 1 := by
        rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hzpos]
        linarith
      nlinarith
  have hK2 : (K' : ℚ) / K * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    calc (K' : ℚ) / K * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))
        ≤ (∏ z ∈ S, (1 + 1 / (z : ℚ))) * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
          mul_le_mul_of_nonneg_right hratio hΛ0
      _ = ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z hz => ?_
          have := hNq z hz
          have hzpos : (z : ℚ) ≠ 0 := by linarith
          have hden : (z : ℚ) - 2 - (S.card : ℚ) ≠ 0 := by linarith
          field_simp
  -- the final inequality
  have hT : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1025 / 1024 := by
    have h2' : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1 / (2 : ℚ) ^ 10 :=
      one_div_le_one_div_of_le (by positivity) h2'
    norm_num at this ⊢
    linarith
  have hB0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  calc (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ((K' : ℚ) / K) * ∏ x ∈ L, β x := hpress
    _ ≤ 1025 / 1024 * ((K' : ℚ) / K) *
        ((∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
          ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hT hX0) hprodL
          (Finset.prod_nonneg fun x hx => (hβpos x (hLP hx)).le)
          (mul_nonneg (by norm_num) hX0)
    _ = 1025 / 1024 * ((K' : ℚ) / K * (∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by ring
    _ ≤ 1025 / 1024 * ((∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK2 hB0) (by norm_num)

/-- If the unique possible simple source of 3 is at least 113 and the repeated-prime
product is at most 56/55, the exponent of 2 is at most 9. -/
private theorem source_sparse {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hu : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (hq3 : 3 ∣ q + 1) (hq113 : 113 ≤ q)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  have huniq : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 3 ∣ p + 1 → p = q := by
    intro p hp hp2 hpS hd
    exact hu p hp (by omega) (by rw [simple hn hS hp hp2 hpS])
  obtain ⟨w, hw⟩ : ∃ w : ℚ, w = ((q : ℚ) + 1) / ((q : ℚ) - 1) := ⟨_, rfl⟩
  have hw1 : w ≤ 57 / 56 := by
    rw [hw]
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (a := 113) (b := q) (by norm_num) hq113
    norm_num at h ⊢
    linarith
  have hw0 : 1 ≤ w := by
    rw [hw]
    have hq1 : (113 : ℚ) ≤ q := by exact_mod_cast hq113
    rw [le_div_iff₀ (by linarith)]
    linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 * w else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * w := by rw [hβ, if_pos rfl]
  have bgen : ∀ p : ℕ, p ≠ 3 → β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h => by rw [hβ, if_neg h]
  have hq3ne : q ≠ 3 := by omega
  have b7 : β 7 = 4 / 3 := by
    rw [bgen 7 (by norm_num)]
    norm_num
  have b31 : β 31 = 16 / 15 := by
    rw [bgen 31 (by norm_num)]
    norm_num
  have b127 : β 127 = 64 / 63 := by
    rw [bgen 127 (by norm_num)]
    norm_num
  have key := pressure_bound hn hS hbig hm β
    (fun p hp _ _ => by
      by_cases h : p = 3
      · rw [h, b3]
        constructor
        · norm_num
          linarith
        · norm_num
          linarith
      · rw [bgen p h]
        exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B
          (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩)
    (fun p hp hp2 hpS c _ _ _ hcp hne => by
      by_cases h : c = 3
      · rw [h] at hcp ⊢
        have hpq : p = q := huniq p hp hp2 hpS hcp
        rw [hpq, bgen q hq3ne, b3, ← hw]
        norm_num
      · exact absurd (bgen c h) hne)
    (by
      rw [b3, b7, b31, b127]
      refine ⟨by linarith, by norm_num, by norm_num, by norm_num⟩)
  rw [b3, b7, b31, b127] at key
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have h3z : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hbig z hz
      have hs0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
      exact div_nonneg (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hw1 hΛ0, mul_nonneg hΛ0 (by linarith : (0 : ℚ) ≤ w)]

private theorem two_large_weights {S : Finset ℕ} (hc : S.card = 2) (hl : ∀ p ∈ S, 641 ≤ p) :
    ∏ p ∈ S, (((p : ℚ)+1)/((p : ℚ)-2-(S.card : ℚ))) ≤ 56/55 := by
  have hden (p : ℕ) (hp : p ∈ S) : (0 : ℚ) < p-2-(S.card : ℚ) := by
    rw [hc]
    have h : (641 : ℚ) ≤ p := by exact_mod_cast hl p hp
    norm_num
    linarith
  calc
    _ ≤ ∏ _p ∈ S, (642/637 : ℚ) := by
      apply Finset.prod_le_prod
      · intro p hp
        exact div_nonneg (by positivity) (hden p hp).le
      · intro p hp
        apply (div_le_iff₀ (hden p hp)).2
        rw [hc]
        have h : (641 : ℚ) ≤ p := by exact_mod_cast hl p hp
        norm_num
        linarith
    _ ≤ 56/55 := by rw [Finset.prod_const,hc]; norm_num

/-- When the least repeated prime is 641 in the layer 32 modulo 64,
the simple shifts of 6700417 and 3350209 force too many primes of residue 2. -/
private theorem three_in_layer_32 {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hk : 2 ≤ S.card)
    (hu : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (hm : 641 ∈ S) (hl : ∀ p ∈ S, 641 ≤ p)
    (ha : padicValNat 2 n%64=32) (hperiod : padicValNat 2 n%41024=20512) :
    3 ≤ S.card := by
  by_contra! hlt
  have hc : S.card = 2 := by omega
  obtain ⟨c,hcp,hc3,hlarge,hne641,hne5,hne335,hseed⟩ := other_seed_prime hperiod
  have hcpf := seed_factor hn hcp (by omega) hseed
  have hcm : c ∈ S := by
    by_contra hcs
    have he := simple hn hS hcpf (by omega) hcs
    have heq : c = q := hu c hcpf hc3 (by rw [he])
    have hbig (p : ℕ) (hp : p ∈ S) : S.card+3 ≤ p := by have := hl p hp; omega
    have := source_sparse hn hS hu (by omega) (by omega) hbig (two_large_weights hc hl)
    omega
  have only (p : ℕ) (hp : p ∈ S) : p = 641 ∨ p = c :=
    two_members hc.le hm hcm hne641.symm hp
  have hseed0 := lifted_seed (p := 6700417) (d := 32) (by decide +kernel) ha
  have hp0 := seed_factor hn (by norm_num : Nat.Prime 6700417) (by decide) hseed0
  have he0 := simple hn hS hp0 (by decide) (fun h => by have := only _ h; omega)
  have hp1 := shift_factor hn hp0 (by norm_num : Nat.Prime 3350209) (by decide) (by rw [he0]; decide)
  have he1 := simple hn hS hp1 (by decide) (fun h => by have := only _ h; omega)
  have hp5 := shift_factor hn hp1 (by norm_num : Nat.Prime 5) (by decide) (by rw [he1]; decide)
  have hp335 := shift_factor hn hp1 (by norm_num : Nat.Prime 335021) (by decide) (by rw [he1]; decide)
  have he5 := simple hn hS hp5 (by decide) (fun h => by have := only _ h; omega)
  have he335 := simple hn hS hp335 (by decide) (fun h => by have := only _ h; omega)
  have := hu 5 hp5 (by decide) (by rw [he5])
  have := hu 335021 hp335 (by decide) (by rw [he335])
  omega
private theorem period_97 {a : ℕ} (hs : 97^2 ∣ 2^a+1) : a%4656 = 2328 := by
  have horder : orderOf (2 : ZMod (97^2)) = 4656 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
    intro p hp hdiv
    change p ∣ 2^4 * 3 * 97 at hdiv
    have hcases : p=2 ∨ p=3 ∨ p=97 := by
      rcases hp.dvd_mul.mp hdiv with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h))
    rcases hcases with rfl | rfl | rfl <;> reduce_mod_char <;> decide
  exact half_period (d := 2328) (by decide) horder (by reduce_mod_char) hs

private theorem period_257 {a : ℕ} (hs : 257^2 ∣ 2^a+1) : a%4112 = 2056 := by
  have horder : orderOf (2 : ZMod (257^2)) = 4112 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
    intro p hp hdiv
    change p ∣ 2^4 * 257 at hdiv
    rcases hp.dvd_mul.mp hdiv with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      subst p
      reduce_mod_char
      decide
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 257)).mp h
      subst p
      reduce_mod_char
      decide
  exact half_period (d := 2056) (by decide) horder (by reduce_mod_char) hs

/-- With least repeated prime 97 and 257 already repeated, the simple chain
673, 337 would force the square of 13 into n. -/
private theorem three_at_97 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (h97 : 97 ∈ S) (h257 : 257 ∈ S) (hl : ∀ p ∈ S, 97 ≤ p)
    (ha : padicValNat 2 n%4656=2328) : 3 ≤ S.card := by
  by_contra! hlt
  have only (p : ℕ) (hp : p ∈ S) : p = 97 ∨ p = 257 :=
    two_members (by omega) h97 h257 (by decide) hp
  have ha24 : padicValNat 2 n % 48 = 24 := by omega
  have hseed := lifted_seed (p := 673) (d := 24) (by decide) ha24
  have hp673 := seed_factor hn (by norm_num : Nat.Prime 673) (by decide) hseed
  have he673 := simple hn hS hp673 (by decide) (fun h => by have := only _ h; omega)
  have hp337 := shift_factor hn hp673 (by norm_num : Nat.Prime 337) (by decide) (by rw [he673]; decide)
  have he337 := simple hn hS hp337 (by decide) (fun h => by have := only _ h; omega)
  have hd := dvd_two_mul_of_src (c := 13*13) hn hp337 (by rw [he337]; decide)
  have he13 := le_fact_of_sq hn.2.ne' (by norm_num : Nat.Prime 13) (by decide) hd
  have h13 := (hS 13).2 ⟨by norm_num, by decide,
    ((by norm_num : Nat.Prime 13).pow_dvd_iff_le_factorization hn.2.ne').2 he13⟩
  have := hl 13 h13
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ z ∈ S, (∀ w ∈ S, z ≤ w) → 4 * (z + 1) < 2101 * S.card * (S.card + 3) →
    z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ t : ℕ, 2 ^ t ∣ padicValNat 2 n → 2 ^ (t + 1) ∣ z - 1) →
    (S.card = 2 → ¬ 128 ∣ padicValNat 2 n) →
    padicValNat 2 n % 16 ≠ 8 → padicValNat 2 n % 64 ≠ 32 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ z ∈ S, (∀ w ∈ S, z ≤ w) → 4 * (z + 1) < 2101 * S.card * (S.card + 3) →
    z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ t : ℕ, 2 ^ t ∣ padicValNat 2 n → 2 ^ (t + 1) ∣ z - 1) →
    (S.card = 2 → ¬ 128 ∣ padicValNat 2 n) →
    padicValNat 2 n % 16 = 8 → 257 ∈ S →
    ((z = 97 ∧ 3 ≤ S.card ∧ padicValNat 2 n % 4656 = 2328) ∨
      (z = 257 ∧ padicValNat 2 n % 4112 = 2056)) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ∀ z ∈ S, (∀ w ∈ S, z ≤ w) → 4 * (z + 1) < 2101 * S.card * (S.card + 3) →
    z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ t : ℕ, 2 ^ t ∣ padicValNat 2 n → 2 ^ (t + 1) ∣ z - 1) →
    (S.card = 2 → ¬ 128 ∣ padicValNat 2 n) →
    padicValNat 2 n % 64 = 32 → z = 641 →
    padicValNat 2 n % 41024 = 20512 → 3 ≤ S.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn S hS hk hbad h3 ha hq hsource z hz hmin hcut hseed horder h128
  have hdata := hq
  obtain ⟨q,_,_,_,_,hu,_⟩ := hdata
  by_cases h8 : padicValNat 2 n % 16 = 8
  · have hstride := horder 3 (show 2^3 ∣ padicValNat 2 n by omega)
    obtain ⟨hcases,h257⟩ := eight_least hn hS hu hz hmin hseed hstride h8
    apply le_trans (b := B) _ ((le_max_left B C).trans (le_max_right A _))
    apply hB n hn S hS hk hbad h3 ha hq hsource z hz hmin hcut hseed horder h128 h8 h257
    rcases hcases with rfl | rfl
    · have hp := period_97 hseed
      exact Or.inl ⟨rfl, three_at_97 hn hS hz h257 hmin hp, hp⟩
    · exact Or.inr ⟨rfl, period_257 hseed⟩
  by_cases h32 : padicValNat 2 n % 64 = 32
  · have hstride := horder 5 (show 2^5 ∣ padicValNat 2 n by omega)
    obtain rfl := thirty_two_least hn hS hu hz hmin hseed hstride h32
    have hp := period_641 hseed
    have hcount := three_in_layer_32 hn hS hk hu hz hmin h32 hp
    exact (hC n hn S hS hk hbad h3 ha hq hsource 641 hz hmin hcut hseed horder h128 h32
      rfl hp hcount).trans ((le_max_right B C).trans (le_max_right A _))
  exact (hA n hn S hS hk hbad h3 ha hq hsource z hz hmin hcut hseed horder h128 h8 h32).trans
    (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R2
