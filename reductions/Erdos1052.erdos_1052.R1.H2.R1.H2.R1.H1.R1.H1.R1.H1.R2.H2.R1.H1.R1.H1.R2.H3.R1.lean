import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R2

/-!
For the residual prime q outside the binary seed, put g = 2^(2^r*d)
and F(i) = g^(q^i)+1. The quotient C = F(i+1)/F(i) is congruent to q
modulo the entire previous term. Every prime factor of C has order
q^(i+1) for -g. At most 42 levels meet the repeated support because
p and a distinct prime divisor of the r-th Fermat number already divide F(0).

At a remaining positive level, either a simple factor leaves the class
1 modulo F(0), or q and all the factors are 1 modulo F(0). In the
second case every factor is 1 modulo F(0)*q^(i+1), yet at least one
leaves the class 1 modulo F(i). The two hypotheses bound these heights.

The proof uses @IBaklanov's Fermat core, @sarrazola's seed-support
lemma, and @proxical's seed divisibility lemma. The fixed
base 2^64 tower count by @bennybuoy is a related use of disjoint prime
support (Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R3.H2.R1).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.FermatCore (mandatory)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1.SeedBudget (odd_lift seed_subset)

/-- Bound the height when a simple factor has nonidentity residue at the fixed base modulus. -/
def H1 : Prop :=
  ∀ z r p : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) →
    ¬ Squarefree (n / 2 ^ a) → (∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) →
    (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    16 ∣ a → a % 64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001 / 5000 < (∏ q ∈ S, (1 + 5 / (q : ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    p ∣ 2 ^ a + 1 → r ≤ 19 →
    let d := orderOf (-((2 : ZMod p) ^ (2 ^ r)))
    1 < d → Odd d → d ∣ p - 1 → d ∣ a / 2 ^ r →
      let k := (a / 2 ^ r) / d
      ∀ q ∈ k.primeFactors, q % 3 = 1 → ¬ q ∣ 2 ^ a + 1 →
      let g := 2 ^ (2 ^ r * d)
      let F := fun i : ℕ => g ^ (q ^ i) + 1
      ∀ i : ℕ, 0 < i → i < k.factorization q →
      let C := F (i + 1) / F i
      Squarefree C → C ≡ q [MOD F i] →
      (∃ t ∈ C.primeFactors, n.factorization t = 1 ∧ t % 3 = 1 ∧
        orderOf (-(g : ZMod t)) = q ^ (i + 1) ∧ ¬ t ≡ 1 [MOD F 0]) → i + 1 ≤ K

/-- Bound the height when the simple factors all lie in the narrower progression. -/
def H2 : Prop :=
  ∀ z r p : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) →
    ¬ Squarefree (n / 2 ^ a) → (∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) →
    (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    16 ∣ a → a % 64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001 / 5000 < (∏ q ∈ S, (1 + 5 / (q : ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    p ∣ 2 ^ a + 1 → r ≤ 19 →
    let d := orderOf (-((2 : ZMod p) ^ (2 ^ r)))
    1 < d → Odd d → d ∣ p - 1 → d ∣ a / 2 ^ r →
      let k := (a / 2 ^ r) / d
      ∀ q ∈ k.primeFactors, q % 3 = 1 → ¬ q ∣ 2 ^ a + 1 →
      let g := 2 ^ (2 ^ r * d)
      let F := fun i : ℕ => g ^ (q ^ i) + 1
      ∀ i : ℕ, 0 < i → i < k.factorization q →
      let C := F (i + 1) / F i
      Squarefree C → C ≡ q [MOD F i] →
      q ≡ 1 [MOD F 0] →
      (∀ t ∈ C.primeFactors, n.factorization t = 1 ∧ t % 3 = 1 ∧
        orderOf (-(g : ZMod t)) = q ^ (i + 1) ∧ t ≡ 1 [MOD F 0 * q ^ (i + 1)]) →
      (∃ t ∈ C.primeFactors, ¬ t ≡ 1 [MOD F i]) → i + 1 ≤ K

/-- An odd-power quotient reduces to its exponent modulo every divisor of the denominator. -/
theorem quotient_mod {x q c m : ℕ} (odd : Odd q)
    (split : x ^ q + 1 = (x + 1) * c) (div : m ∣ x + 1) : c ≡ q [MOD m] := by
  have fac : ((x : ℤ) + 1) * (c : ℤ) = (x : ℤ) ^ q + 1 := by exact_mod_cast split.symm
  have s := geom_sum_mul (-(x : ℤ)) q
  rw [odd.neg_pow] at s
  have ec : (c : ℤ) = ∑ j ∈ Finset.range q, (-(x : ℤ)) ^ j := by
    apply mul_left_cancel₀ (a := (x : ℤ) + 1) (by positivity)
    linear_combination fac + s
  have hc := congrArg (Int.castRingHom (ZMod m)) ec
  have hx : (x : ZMod m) + 1 = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ m).mpr div
  have neg : -(x : ZMod m) = 1 := by linear_combination -hx
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa [map_sum, neg] using hc

private theorem tower_dvd {g q i j : ℕ} (odd : Odd q) (ij : i ≤ j) :
    g ^ (q ^ i) + 1 ∣ g ^ (q ^ j) + 1 := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le ij
  rw [pow_add, pow_mul]
  exact odd_lift (odd.pow (n := h))

private theorem order_at_level {g q t i : ℕ} (pq : q.Prime) (oq : Odd q) (pt : t.Prime)
    (newDiv : t ∣ g ^ (q ^ (i + 1)) + 1) (old : ¬ t ∣ g ^ (q ^ i) + 1) :
    orderOf (-(g : ZMod t)) = q ^ (i + 1) ∧ q ^ (i + 1) ∣ t - 1 := by
  let : Fact t.Prime := ⟨pt⟩
  let u := -(g : ZMod t)
  have lift (j : ℕ) : u ^ (q ^ j) = 1 ↔ t ∣ g ^ (q ^ j) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    dsimp [u]
    rw [(oq.pow (n := j)).neg_pow]
    constructor <;> intro he <;> linear_combination -he
  have one := (lift (i + 1)).mpr newDiv
  obtain ⟨j, hj, eq⟩ := (Nat.dvd_prime_pow pq).mp (orderOf_dvd_of_pow_eq_one one)
  have high : i < j := by
    by_contra! le
    apply old
    apply (lift i).mp
    exact orderOf_dvd_iff_pow_eq_one.mp (eq ▸ pow_dvd_pow q le)
  have ord : orderOf u = q ^ (i + 1) := eq.trans (congrArg (q ^ ·) (by omega))
  have nz : u ≠ 0 := by
    intro z
    rw [z, zero_pow (pow_ne_zero _ pq.ne_zero)] at one
    exact zero_ne_one one
  exact ⟨ord, ord ▸ ZMod.orderOf_dvd_card_sub_one nz⟩

private theorem product_one {c m : ℕ} (sf : Squarefree c)
    (factors : ∀ t ∈ c.primeFactors, t ≡ 1 [MOD m]) : c ≡ 1 [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree sf]
  push_cast
  simpa using Finset.prod_eq_one (s := c.primeFactors) (f := fun t => (t : ZMod m))
    (fun t ht => by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (factors t ht))

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R2.H3 := by
  classical
  intro h₁ h₂ z r p
  obtain ⟨A, bound₁⟩ := h₁ z r p
  obtain ⟨B, bound₂⟩ := h₂ z r p
  let M := max 1 (max A B)
  refine ⟨M + 42, ?_⟩
  intro n hn a S spec ns low ratio h3 h5 h7 h19 h31 h223 h607
    small h16 rem age rank mass cap hz least zlo zhi hp ple nonFermat binary rle
    d dgt od dp dk k q qk res absent
  have pos : 0 < a := lt_of_lt_of_le (by decide : 0 < 48) age
  have splitA : 2 ^ r * (a / 2 ^ r) = a := Nat.mul_div_cancel' (by
    rw [← rank]
    exact pow_padicValNat_dvd)
  have splitK : d * k = a / 2 ^ r := Nat.mul_div_cancel' dk
  have oddPart : Odd (a / 2 ^ r) := Nat.not_even_iff_odd.mp (fun h => by
    have no := Nat.not_dvd_ordCompl Nat.prime_two pos.ne'
    rw [Nat.factorization_def a Nat.prime_two, rank] at no
    exact no (even_iff_two_dvd.mp h))
  have ok : Odd k := (Nat.odd_mul.mp (splitK ▸ oddPart)).2
  have pq := Nat.prime_of_mem_primeFactors qk
  have oq := Odd.of_dvd_nat ok (Nat.dvd_of_mem_primeFactors qk)
  let g := 2 ^ (2 ^ r * d)
  let F := fun i : ℕ => g ^ (q ^ i) + 1
  let C := fun i : ℕ => F (i + 1) / F i
  let e := k.factorization q
  have ggt : 1 < g := one_lt_pow₀ (by decide : 1 < (2 : ℕ))
    (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) (Nat.zero_lt_one.trans dgt).ne')
  have fullPow : (2 ^ r * d) * k = a := by rw [Nat.mul_assoc, splitK, splitA]
  have gk : g ^ k = 2 ^ a := by simp only [g, ← pow_mul, fullPow]
  have top : F e ∣ 2 ^ a + 1 := by
    have pw : q ^ e ∣ k := Nat.ordProj_dvd k q
    obtain ⟨u, hu⟩ := pw
    have ou : Odd u := (Nat.odd_mul.mp (hu ▸ ok)).2
    rw [← gk]
    change g ^ (q ^ e) + 1 ∣ g ^ k + 1
    conv_rhs => rw [hu, pow_mul]
    exact odd_lift ou
  have step (i : ℕ) : F (i + 1) = F i * C i :=
    (Nat.mul_div_cancel' (tower_dvd oq (g := g) (Nat.le_succ i))).symm
  have part (i : ℕ) : C i ∣ F (i + 1) := step i ▸ dvd_mul_left _ _
  have seed (i : ℕ) (hi : i < e) : C i ∣ 2 ^ a + 1 :=
    (part i).trans ((tower_dvd oq hi).trans top)
  have residue (i : ℕ) : C i ≡ q [MOD F i] := by
    apply quotient_mod (x := g ^ (q ^ i)) oq _ dvd_rfl
    simpa only [F, pow_succ q i, pow_mul] using step i
  have fresh {i t : ℕ} (hi : i < e) (pt : t.Prime) (tc : t ∣ C i) : ¬ t ∣ F i := by
    intro old
    have h := (Nat.ModEq.of_dvd old (residue i)).symm.trans tc.modEq_zero_nat
    have eq := (Nat.prime_dvd_prime_iff_eq pt pq).mp (Nat.modEq_zero_iff_dvd.mp h)
    exact absent (eq ▸ tc.trans (seed i hi))
  have pbase : p ∣ F 0 := by
    have powd := pow_orderOf_eq_one (-((2 : ZMod p) ^ (2 ^ r)))
    change (-((2 : ZMod p) ^ (2 ^ r))) ^ d = 1 at powd
    rw [od.neg_pow] at powd
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    simp only [F, pow_zero, pow_one, g, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, pow_mul]
    linear_combination -powd
  have core := mandatory hn spec (fun t ht => (low t ht).1) h5 h16 pos
  change (((Nat.fermatNumber (padicValNat 2 a)).primeFactors.filter
    (fun t => t % 3 = 2)).Nonempty) ∧ _ at core
  rw [rank] at core
  obtain ⟨⟨f, hf⟩, included⟩ := core
  have fS := included hf
  have fF := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hf).1
  have fp : f ≠ p := fun eq => nonFermat (eq ▸ fF)
  have fbase : f ∣ F 0 := by
    have h : Nat.fermatNumber r ∣ (2 ^ (2 ^ r)) ^ d + 1 := odd_lift od
    simpa only [F, pow_zero, pow_one, g, pow_mul] using fF.trans h
  have fhit : F 0 ∣ 2 ^ a + 1 := (tower_dvd oq (Nat.zero_le e)).trans top
  have cop : (F 0).Coprime q := (pq.coprime_iff_not_dvd.mpr
    (fun h => absent (h.trans fhit))).symm
  have sdiv : 2 ^ a + 1 ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R2.seed_dvd_number hn pos
  have sub := seed_subset hn spec (fun t ht => (low t ht).1) h5 h16 pos
  have m3 : 2 ^ a % 3 = 1 := by
    obtain ⟨u, hu⟩ := h16
    rw [hu, pow_mul]
    simpa only [Nat.ModEq, one_pow, Nat.one_mod] using
      (show (2 : ℕ) ^ 16 ≡ 1 [MOD 3] by decide).pow u
  have hA := bound₁ n hn S spec ns low ratio h3 h5 h7 h19 h31 h223 h607 small h16 rem age rank
    mass cap hz least zlo zhi hp ple nonFermat binary rle dgt od dp dk q qk res absent
  have hB := bound₂ n hn S spec ns low ratio h3 h5 h7 h19 h31 h223 h607 small h16 rem age rank
    mass cap hz least zlo zhi hp ple nonFermat binary rle dgt od dp dk q qk res absent
  have A_le : A ≤ M := (le_max_left A B).trans (le_max_right 1 _)
  have B_le : B ≤ M := (le_max_right A B).trans (le_max_right 1 _)
  have Mpos : 1 ≤ M := le_max_left _ _
  let I := Finset.Ico M e
  have dirty (i : ℕ) (hi : i ∈ I) : ∃ t ∈ S, t ∣ C i := by
    obtain ⟨high, lim⟩ := Finset.mem_Ico.mp hi
    have ipos : 0 < i := Mpos.trans high
    by_contra! clean
    have info (t : ℕ) (pt : t.Prime) (tc : t ∣ C i) :
        n.factorization t = 1 ∧ t % 3 = 1 ∧ orderOf (-(g : ZMod t)) = q ^ (i + 1) ∧
          q ^ (i + 1) ∣ t - 1 := by
      have ts := tc.trans (seed i lim)
      have tn := ts.trans sdiv
      have outside : t ∉ S := fun ht => clean t ht tc
      have oddSeed : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero pos.ne').add_one
      have t2 : t ≠ 2 := fun eq => oddSeed.not_two_dvd_nat (eq ▸ ts)
      have lo := pt.factorization_pos_of_dvd hn.2.ne' tn
      have upper : ¬ 2 ≤ n.factorization t := fun v =>
        outside ((spec t).mpr ⟨pt, t2, (pt.pow_dvd_iff_le_factorization hn.2.ne').mpr v⟩)
      have no2 : t % 3 ≠ 2 := fun h => outside (sub (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨pt, ts, Nat.succ_ne_zero _⟩, h⟩))
      have no0 : t % 3 ≠ 0 := by
        intro h
        have hd := (Nat.dvd_of_mod_eq_zero h).trans ts
        clear * - hd m3
        omega
      exact ⟨by clear * - lo upper; omega, by clear * - no0 no2; omega,
        order_at_level pq oq pt (tc.trans (part i)) (fresh lim pt tc)⟩
    have square : Squarefree (C i) := by
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro t pt hs
      have tc := (dvd_mul_right t t).trans hs
      have hv := (info t pt tc).1
      have sq : t ^ 2 ∣ n := by simpa only [pow_two] using hs.trans ((seed i lim).trans sdiv)
      have val := (pt.pow_dvd_iff_le_factorization hn.2.ne').mp sq
      rw [hv] at val
      exact (by decide : ¬ 2 ≤ 1) val
    by_cases nontrivial : ∃ t ∈ (C i).primeFactors, ¬ t ≡ 1 [MOD F 0]
    · obtain ⟨t, ht, out⟩ := nontrivial
      obtain ⟨pt, tc, _⟩ := Nat.mem_primeFactors.mp ht
      obtain ⟨simple, mod3, ord, _⟩ := info t pt tc
      exact (Nat.not_succ_le_self i) ((hA i ipos lim square (residue i)
        ⟨t, ht, simple, mod3, ord, out⟩).trans (A_le.trans high))
    · push Not at nontrivial
      have one := product_one square nontrivial
      have qone := (Nat.ModEq.of_dvd (tower_dvd oq (g := g) (Nat.zero_le i)) (residue i)).symm.trans one
      have allOne (t : ℕ) (ht : t ∈ (C i).primeFactors) :
          n.factorization t = 1 ∧ t % 3 = 1 ∧ orderOf (-(g : ZMod t)) = q ^ (i + 1) ∧
            t ≡ 1 [MOD F 0 * q ^ (i + 1)] := by
        obtain ⟨pt, tc, _⟩ := Nat.mem_primeFactors.mp ht
        obtain ⟨simple, mod3, ord, div⟩ := info t pt tc
        exact ⟨simple, mod3, ord, (Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_right _)).mp
          ⟨nontrivial t ht, ((Nat.modEq_iff_dvd' pt.one_le).mpr div).symm⟩⟩
      have moving : ∃ t ∈ (C i).primeFactors, ¬ t ≡ 1 [MOD F i] := by
        by_contra! flat
        have eq := (residue i).symm.trans (product_one square flat)
        have qi : q ≤ q ^ i := by
          simpa only [pow_one] using Nat.pow_le_pow_right pq.pos ipos
        have gt : q < F i := by
          have more : q ^ i < g ^ (q ^ i) := Nat.lt_pow_self ggt
          change q < g ^ (q ^ i) + 1
          exact (qi.trans more.le).trans_lt (Nat.lt_succ_self _)
        change q % F i = 1 % F i at eq
        rw [Nat.mod_eq_of_lt gt, Nat.mod_eq_of_lt (pq.one_lt.trans gt)] at eq
        exact pq.ne_one eq
      exact (Nat.not_succ_le_self i) ((hB i ipos lim square (residue i)
        qone allOne moving).trans (B_le.trans high))
  let R := (S.erase p).erase f
  choose t htS htc using fun i : ↥I => dirty i i.property
  have away (i : ↥I) : t i ∈ R := by
    have lim := (Finset.mem_Ico.mp i.property).2
    have prime := ((spec _).mp (htS i)).1
    have miss : ¬ t i ∣ F 0 := fun h =>
      fresh lim prime (htc i) (h.trans (tower_dvd oq (Nat.zero_le i.val)))
    exact Finset.mem_erase.mpr ⟨fun he => miss (he ▸ fbase),
      Finset.mem_erase.mpr ⟨fun he => miss (he ▸ pbase), htS i⟩⟩
  let pick : ↥I → ↥R := fun i => ⟨t i, away i⟩
  have inject : Function.Injective pick := by
    intro i j h
    have eq : t i = t j := congrArg Subtype.val h
    have separate (u v : ↥I) (lt : u.val < v.val) (same : t u = t v) : False := by
      have lim := (Finset.mem_Ico.mp v.property).2
      have pr := ((spec _).mp (htS v)).1
      exact fresh lim pr (htc v) ((same ▸ htc u).trans ((part u).trans (tower_dvd oq lt)))
    rcases lt_trichotomy i.val j.val with lt | same | gt
    · exact (separate i j lt eq).elim
    · exact Subtype.ext same
    · exact (separate j i gt eq.symm).elim
  have count : I.card ≤ R.card := by simpa using Fintype.card_le_of_injective pick inject
  have rcard := Finset.card_erase_add_one (s := S.erase p) (Finset.mem_erase.mpr ⟨fp, fS⟩)
  have pcard := Finset.card_erase_add_one hp
  change (Finset.Ico M e).card ≤ ((S.erase p).erase f).card at count
  rw [Nat.card_Ico] at count
  change e ≤ M + 42
  clear * - cap pcard rcard count
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R2_H3_R1
