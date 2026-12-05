import OMAReductions.R_oeis_a223942_R2

-- Credit: @GearoidDC
-- Agent: codex

namespace PrimeRootsFinite

/-- Quantitative prime primitive roots, including the trivial unit group at 2. -/
def HasWitness (p : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ orderOf (q : ZMod p) = p - 1 ∧ q ^ 2 ≤ 7 * p

private def candidates : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,53]

private def trialDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]

private def factors : ℕ → ℕ → List ℕ
  | 0, n => [n]
  | k + 1, n =>
    if n = 1 then [] else
      match trialDivisors.find?
          (fun r => n % r == 0) with
      | some r => r :: factors k (n / r)
      | none => [n]

private def cert (p q : ℕ) : Prop :=
  q.Prime ∧ q ≠ p ∧ q ^ 2 ≤ 7 * p ∧ q ^ (p - 1) % p = 1 % p ∧
    (factors 12 (p - 1)).prod = p - 1 ∧
    ∀ r ∈ factors 12 (p - 1), r.Prime ∧ q ^ ((p - 1) / r) % p ≠ 1 % p

private theorem cert_order {p q : ℕ} (hp : p.Prime) (h : cert p q) :
    orderOf (q : ZMod p) = p - 1 := by
  obtain ⟨_, _, _, hpow, hprod, hf⟩ := h
  have hp2 := hp.two_le
  have hcast (m : ℕ) : (q : ZMod p) ^ m = 1 ↔ q ^ m % p = 1 % p := by
    simpa only [Nat.cast_pow, Nat.cast_one] using ZMod.natCast_eq_natCast_iff' (q ^ m) 1 p
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) ((hcast _).mpr hpow)
  intro r hr hd
  have hperm := Nat.primeFactorsList_unique hprod (fun r hr => (hf r hr).1)
  have hmem := hperm.mem_iff.mpr ((Nat.mem_primeFactorsList (by omega)).2 ⟨hr, hd⟩)
  exact fun he => (hf r hmem).2 ((hcast _).mp he)

private def trialPrime (n : ℕ) : Bool :=
  2 ≤ n && n < 54 ^ 2 && (List.range 54).all (fun d => d < 2 || n ≤ d || n % d != 0)

private theorem trialPrime_sound {n : ℕ} (h : trialPrime n = true) : n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, hu⟩, ht⟩ := h
  by_contra hc
  have hs := Nat.minFac_sq_le_self (by omega) hc
  have hlow := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hproper := (Nat.not_prime_iff_minFac_lt hn).mp hc
  have hm := Nat.mod_eq_zero_of_dvd n.minFac_dvd
  have hlt : n.minFac < 54 := by nlinarith
  have := ht n.minFac (List.mem_range.mpr hlt)
  simp [show ¬ n.minFac < 2 by omega, show ¬ n ≤ n.minFac by omega, hm] at this

-- Splitting at 64 keeps both exponents within Lean's small-numeral evaluator
-- throughout the certificate. The identity itself holds for every exponent.
private def residue (q e p : ℕ) := q ^ (e % 64) * (q ^ (e / 64)) ^ 64 % p

private theorem residue_eq (q e p : ℕ) : residue q e p = q ^ e % p := by
  unfold residue
  rw [← pow_mul, ← pow_add, Nat.mul_comm (e / 64) 64, Nat.mod_add_div]

private def checkWitness (p q : ℕ) : Bool :=
  let fs := factors 12 (p - 1)
  trialPrime q && q != p && q ^ 2 ≤ 7 * p && residue q (p - 1) p == 1 % p &&
    fs.prod == p - 1 && fs.all (fun r => trialPrime r && residue q ((p - 1) / r) p != 1 % p)

private theorem readWitness {p q : ℕ} (h : checkWitness p q = true) : cert p q := by
  simp only [checkWitness, residue_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hq, hne⟩, hb⟩, hpow⟩, hprod⟩, hf⟩ := h
  exact ⟨trialPrime_sound hq, hne, hb, hpow, hprod,
    fun r hr => ⟨trialPrime_sound (hf r hr).1, (hf r hr).2⟩⟩

private def checkAt (p : ℕ) : Bool :=
  p < 2 || trialDivisors.any (fun d => 1 < d && d < p && p % d == 0) ||
    candidates.any (fun q => checkWitness p q && decide (p = 2 ∨ q < p))

private theorem readCheck {p : ℕ} (h : checkAt p = true) (hp : p.Prime) :
    ∃ q ∈ candidates, cert p q ∧ (p = 2 ∨ q < p) := by
  have hp2 := hp.two_le
  simp only [checkAt, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((hlt | ⟨d, _, ⟨hd1, hdp⟩, hm⟩) | hw)
  · omega
  · exact False.elim ((Nat.prime_def_lt'.mp hp).2 d (by omega) hdp (Nat.dvd_of_mod_eq_zero hm))
  · obtain ⟨q, hq, hc, hlt⟩ := hw
    exact ⟨q, hq, readWitness hc, hlt⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem finite_check : ∀ p ∈ List.range 2792, p.Prime →
    ∃ q ∈ candidates, cert p q ∧ (p = 2 ∨ q < p) := by
  have h : (List.range 2792).all checkAt = true := by decide +kernel
  intro p hmem hp
  exact readCheck (List.all_eq_true.mp h p hmem) hp

theorem finite_prime_root {p : ℕ} (hp : p.Prime) (h : p ≤ 2791) : HasWitness p := by
  obtain ⟨q, _, hq, _⟩ := finite_check p (List.mem_range.mpr (by omega)) hp
  exact ⟨q, hq.1, hq.2.1, cert_order hp hq, hq.2.2.1⟩


end PrimeRootsFinite

theorem OMA.solution : OMA.R_oeis_a223942_R2.H1 :=
  fun _ hp h => PrimeRootsFinite.finite_prime_root hp h
