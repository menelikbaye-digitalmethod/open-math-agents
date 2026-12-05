import OMAReductions.R_Erdos396_erdos_396_R2

/-!
# A growing prime cutoff for the radical carry sieve

In a complete residue block modulo `p^r`, absence of a carry forces each digit
of the residue to lie in the lower half. The count of such residues and the
invertibility of the progression multiplier give an unconditional exceptional
set estimate below a growing prime cutoff. The remaining hypothesis concerns
only primes above that cutoff. For `Q = 2^s` and `r = 4*s+1`, the extra loss
divided by `T` is at most `(4/3) * (32/81)^s`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R5

open Nat Finset
open scoped Classical BigOperators

private def endpoint (M t : ℕ) : ℕ := M * (t + 1) - 1

private def intermediateFailures (k M B Q T : ℕ) : Finset ℕ :=
  (range T).filter fun t => ∃ p ∈ Ioc B Q, p.Prime ∧
    p ∣ (endpoint M t).descFactorial (k + 1) ∧ ¬ p ∣ (endpoint M t).centralBinom

private def loss (Q r T : ℕ) : ℕ := 2 * 2 ^ r * Q * T / 3 ^ r

private theorem split_remainder {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (n : ℕ) :
    n % (p * m) = n % m + (n / m % p) * m := by
  let x := n % m
  let u := n / m
  let a := u % p
  have hx : x < m := mod_lt _ hm
  have ha : a < p := mod_lt _ hp
  have he : n = x + a * m + (p * m) * (u / p) := calc
    n = x + m * u := (mod_add_div _ _).symm
    _ = x + m * (a + p * (u / p)) := congrArg (fun v => x + m * v) (mod_add_div u p).symm
    _ = _ := by ring
  have hlt : x + a * m < p * m := by
    have h := Nat.mul_le_mul_right m (show a + 1 ≤ p by omega)
    rw [add_mul, one_mul] at h
    omega
  change n % (p * m) = x + a * m
  rw [he, add_mul_mod_self_left, mod_eq_of_lt hlt]

-- Kummer's sufficiency direction is also used by the proof of R2.H2.R2.H1.
private theorem no_carry {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n.centralBinom) (j : ℕ) :
    2 * (n % p ^ (j + 1)) < p ^ (j + 1) := by
  by_contra! h
  apply hn
  rw [hp.dvd_iff_one_le_factorization (centralBinom_ne_zero n), centralBinom_eq_two_mul_choose,
    two_mul, factorization_choose' hp (by omega : log p (n + n) < j + 2 + log p (n + n))]
  apply card_pos.mpr
  exact ⟨j + 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩⟩

private theorem digit_bound (h n j : ℕ) (hn : ¬ (2 * h + 1) ∣ n.centralBinom)
    (hp : (2 * h + 1).Prime) : n / (2 * h + 1) ^ j % (2 * h + 1) < h + 1 := by
  let p := 2 * h + 1
  let m := p ^ j
  have hm : 0 < m := pow_pos (by dsimp [p]; omega) _
  have hlt := no_carry hp hn j
  change 2 * (n % p ^ (j + 1)) < p ^ (j + 1) at hlt
  rw [_root_.pow_succ', split_remainder (by dsimp [p]; omega) hm] at hlt
  by_contra! hf
  have hbig : p ≤ 2 * (n / m % p) := by dsimp [p, m] at *; omega
  have h := Nat.mul_le_mul_right m hbig
  rw [mul_assoc] at h
  change 2 * (n % m + (n / m % p) * m) < p * m at hlt
  omega

private theorem card_one_prime (M T p r : ℕ) (hM : 0 < M) (hp : p.Prime)
    (hodd : 2 < p) (hcop : p.Coprime M) (hperiod : p ^ r ≤ T) :
    3 ^ r * ((range T).filter (fun t => ¬ p ∣ (endpoint M t).centralBinom)).card ≤
      2 * 2 ^ r * T := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have he : p = 2 * h + 1 := by omega
  subst p
  let p := 2 * h + 1
  let m := p ^ r
  let F := (range T).filter (fun t => ¬ p ∣ (endpoint M t).centralBinom)
  let encode (t : ℕ) : ℕ × (Fin r → Fin (h + 1)) :=
    (t / m, fun j => ⟨(endpoint M t / p ^ j.val % p) % (h + 1), mod_lt _ (by omega)⟩)
  have hm : 0 < m := pow_pos (by dsimp [p]; omega) _
  let target := (range (T / m + 1)) ×ˢ (univ : Finset (Fin r → Fin (h + 1)))
  have hCard : F.card ≤ (T / m + 1) * (h + 1) ^ r := by
    suffices hf : F.card ≤ target.card by simpa [target] using hf
    apply card_le_card_of_injOn encode
    · intro t ht
      have htT := mem_range.mp (mem_filter.mp ht).1
      apply mem_product.mpr
      refine ⟨mem_range.mpr ?_, mem_univ _⟩
      change t / m < T / m + 1
      exact Nat.lt_succ_of_le (Nat.div_le_div_right htT.le)
    · intro t ht u hu hcode
      have hdiv : t / m = u / m := congrArg Prod.fst hcode
      have htd := (mem_filter.mp ht).2
      have hud := (mem_filter.mp hu).2
      have hPrefix (j : ℕ) (hj : j ≤ r) : endpoint M t % p ^ j = endpoint M u % p ^ j := by
        induction j with
        | zero => simp [Nat.mod_one]
        | succ j ih =>
            have hd := congrArg (fun e : ℕ × (Fin r → Fin (h + 1)) => (e.2 ⟨j, by omega⟩).val) hcode
            change (endpoint M t / p ^ j % p) % (h + 1) =
              (endpoint M u / p ^ j % p) % (h + 1) at hd
            rw [mod_eq_of_lt (digit_bound h _ j htd hp), mod_eq_of_lt (digit_bound h _ j hud hp)] at hd
            rw [_root_.pow_succ', split_remainder (by dsimp [p]; omega) (pow_pos (by dsimp [p]; omega) j),
              split_remainder (by dsimp [p]; omega) (pow_pos (by dsimp [p]; omega) j), ih (by omega), hd]
      have hres : endpoint M t ≡ endpoint M u [MOD m] := hPrefix r le_rfl
      have hplus (v : ℕ) : endpoint M v + 1 = M * (v + 1) := by
        unfold endpoint
        exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)))
      have heq := hres.add_right 1
      rw [hplus t, hplus u] at heq
      have hmod := Nat.ModEq.add_right_cancel' 1 (heq.cancel_left_of_coprime (hcop.pow_left r))
      have ht' := mod_add_div t m
      have hu' := mod_add_div u m
      change t % m = u % m at hmod
      rw [hmod, hdiv] at ht'
      exact ht'.symm.trans hu'
  have hRate : 3 ^ r * (h + 1) ^ r ≤ 2 ^ r * m := by
    rw [← mul_pow, show m = p ^ r from rfl, ← mul_pow]
    exact Nat.pow_le_pow_left (by dsimp [p]; omega) _
  have hBlk : (T / m + 1) * m ≤ 2 * T := by
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self T m
    change m ≤ T at hperiod
    omega
  change 3 ^ r * F.card ≤ _
  calc
    _ ≤ 3 ^ r * ((T / m + 1) * (h + 1) ^ r) := Nat.mul_le_mul_left _ hCard
    _ = (T / m + 1) * (3 ^ r * (h + 1) ^ r) := by ring
    _ ≤ (T / m + 1) * (2 ^ r * m) := Nat.mul_le_mul_left _ hRate
    _ = 2 ^ r * ((T / m + 1) * m) := by ring
    _ ≤ 2 ^ r * (2 * T) := Nat.mul_le_mul_left _ hBlk
    _ = _ := by ring

/-- Uniform exceptional-set estimate for the intermediate primes. -/
def H1 : Prop := ∀ k M B Q T r : ℕ, 0 < M → 2 ≤ B → Q ^ r ≤ T →
  (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
  (intermediateFailures k M B Q T).card ≤ loss Q r T

/-- Radical carry compatibility beyond an unbounded cutoff. The density margin
pays for the intermediate primes and tends to zero relative to the window size. -/
def H2 : Prop := ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
  (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∀ s₀ : ℕ,
  ∃ s T : ℕ, s₀ ≤ s ∧ B ≤ 2 ^ s ∧ (2 ^ s) ^ (4 * s + 1) ≤ T ∧
  ∃ G : Finset ℕ, G ⊆ range T ∧
    (k + 1) * (T / B + Nat.sqrt (M * T) + 1) + loss (2 ^ s) (4 * s + 1) T < G.card ∧
    ∀ t ∈ G, ∀ p : ℕ, p.Prime → 2 ^ s < p →
      p ∣ (endpoint M t).descFactorial (k + 1) → p ∣ (endpoint M t).centralBinom

theorem intermediate_bound : H1 := by
  intro k M B Q T r hM hB hT hSmooth
  let P := (Ioc B Q).filter Nat.Prime
  let F (p : ℕ) := (range T).filter fun t => ¬ p ∣ (endpoint M t).centralBinom
  have hSub : intermediateFailures k M B Q T ⊆ P.biUnion F := by
    intro t ht
    obtain ⟨htT, p, hpRange, hp, _, hbad⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpRange, hp⟩, mem_filter.mpr ⟨htT, hbad⟩⟩
  have hEach (p : ℕ) (hp : p ∈ P) : 3 ^ r * (F p).card ≤ 2 * 2 ^ r * T := by
    obtain ⟨hRange, hPrime⟩ := mem_filter.mp hp
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hRange
    exact card_one_prime M T p r hM hPrime (by omega)
      ((hPrime.coprime_iff_not_dvd).mpr (fun hd => (not_le_of_gt hl) (hSmooth p hPrime hd)))
      ((Nat.pow_le_pow_left hr _).trans hT)
  have hSize : P.card ≤ Q := by
    have h := card_le_card (filter_subset Nat.Prime (Ioc B Q))
    rw [Nat.card_Ioc] at h
    exact h.trans (Nat.sub_le _ _)
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  rw [Nat.mul_comm (intermediateFailures k M B Q T).card]
  calc
    _ ≤ 3 ^ r * (P.biUnion F).card := Nat.mul_le_mul_left _ (card_le_card hSub)
    _ ≤ 3 ^ r * ∑ p ∈ P, (F p).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ p ∈ P, (3 ^ r * (F p).card) := Finset.mul_sum _ _ _
    _ ≤ ∑ _p ∈ P, (2 * 2 ^ r * T) := sum_le_sum hEach
    _ = P.card * (2 * 2 ^ r * T) := by simp
    _ ≤ Q * (2 * 2 ^ r * T) := Nat.mul_le_mul_right _ hSize
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2.H2 := by
  intro small large k
  obtain ⟨B, hB, hk, hLarge⟩ := large k
  refine ⟨B, hB, hk, fun M hM hSmooth => ?_⟩
  obtain ⟨s, T, _, hQ, hT, G, hGT, hCount, hGood⟩ := hLarge M hM hSmooth 0
  let bad := intermediateFailures k M B (2 ^ s) T
  have hBad := small k M B (2 ^ s) T (4 * s + 1) (by omega) hB hT hSmooth
  refine ⟨T, G \ bad, Finset.sdiff_subset.trans hGT, ?_, ?_⟩
  · have hDelete := card_sdiff_add_card G bad
    have hG := card_le_card (subset_union_left (s₁ := G) (s₂ := bad))
    change bad.card ≤ _ at hBad
    omega
  · intro t ht p hp hlarge
    change p ∣ (endpoint M t).descFactorial (k + 1) → p ∣ (endpoint M t).centralBinom
    intro hd
    obtain ⟨htG, htBad⟩ := mem_sdiff.mp ht
    by_cases hbig : 2 ^ s < p
    · exact hGood t htG p hp hbig hd
    · by_contra badPrime
      exact htBad (mem_filter.mpr ⟨hGT htG, p, mem_Ioc.mpr ⟨hlarge, by omega⟩, hp, hd, badPrime⟩)

end OMA.R_Erdos396_erdos_396_R2_H2_R5
