import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

-- Credit: @gdinsdale

/-!
A failed carry at a prime p for the cofactor q produces an exceptional integer
p²q for the repeated-prime valuation estimate in PR #91016. Multiplication by p²
only shifts the base-p digits. At scale T this detects all failures for
p < (log₂(T+2))^a for every fixed a at an eventual cost ≤ T/D. The remaining problem
only concerns primes beyond the chosen growing cutoff.

For related estimates on the progression and its middle prime range see
@PianothShaveck's notes #366061, #379246 and #379893.
The transfer below also covers offsets of valuation one.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R3
open Finset

/-- The exceptional indices for the growing initial segment of primes have density zero,
simultaneously across the entire shifted window. -/
def H1 : Prop :=
  ∀ k M D a : ℕ, k + 1 < M → 0 < D → ∃ J : ℕ, ∀ T ≥ J, ∃ U : Finset ℕ,
    U.card ≤ T / D ∧
    ∀ t < T, t ∉ U → ∀ p : ℕ, p.Prime → p < (Nat.log 2 (T + 2)) ^ a →
      ∀ i ≤ k, (M * (t + 1) - 1) % p = i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j)

/-- Positive surplus for the tail primes along arbitrarily long prefixes.
The exponent and the surplus denominator may depend on the progression. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ 2 * k ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ a D : ℕ, 1 ≤ a ∧ 0 < D ∧ ∀ L : ℕ, ∃ T ≥ L, ∃ G : Finset ℕ, G ⊆ range T ∧
      T / D + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → (Nat.log 2 (T + 2)) ^ a ≤ p →
        ∀ i ≤ k, (M * (t + 1) - 1) % p = i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j)

theorem shift_no_carry {p q : ℕ} (hp : p.Prime)
    (h : ∀ j : ℕ, 1 ≤ j → 2 * (q % p ^ j) < p ^ j) :
    ∀ j : ℕ, 1 ≤ j → 2 * ((p * q) % p ^ j) < p ^ j := by
  intro j hj
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [pow_succ', Nat.mul_mod_mul_left, ← Nat.mul_assoc, mul_comm 2 p, Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ hp.pos
  by_cases ha : a = 0
  · simp [ha, Nat.mod_one]
  · exact h a (by omega)

theorem lifted_exception {p q : ℕ} (hp : p.Prime) (hq : 0 < q)
    (h : ¬ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j)) :
    let x := p * (p * q)
    2 ≤ x.factorization p ∧ x.centralBinom.factorization p < x.factorization p := by
  dsimp only
  have hpow : p ^ 2 ∣ p * (p * q) := ⟨q, by ring⟩
  have htwo := (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hp.ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne'))).mp hpow
  refine ⟨htwo, ?_⟩
  have hnone : ∀ j : ℕ, 1 ≤ j → 2 * (q % p ^ j) < p ^ j :=
    fun j hj => Nat.lt_of_not_ge (fun hh => h ⟨j, hj, hh⟩)
  have hshift := shift_no_carry hp (shift_no_carry hp hnone)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  have he : ((Ico 1 (Nat.log p (p * (p * q) + p * (p * q)) + 1)).filter
      (fun j => p ^ j ≤ p * (p * q) % p ^ j + p * (p * q) % p ^ j)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro j hj
    have := hshift j (mem_Ico.mp hj).1
    omega
  rw [he, card_empty]
  omega

/-- Transfer the repeated-prime exceptional-set estimate of @RGerhardt-Pressmind
(PR #91016, using the split proposed by @Pixelstorm44) to cofactor failures along
any fixed progression. Even offsets divisible by the prime only once are covered. -/
theorem small_primes_of_repeated (hrep :
    ∀ e A : ℕ, ∃ B : ℕ, ∀ Y ≥ B, ∃ b : Finset ℕ,
    (A * (Nat.log 2 (Y + 2)) ^ e) * b.card ≤ Y ∧
    ∀ m < Y, ∀ p : ℕ, p.Prime → 2 ≤ m.factorization p →
      m.centralBinom.factorization p < m.factorization p → m ∈ b) : H1 := by
  classical
  intro k M D a hM hD
  have hMp : 0 < M := by omega
  obtain ⟨J, hJ⟩ := hrep (a * 2) (D * (k + 1) * M)
  refine ⟨J + 1, ?_⟩
  intro T hT
  let K := (Nat.log 2 (T + 2)) ^ a
  have hK : 1 ≤ K := by
    exact Nat.one_le_pow a _ (Nat.le_log_of_pow_le (by decide) (by omega))
  let Y := K * M * T
  have hKM : 1 ≤ K * M := Nat.mul_pos (by omega) hMp
  have hTY : T ≤ Y := Nat.le_mul_of_pos_left T hKM
  obtain ⟨b, hb, hbad⟩ := hJ Y (by omega)
  let decode (w : (ℕ × ℕ) × ℕ) := ((w.2 / w.1.1 + w.1.2 + 1) / M) - 1
  let U := ((range K ×ˢ range (k + 1)) ×ˢ b).image decode
  have hUcard : U.card ≤ T / D := by
    have hlog : K ≤ (Nat.log 2 (Y + 2)) ^ a := Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) a
    rw [pow_mul] at hb
    have hcard : U.card ≤ (K * (k + 1)) * b.card := by
      exact (card_image_le).trans (by simp)
    have hbound : (D * (k + 1) * M * K ^ 2) * b.card ≤ K * M * T := by
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog 2))).trans hb
    have hc : (K * M) * (D * ((K * (k + 1)) * b.card)) ≤ (K * M) * T := by
      calc
        _ = (D * (k + 1) * M * K ^ 2) * b.card := by ring
        _ ≤ _ := hbound
    have hcancel := Nat.le_of_mul_le_mul_left hc hKM
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ hcard).trans hcancel)
  refine ⟨U, hUcard, ?_⟩
  intro t ht hUn p hp hpK i hi hmod
  by_contra hn
  let n := M * (t + 1) - 1
  have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hin : i < n := by dsimp [n]; omega
  have hnmod : n % p = i := hmod
  have hdecomp : p * ((n - i) / p) = n - i := by
    have hdiv := Nat.mod_add_div n p
    rw [hnmod] at hdiv
    have hni : n - i = p * (n / p) := by omega
    rw [hni, Nat.mul_div_cancel_left _ hp.pos]
  have hq : 0 < (n - i) / p := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hdecomp
    omega
  obtain ⟨hval, hlow⟩ := lifted_exception hp hq hn
  rw [hdecomp] at hval hlow
  have hMT : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left _ (by omega)
  have hnT : n - i ≤ M * T := by dsimp [n]; omega
  have hMTpos : 0 < M * T := Nat.mul_pos hMp (by omega)
  have hxY : p * (n - i) < Y := by
    calc
      _ ≤ p * (M * T) := Nat.mul_le_mul_left _ hnT
      _ < K * (M * T) := Nat.mul_lt_mul_of_pos_right (show p < K from hpK) hMTpos
      _ = Y := by dsimp [Y]; ring
  have hmem := hbad _ hxY p hp hval hlow
  apply hUn
  apply mem_image.mpr
  refine ⟨((p, i), p * (n - i)), mem_product.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (show p < K from hpK), mem_range.mpr (show i < k + 1 by omega)⟩, hmem⟩, ?_⟩
  change ((p * (n - i) / p + i + 1) / M) - 1 = t
  rw [Nat.mul_div_cancel_left _ hp.pos, Nat.sub_add_cancel (by omega : i ≤ n)]
  have hnp : n + 1 = M * (t + 1) := by dsimp [n]; omega
  rw [hnp, Nat.mul_div_cancel_left _ hMp]
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3.H2 := by
  classical
  intro h1 h2 k
  obtain ⟨B, hB, hk, htail⟩ := h2 k
  refine ⟨B, hB, by omega, ?_⟩
  intro M hM hs
  obtain ⟨a, D, _, hD, hlarge⟩ := htail M hM hs
  obtain ⟨J, hJ⟩ := h1 k M D a hM hD
  obtain ⟨T, hT, G, hGT, hGcard, hG⟩ := hlarge J
  obtain ⟨U, hUcard, hsmall⟩ := hJ T hT
  refine ⟨T, (range T) \ (G \ U), sdiff_subset, ?_, ?_⟩
  · have hdiff : (G \ U).card + U.card ≥ G.card := card_le_card_sdiff_add_card
    have hcut := card_sdiff_of_subset (show G \ U ⊆ range T from sdiff_subset.trans hGT)
    rw [hcut, card_range]
    have hh := card_le_card (show G \ U ⊆ range T from sdiff_subset.trans hGT)
    rw [card_range] at hh
    omega
  · intro t ht htE p hp hBp
    have htG : t ∈ G \ U := by
      by_contra hn
      exact htE (mem_sdiff.mpr ⟨mem_range.mpr ht, hn⟩)
    obtain ⟨hGmem, hUn⟩ := mem_sdiff.mp htG
    refine ⟨fun hsmall => by omega, fun _ i hi hmod => ?_⟩
    by_cases hKp : (Nat.log 2 (T + 2)) ^ a ≤ p
    · exact hG t hGmem p hp hBp hKp i hi hmod
    · exact hsmall t ht hUn p hp (by omega) i hi hmod

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R3
