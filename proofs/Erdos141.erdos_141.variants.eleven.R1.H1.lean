import OMAReductions.R_Erdos141_erdos_141_variants_eleven_R1
import Mathlib

/-!
Equally spaced primes p + i * D with no primes strictly between consecutive terms are the
consecutive primes nth (count p + i): the prime count increases by exactly one at each term.
So the set of terms is both an arithmetic progression and a run of consecutive primes.
-/

namespace Erdos141Bridge

theorem count_next (q r : ℕ) (hq : q.Prime) (hqr : q < r)
    (hno : ∀ m, q < m → m < r → ¬ m.Prime) :
    Nat.count Nat.Prime r = Nat.count Nat.Prime q + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, r = q + 1 + t := ⟨r - q - 1, by omega⟩
  induction t with
  | zero => rw [add_zero, Nat.count_succ, if_pos hq]
  | succ t ih =>
    rw [← add_assoc, Nat.count_succ, if_neg (hno _ (by omega) (by omega)), add_zero]
    exact ih (by omega) (fun m h1 h2 => hno m h1 (by omega))

theorem nth_eq (p D K : ℕ) (hD : 0 < D) (hp : ∀ i < K, (p + i * D).Prime)
    (hgap : ∀ i < K - 1, ∀ r, p + i * D < r → r < p + (i + 1) * D → ¬ r.Prime) :
    ∀ i < K, Nat.nth Nat.Prime (Nat.count Nat.Prime p + i) = p + i * D := by
  intro i
  induction i with
  | zero =>
    intro h0
    have h := hp 0 h0
    simp only [zero_mul, add_zero] at h ⊢
    exact Nat.nth_count h
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have hq := hp i (by omega)
    have hr := hp (i + 1) hi
    have hc : Nat.count Nat.Prime (p + i * D) = Nat.count Nat.Prime p + i := by
      rw [← h1, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    have hlt : p + i * D < p + (i + 1) * D := by nlinarith
    have hn := count_next _ _ hq hlt (hgap i (by omega))
    rw [hc] at hn
    rw [← add_assoc, ← hn, Nat.nth_count hr]

theorem isProg (p D K : ℕ) (hD : 0 < D) (hp : ∀ i < K, (p + i * D).Prime)
    (hgap : ∀ i < K - 1, ∀ r, p + i * D < r → r < p + (i + 1) * D → ¬ r.Prime) :
    Erdos141.Set.IsAPAndPrimeProgressionOfLength ((fun i : ℕ => p + i * D) '' Set.Iio K) K := by
  have hinj : Function.Injective (fun i : ℕ => p + i * D) := by
    intro i j hij
    simp only at hij
    have hmul : i * D = j * D := by omega
    exact Nat.eq_of_mul_eq_mul_right hD hmul
  have hcard : ENat.card ((fun i : ℕ => p + i * D) '' Set.Iio K) = (K : ℕ∞) := by
    show Set.encard ((fun i : ℕ => p + i * D) '' Set.Iio K) = (K : ℕ∞)
    rw [hinj.encard_image, ← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_range]
  refine ⟨⟨p, D, hcard, ?_⟩, ⟨Nat.count Nat.Prime p, hcard, ?_⟩⟩
  · ext x
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_ofPred_eq, smul_eq_mul, Nat.cast_lt,
      exists_prop]
  · ext x
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_ofPred_eq, Nat.cast_lt, exists_prop]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, nth_eq p D K hD hp hgap i hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, (nth_eq p D K hD hp hgap i hi).symm⟩

theorem infinite (K : ℕ) (hK : 0 < K)
    (h : ∀ N : ℕ, ∃ p D : ℕ, N ≤ p ∧ 0 < D ∧ (∀ i < K, (p + i * D).Prime) ∧
      ∀ i < K - 1, ∀ r, p + i * D < r → r < p + (i + 1) * D → ¬ r.Prime) :
    (Erdos141.consecutivePrimeArithmeticProgressions K).Infinite := by
  apply Set.Infinite.of_image sInf
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, D, hNp, hD, hp, hgap⟩ := h (N + 1)
  refine ⟨p, ⟨_, isProg p D K hD hp hgap, ?_⟩, by omega⟩
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨0, hK, by simp⟩
  · rintro x ⟨i, -, rfl⟩
    exact Nat.le_add_right _ _

end Erdos141Bridge

theorem OMA.solution : OMA.R_Erdos141_erdos_141_variants_eleven_R1.H1 := by
  rintro ⟨p, k, -, hk, hpr, hgap⟩
  exact ⟨_, Erdos141Bridge.isProg p (2310 * k) 11 (by omega) hpr
    (fun i hi => hgap i (by omega))⟩
