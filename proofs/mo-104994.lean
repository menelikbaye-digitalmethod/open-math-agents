import OMAStatements.S_mo_104994
import Mathlib

open Ideal OMA.S_mo_104994

private lemma rp {R : Type} [CommRing R] {I : Ideal R} (hI : I ≠ ⊤) (h : DetectsSquare I) :
    I.radical.IsPrime :=
  isPrime_iff.2 ⟨fun ht => hI (radical_eq_top.1 ht), fun {a b} ⟨k, hk⟩ =>
    (h (a ^ (k + k)) (b ^ (k + k)) (by
      rw [sq, show a ^ (k + k) * b ^ (k + k) = (a * b) ^ k * (a * b) ^ k by ring]
      exact mul_mem_mul hk hk)).imp (⟨_, ·⟩) (⟨_, ·⟩)⟩

theorem OMA.solution : type_of% @OMA.S_mo_104994.main := by
  refine ⟨fun R _ I => rp, fun R _ _ I h0 ht => ⟨fun h => ?_, ?_⟩⟩
  · let P := I.radical
    have hP : P.IsPrime := rp ht h
    have : P.IsMaximal := hP.isMaximal fun hp => h0 (bot_unique (hp ▸ le_radical))
    obtain ⟨Q, hj, hs⟩ := eq_prime_pow_mul_coprime h0 P
    have hQ : Q = ⊤ := radical_eq_top.1 (top_unique (hj ▸ sup_le (radical_mono (hs ▸ mul_le_right)) le_radical))
    rw [hQ, mul_top] at hs
    exact ⟨P, _, hP, Nat.pos_of_ne_zero fun hn => ht (by simpa [hn] using hs), hs⟩
  · rintro ⟨P, n, hP, hn, rfl⟩ a b hab
    have hP0 : P ≠ ⊥ := by rintro rfl; exact h0 (by simp [hn.ne'])
    have hm := pow_dvd_iff_le_emultiplicity.1 (dvd_iff_le.2 (by
      simpa [span_singleton_mul_span_singleton, span_singleton_le_iff_mem, pow_add, ← sq] using hab) :
      P ^ (n + n) ∣ span {a} * span {b})
    rw [emultiplicity_mul (prime_of_isPrime hP0 hP)] at hm
    by_contra! hc
    have lt1 : emultiplicity P (span {a}) < n := lt_of_not_ge fun g =>
      hc.1 (span_singleton_le_iff_mem _ |>.1 (dvd_iff_le.1 (pow_dvd_iff_le_emultiplicity.2 g)))
    have lt2 : emultiplicity P (span {b}) < n := lt_of_not_ge fun g =>
      hc.2 (span_singleton_le_iff_mem _ |>.1 (dvd_iff_le.1 (pow_dvd_iff_le_emultiplicity.2 g)))
    exact hm.not_gt (by simpa using ENat.add_lt_add lt1 lt2)
