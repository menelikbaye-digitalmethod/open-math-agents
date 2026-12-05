import OMAStatements.S_oeis_a218483
import Mathlib

/-!
# A218483: the four conjectures about Fermat pseudoprimes to base 2

Let `N` be a Fermat pseudoprime to base 2. Then `N` is odd, because `N ∣ 2^(N-1) - 1` and that
number is odd.
1. If `N ≡ 15 (mod 40)`, then `5 ∣ N` and `N - 1 ≡ 2 (mod 4)`, so `2^(N-1) ≡ 4 (mod 5)`. This
   contradicts `5 ∣ 2^(N-1) - 1`.
2. and 4. For an odd prime `p ∣ N`, `N = 8pn + p²` is solvable iff `N ≡ 1 (mod 8)`
   (`writable_iff`). One direction uses `p² ≡ 1 (mod 8)`. For the other, write `N = pm`; then
   `m ≡ p²m = p·N ≡ p (mod 8)`. The criterion does not depend on `p`, which gives both statements.
3. If `N = p₁p₂ = 8p₁n + p₁²`, then `p₂ = 8n + p₁`, so `8p₂(-n) + p₂² = p₂(p₂ - 8n) = p₂p₁`.
-/

namespace OMA.P218483

open OMA.S_oeis_a218483

lemma odd_of_psp {N : ℕ} (h : Nat.FermatPsp N 2) : N % 2 = 1 := by
  obtain ⟨hd, -, h1⟩ := h
  by_contra he
  have h2 : 2 ∣ N := by omega
  have hdvd : 2 ∣ 2 ^ (N - 1) - 1 := h2.trans hd
  have hpos : 2 ∣ 2 ^ (N - 1) := dvd_pow_self 2 (by omega)
  have : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
  omega

lemma sq_mod_eight {p : ℕ} (hp : p % 2 = 1) : p ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases this with h | h | h | h <;> rw [h]

lemma writable_iff {N p : ℕ} (hp : p.Prime) (hp2 : p % 2 = 1) (hpN : p ∣ N) :
    Writable N p ↔ N % 8 = 1 := by
  have hsq := sq_mod_eight hp2
  constructor
  · rintro ⟨n, hn⟩
    have hsqz : ((p : ℤ) ^ 2) % 8 = 1 := by exact_mod_cast hsq
    have : (N : ℤ) % 8 = 1 := by
      rw [hn, show 8 * (p : ℤ) * n + (p : ℤ) ^ 2 = (p : ℤ) ^ 2 + 8 * (p * n) by ring]
      omega
    omega
  · intro hN
    obtain ⟨m, rfl⟩ := hpN
    have h1 : p * m ≡ 1 [MOD 8] := hN
    have h2 : p * p ≡ 1 [MOD 8] := by
      show p * p % 8 = 1 % 8
      rw [← sq]; exact hsq
    have hm : m ≡ p [MOD 8] := by
      calc m = m * 1 := (mul_one m).symm
        _ ≡ m * (p * p) [MOD 8] := (h2.symm.mul_left m)
        _ = p * (p * m) := by ring
        _ ≡ p * 1 [MOD 8] := h1.mul_left p
        _ = p := mul_one p
    obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd).1 hm
    push_cast at hc
    refine ⟨-c, ?_⟩
    push_cast
    have : (m : ℤ) = p - 8 * c := by linarith
    rw [this]
    ring

theorem main' :
    (∀ N : ℕ, Nat.FermatPsp N 2 → N % 40 ≠ 15) ∧
    (∀ N : ℕ, Nat.FermatPsp N 2 → ∀ p : ℕ, p.Prime → p ∣ N → Writable N p →
      ∀ q : ℕ, q.Prime → q ∣ N → Writable N q) ∧
    (∀ N : ℕ, Nat.FermatPsp N 2 → ∀ p1 p2 : ℕ, p1.Prime → p2.Prime → N = p1 * p2 →
      ∀ n : ℕ, N = 8 * p1 * n + p1 ^ 2 →
        (N : ℤ) = 8 * p2 * (-(n : ℤ)) + (p2 : ℤ) ^ 2) ∧
    (∀ N : ℕ, Nat.FermatPsp N 2 → ∀ p : ℕ, p.Prime → p ∣ N → ¬ Writable N p →
      ∀ q : ℕ, q.Prime → q ∣ N → ¬ Writable N q) := by
  -- prime factors of an odd number are odd
  have hodd : ∀ N p : ℕ, N % 2 = 1 → p ∣ N → p % 2 = 1 := by
    intro N p hN hp
    by_contra h
    have : 2 ∣ p := by omega
    have := this.trans hp
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N hN h15
    have hd := hN.1
    have h5 : 5 ∣ N := by omega
    have hd5 : 5 ∣ 2 ^ (N - 1) - 1 := h5.trans hd
    have hexp : N - 1 = 4 * ((N - 1) / 4) + 2 := by omega
    have hmod : 2 ^ (N - 1) % 5 = 4 := by
      rw [hexp, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
    omega
  · intro N hN p hp hpN hw q hq hqN
    have hN2 := odd_of_psp hN
    rw [writable_iff hq (hodd N q hN2 hqN) hqN]
    exact (writable_iff hp (hodd N p hN2 hpN) hpN).1 hw
  · intro N _ p1 p2 hp1 _ hN n hn
    have hp2 : p2 = 8 * n + p1 := by
      apply Nat.eq_of_mul_eq_mul_left hp1.pos
      rw [← hN, hn]; ring
    rw [hN, hp2]
    push_cast
    ring
  · intro N hN p hp hpN hw q hq hqN hwq
    have hN2 := odd_of_psp hN
    apply hw
    rw [writable_iff hp (hodd N p hN2 hpN) hpN]
    exact (writable_iff hq (hodd N q hN2 hqN) hqN).1 hwq

end OMA.P218483

theorem OMA.solution : type_of% @OMA.S_oeis_a218483.main := OMA.P218483.main'
