import OMAStatements.S_oeis_a257313
import Mathlib

-- Reduction oeis-a257313.R1 of A257313
-- Credit: @hiromarukai-maker

/-!
* `H1`: every term is prime + 8, no term repeats, and the greedy rule holds.
* `H2`: some odd prime divides infinitely many terms.
If `q` divides infinitely many terms, every unused `p + 8` divisible by `q` is eventually forced (terms are distinct).
By Dirichlet there are infinitely many `p + 8` divisible by `q * r`, so every odd prime `r` also divides infinitely
many terms, hence every `p + 8` with `p` odd occurs; 10 is the first term.
-/

namespace OMA.R_oeis_a257313_R1

open OMA.S_oeis_a257313

def H1 : Prop :=
  (∀ n ≥ 1, ∃ p : ℕ, p.Prime ∧ a n = p + 8) ∧ Set.InjOn a (Set.Ici 1) ∧
  ∀ n ≥ 2, ∀ p : ℕ, p.Prime → 1 < Nat.gcd (p + 8) (a n) → (∀ k ≥ 1, a k ≠ p + 8) → a (n + 1) ≤ p + 8

def H2 : Prop := ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ ∀ N, ∃ n ≥ N, q ∣ a n

lemma used (h1 : H1) {q : ℕ} (hq : q.Prime) (hi : ∀ N, ∃ n ≥ N, q ∣ a n) {p : ℕ} (hp : p.Prime)
    (hd : q ∣ p + 8) : ∃ k ≥ 1, a k = p + 8 := by
  by_contra hc
  push Not at hc
  obtain ⟨-, hinj, hmin⟩ := h1
  have hfin : {n | n ∈ Set.Ici 1 ∧ a n ≤ p + 8}.Finite := by
    apply Set.Finite.of_finite_image (f := a)
    · exact (Set.finite_Iic (p + 8)).subset (by rintro _ ⟨n, hn, rfl⟩; exact hn.2)
    · exact hinj.mono (fun n hn => hn.1)
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨n, hn, hqn⟩ := hi (B + 2)
  have hg : 1 < Nat.gcd (p + 8) (a n) :=
    lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hd hqn))
  have := hmin n (by omega) p hp hg hc
  have h3 : n + 1 ≤ B := hB ⟨by simp, this⟩
  omega

lemma spread (h1 : H1) {q r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hr : r.Prime) (hr2 : r ≠ 2)
    (hi : ∀ N, ∃ n ≥ N, q ∣ a n) : ∀ N, ∃ n ≥ N, r ∣ a n := by
  intro N
  have : NeZero (q * r) := ⟨Nat.mul_ne_zero hq.ne_zero hr.ne_zero⟩
  have c8 : ∀ s : ℕ, s.Prime → s ≠ 2 → Nat.Coprime 8 s := fun s hs h2 => by
    have : Nat.Coprime 2 s := (Nat.coprime_primes Nat.prime_two hs).2 (Ne.symm h2)
    exact Nat.Coprime.pow_left 3 this
  have hu : IsUnit (-8 : ZMod (q * r)) := by
    have := (ZMod.isUnit_iff_coprime 8 (q * r)).2 (Nat.Coprime.mul_right (c8 q hq hq2) (c8 r hr hr2))
    exact (by exact_mod_cast this : IsUnit (8 : ZMod (q * r))).neg
  have hT := Nat.infinite_setOfPred_prime_and_eq_mod hu
  have hk : ∀ p ∈ {p : ℕ | p.Prime ∧ (p : ZMod (q * r)) = -8}, ∃ k ≥ 1, a k = p + 8 ∧ r ∣ a k := by
    rintro p ⟨hp, he⟩
    have hd : q * r ∣ p + 8 := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [he]; ring
    obtain ⟨k, hk, hak⟩ := used h1 hq hi hp (dvd_trans (dvd_mul_right q r) hd)
    exact ⟨k, hk, hak, hak ▸ dvd_trans (dvd_mul_left r q) hd⟩
  by_contra hc
  push Not at hc
  apply hT
  refine Set.Finite.subset (((Set.finite_lt_nat N).image (fun k => a k - 8))) ?_
  intro p hp
  obtain ⟨k, -, hak, hrk⟩ := hk p hp
  refine ⟨k, ?_, by simp [hak]⟩
  by_contra hlt
  exact hc k (by simpa using hlt) hrk

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257313.main := by
  intro h1 ⟨q, hq, hq2, hi⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨p, hp, e⟩ := h1.1 n hn
    simpa [e] using hp
  · intro m hm n hn h
    obtain ⟨p, -, e⟩ := h1.1 m hm
    obtain ⟨p', -, e'⟩ := h1.1 n hn
    apply h1.2.1 hm hn
    simp only [e, e'] at h ⊢
    omega
  · intro p hp
    have hp' : p.Prime := hp
    rcases eq_or_ne p 2 with rfl | h2
    · exact ⟨1, by simp, by simp [a, L]⟩
    · have hodd : Odd (p + 8) := (hp'.odd_of_ne_two h2).add_even (by decide)
      have hs : (p + 8).minFac.Prime := Nat.minFac_prime (by omega)
      have hs2 : (p + 8).minFac ≠ 2 := by
        intro h
        have := Nat.minFac_dvd (p + 8)
        rw [h] at this
        exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 this)
      obtain ⟨k, hk, e⟩ := used h1 hs (spread h1 hq hq2 hs hs2 hi) hp' (Nat.minFac_dvd _)
      exact ⟨k, hk, by simp [e]⟩

end OMA.R_oeis_a257313_R1
