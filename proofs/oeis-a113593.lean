import OMAStatements.S_oeis_a113593

namespace OMA.S_oeis_a113593

def smallDiff (n : ℕ) : ℕ := [0, 0, 1, 2, 6, 6, 30, 150].getD n 0

def start (n : ℕ) : ℕ := [0, 2, 2, 3, 5, 5, 7, 7].getD n 0

def profile (n : ℕ) : ℕ := if n < 8 then smallDiff n else primorial n

set_option maxHeartbeats 6000000 in
theorem short_min (n : Fin 8) (hn : 0 < n.val) : IsLeast (differences n.val) (smallDiff n.val) := by
  have witnesses : ∀ t : Fin 8, 0 < t.val →
      (1 < t.val → 0 < smallDiff t.val) ∧
      ∀ j : Fin t.val, (start t.val + j.val * smallDiff t.val).Prime := by decide +kernel
  refine ⟨⟨(witnesses n hn).1, start n.val, (witnesses n hn).2⟩, ?_⟩
  rintro d ⟨hd, a, ha⟩
  by_contra! hlt
  let e : Fin (smallDiff n.val) := ⟨d, hlt⟩
  by_cases hsmall : a < 8
  · have check : ∀ t : Fin 8, ∀ f : Fin (smallDiff t.val), (1 < t.val → 0 < f.val) →
        ∀ b : Fin 8, ¬ ∀ j : Fin t.val, (b.val + j.val * f.val).Prime := by decide +kernel
    exact check n e hd ⟨a, hsmall⟩ ha
  · have sieve : ∀ t : Fin 8, ∀ f : Fin (smallDiff t.val), (1 < t.val → 0 < f.val) →
        ¬ ∀ q : Fin 8, q.val.Prime → q.val ≤ t.val → q.val ∣ f.val := by decide +kernel
    apply sieve n e hd
    intro q hprime hqn
    change q.val ∣ d
    by_contra hnd
    have hit : ∀ p : Fin 8, p.val.Prime → ∀ u v : Fin p.val, v.val ≠ 0 →
        ∃ j : Fin p.val, (u.val + j.val * v.val) % p.val = 0 := by decide +kernel
    obtain ⟨j, hj⟩ := hit q hprime ⟨a % q.val, Nat.mod_lt _ hprime.pos⟩
      ⟨d % q.val, Nat.mod_lt _ hprime.pos⟩ (fun hz => hnd (Nat.dvd_of_mod_eq_zero hz))
    have modEq := (Nat.mod_modEq a q.val).add ((Nat.mod_modEq d q.val).mul_left j.val)
    have hdvd : q.val ∣ a + j.val * d := Nat.dvd_of_mod_eq_zero (Eq.trans (Eq.symm modEq) hj)
    have hp := ha ⟨j.val, lt_of_lt_of_le j.isLt hqn⟩
    have eq := (Nat.dvd_prime_two_le hp hprime.two_le).mp hdvd
    change q.val = a + j.val * d at eq
    omega

end OMA.S_oeis_a113593

open OMA.S_oeis_a113593

theorem OMA.solution : type_of% @OMA.S_oeis_a113593.main := by
  intro hw d
  have allmin (n : ℕ) (hn : 0 < n) : IsLeast (differences n) (profile n) := by
    by_cases h : n < 8
    · simpa [profile, h] using short_min ⟨n, h⟩ hn
    · simpa [profile, h] using hw n (by omega)
  constructor
  · rintro ⟨n, hn, hd⟩
    rw [hd.unique (allmin n hn)]
    by_cases h : n < 8
    · have early : ∀ t : Fin 8, smallDiff t.val = 0 ∨ smallDiff t.val = 150 ∨
          ∃ k : Fin 8, smallDiff t.val = primorial k.val := by decide +kernel
      rw [profile, if_pos h]
      rcases early ⟨n, h⟩ with h0 | h150 | ⟨k, hk⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h150)
      · exact Or.inr (Or.inr ⟨k.val, hk⟩)
    · exact Or.inr (Or.inr ⟨n, if_neg h⟩)
  · rintro (rfl | rfl | ⟨k, rfl⟩)
    · exact ⟨1, by decide, allmin 1 (by decide)⟩
    · exact ⟨7, by decide, allmin 7 (by decide)⟩
    · by_cases h : k < 8
      · have early : ∀ t : Fin 8, ∃ i : Fin 9, 0 < i.val ∧ profile i.val = primorial t.val := by decide +kernel
        obtain ⟨i, hi, he⟩ := early ⟨k, h⟩
        exact ⟨i.val, hi, he ▸ allmin i.val hi⟩
      · exact ⟨k, by omega, hw k (by omega)⟩
