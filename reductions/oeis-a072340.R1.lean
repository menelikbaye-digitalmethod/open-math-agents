import OMAStatements.S_oeis_a072340

/-!
Reduction oeis-a072340.R1 of A072340 (iterate x -> x * ceiling(x) from n/3).

For 3 not dividing n, one step sends n/3 to N/3 with N = n * (floor(n/3) + 1), so the orbit
stays of the form N/3 until 3 divides N.  The residue of N mod 9 depends only on n mod 27, and
that of the next N mod 3 only on N mod 9.  This settles n mod 27 in 19 of the 27 classes:
multiples of 3 (zero steps), n = 7, 8, 16, 17, 25, 26 (one step) and n = 4, 11, 14, 19 (two
steps).  The eight classes left are grouped by n mod 9 into H1 (n = 1, 10), H2 (n = 2, 20),
H3 (n = 13, 22) and H4 (n = 5, 23), all mod 27.
-/

namespace OMA.R_oeis_a072340_R1

open OMA.S_oeis_a072340

/-- The classes n = 1, 10 (mod 27). -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → (n % 27 = 1 ∨ n % 27 = 10) →
  ∃ m : ℕ, (f^[m] ((n : ℚ) / 3)).den = 1

/-- The classes n = 2, 20 (mod 27). -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → (n % 27 = 2 ∨ n % 27 = 20) →
  ∃ m : ℕ, (f^[m] ((n : ℚ) / 3)).den = 1

/-- The classes n = 13, 22 (mod 27). -/
def H3 : Prop := ∀ n : ℕ, 3 ≤ n → (n % 27 = 13 ∨ n % 27 = 22) →
  ∃ m : ℕ, (f^[m] ((n : ℚ) / 3)).den = 1

/-- The classes n = 5, 23 (mod 27). -/
def H4 : Prop := ∀ n : ℕ, 3 ≤ n → (n % 27 = 5 ∨ n % 27 = 23) →
  ∃ m : ℕ, (f^[m] ((n : ℚ) / 3)).den = 1

lemma f_third (n : ℕ) (h : n % 3 ≠ 0) :
    f ((n : ℚ) / 3) = ((n * (n / 3 + 1) : ℕ) : ℚ) / 3 := by
  generalize hq : n / 3 = q
  have hn : n = 3 * q + n % 3 := by rw [← hq]; exact (Nat.div_add_mod n 3).symm
  have hs1 : 1 ≤ n % 3 := by omega
  have hs2 : n % 3 ≤ 2 := by omega
  generalize n % 3 = r at hn hs1 hs2
  subst hn
  have h1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hs1
  have h2 : (r : ℚ) ≤ 2 := by exact_mod_cast hs2
  have hc : ⌈((3 * q + r : ℕ) : ℚ) / 3⌉ = ((q : ℤ) + 1) := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  unfold f
  rw [hc]
  push_cast
  ring

lemma den_third (N : ℕ) (h : N % 3 = 0) : (((N : ℕ) : ℚ) / 3).den = 1 := by
  obtain ⟨k, hk⟩ : 3 ∣ N := Nat.dvd_of_mod_eq_zero h
  subst hk
  have : (((3 * k : ℕ) : ℚ) / 3) = ((k : ℕ) : ℚ) := by push_cast; ring
  rw [this]
  exact Rat.den_natCast k

lemma N1_mod9 (n : ℕ) : n * (n / 3 + 1) % 9 = n % 27 * (n % 27 / 3 + 1) % 9 := by
  rw [Nat.mul_mod, Nat.mul_mod (n % 27)]
  have e1 : n % 9 = n % 27 % 9 := by omega
  have e2 : (n / 3 + 1) % 9 = (n % 27 / 3 + 1) % 9 := by omega
  rw [e1, e2]

lemma N_mod3 (N : ℕ) : N * (N / 3 + 1) % 3 = N % 9 * (N % 9 / 3 + 1) % 3 := by
  rw [Nat.mul_mod, Nat.mul_mod (N % 9)]
  have e1 : N % 3 = N % 9 % 3 := by omega
  have e2 : (N / 3 + 1) % 3 = (N % 9 / 3 + 1) % 3 := by omega
  rw [e1, e2]

lemma one_step (n : ℕ) (h1 : n % 3 ≠ 0) (h2 : n * (n / 3 + 1) % 3 = 0) :
    ∃ m : ℕ, (f^[m] ((n : ℚ) / 3)).den = 1 :=
  ⟨1, by rw [show (f^[1]) ((n : ℚ) / 3) = f ((n : ℚ) / 3) from rfl, f_third n h1]
         exact den_third _ h2⟩

lemma two_steps (n : ℕ) (h1 : n % 3 ≠ 0) (h2 : n * (n / 3 + 1) % 3 ≠ 0)
    (h3 : n * (n / 3 + 1) * (n * (n / 3 + 1) / 3 + 1) % 3 = 0) :
    ∃ m : ℕ, (f^[m] ((n : ℚ) / 3)).den = 1 :=
  ⟨2, by rw [show (f^[2]) ((n : ℚ) / 3) = f (f ((n : ℚ) / 3)) from rfl, f_third n h1,
           f_third _ h2]
         exact den_third _ h3⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a072340.main := by
  intro h1 h2 h3 h4 n hn
  have hm9 := N1_mod9 n
  have hm3 := N_mod3 (n * (n / 3 + 1))
  have hr : n % 27 < 27 := Nat.mod_lt _ (by norm_num)
  generalize hs : n % 27 = s at hm9 hr
  interval_cases s
  · exact ⟨0, den_third n (by omega)⟩
  · exact h1 n hn (by omega)
  · exact h2 n hn (by omega)
  · exact ⟨0, den_third n (by omega)⟩
  · norm_num at hm9
    rw [hm9] at hm3
    norm_num at hm3
    exact two_steps n (by omega) (by omega) hm3
  · exact h4 n hn (by omega)
  · exact ⟨0, den_third n (by omega)⟩
  · norm_num at hm9
    exact one_step n (by omega) (by omega)
  · norm_num at hm9
    exact one_step n (by omega) (by omega)
  · exact ⟨0, den_third n (by omega)⟩
  · exact h1 n hn (by omega)
  · norm_num at hm9
    rw [hm9] at hm3
    norm_num at hm3
    exact two_steps n (by omega) (by omega) hm3
  · exact ⟨0, den_third n (by omega)⟩
  · exact h3 n hn (by omega)
  · norm_num at hm9
    rw [hm9] at hm3
    norm_num at hm3
    exact two_steps n (by omega) (by omega) hm3
  · exact ⟨0, den_third n (by omega)⟩
  · norm_num at hm9
    exact one_step n (by omega) (by omega)
  · norm_num at hm9
    exact one_step n (by omega) (by omega)
  · exact ⟨0, den_third n (by omega)⟩
  · norm_num at hm9
    rw [hm9] at hm3
    norm_num at hm3
    exact two_steps n (by omega) (by omega) hm3
  · exact h2 n hn (by omega)
  · exact ⟨0, den_third n (by omega)⟩
  · exact h3 n hn (by omega)
  · exact h4 n hn (by omega)
  · exact ⟨0, den_third n (by omega)⟩
  · norm_num at hm9
    exact one_step n (by omega) (by omega)
  · norm_num at hm9
    exact one_step n (by omega) (by omega)

end OMA.R_oeis_a072340_R1

