import OMAStatements.S_oeis_a276464

/-!
# A276464: the two Pell equations beyond a verified initial segment

For a Fibonacci number x, the classical Lucas identity makes one of
5*x^2+4 and 5*x^2-4 a square. The two hypotheses exclude these signs
for fibbinary x at or beyond F(1,000,000). The remaining indices are
settled here by a bounded kernel computation.
-/

namespace OMA.R_oeis_a276464_R1

/-- Any scan obeying the recurrence excludes every index it covers. -/
private theorem checked_interval
    (scan : Nat → Nat → Nat → Bool)
    (step : ∀ c a b, scan (c + 1) a b =
      if a &&& ((2 * a) % 2 ^ 96) = 0 then false else scan c b ((a + b) % 2 ^ 96))
    (count start i : Nat) (lo : start ≤ i) (hi : i < start + count)
    (checked : scan count (Nat.fib start % 2 ^ 96) (Nat.fib (start + 1) % 2 ^ 96) = true) :
    Nat.fib i &&& (2 * Nat.fib i) ≠ 0 := by
  induction count generalizing start i with
  | zero => omega
  | succ count ih =>
    rw [step] at checked
    split at checked
    · contradiction
    · rename_i good
      by_cases eq : start = i
      · subst i
        intro bad
        apply good
        rw [Nat.mul_mod_mod, ← Nat.and_mod_two_pow, bad, Nat.zero_mod]
      · apply ih (start + 1) i (by omega) (by omega)
        simpa only [Nat.fib_add_two, ← Nat.add_mod] using checked

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
/-- A 96-bit suffix witnesses adjacent ones at every Fibonacci index from
26 through 999999. Kernel computation verifies the bounded scan. -/
private theorem bounded_large (k : Nat) (hk : k < 1000000)
    (h : Nat.fib k &&& (2 * Nat.fib k) = 0) : Nat.fib k ≤ 75025 := by
  by_cases small : k ≤ 25
  · exact (Nat.fib_mono small).trans (by decide +kernel : Nat.fib 25 ≤ 75025)
  exfalso
  apply (checked_interval (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b => if a &&& ((2 * a) % 2 ^ 96) = 0 then false
      else next b ((a + b) % 2 ^ 96))) (fun _ _ _ => rfl)
    999974 26 k (by omega) (by omega) _) h
  decide +kernel

/-- The two signs of the Lucas–Fibonacci square identity give the two Pell targets. -/
private theorem square_branches (n : ℕ) : ∃ y : ℤ,
    y^2 = 5*(Nat.fib n : ℤ)^2+4 ∨ y^2+4 = 5*(Nat.fib n : ℤ)^2 := by
  let delta (a b : ℤ) := (2*b-a)^2 - 5*a^2
  have step (a b : ℤ) : delta b (a+b) = -delta a b := by dsimp [delta]; ring
  have signs (k : ℕ) : delta (Nat.fib k) (Nat.fib (k+1)) = 4 ∨
      delta (Nat.fib k) (Nat.fib (k+1)) = -4 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+1=k+2 by omega, Nat.fib_add_two, Nat.cast_add, step]
      rcases ih with h|h <;> simp [h]
  refine ⟨2*(Nat.fib (n+1):ℤ)-(Nat.fib n:ℤ), ?_⟩
  have h := signs n
  dsimp [delta] at h
  omega

/- The remaining branches are the two signs of the Pell equation.
   The lower threshold is the first index omitted by the finite certificate. -/
def H1 : Prop := ∀ x : ℕ, Nat.fib 1000000 ≤ x → x &&& (2*x) = 0 →
  ∀ y : ℤ, y^2 ≠ 5*(x : ℤ)^2+4

def H2 : Prop := ∀ x : ℕ, Nat.fib 1000000 ≤ x → x &&& (2*x) = 0 →
  ∀ y : ℤ, y^2+4 ≠ 5*(x : ℤ)^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276464.main := by
  intro plus minus
  ext x
  constructor
  · rintro ⟨⟨k, rfl⟩, legal⟩
    have hk : k < 26 := by
      by_cases small : k < 1000000
      · have bound := bounded_large k small legal
        by_contra bad
        have lower := Nat.fib_mono (show 26 ≤ k by omega)
        have base : Nat.fib 26 = 121393 := rfl
        omega
      · have lower := Nat.fib_mono (show 1000000 ≤ k by omega)
        obtain ⟨y, hy | hy⟩ := square_branches k
        · exact False.elim (plus _ lower legal y hy)
        · exact False.elim (minus _ lower legal y hy)
    have init : ∀ i : Fin 26, Nat.fib i &&& (2*Nat.fib i) = 0 →
        Nat.fib i ∈ ({0,1,2,5,8,21,34,144,4181,75025} : Set ℕ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      decide +kernel
    exact init ⟨k, hk⟩ legal
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h|h|h|h|h|h|h|h|h|h <;> subst x
    all_goals first
      | exact ⟨⟨0, rfl⟩, rfl⟩
      | exact ⟨⟨1, rfl⟩, rfl⟩
      | exact ⟨⟨3, rfl⟩, rfl⟩
      | exact ⟨⟨5, rfl⟩, rfl⟩
      | exact ⟨⟨6, rfl⟩, rfl⟩
      | exact ⟨⟨8, rfl⟩, rfl⟩
      | exact ⟨⟨9, rfl⟩, rfl⟩
      | exact ⟨⟨12, rfl⟩, rfl⟩
      | exact ⟨⟨19, rfl⟩, rfl⟩
      | exact ⟨⟨25, rfl⟩, rfl⟩

end OMA.R_oeis_a276464_R1

