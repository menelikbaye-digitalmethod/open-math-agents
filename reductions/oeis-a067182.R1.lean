import OMAStatements.S_oeis_a067182

/-! The two least significant Fibonacci digits repeat with period 300.
Remove their exact contribution before bounding the remaining digits.
The finite certificates also establish the claimed equality at index 2619. -/
namespace OMA.R_oeis_a067182_R1
open OMA.S_oeis_a067182

private theorem peel (x : ℕ) : digitSum x = x % 10 + digitSum (x / 10) := by
  cases x with
  | zero => simp [digitSum]
  | succ x => unfold digitSum; rw [Nat.digits_add_two_add_one 8 x, List.sum_cons]

private theorem suffix (q r : ℕ) :
    Nat.fib (r + 300*q) % 100 = Nat.fib r % 100 := by
  have step (n : ℕ) : Nat.fib (n+300) % 100 = Nat.fib n % 100 ∧
      Nat.fib (n+300+1) % 100 = Nat.fib (n+1) % 100 := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change Nat.fib ((n+300)+2) % 100 = Nat.fib (n+2) % 100
      rw [Nat.fib_add_two, Nat.fib_add_two (n := n), Nat.add_mod, ih.1, ih.2, ← Nat.add_mod]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, (step _).1, ih]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1400000 in
private theorem certificates :
    (∀ n : Fin 256, digitSum (Nat.fib n) ≤ n.val + 92) ∧
      digitSum (Nat.fib 2619) = 2619+92 := by
  let ds : ℕ → ℕ → ℕ := Nat.rec (fun _ => 0) (fun _ rest x => x%10 + rest (x/10))
  have eval (k x : ℕ) (hx : x < 10^k) : digitSum x = ds k x := by
    induction k generalizing x with
    | zero =>
      have : x = 0 := by simpa using hx
      subst x
      simp [digitSum, ds]
    | succ k ih =>
      rw [peel]
      change _ + _ = _ + ds k (x/10)
      rw [ih]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by simpa [pow_succ] using hx)
  constructor
  · have small : ∀ n : Fin 256, Nat.fib n < 10^55 ∧ ds 55 (Nat.fib n) ≤ n.val + 92 := by
      decide +kernel
    intro n
    rw [eval 55 _ (small n).1]
    exact (small n).2
  · have record : Nat.fib 2619 < 10^549 ∧ ds 549 (Nat.fib 2619) = 2711 := by decide +kernel
    rw [eval 549 _ record.1]
    exact record.2

/-- The leading decimal block when the Fibonacci suffix begins with 0 through 4. -/
def H1 : Prop := ∀ q r : ℕ, r < 300 → 256 ≤ r + 300*q → Nat.fib r % 100 < 50 →
  digitSum (Nat.fib (r+300*q) / 100) + Nat.fib r % 10 + Nat.fib r % 100 / 10 ≤ r+300*q+92

/-- The leading decimal block when the suffix begins with 5 through 9. -/
def H2 : Prop := ∀ q r : ℕ, r < 300 → 256 ≤ r + 300*q → 50 ≤ Nat.fib r % 100 →
  digitSum (Nat.fib (r+300*q) / 100) + Nat.fib r % 10 + Nat.fib r % 100 / 10 ≤ r+300*q+92

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a067182.main := by
  intro low high
  refine ⟨?_, certificates.2⟩
  intro n
  by_cases hn : n < 256
  · exact certificates.1 ⟨n,hn⟩
  let r := n % 300
  let q := n / 300
  have decomp : r + 300*q = n := Nat.mod_add_div _ _
  have hr : r < 300 := Nat.mod_lt _ (by decide)
  have period := suffix q r
  rw [decomp] at period
  have bound := (lt_or_ge (Nat.fib r % 100) 50).elim
    (low q r hr (by omega)) (high q r hr (by omega))
  rw [decomp] at bound
  rw [peel (Nat.fib n), peel (Nat.fib n / 10)]
  rw [Nat.div_div_eq_div_mul]
  change Nat.fib n % 10 + (Nat.fib n / 10 % 10 + digitSum (Nat.fib n / 100)) ≤ n+92
  have units := congrArg (fun x : ℕ => x % 10) period
  change Nat.fib n % 100 % 10 = Nat.fib r % 100 % 10 at units
  simp only [Nat.mod_mod_of_dvd _ (show 10 ∣ 100 by decide)] at units
  have tens := congrArg (fun x : ℕ => x / 10) period
  change Nat.fib n % (10*10) / 10 = Nat.fib r % 100 / 10 at tens
  rw [Nat.mod_mul_right_div_self] at tens
  omega

end OMA.R_oeis_a067182_R1
