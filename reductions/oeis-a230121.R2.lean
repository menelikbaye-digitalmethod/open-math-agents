import OMAStatements.S_oeis_a230121

/-! Split Zhi-Wei Sun's triangular-number conjecture by prime divisors of
the two shifts n+1 and n+2. For a split prime p = r²+3rs+s², the null
direction (rs, r(r+s), s(r+s), r²+rs+s²) produces representations in both
classes -1 and -2 modulo p. The remaining inputs avoid all split prime
divisors in both shifts.

The finite-exception proof below is from Ellis's reduction:
https://github.com/lefttosolve2/open-math-agents/pull/58154. -/
namespace OMA.R_oeis_a230121_R2

/-- The two progression families for every prime congruent to ±1 modulo 5. -/
def H1 : Prop := ∀ n p : ℕ, p.Prime → (p % 5 = 1 ∨ p % 5 = 4) →
    (p ∣ n+1 ∨ p ∣ n+2) → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2

/-- The residual inputs avoid split primes in both consecutive shifts. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → n ∉ ({1,2,4,5,7,12} : Set ℕ) →
    (∀ p : ℕ, p.Prime → (p % 5 = 1 ∨ p % 5 = 4) → ¬ (p ∣ n+1 ∨ p ∣ n+2)) →
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2

lemma half_eq (a : ℕ) : a * (a + 1) / 2 * 2 = a * (a + 1) :=
  Nat.div_mul_cancel (Nat.even_mul_succ_self a).two_dvd

lemma tri_sum (x y z t : ℕ) (h : x * (x + 1) + y * (y + 1) + z * (z + 1) = t * (t + 1)) :
    x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  have hx := half_eq x
  have hy := half_eq y
  have hz := half_eq z
  have ht := half_eq t
  generalize x * (x + 1) = A at *
  generalize y * (y + 1) = B at *
  generalize z * (z + 1) = C at *
  generalize t * (t + 1) = D at *
  omega

lemma tri_sum_rev (x y z t : ℕ)
    (h : x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2) :
    x * (x + 1) + y * (y + 1) + z * (z + 1) = t * (t + 1) := by
  have hx := half_eq x
  have hy := half_eq y
  have hz := half_eq z
  have ht := half_eq t
  generalize x * (x + 1) = A at *
  generalize y * (y + 1) = B at *
  generalize z * (z + 1) = C at *
  generalize t * (t + 1) = D at *
  omega

lemma excl (n x y z t : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 12)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hs : x + y + z = n)
    (ht : x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2) : False := by
  have key := tri_sum_rev x y z t ht
  have htn : t ≤ n := by
    by_contra hc
    push_neg at hc
    subst hs
    have hc' : x + y + z + 1 ≤ t := hc
    nlinarith [Nat.zero_le (x * y), Nat.zero_le (y * z), Nat.zero_le (x * z),
      Nat.mul_le_mul hc' hc']
  obtain rfl : z = n - x - y := by omega
  have hxn : x ≤ n := by omega
  have hyn : y ≤ n := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases x <;> interval_cases y <;>
    first
    | omega
    | (interval_cases t <;> omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230121.main := by
  intro build residual
  ext n
  change (0 < n ∧ ¬ (∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2)) ↔ n ∈ ({1,2,4,5,7,12} : Set ℕ)
  constructor
  · rintro ⟨hn, no⟩
    by_contra skip
    apply no (residual n hn skip ?_)
    exact fun p hp hr hd => no (build n p hp hr hd)
  · intro small
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at small
    refine ⟨by omega, ?_⟩
    rintro ⟨x,y,z,t,hx,hy,hz,hs,ht⟩
    exact excl n x y z t small hx hy hz hs ht
end OMA.R_oeis_a230121_R2
