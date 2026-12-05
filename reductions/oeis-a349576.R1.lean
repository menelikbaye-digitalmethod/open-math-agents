import OMAStatements.S_oeis_a349576

-- Credit: @GearoidDC
namespace OMA.R_oeis_a349576_R1

open Finset OMA.S_oeis_a349576

/-- In arbitrarily long prefixes, the number of steps exceeds three times
the number of nontrivial gcds by an arbitrarily large margin. -/
def H1 : Prop := ∀ k : ℕ, ∃ n : ℕ,
  3 * ((range n).filter (fun i => 1 < (pair i).2.gcd (pair i).1)).card + k ≤ n

/-- The product of the nontrivial gcds in any prefix is at most a fixed
constant times eight to the number of those gcds. -/
def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ,
  (∏ i ∈ range n, (pair i).2.gcd (pair i).1) ≤
    C * 8 ^ ((range n).filter (fun i => 1 < (pair i).2.gcd (pair i).1)).card

theorem pair_pos (i : ℕ) : 0 < (pair i).1 ∧ 0 < (pair i).2 := by
  induction i with
  | zero => decide
  | succ i ih => exact ⟨ih.2, Nat.succ_pos _⟩

/-- A reset of size g can reduce the potential x*y² by a factor of at
most g²/4. The extra one in the recurrence gives strict inequality. -/
theorem growth_step (i : ℕ) :
    4 * ((pair i).1 * (pair i).2 ^ 2) <
      ((pair (i+1)).1 * (pair (i+1)).2 ^ 2) * ((pair i).2.gcd (pair i).1) ^ 2 := by
  let x := (pair i).1
  let y := (pair i).2
  let g := y.gcd x
  let z := (y+x)/g + 1
  have hy : 0 < y := (pair_pos i).2
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hy
  have dvd : g ∣ y+x := dvd_add (Nat.gcd_dvd_left y x) (Nat.gcd_dvd_right y x)
  have recover : z*g = y+x+g := by
    dsimp [z]
    rw [Nat.add_mul, Nat.div_mul_cancel dvd, Nat.one_mul]
  have hsum : y+x < z*g := by omega
  have hs : 4*x*y < (z*g)^2 :=
    (by simpa [add_comm, mul_assoc] using four_mul_le_sq_add x y :
      4*x*y ≤ (y+x)^2).trans_lt (Nat.pow_lt_pow_left hsum (by decide))
  change 4*(x*y^2) < (y*z^2)*g^2
  calc
    4*(x*y^2) = (4*x*y)*y := by ring
    _ < (z*g)^2*y := Nat.mul_lt_mul_of_pos_right hs hy
    _ = _ := by ring

/-- This bound applies to any segment, including a full period. -/
theorem segment (s k : ℕ) :
    4^k * ((pair s).1 * (pair s).2^2) ≤
      ((pair (s+k)).1 * (pair (s+k)).2^2) *
        (∏ j ∈ range k, (pair (s+j)).2.gcd (pair (s+j)).1)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_pow, pow_succ]
    have hs := Nat.mul_le_mul_right ((∏ j ∈ range k, (pair (s+j)).2.gcd (pair (s+j)).1)^2)
      (growth_step (s+k)).le
    calc
      _ = 4 * (4^k * ((pair s).1 * (pair s).2^2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 4 ih
      _ = _ := by ac_rfl
      _ ≤ _ := hs
      _ = _ := by simp only [Nat.add_assoc]; ring

theorem period_budget {s p : ℕ} (hp : 0 < p) (h : pair (s+p) = pair s) :
    2^p < ∏ j ∈ range p, (pair (s+j)).2.gcd (pair (s+j)).1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let V (j : ℕ) := (pair j).1 * (pair j).2^2
  let P := ∏ j ∈ range k, (pair (s+j)).2.gcd (pair (s+j)).1
  let g := (pair (s+k)).2.gcd (pair (s+k)).1
  have hP : 0 < P := Finset.prod_pos fun i _ =>
    Nat.gcd_pos_of_pos_left _ (pair_pos (s+i)).2
  have h0 : 4^k * V s ≤ V (s+k)*P^2 := segment s k
  have h1 : 4 * V (s+k) < V s * g^2 := by
    have e := growth_step (s+k)
    rw [show s+k+1 = s+(k+1) by omega, h] at e
    exact e
  have final : (2^(k+1))^2 * V s < (P*g)^2 * V s := calc
    _ = 4 * (4^k * V s) := by rw [pow_right_comm]; norm_num; ring
    _ ≤ 4 * (V (s+k)*P^2) := Nat.mul_le_mul_left _ h0
    _ = (4*V (s+k))*P^2 := by ring
    _ < (V s*g^2)*P^2 := Nat.mul_lt_mul_of_pos_right h1 (pow_pos hP _)
    _ = _ := by ring
  rw [Finset.prod_range_succ]
  change 2^(k+1) < P*g
  by_contra! hle
  exact final.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 2))

theorem bounded_of_period {N p : ℕ} (hp : 0 < p)
    (h : ∀ n, N ≤ n → a (n+p) = a n) : ∃ B, ∀ n, a n ≤ B := by
  refine ⟨∑ j ∈ range (N+p), a j, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < N+p
    · exact Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr small)
    · rw [show n = (n-p)+p by omega, h (n-p) (by omega)]
      exact ih (n-p) (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349576.main := by
  rintro freq ⟨C, size⟩ ⟨N, p, hp, period⟩
  obtain ⟨B,hB⟩ := bounded_of_period hp period
  let k := B^3*C^2
  obtain ⟨n,hn⟩ := freq k
  let r := ((range n).filter (fun i => 1 < (pair i).2.gcd (pair i).1)).card
  let P := ∏ i ∈ range n, (pair i).2.gcd (pair i).1
  have hx : (pair n).1 ≤ B := by simpa [a] using hB (n+1)
  have hy : (pair n).2 ≤ B := by
    have h' : (pair (n+1)).1 ≤ B := by simpa [a] using hB ((n+1)+1)
    exact h'
  have potential : (pair n).1 * (pair n).2^2 ≤ B^3 := by
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using
      Nat.mul_le_mul hx (Nat.pow_le_pow_left hy 2)
  have budget : 4^n ≤ ((pair n).1*(pair n).2^2)*P^2 := by
    have h := segment 0 n
    simp only [Nat.zero_add] at h
    exact (Nat.le_mul_of_pos_right _ (by decide : 0 < (pair 0).1*(pair 0).2^2)).trans h
  have count : 4^(3*r) * 4^k ≤ 4^(3*r) * k := calc
    _ = 4^(3*r+k) := (pow_add ..).symm
    _ ≤ 4^n := Nat.pow_le_pow_right (by decide) hn
    _ ≤ _ := budget
    _ ≤ B^3*(C*8^r)^2 := Nat.mul_le_mul potential (Nat.pow_le_pow_left (size n) 2)
    _ = _ := by rw [pow_mul, mul_pow, pow_right_comm (8:ℕ)]; dsimp [k]; ring
  have impossible := Nat.le_of_mul_le_mul_left count (by positivity)
  exact (Nat.lt_pow_self (n := k) (by decide : 1 < 4)).not_ge impossible

end OMA.R_oeis_a349576_R1
