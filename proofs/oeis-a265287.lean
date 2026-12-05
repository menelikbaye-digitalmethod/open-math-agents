import OMAStatements.S_oeis_a265287

-- Problem: A265287 every sqrt(2)x+1 trajectory reaches 1 (two-step lemma plus irrationality of sqrt 2)
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a265287.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A265287

open OMA.S_oeis_a265287

noncomputable def g (x : ℕ) : ℕ := ⌊Real.sqrt 2 * x + 1⌋₊

theorem sqrt_bounds : 7 / 5 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h := Real.sqrt_nonneg (2 : ℝ)
  constructor <;> nlinarith

theorem bounds (x : ℕ) :
    Real.sqrt 2 * x < (g x : ℝ) ∧ (g x : ℝ) ≤ Real.sqrt 2 * x + 1 := by
  unfold g
  constructor
  · linarith [Nat.lt_floor_add_one (Real.sqrt 2 * x + 1)]
  · exact Nat.floor_le (by positivity)

theorem two_steps (x : ℕ) : g (g x) = 2*x+1 ∨ g (g x) = 2*x+2 := by
  obtain ⟨lo, hi⟩ := bounds x
  obtain ⟨lo', hi'⟩ := bounds (g x)
  have hs : 0 < Real.sqrt 2 := by positivity
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have eqn : Real.sqrt 2 * (Real.sqrt 2 * x) = 2 * x := by
    calc
      _ = (Real.sqrt 2)^2 * x := by ring
      _ = _ := by rw [sq]
  have lower := mul_lt_mul_of_pos_left lo hs
  have upper := mul_le_mul_of_nonneg_left hi hs.le
  rw [eqn] at lower
  rw [mul_add, eqn, mul_one] at upper
  have a : (2 : ℝ)*x < (g (g x) : ℝ) := by linarith
  have b : (g (g x) : ℝ) < 2*x+3 := by linarith [sqrt_bounds.2]
  have an : 2*x < g (g x) := by exact_mod_cast a
  have bn : g (g x) < 2*x+3 := by exact_mod_cast b
  omega

def Good (x : ℕ) : Prop := ∃ k : ℕ, f^[k] x = 1

theorem good_one : Good 1 := ⟨0, rfl⟩

theorem good_prev {x : ℕ} (h : Good (f x)) : Good x := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1, by simpa only [Function.iterate_succ_apply] using hk⟩

theorem good_even {x : ℕ} (he : x % 2 = 0) (h : Good (x/2)) : Good x := by
  apply good_prev
  simpa [f, he] using h

theorem good_twice {x : ℕ} (h : Good x) : Good (2*x) := by
  apply good_even (by omega)
  simpa using h

theorem odd_prev {x : ℕ} (ho : x % 2 ≠ 0) (h : Good (g x)) : Good x := by
  apply good_prev
  simpa [f, g, ho] using h

theorem good_three : Good 3 := by
  obtain ⟨a,b⟩ := bounds 3
  obtain ⟨c,d⟩ := bounds 5
  norm_num at a b c d
  obtain ⟨p,q⟩ := sqrt_bounds
  have h₁ : (4:ℝ) < g 3 := by linarith
  have h₂ : (g 3 : ℝ) < 6 := by linarith
  have h₃ : (7:ℝ) < g 5 := by linarith
  have h₄ : (g 5 : ℝ) < 9 := by linarith
  have e₁ : 4 < g 3 := by exact_mod_cast h₁
  have e₂ : g 3 < 6 := by exact_mod_cast h₂
  have e₃ : 7 < g 5 := by exact_mod_cast h₃
  have e₄ : g 5 < 9 := by exact_mod_cast h₄
  apply odd_prev (by decide)
  rw [show g 3 = 5 by omega]
  apply odd_prev (by decide)
  rw [show g 5 = 8 by omega]
  exact good_twice (good_twice (good_twice good_one))

def Stranded (x : ℕ) : Prop := x % 2 ≠ 0 ∧ ¬ Good x ∧ Good (x+1)

theorem pair_step {x : ℕ} (a : Stranded x) (b : Stranded (g x)) :
    g (g x) = 2*x+1 ∧ Stranded (g (g x)) := by
  have bad : ¬ Good (g (g x)) := fun h => b.2.1 (odd_prev b.1 h)
  have nextGood : Good (2*x+2) := by
    simpa [Nat.mul_add] using good_twice a.2.2
  have oddcase : g (g x) = 2*x+1 := (two_steps x).resolve_right (fun he => bad (by simpa only [he] using nextGood))
  exact ⟨oddcase, by omega, bad, by simpa only [oddcase, Nat.add_assoc] using nextGood⟩

theorem pairs {n : ℕ} (a : Stranded n) (b : Stranded (g n)) (k : ℕ) :
    ∃ x, Stranded x ∧ Stranded (g x) ∧
      x+1 = 2^k*(n+1) ∧ g x+1 = 2^k*(g n+1) := by
  induction k with
  | zero => exact ⟨n,a,b,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,hy,ex,ey⟩ := ih
    obtain ⟨ec,hc⟩ := pair_step hx hy
    obtain ⟨ed,hd⟩ := pair_step hy hc
    refine ⟨g (g x),hc,hd,?_,?_⟩
    · rw [pow_succ, mul_right_comm (2^k) 2, ← ex, ec]
      omega
    · rw [pow_succ, mul_right_comm (2^k) 2, ← ey, ed]
      omega

theorem amplification {d : ℝ} (bound : ∀ k : ℕ, |(2:ℝ)^k*d| ≤ 2) : d = 0 := by
  by_contra h
  have hp := abs_pos.mpr h
  obtain ⟨k,hk⟩ := exists_nat_gt (2 / |d|)
  have hk' := (div_lt_iff₀ hp).mp hk
  have growth (j : ℕ) : (j:ℝ)+1 ≤ (2:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Nat.cast_succ, pow_succ]
      have hj : 0 ≤ (j:ℝ) := by positivity
      linarith
  have hb := bound k
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k)] at hb
  have hle : (k:ℝ) ≤ (2:ℝ)^k := by linarith [growth k]
  linarith [mul_le_mul_of_nonneg_right hle hp.le]

theorem no_pair {n : ℕ} (a : Stranded n) (b : Stranded (g n)) : False := by
  let d : ℝ := ((g n : ℝ)+1) - Real.sqrt 2*((n:ℝ)+1)
  have dz : d = 0 := by
    apply amplification
    intro k
    obtain ⟨x,_,_,ex,ey⟩ := pairs a b k
    have ex' : (x:ℝ)+1 = (2:ℝ)^k*((n:ℝ)+1) := by exact_mod_cast ex
    have ey' : (g x:ℝ)+1 = (2:ℝ)^k*((g n:ℝ)+1) := by exact_mod_cast ey
    have e : (2:ℝ)^k*d = ((g x:ℝ)+1) - Real.sqrt 2*((x:ℝ)+1) := by
      rw [ex', ey']
      dsimp [d]
      ring
    rw [e, abs_le]
    obtain ⟨lo, hi⟩ := bounds x
    constructor <;> linarith [sqrt_bounds.1, sqrt_bounds.2]
  apply irrational_sqrt_two
  refine ⟨((g n : ℚ)+1)/((n : ℚ)+1), ?_⟩
  push_cast
  apply (div_eq_iff (by positivity : (n:ℝ)+1 ≠ 0)).2
  dsimp [d] at dz
  linarith

theorem all_good (n : ℕ) (hn : 1 ≤ n) : Good n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simpa [h1] using good_one
    by_cases he : n % 2 = 0
    · exact good_even he (ih (n/2) (by omega) (by omega))
    by_cases h3 : n = 3
    · simpa [h3] using good_three
    have hn5 : 5 ≤ n := by omega
    have gpos : 0 < g n := by
      have hh : (0:ℝ) < g n := lt_of_le_of_lt (by positivity) (bounds n).1
      exact_mod_cast hh
    have lt2 : g n + 1 < 2*n := by
      have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn5
      have est := mul_le_mul_of_nonneg_right sqrt_bounds.2.le (by positivity : 0 ≤ (n:ℝ))
      have hh : (g n : ℝ) + 1 < 2*n := by linarith [(bounds n).2]
      exact_mod_cast hh
    by_contra bad
    have bg : ¬ Good (g n) := fun h => bad (odd_prev he h)
    have hg : g n % 2 ≠ 0 := by
      intro even
      exact bg (good_even even (ih (g n/2) (by omega) (by omega)))
    have a : Stranded n := ⟨he, bad, good_even (by omega) (ih ((n+1)/2) (by omega) (by omega))⟩
    have b : Stranded (g n) :=
      ⟨hg, bg, good_even (by omega) (ih ((g n+1)/2) (by omega) (by omega))⟩
    exact no_pair a b

end A265287

theorem OMA.solution : type_of% @OMA.S_oeis_a265287.main := A265287.all_good
