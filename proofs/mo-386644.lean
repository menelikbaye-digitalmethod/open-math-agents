import OMAStatements.S_mo_386644
import Mathlib

open OMA.S_mo_386644

namespace ThreeCycleSteps

def f (n : ℕ) := if n % 3 = 2 then n - 1 else n + 2

noncomputable def g (z : ℂ) :=
  z + 1 + (-2) * Complex.cos (((2 * Real.pi / 3 : ℝ) : ℂ) * (z + 1))

lemma reach (k : ℕ) : f^[3*k] 0 = 3*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih]
    change f (f (f (3*k))) = _
    simp [f, Nat.add_mod]
    omega

lemma reaches (n : ℕ) : ∃ k : ℕ, f^[k] 0 = n := by
  let t := n / 3
  have h := reach t
  have hn : n = 3*t + n%3 := by dsimp [t]; omega
  have lt := Nat.mod_lt n (by decide : 0 < 3)
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0|h1|h2
  · exact ⟨3*t, by omega⟩
  · refine ⟨3*t+2,?_⟩
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',h]
    simp [f, Nat.add_mod]
    omega
  · refine ⟨3*t+1,?_⟩
    rw [Function.iterate_succ_apply',h]
    simp [f]
    omega

lemma eval_nat (n : ℕ) : g n = (f n : ℂ) := by
  have hc : Real.cos (2*Real.pi/3) = -(1/2:ℝ) := by
    rw [show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hh (k : ℕ) (r : ℕ) :
      Real.cos ((2*Real.pi/3) * ((3*k+r:ℕ)+1 : ℝ)) =
        Real.cos ((2*Real.pi/3)*(r+1)) := by
    push_cast
    rw [← Real.cos_add_nat_mul_two_pi ((2*Real.pi/3)*((r:ℝ)+1)) k]
    congr 1 <;> ring
  obtain ⟨k,r,hr,hn⟩ : ∃ k r : ℕ, r < 3 ∧ n = 3*k+r :=
    ⟨n/3,n%3,Nat.mod_lt _ (by decide),by omega⟩
  subst n
  have hfour : Real.cos (2*Real.pi/3 * 2) = -(1/2:ℝ) := by
    rw [show 2*Real.pi/3 * 2 = 2*Real.pi - (2*Real.pi/3) by ring, Real.cos_two_pi_sub,hc]
  have hthree : Real.cos (2*Real.pi/3 * 3) = 1 := by
    rw [show 2*Real.pi/3 * 3 = 2*Real.pi by ring, Real.cos_two_pi]
  have hreal : (3*k+r : ℕ) + 1 + (-2:ℝ) * Real.cos (2*Real.pi/3 * ((3*k+r:ℕ)+1)) =
      (f (3*k+r) : ℝ) := by
    rw [hh]
    interval_cases r <;> norm_num [f,Nat.add_mod,hc,hfour,hthree] <;> ring
  have hcomplex := congrArg Complex.ofReal hreal
  push_cast at hcomplex ⊢
  simpa [g] using hcomplex

end ThreeCycleSteps

open ThreeCycleSteps

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386644.main) := by
  intro h
  have he (D : Set ℂ) : ElementaryOn D g :=
    .add (.add .var (.const 1)) (.mul (.const _) (.cos (.mul (.const _) (.add .var (.const 1)))))
  have bad := h f g (by unfold g; fun_prop) ⟨0,1,zero_lt_one,he _⟩ eval_nat reaches 0
  norm_num [f] at bad
