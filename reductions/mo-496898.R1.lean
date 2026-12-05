import OMAStatements.S_mo_496898

/-! The triangular prime and composite sumset conjecture follows from the prescribed-set theorem of Tao and Ziegler (2023, Proposition 5.1) applied to factorials. First choose each column to make all preceding row sums prime, then choose a later factorial divisible by every column to date. The second step is elementary and has a separate checked proof. Full manuscript: https://github.com/lefttosolve2/open-math-agents/pull/46047#issuecomment-7270510665 . -/

namespace OMA.R_mo_496898_R1

/-- The prescribed-set form of Tao and Ziegler's prime-producing chain,
as stated after their Corollary 1.6 and proved in Proposition 5.1. -/
def H1 : Prop := ∀ f : ℕ → ℕ, StrictMono f →
    (∀ p : ℕ, p.Prime → ∃ c : Fin p, ∀ n : ℕ, f n % p ≠ c.val) →
    ∃ h : ℕ → ℕ, StrictMono h ∧
      ∀ k B : ℕ, ∃ s : ℕ, B < s ∧ ∀ i ≤ k, Nat.Prime (f (h i) + s)

/-- The factorials starting at 2! omit a residue class modulo every prime. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ∃ c : Fin p, ∀ n : ℕ, (n+2).factorial % p ≠ c.val

theorem main : H1 → H2 → type_of% @OMA.S_mo_496898.main := by
  intro chain admissible
  let f : ℕ → ℕ := fun n => (n+2).factorial
  have mf : StrictMono f := fun {i j} hij => Nat.factorial_lt_of_lt (by omega) (by omega)
  obtain ⟨h,mh,prod⟩ := chain f mf admissible
  choose shift shift_lt shift_prime using prod
  let st : ℕ → ℕ × ℕ := Nat.rec (2,2) (fun _ prev =>
    let b := shift prev.1 prev.2
    (max (prev.1+1) b,b))
  let r (n : ℕ) := (st n).1
  let b (n : ℕ) := (st n).2
  have rb (n : ℕ) : r (n+1) = max (r n+1) (shift (r n) (b n)) := rfl
  have bb (n : ℕ) : b (n+1) = shift (r n) (b n) := rfl
  have mr : StrictMono r := strictMono_nat_of_lt_succ (fun n => by
    rw [rb]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
  have mb : StrictMono b := strictMono_nat_of_lt_succ (fun n => by
    rw [bb]; exact shift_lt _ _)
  have br : ∀ n, b n ≤ r n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => rw [rb,bb]; exact le_max_right _ _
  have b0 : b 0 = 2 := rfl
  refine ⟨fun i => f (h (r i)), b, mf.comp (mh.comp mr), mb, ?_, ?_⟩
  · intro i j hij
    cases j with
    | zero => omega
    | succ j =>
      rw [bb]
      exact shift_prime (r j) (b j) (r i) (mr.monotone (by omega))
  · intro i j hji
    have bj : 1 < b j := by have := mb.monotone (Nat.zero_le j); omega
    have small : b j ≤ h (r i) + 2 := by
      have h₁ := mb.monotone hji
      have h₂ := br i
      have h₃ := mh.le_apply (x := r i)
      omega
    have div : b j ∣ f (h (r i)) := Nat.dvd_factorial (by omega) small
    have divsum := Nat.dvd_add div (dvd_refl (b j))
    have pos : 0 < f (h (r i)) := Nat.factorial_pos _
    change 1 < f (h (r i)) + b j ∧ ¬ Nat.Prime (f (h (r i)) + b j)
    exact ⟨by omega, Nat.not_prime_of_dvd_of_lt divsum bj (by omega)⟩
end OMA.R_mo_496898_R1
