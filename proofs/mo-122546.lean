import OMAStatements.S_mo_122546

-- Problem: containment of NFA languages is not preserved by Büchi acceptance (MathOverflow 122546)
-- Upstream: formal-conjectures statements/mo-122546.lean (declaration OMA.S_mo_122546.main)
-- Credit: @yhay81
-- One letter, states false (start) and true (accepting). A always moves to true, so L(A) = a⁺ and
-- A accepts a^ω. B may stay in false or move to true, where it is stuck, so L(B) = a⁺ too, but no
-- run of B on a^ω can ever enter true, so B does not accept a^ω.

namespace OMA.P122546

/-- `A`: from any state, read the letter and go to the accepting state `true`. -/
def A : NFA Unit Bool where
  step := fun _ _ => {true}
  start := {false}
  accept := {true}

/-- `B`: from `false` go to either state; from `true` there is no transition. -/
def B : NFA Unit Bool where
  step := fun s _ => if s then ∅ else Set.univ
  start := {false}
  accept := {true}

theorem B_acc : ∀ (x : List Unit) (S : Set Bool), false ∈ S → true ∈ S → x ∈ B.acceptsFrom S := by
  intro x
  induction x with
  | nil => intro S _ ht; exact (NFA.nil_mem_acceptsFrom B).2 ⟨true, ht, rfl⟩
  | cons a x ih =>
    intro S hf _
    rw [NFA.cons_mem_acceptsFrom B]
    apply ih
    · exact NFA.mem_stepSet.2 ⟨false, hf, by simp [B]⟩
    · exact NFA.mem_stepSet.2 ⟨false, hf, by simp [B]⟩

end OMA.P122546

open OMA.P122546 in
theorem OMA.solution : type_of% @OMA.S_mo_122546.main := by
  refine ⟨Unit, Bool, Bool, inferInstance, inferInstance, inferInstance, A, B, ?_, ?_⟩
  · intro x hx
    cases x with
    | nil =>
      rw [NFA.mem_accepts, NFA.evalFrom_nil] at hx
      obtain ⟨s, hs, hs'⟩ := hx
      simp [A] at hs hs'
      rw [hs] at hs'
      exact absurd hs' (by decide)
    | cons a x =>
      rw [NFA.accepts_eq_acceptsFrom_start, NFA.cons_mem_acceptsFrom B]
      exact B_acc x _ (NFA.mem_stepSet.2 ⟨false, rfl, by simp [B]⟩)
        (NFA.mem_stepSet.2 ⟨false, rfl, by simp [B]⟩)
  · intro hall
    obtain ⟨r, h0, hstep, hacc⟩ := hall (fun _ => ())
      (Exists.intro (fun n => decide (n ≠ 0)) ⟨by simp [A], fun n => by simp [A], fun N =>
        ⟨N + 1, by omega, by simp [A]⟩⟩)
    have hr : ∀ n, r n = false := by
      intro n
      induction n with
      | zero => simpa [B] using h0
      | succ n ih =>
        have := hstep n
        rw [ih] at this
        cases h : r (n + 1)
        · rfl
        · have h1 := hstep (n + 1)
          rw [h] at h1
          simp [B] at h1
    obtain ⟨n, -, hn⟩ := hacc 0
    rw [hr n] at hn
    simp [B] at hn
