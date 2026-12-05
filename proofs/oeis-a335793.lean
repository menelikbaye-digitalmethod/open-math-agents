import OMAStatements.S_oeis_a335793

namespace OMA.S_oeis_a335793

private def advance : ℕ → State → State
  | 0, x => x
  | k + 1, x => advance k (step x)

private theorem run_add (n k : ℕ) : run (n + k) = advance k (run n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      change run (n + k + 1) = advance k (step (run n))
      rw [show n + k + 1 = (n + 1) + k by omega, ih]
      rfl

private theorem trace0 (x : State) :
    observe x = x.s := rfl

private theorem trace1 (x : State) :
    observe (advance 1 x) = x.a + x.b + x.c + x.initial := by
  change observe (advance 0 (step x)) = _
  calc
    _ = (step x).s := trace0 (step x)
    _ = _ := by simp only [step] <;> ring

private theorem trace2 (x : State) :
    observe (advance 2 x) = 3 * x.a + 4 * x.b + 3 * x.c + x.d + x.e + x.f + x.g + 3 * x.initial := by
  change observe (advance 1 (step x)) = _
  calc
    _ = (step x).a + (step x).b + (step x).c + (step x).initial := trace1 (step x)
    _ = _ := by simp only [step] <;> ring

private theorem trace3 (x : State) :
    observe (advance 3 x) = 11 * x.a + 14 * x.b + 9 * x.c + 5 * x.d + 5 * x.e + 5 * x.f + 5 * x.g + 11 * x.initial := by
  change observe (advance 2 (step x)) = _
  calc
    _ = 3 * (step x).a + 4 * (step x).b + 3 * (step x).c + (step x).d + (step x).e + (step x).f + (step x).g + 3 * (step x).initial := trace2 (step x)
    _ = _ := by simp only [step] <;> ring

private theorem trace4 (x : State) :
    observe (advance 4 x) = 41 * x.a + 50 * x.b + 31 * x.c + 19 * x.d + 19 * x.e + 19 * x.f + 19 * x.g + 41 * x.initial := by
  change observe (advance 3 (step x)) = _
  calc
    _ = 11 * (step x).a + 14 * (step x).b + 9 * (step x).c + 5 * (step x).d + 5 * (step x).e + 5 * (step x).f + 5 * (step x).g + 11 * (step x).initial := trace3 (step x)
    _ = _ := by simp only [step] <;> ring

end OMA.S_oeis_a335793

open OMA.S_oeis_a335793

theorem OMA.solution : type_of% @OMA.S_oeis_a335793.main := by
  intro n
  change observe (run (n + 4)) = 5 * observe (run (n + 3)) - 6 * observe (run (n + 2)) + 4 * observe (run (n + 1))
  rw [run_add n 4, run_add n 3, run_add n 2, run_add n 1]
  change observe (advance 4 (run n)) = 5 * observe (advance 3 (run n)) - 6 * observe (advance 2 (run n)) + 4 * observe (advance 1 (run n))
  simp only [trace4, trace3, trace2, trace1]
  <;> ring
