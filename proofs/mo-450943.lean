import OMAStatements.S_mo_450943
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450943.main := by
  let u (v : ℕ) : ℤ := 64 * v + 13
  let fam (v : ℕ) : ℤ × ℤ := (9 * u v ^ 4 + 8 * u v, 27 * u v ^ 6 + 36 * u v ^ 3 + 8)
  have hinj : Function.Injective fam := .of_comp (f := Prod.fst) <| StrictMono.injective fun a b (h : a < b) => by
    dsimp [fam, u]; gcongr
  refine Set.infinite_of_injective_forall_mem hinj fun v =>
    ⟨by intro h; linarith [show (0 : ℤ) ≤ (fam v).2 by dsimp [fam, u]; positivity],
      -9 * (12288 * (v : ℤ) ^ 3 + 7488 * (v : ℤ) ^ 2 + 1521 * v + 103),
      by intro h; linarith [show (0 : ℤ) < 12288 * (v : ℤ) ^ 3 + 7488 * (v : ℤ) ^ 2 + 1521 * v + 103 by positivity],
      by dsimp [fam, u]; ring⟩
