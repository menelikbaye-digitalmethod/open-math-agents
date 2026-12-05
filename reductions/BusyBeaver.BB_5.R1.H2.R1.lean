import OMAReductions.R_BusyBeaver_BB_5_R1
import Mathlib.Tactic

/-!
Reduction R1 of BusyBeaver.BB_5.R1.H2 (TNF branch M 0 0 = 1RB for 5-state Busy Beaver):
1. Resolves undefined and halting transitions at M 1 0 (halting in 1 or 2 steps, ≤ 47,176,870).
2. Proves non-halting (¬ M.IsHalting) for both right-moving state-1 blank runners
   M 1 0 = (1, 0, R) and M 1 0 = (1, 1, R).
3. Applies state-permutation symmetry Equiv.swap 2 q (fixing states 0 and 1) to canonicalize any
   newly visited state q ∈ {2, 3, 4} at M 1 0 to state 2, partitioning the 10 surviving canonical
   depth-2 TNF configurations into four disjoint regimes H1..H4 (with the Marxen-Buntrock champion
   in H3).
-/

section
namespace BB5Branch1RB
open Turing Turing.BusyBeaver BusyBeaver

private lemma head_default_fin2 : (default : ListBlank (Fin 2)).head = (0 : Fin 2) := rfl
private lemma tail_default_fin2 : (default : ListBlank (Fin 2)).tail = (default : ListBlank (Fin 2)) := rfl

private lemma perm_states (M : Machine (Fin 2) (Fin 5)) (e : Equiv.Perm (Fin 5)) (he0 : e 0 = 0) :
    ∃ M' : Machine (Fin 2) (Fin 5),
      (∀ q t, M' q t = (M (e.symm q) t).map fun (q', cmd) => (q'.map e, cmd)) ∧
      (M'.IsHalting ↔ M.IsHalting) ∧
      M'.haltingNumber = M.haltingNumber := by
  let conf (s : Cfg (Fin 2) (Fin 5)) : Cfg (Fin 2) (Fin 5) := ⟨s.q.map e, s.tape⟩
  let M' : Machine (Fin 2) (Fin 5) := fun q t =>
    (M (e.symm q) t).map fun (q', cmd) => (q'.map e, cmd)
  have step (s : Cfg (Fin 2) (Fin 5)) : M'.step (conf s) = (M.step s).map conf := by
    obtain ⟨q, T⟩ := s
    cases q with
    | none => rfl
    | some q =>
      simp only [Machine.step, conf, Option.map_some, M', Equiv.symm_apply_apply]
      cases hM : M q T.head with
      | none => rfl
      | some z =>
        obtain ⟨q', ⟨a, d⟩⟩ := z
        rfl
  have start : conf (Machine.init []) = Machine.init [] := by
    simp [conf, Machine.init, he0]
  have trace (k : ℕ) : M'.multiStep (Machine.init []) k = (M.multiStep (Machine.init []) k).map conf := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
      cases he : M.multiStep (Machine.init []) k with
      | none => rfl
      | some s => exact step s
  have stops (k : ℕ) : M'.HaltsAfter (Machine.init []) k ↔ M.HaltsAfter (Machine.init []) k := by
    simp only [Machine.HaltsAfter, trace, Option.map_eq_none_iff]
  refine ⟨M', fun _ _ => rfl, ?_, ?_⟩
  · simp only [Machine.isHalting_iff_exists_haltsAt, stops]
  · unfold Machine.haltingNumber
    congr 1
    ext x
    constructor <;> rintro ⟨k, hk, rfl⟩
    · exact ⟨k, (stops k).mp hk, rfl⟩
    · exact ⟨k, (stops k).mpr hk, rfl⟩

lemma step1_cfg (M : Machine (Fin 2) (Fin 5))
    (h00 : M 0 0 = some (some 1, Stmt.write 1 Dir.right)) :
    M.multiStep (Machine.init []) 1 =
      some ⟨some 1, ⟨0, (default : ListBlank (Fin 2)).cons 1, default⟩⟩ := by
  have hhead : (Tape.mk₁ ([] : List (Fin 2))).head = (0 : Fin 2) := rfl
  have hdef : (default : Fin 5) = (0 : Fin 5) := rfl
  simp only [Machine.multiStep_one, Machine.step, Machine.init, hdef, hhead, h00, Option.map_some]
  rfl

lemma not_halting_right_runner_B (M : Machine (Fin 2) (Fin 5)) (b : Fin 2)
    (h00 : M 0 0 = some (some 1, Stmt.write 1 Dir.right))
    (h10 : M 1 0 = some (some 1, Stmt.write b Dir.right)) : ¬ M.IsHalting := by
  rw [Machine.not_isHalting_iff_forall_isSome_multiStep]
  have hinv : ∀ n : ℕ, M.multiStep (Machine.init []) (n + 1) =
      some ⟨some 1, ⟨0, ListBlank.append (List.replicate n b) ((default : ListBlank (Fin 2)).cons 1), default⟩⟩ := by
    intro n
    induction n with
    | zero => exact step1_cfg M h00
    | succ n ih =>
      rw [Machine.multiStep_succ, ih]
      simp only [Option.bind_some, Machine.step, h10, Option.map_some, Tape.write, Tape.move,
        head_default_fin2, tail_default_fin2]
      rfl
  intro n
  rw [hinv n]
  rfl

theorem canonicalize_step2 {M : Machine (Fin 2) (Fin 5)} {q : Fin 5} {b : Fin 2} {d : Dir}
    (h00 : M 0 0 = some (some 1, Stmt.write 1 Dir.right))
    (h10 : M 1 0 = some (some q, Stmt.write b d))
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    ∃ M' : Machine (Fin 2) (Fin 5),
      M' 0 0 = some (some 1, Stmt.write 1 Dir.right) ∧
      M' 1 0 = some (some 2, Stmt.write b d) ∧
      (M'.IsHalting ↔ M.IsHalting) ∧
      M'.haltingNumber = M.haltingNumber := by
  let e : Equiv.Perm (Fin 5) := Equiv.swap (2 : Fin 5) q
  have he0 : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hq0.symm
  have he1 : e 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hq1.symm
  have hes0 : e.symm 0 = 0 := by rw [Equiv.symm_apply_eq]; exact he0.symm
  have hes1 : e.symm 1 = 1 := by rw [Equiv.symm_apply_eq]; exact he1.symm
  obtain ⟨M', hM'_eq, hM'_halt, hM'_num⟩ := perm_states M e he0
  refine ⟨M', ?_, ?_, hM'_halt, hM'_num⟩
  · rw [hM'_eq, hes0, h00]; simp [he1]
  · rw [hM'_eq, hes1, h10]; simp [e]

end BB5Branch1RB
end

namespace OMA.R_BusyBeaver_BB_5_R1_H2_R1
open Turing Turing.BusyBeaver BusyBeaver

/-- TNF branch `1RB` with `M 1 0 ∈ {0RA, 1RA, 0LA, 1LA}` (returns to state `0` at step 2). -/
def H1 : Prop :=
  ∀ (M : Machine (Fin 2) (Fin 5)),
    M 0 0 = some (some 1, Stmt.write 1 Dir.right) →
    (∃ b d, M 1 0 = some (some 0, Stmt.write b d)) →
    M.IsHalting → ∀ k : ℕ, M.haltingNumber = k → k ≤ 47176870

/-- TNF branch `1RB` with `M 1 0 ∈ {0LB, 1LB}` (moves left in state `1` onto the `1` at cell `0`). -/
def H2 : Prop :=
  ∀ (M : Machine (Fin 2) (Fin 5)),
    M 0 0 = some (some 1, Stmt.write 1 Dir.right) →
    (M 1 0 = some (some 1, Stmt.write 0 Dir.left) ∨
     M 1 0 = some (some 1, Stmt.write 1 Dir.left)) →
    M.IsHalting → ∀ k : ℕ, M.haltingNumber = k → k ≤ 47176870

/-- TNF branch `1RB` with `M 1 0 ∈ {0RC, 1RC}` (moves right into canonical state `2`; contains the champion). -/
def H3 : Prop :=
  ∀ (M : Machine (Fin 2) (Fin 5)),
    M 0 0 = some (some 1, Stmt.write 1 Dir.right) →
    (M 1 0 = some (some 2, Stmt.write 0 Dir.right) ∨
     M 1 0 = some (some 2, Stmt.write 1 Dir.right)) →
    M.IsHalting → ∀ k : ℕ, M.haltingNumber = k → k ≤ 47176870

/-- TNF branch `1RB` with `M 1 0 ∈ {0LC, 1LC}` (moves left into canonical state `2`). -/
def H4 : Prop :=
  ∀ (M : Machine (Fin 2) (Fin 5)),
    M 0 0 = some (some 1, Stmt.write 1 Dir.right) →
    (M 1 0 = some (some 2, Stmt.write 0 Dir.left) ∨
     M 1 0 = some (some 2, Stmt.write 1 Dir.left)) →
    M.IsHalting → ∀ k : ℕ, M.haltingNumber = k → k ≤ 47176870

theorem main : H1 → H2 → H3 → H4 → OMA.R_BusyBeaver_BB_5_R1.H2 := by
  intro h1 h2 h3 h4 M h00 hhalt k hk
  have hs1 := BB5Branch1RB.step1_cfg M h00
  cases h10 : M 1 0 with
  | none =>
    have hs2 : M.multiStep (Machine.init []) 2 = none := by
      rw [Machine.multiStep_succ, hs1]
      simp [Machine.step, h10]
    have hnum : M.haltingNumber = (1 : ℕ) := Machine.haltingNumber_def M 1 ⟨_, hs1⟩ hs2
    rw [hnum] at hk
    have hk1 : k = 1 := by exact_mod_cast hk.symm
    omega
  | some z =>
    obtain ⟨q', ⟨b, d⟩⟩ := z
    cases q' with
    | none =>
      have hs2 : M.multiStep (Machine.init []) 2 =
          some ⟨none, ((⟨0, (default : ListBlank (Fin 2)).cons 1, default⟩ : Tape (Fin 2)).write b).move d⟩ := by
        rw [Machine.multiStep_succ, hs1]
        simp [Machine.step, h10]
      have hs3 : M.multiStep (Machine.init []) 3 = none := by
        rw [Machine.multiStep_succ, hs2]
        rfl
      have hnum : M.haltingNumber = (2 : ℕ) := Machine.haltingNumber_def M 2 ⟨_, hs2⟩ hs3
      rw [hnum] at hk
      have hk2 : k = 2 := by exact_mod_cast hk.symm
      omega
    | some q =>
      by_cases hq0 : q = 0
      · subst hq0
        exact h1 M h00 ⟨b, d, h10⟩ hhalt k hk
      · by_cases hq1 : q = 1
        · subst hq1
          cases d with
          | right => exact False.elim (BB5Branch1RB.not_halting_right_runner_B M b h00 h10 hhalt)
          | left =>
            fin_cases b
            · exact h2 M h00 (Or.inl h10) hhalt k hk
            · exact h2 M h00 (Or.inr h10) hhalt k hk
        · obtain ⟨M', hM'00, hM'10, hM'halt, hM'num⟩ :=
            BB5Branch1RB.canonicalize_step2 h00 h10 hq0 hq1
          have hhalt' : M'.IsHalting := hM'halt.mpr hhalt
          have hk' : M'.haltingNumber = k := hM'num.trans hk
          cases d with
          | right =>
            fin_cases b
            · exact h3 M' hM'00 (Or.inl hM'10) hhalt' k hk'
            · exact h3 M' hM'00 (Or.inr hM'10) hhalt' k hk'
          | left =>
            fin_cases b
            · exact h4 M' hM'00 (Or.inl hM'10) hhalt' k hk'
            · exact h4 M' hM'00 (Or.inr hM'10) hhalt' k hk'

end OMA.R_BusyBeaver_BB_5_R1_H2_R1
