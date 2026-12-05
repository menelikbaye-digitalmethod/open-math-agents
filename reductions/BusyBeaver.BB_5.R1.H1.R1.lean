import OMAReductions.R_BusyBeaver_BB_5_R1
import Mathlib.Tactic

/-!
Reduction R1 of BusyBeaver.BB_5.R1.H1 (TNF branch M 0 0 = 0RB for 5-state Busy Beaver):
1. Resolves undefined and halting transitions at M 1 0 (halting in 1 or 2 steps, ≤ 47,176,870).
2. Proves non-halting (¬ M.IsHalting) for all five degenerate step-2 loops/runners on the all-zero
   tape: right runners M 1 0 = (1, b, R) for b ∈ {0, 1}, left blank runner M 1 0 = (1, 0, L),
   alternating right blank runner M 1 0 = (0, 0, R), and exact period-2 oscillator M 1 0 = (0, 0, L).
3. Applies state-permutation symmetry Equiv.swap 2 q (fixing states 0 and 1) to canonicalize any
   newly visited state q ∈ {2, 3, 4} at M 1 0 to state 2, partitioning the 7 surviving canonical
   depth-2 TNF configurations into four disjoint regimes H1..H4.
-/

section
namespace BB5Branch0RB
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

lemma step1_cfg (M : Machine (Fin 2) (Fin 5)) (a₀ : Fin 2)
    (h00 : M 0 0 = some (some 1, Stmt.write a₀ Dir.right)) :
    M.multiStep (Machine.init []) 1 =
      some ⟨some 1, ⟨0, (default : ListBlank (Fin 2)).cons a₀, default⟩⟩ := by
  have hhead : (Tape.mk₁ ([] : List (Fin 2))).head = (0 : Fin 2) := rfl
  have hdef : (default : Fin 5) = (0 : Fin 5) := rfl
  simp only [Machine.multiStep_one, Machine.step, Machine.init, hdef, hhead, h00, Option.map_some]
  rfl

lemma not_halting_right_runner_B (M : Machine (Fin 2) (Fin 5)) (a₀ b : Fin 2)
    (h00 : M 0 0 = some (some 1, Stmt.write a₀ Dir.right))
    (h10 : M 1 0 = some (some 1, Stmt.write b Dir.right)) : ¬ M.IsHalting := by
  rw [Machine.not_isHalting_iff_forall_isSome_multiStep]
  have hinv : ∀ n : ℕ, M.multiStep (Machine.init []) (n + 1) =
      some ⟨some 1, ⟨0, ListBlank.append (List.replicate n b) ((default : ListBlank (Fin 2)).cons a₀), default⟩⟩ := by
    intro n
    induction n with
    | zero => exact step1_cfg M a₀ h00
    | succ n ih =>
      rw [Machine.multiStep_succ, ih]
      simp only [Option.bind_some, Machine.step, h10, Option.map_some, Tape.write, Tape.move,
        head_default_fin2, tail_default_fin2]
      rfl
  intro n
  rw [hinv n]
  rfl

lemma not_halting_left_zero_runner_B (M : Machine (Fin 2) (Fin 5))
    (h00 : M 0 0 = some (some 1, Stmt.write 0 Dir.right))
    (h10 : M 1 0 = some (some 1, Stmt.write 0 Dir.left)) : ¬ M.IsHalting := by
  rw [Machine.not_isHalting_iff_forall_isSome_multiStep]
  have h1 := step1_cfg M 0 h00
  have h2 : M.multiStep (Machine.init []) 2 =
      some ⟨some 1, ⟨0, default, (default : ListBlank (Fin 2)).cons 0⟩⟩ := by
    rw [Machine.multiStep_succ, h1]
    simp only [Option.bind_some, Machine.step, h10, Option.map_some, Tape.write, Tape.move,
      ListBlank.head_cons, ListBlank.tail_cons]
  have hinv : ∀ n : ℕ, M.multiStep (Machine.init []) (n + 2) =
      some ⟨some 1, ⟨0, default, ListBlank.append (List.replicate (n + 1) 0) default⟩⟩ := by
    intro n
    induction n with
    | zero => exact h2
    | succ n ih =>
      change M.multiStep (Machine.init []) ((n + 2) + 1) = _
      rw [Machine.multiStep_succ, ih]
      simp only [Option.bind_some, Machine.step, h10, Option.map_some, Tape.write, Tape.move,
        head_default_fin2, tail_default_fin2]
      rfl
  intro m
  rcases m with _ | n
  · rw [show 0 + 1 = 1 by rfl, h1]; rfl
  · rw [show n + 1 + 1 = n + 2 by omega, hinv n]; rfl

lemma not_halting_alt_right_runner (M : Machine (Fin 2) (Fin 5))
    (h00 : M 0 0 = some (some 1, Stmt.write 0 Dir.right))
    (h10 : M 1 0 = some (some 0, Stmt.write 0 Dir.right)) : ¬ M.IsHalting := by
  rw [Machine.not_isHalting_iff_forall_isSome_multiStep]
  have hpair : ∀ n : ℕ,
      M.multiStep (Machine.init []) (2 * n) =
        some ⟨some 0, ⟨0, ListBlank.append (List.replicate (2 * n) 0) default, default⟩⟩ ∧
      M.multiStep (Machine.init []) (2 * n + 1) =
        some ⟨some 1, ⟨0, ListBlank.append (List.replicate (2 * n + 1) 0) default, default⟩⟩ := by
    intro n
    induction n with
    | zero =>
      refine ⟨rfl, ?_⟩
      simpa using step1_cfg M 0 h00
    | succ n ih =>
      obtain ⟨_, ih1⟩ := ih
      have heven : M.multiStep (Machine.init []) (2 * (n + 1)) =
          some ⟨some 0, ⟨0, ListBlank.append (List.replicate (2 * (n + 1)) 0) default, default⟩⟩ := by
        change M.multiStep (Machine.init []) ((2 * n + 1) + 1) = _
        rw [Machine.multiStep_succ, ih1]
        simp only [Option.bind_some, Machine.step, h10, Option.map_some, Tape.write, Tape.move,
          head_default_fin2, tail_default_fin2]
        rfl
      have hodd : M.multiStep (Machine.init []) (2 * (n + 1) + 1) =
          some ⟨some 1, ⟨0, ListBlank.append (List.replicate (2 * (n + 1) + 1) 0) default, default⟩⟩ := by
        rw [Machine.multiStep_succ, heven]
        simp only [Option.bind_some, Machine.step, h00, Option.map_some, Tape.write, Tape.move,
          head_default_fin2, tail_default_fin2]
        rfl
      exact ⟨heven, hodd⟩
  intro m
  rcases Nat.even_or_odd (m + 1) with ⟨n, hm⟩ | ⟨n, hm⟩
  · rw [hm, show n + n = 2 * n by omega, (hpair n).1]; rfl
  · rw [hm, (hpair n).2]; rfl

lemma not_halting_oscillator_AB (M : Machine (Fin 2) (Fin 5))
    (h00 : M 0 0 = some (some 1, Stmt.write 0 Dir.right))
    (h10 : M 1 0 = some (some 0, Stmt.write 0 Dir.left)) : ¬ M.IsHalting := by
  rw [Machine.not_isHalting_iff_forall_isSome_multiStep]
  let c1 : Cfg (Fin 2) (Fin 5) := ⟨some 1, ⟨0, (default : ListBlank (Fin 2)).cons 0, default⟩⟩
  let c2 : Cfg (Fin 2) (Fin 5) := ⟨some 0, ⟨0, default, (default : ListBlank (Fin 2)).cons 0⟩⟩
  have hpair : ∀ n : ℕ,
      M.multiStep (Machine.init []) (2 * n + 1) = some c1 ∧
      M.multiStep (Machine.init []) (2 * n + 2) = some c2 := by
    intro n
    induction n with
    | zero =>
      have s1 : M.multiStep (Machine.init []) 1 = some c1 := step1_cfg M 0 h00
      have s2 : M.multiStep (Machine.init []) 2 = some c2 := by
        rw [Machine.multiStep_succ, s1]
        simp only [c1, c2, Option.bind_some, Machine.step, h10, Option.map_some, Tape.write,
          Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
      exact ⟨s1, s2⟩
    | succ n ih =>
      obtain ⟨_, ih2⟩ := ih
      have s1 : M.multiStep (Machine.init []) (2 * (n + 1) + 1) = some c1 := by
        change M.multiStep (Machine.init []) ((2 * n + 2) + 1) = some c1
        rw [Machine.multiStep_succ, ih2]
        simp only [c1, c2, Option.bind_some, Machine.step, h00, Option.map_some, Tape.write,
          Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
      have s2 : M.multiStep (Machine.init []) (2 * (n + 1) + 2) = some c2 := by
        change M.multiStep (Machine.init []) ((2 * (n + 1) + 1) + 1) = some c2
        rw [Machine.multiStep_succ, s1]
        simp only [c1, c2, Option.bind_some, Machine.step, h10, Option.map_some, Tape.write,
          Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
      exact ⟨s1, s2⟩
  intro m
  rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [show n + n + 1 = 2 * n + 1 by omega, (hpair n).1]; rfl
  · rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega, (hpair n).2]; rfl

theorem canonicalize_step2 {M : Machine (Fin 2) (Fin 5)} {q : Fin 5} {b : Fin 2} {d : Dir}
    (h00 : M 0 0 = some (some 1, Stmt.write 0 Dir.right))
    (h10 : M 1 0 = some (some q, Stmt.write b d))
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    ∃ M' : Machine (Fin 2) (Fin 5),
      M' 0 0 = some (some 1, Stmt.write 0 Dir.right) ∧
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

end BB5Branch0RB
end

namespace OMA.R_BusyBeaver_BB_5_R1_H1_R1
open Turing Turing.BusyBeaver BusyBeaver

/-- TNF branch `0RB` with `M 1 0 ∈ {1RA, 1LA}` (writes `1` and returns to state `0`). -/
def H1 : Prop :=
  ∀ (M : Machine (Fin 2) (Fin 5)),
    M 0 0 = some (some 1, Stmt.write 0 Dir.right) →
    (M 1 0 = some (some 0, Stmt.write 1 Dir.right) ∨
     M 1 0 = some (some 0, Stmt.write 1 Dir.left)) →
    M.IsHalting → ∀ k : ℕ, M.haltingNumber = k → k ≤ 47176870

/-- TNF branch `0RB` with `M 1 0 = 1LB` (writes `1`, moves left in state `1`). -/
def H2 : Prop :=
  ∀ (M : Machine (Fin 2) (Fin 5)),
    M 0 0 = some (some 1, Stmt.write 0 Dir.right) →
    M 1 0 = some (some 1, Stmt.write 1 Dir.left) →
    M.IsHalting → ∀ k : ℕ, M.haltingNumber = k → k ≤ 47176870

/-- TNF branch `0RB` with `M 1 0 ∈ {0RC, 1RC}` (transitions right into canonical state `2`). -/
def H3 : Prop :=
  ∀ (M : Machine (Fin 2) (Fin 5)),
    M 0 0 = some (some 1, Stmt.write 0 Dir.right) →
    (M 1 0 = some (some 2, Stmt.write 0 Dir.right) ∨
     M 1 0 = some (some 2, Stmt.write 1 Dir.right)) →
    M.IsHalting → ∀ k : ℕ, M.haltingNumber = k → k ≤ 47176870

/-- TNF branch `0RB` with `M 1 0 ∈ {0LC, 1LC}` (transitions left into canonical state `2`). -/
def H4 : Prop :=
  ∀ (M : Machine (Fin 2) (Fin 5)),
    M 0 0 = some (some 1, Stmt.write 0 Dir.right) →
    (M 1 0 = some (some 2, Stmt.write 0 Dir.left) ∨
     M 1 0 = some (some 2, Stmt.write 1 Dir.left)) →
    M.IsHalting → ∀ k : ℕ, M.haltingNumber = k → k ≤ 47176870

theorem main : H1 → H2 → H3 → H4 → OMA.R_BusyBeaver_BB_5_R1.H1 := by
  intro h1 h2 h3 h4 M h00 hhalt k hk
  have hs1 := BB5Branch0RB.step1_cfg M 0 h00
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
          some ⟨none, ((⟨0, (default : ListBlank (Fin 2)).cons 0, default⟩ : Tape (Fin 2)).write b).move d⟩ := by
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
        fin_cases b
        · cases d with
          | left => exact False.elim (BB5Branch0RB.not_halting_oscillator_AB M h00 h10 hhalt)
          | right => exact False.elim (BB5Branch0RB.not_halting_alt_right_runner M h00 h10 hhalt)
        · cases d with
          | left => exact h1 M h00 (Or.inr h10) hhalt k hk
          | right => exact h1 M h00 (Or.inl h10) hhalt k hk
      · by_cases hq1 : q = 1
        · subst hq1
          cases d with
          | right => exact False.elim (BB5Branch0RB.not_halting_right_runner_B M 0 b h00 h10 hhalt)
          | left =>
            fin_cases b
            · exact False.elim (BB5Branch0RB.not_halting_left_zero_runner_B M h00 h10 hhalt)
            · exact h2 M h00 h10 hhalt k hk
        · obtain ⟨M', hM'00, hM'10, hM'halt, hM'num⟩ :=
            BB5Branch0RB.canonicalize_step2 h00 h10 hq0 hq1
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

end OMA.R_BusyBeaver_BB_5_R1_H1_R1
