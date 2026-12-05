import OMAStatements.S_mo_154600

namespace ZetaAux
open OMA.S_mo_154600

def nxt : Fin 3 → Bool → Fin 3
  | 2, _ => 2
  | 0, true => 2
  | 0, false => 1
  | 1, _ => 0

def aut : BuchiAutomaton Bool 3 where
  init := {0}
  trans q a := {nxt q a}
  acc := {2}

def wd (m : ℕ) : ℕ → Bool := fun n => decide (n = m)

def tgt (m n : ℕ) : Fin 3 := if m % 2 = 0 ∧ m < n then 2 else if n % 2 = 0 then 0 else 1

lemma step (m n : ℕ) : nxt (tgt m n) (wd m n) = tgt m (n + 1) := by
  unfold tgt wd
  by_cases hA : m % 2 = 0 ∧ m < n
  · rw [if_pos hA, if_pos (show m % 2 = 0 ∧ m < n + 1 from ⟨hA.1, by omega⟩)]
    rfl
  · rw [if_neg hA]
    by_cases h1 : n = m
    · subst h1
      by_cases h3 : n % 2 = 0
      · rw [if_pos h3, if_pos (show n % 2 = 0 ∧ n < n + 1 from ⟨h3, by omega⟩)]
        simp [nxt]
      · rw [if_neg h3, if_neg (show ¬ (n % 2 = 0 ∧ n < n + 1) by omega),
          if_pos (show (n + 1) % 2 = 0 by omega)]
        simp [nxt]
    · have hB : ¬ (m % 2 = 0 ∧ m < n + 1) := by omega
      rw [if_neg hB]
      by_cases h3 : n % 2 = 0
      · rw [if_pos h3, if_neg (show ¬ ((n + 1) % 2 = 0) by omega)]
        simp [h1, nxt]
      · rw [if_neg h3, if_pos (show (n + 1) % 2 = 0 by omega)]
        simp [nxt]

lemma tgt_run (m : ℕ) : IsRun aut (wd m) (tgt m) := by
  refine ⟨?_, fun n => ?_⟩
  · simp [aut, tgt]
  · simp [aut, step]

lemma run_unique (m : ℕ) (ρ : ℕ → Fin 3) (h : IsRun aut (wd m) ρ) : ∀ n, ρ n = tgt m n := by
  intro n
  induction n with
  | zero => have := h.1; simp [aut] at this; simp [this, tgt]
  | succ n ih =>
    have := h.2 n
    simp only [aut, Set.mem_singleton_iff] at this
    rw [this, ih, step]

lemma accepts_iff (m : ℕ) : Accepts aut (wd m) ↔ m % 2 = 0 := by
  constructor
  · rintro ⟨ρ, hρ, hacc⟩
    obtain ⟨n, -, hn⟩ := hacc 0
    rw [run_unique m ρ hρ n] at hn
    simp only [aut, tgt, Set.mem_singleton_iff] at hn
    by_contra hm
    split_ifs at hn with h1 h2 <;> simp_all
  · intro hm
    refine ⟨tgt m, tgt_run m, fun N => ⟨N + m + 1, by omega, ?_⟩⟩
    simp only [aut, tgt, Set.mem_singleton_iff]
    rw [if_pos ⟨hm, by omega⟩]

end ZetaAux

open ZetaAux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154600.main) := by
  intro h
  obtain ⟨k, hk⟩ := h Bool 3
  have hne : wd k ≠ wd (k + 1) := by
    intro he
    have := congrFun he k
    simp [wd] at this
  have hsim : OMA.S_mo_154600.SimInf k (wd k) (wd (k + 1)) := by
    refine ⟨fun j hj => ?_, ?_⟩
    · simp only [wd]
      have h1 : j ≠ k := by omega
      have h2 : j ≠ k + 1 := by omega
      simp [h1, h2]
    · ext w
      constructor
      · intro hw N
        obtain ⟨p, hp, hpw⟩ := hw (N + k + 2)
        refine ⟨p, by omega, fun j => ?_⟩
        rw [← hpw j]
        have h1 : p + (j : ℕ) ≠ k := by omega
        have h2 : p + (j : ℕ) ≠ k + 1 := by omega
        simp [wd, h1, h2]
      · intro hw N
        obtain ⟨p, hp, hpw⟩ := hw (N + k + 2)
        refine ⟨p, by omega, fun j => ?_⟩
        rw [← hpw j]
        have h1 : p + (j : ℕ) ≠ k := by omega
        have h2 : p + (j : ℕ) ≠ k + 1 := by omega
        simp [wd, h1, h2]
  have hsep : OMA.S_mo_154600.Separates aut (wd k) (wd (k + 1)) := by
    unfold OMA.S_mo_154600.Separates
    rw [accepts_iff, accepts_iff]
    omega
  have := hk (wd k) (wd (k + 1)) hne hsim 3 aut hsep
  omega
