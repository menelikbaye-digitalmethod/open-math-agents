import OMAStatements.S_opg_stable_set_meeting_all_longest_directed_paths
import Mathlib.Logic.Relation
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Structural Reduction of the Laborde–Payan–Xuong Conjecture via Richardson's Theorem

The Laborde–Payan–Xuong Conjecture (`OMA.S_opg_stable_set_meeting_all_longest_directed_paths.main`,
1983) asserts that every finite loopless digraph has a stable set meeting every longest directed path.

This reduction establishes the following unconditional theorems in Lean 4 before splitting the
remaining open problem into two exact, non-overlapping cases:

1. **Kernel and Reverse-Kernel Absorption**: Every finite loopless digraph having either a
   kernel or a reverse kernel satisfies the conjecture directly.
2. **Richardson's Theorem (1953)**: Every finite loopless digraph with no odd directed cycle has
   a kernel (proved from scratch via sink strongly connected components, walk-parity bipartition,
   odd closed-walk reduction, and strong induction on vertex count).
3. **Path-Critical Core and Weak-Component Decomposition**: Deleting all vertices outside all
   longest directed paths and decomposing into weakly connected components preserves exact
   equivalence with the conjecture.
4. **Complete Resolution of Maximum Path Length `≤ 2`**: Combining Richardson's Theorem with the
   isolation of directed 3-cycles in weakly connected digraphs of maximum directed path length `≤ 2`
   settles all cases with longest directed path length at most `2` (and all orders `≤ 3`).

Consequently, the conjecture reduces without loss of generality to weakly connected, path-critical,
kernel-free, reverse-kernel-free loopless digraphs on `Fin N` (`4 ≤ N`) containing both an odd
directed cycle and a directed path of length `3`, split into:

* `H1`: The **strongly connected** case.
* `H2`: The **non-strongly-connected** case.
-/

namespace OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R1

open OMA.S_opg_stable_set_meeting_all_longest_directed_paths

/-- `H1`: Laborde–Payan–Xuong for **strongly connected**, path-critical, kernel-free,
reverse-kernel-free loopless digraphs on `Fin N` (`4 ≤ N`) containing a directed path of length 3
and an odd directed cycle. -/
def H1 : Prop :=
  ∀ (N : ℕ) (D : Digraph (Fin N)),
    4 ≤ N →
    (∀ v, ¬ D.Adj v v) →
    (∀ u v, Relation.ReflTransGen D.Adj u v) →
    (∀ v : Fin N, ∃ (n : ℕ) (p : Fin (n + 1) → Fin N),
      IsDirectedPath D p ∧
      (∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D q → m ≤ n) ∧
      ∃ i, p i = v) →
    (∃ p : Fin 4 → Fin N, IsDirectedPath D p) →
    (∃ (k : ℕ) (c : Fin (2 * k + 3) → Fin N),
      IsDirectedPath D c ∧ D.Adj (c (Fin.last (2 * k + 2))) (c 0)) →
    (¬ ∃ K : Set (Fin N), K.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ u, u ∉ K → ∃ w ∈ K, D.Adj u w) →
    (¬ ∃ K : Set (Fin N), K.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ u, u ∉ K → ∃ w ∈ K, D.Adj w u) →
    ∃ S : Set (Fin N), S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → Fin N), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D q → m ≤ n) →
        ∃ i, p i ∈ S

/-- `H2`: Laborde–Payan–Xuong for **weakly connected, non-strongly-connected**, path-critical,
kernel-free, reverse-kernel-free loopless digraphs on `Fin N` (`4 ≤ N`) containing a directed path
of length 3 and an odd directed cycle. -/
def H2 : Prop :=
  ∀ (N : ℕ) (D : Digraph (Fin N)),
    4 ≤ N →
    (∀ v, ¬ D.Adj v v) →
    (∀ u v, Relation.EqvGen D.Adj u v) →
    (¬ ∀ u v, Relation.ReflTransGen D.Adj u v) →
    (∀ v : Fin N, ∃ (n : ℕ) (p : Fin (n + 1) → Fin N),
      IsDirectedPath D p ∧
      (∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D q → m ≤ n) ∧
      ∃ i, p i = v) →
    (∃ p : Fin 4 → Fin N, IsDirectedPath D p) →
    (∃ (k : ℕ) (c : Fin (2 * k + 3) → Fin N),
      IsDirectedPath D c ∧ D.Adj (c (Fin.last (2 * k + 2))) (c 0)) →
    (¬ ∃ K : Set (Fin N), K.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ u, u ∉ K → ∃ w ∈ K, D.Adj u w) →
    (¬ ∃ K : Set (Fin N), K.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ u, u ∉ K → ∃ w ∈ K, D.Adj w u) →
    ∃ S : Set (Fin N), S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → Fin N), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D q → m ≤ n) →
        ∃ i, p i ∈ S

section

/-! ### Part 1: Kernel and Reverse-Kernel Absorption -/

private lemma lpx_of_kernel {V : Type*} (D : Digraph V) (K : Set V)
    (hKst : K.Pairwise (fun u v => ¬ D.Adj u v))
    (hKabs : ∀ u, u ∉ K → ∃ w ∈ K, D.Adj u w) :
    ∃ S : Set V, S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → V), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m + 1) → V), IsDirectedPath D q → m ≤ n) →
        ∃ i, p i ∈ S := by
  refine ⟨K, hKst, ?_⟩
  intro n p hp hmax
  by_cases hlast : p (Fin.last n) ∈ K
  · exact ⟨Fin.last n, hlast⟩
  · obtain ⟨w, hwK, hadj⟩ := hKabs (p (Fin.last n)) hlast
    by_cases hmem : ∃ i, p i = w
    · obtain ⟨i, hi⟩ := hmem
      exact ⟨i, hi ▸ hwK⟩
    · exfalso
      let p' : Fin (n + 2) → V := Fin.snoc p w
      have hp' : IsDirectedPath D p' := by
        refine ⟨?_, ?_⟩
        · intro a b
          refine Fin.lastCases ?_ (fun a' => ?_) a <;>
            refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
          · rfl
          · exfalso
            simp only [p', Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact hmem ⟨b', hab.symm⟩
          · exfalso
            simp only [p', Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact hmem ⟨a', hab⟩
          · simp only [p', Fin.snoc_castSucc] at hab
            exact congrArg Fin.castSucc (hp.1 hab)
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · change D.Adj (p' (Fin.last n).castSucc) (p' (Fin.last (n + 1)))
            simp only [p', Fin.snoc_castSucc, Fin.snoc_last]
            exact hadj
          · change D.Adj (p' i'.castSucc.castSucc) (p' i'.succ.castSucc)
            simp only [p', Fin.snoc_castSucc]
            exact hp.2 i'
      have hle := hmax (n + 1) p' hp'
      omega

private lemma lpx_of_rev_kernel {V : Type*} (D : Digraph V) (K : Set V)
    (hKst : K.Pairwise (fun u v => ¬ D.Adj u v))
    (hKabs : ∀ u, u ∉ K → ∃ w ∈ K, D.Adj w u) :
    ∃ S : Set V, S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → V), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m + 1) → V), IsDirectedPath D q → m ≤ n) →
        ∃ i, p i ∈ S := by
  refine ⟨K, hKst, ?_⟩
  intro n p hp hmax
  by_cases hfirst : p 0 ∈ K
  · exact ⟨0, hfirst⟩
  · obtain ⟨w, hwK, hadj⟩ := hKabs (p 0) hfirst
    by_cases hmem : ∃ i, p i = w
    · obtain ⟨i, hi⟩ := hmem
      exact ⟨i, hi ▸ hwK⟩
    · exfalso
      let p' : Fin (n + 2) → V := Fin.cons w p
      have hp' : IsDirectedPath D p' := by
        refine ⟨?_, ?_⟩
        · intro a b
          refine Fin.cases ?_ (fun a' => ?_) a <;>
            refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
          · rfl
          · exfalso
            simp only [p', Fin.cons_zero, Fin.cons_succ] at hab
            exact hmem ⟨b', hab.symm⟩
          · exfalso
            simp only [p', Fin.cons_zero, Fin.cons_succ] at hab
            exact hmem ⟨a', hab⟩
          · simp only [p', Fin.cons_succ] at hab
            exact congrArg Fin.succ (hp.1 hab)
        · intro i
          refine Fin.cases ?_ (fun i' => ?_) i
          · change D.Adj (p' 0) (p' (Fin.succ 0))
            simp only [p', Fin.cons_zero, Fin.cons_succ]
            exact hadj
          · change D.Adj (p' i'.castSucc.succ) (p' i'.succ.succ)
            simp only [p', Fin.cons_succ]
            exact hp.2 i'
      have hle := hmax (n + 1) p' hp'
      omega

/-! ### Part 2: Directed Walks and Odd Closed Walk Decomposition -/

private lemma walk_snoc_step {V : Type*} {D : Digraph V} {u v x : V} {k : ℕ}
    (w : Fin (k + 1) → V) (hw0 : w 0 = u) (hwl : w (Fin.last k) = v)
    (hwa : ∀ i : Fin k, D.Adj (w i.castSucc) (w i.succ)) (hvx : D.Adj v x) :
    ∃ w' : Fin (k + 2) → V,
      w' 0 = u ∧ w' (Fin.last (k + 1)) = x ∧
      ∀ i : Fin (k + 1), D.Adj (w' i.castSucc) (w' i.succ) := by
  let w' : Fin (k + 2) → V := Fin.snoc w x
  refine ⟨w', ?_, ?_, ?_⟩
  · simpa [w', Fin.snoc_castSucc] using hw0
  · simp [w', Fin.snoc_last]
  · intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · change D.Adj (w' (Fin.last k).castSucc) (w' (Fin.last (k + 1)))
      simp only [w', Fin.snoc_castSucc, Fin.snoc_last, hwl]
      exact hvx
    · change D.Adj (w' i'.castSucc.castSucc) (w' i'.succ.castSucc)
      simp only [w', Fin.snoc_castSucc]
      exact hwa i'

private lemma walk_of_reflTransGen {V : Type*} {D : Digraph V} {u v : V}
    (h : Relation.ReflTransGen D.Adj u v) :
    ∃ (k : ℕ) (w : Fin (k + 1) → V),
      w 0 = u ∧ w (Fin.last k) = v ∧ ∀ i : Fin k, D.Adj (w i.castSucc) (w i.succ) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩
  | @tail b c _ hbc ih =>
    obtain ⟨k, w, hw0, hwl, hwa⟩ := ih
    obtain ⟨w', hw'0, hw'l, hw'a⟩ := walk_snoc_step w hw0 hwl hwa hbc
    exact ⟨k + 1, w', hw'0, hw'l, hw'a⟩

private lemma walk_concat {V : Type*} {D : Digraph V} {u v x : V} {k₁ k₂ : ℕ}
    (w₁ : Fin (k₁ + 1) → V) (h10 : w₁ 0 = u) (h1l : w₁ (Fin.last k₁) = v)
    (h1a : ∀ i : Fin k₁, D.Adj (w₁ i.castSucc) (w₁ i.succ))
    (w₂ : Fin (k₂ + 1) → V) (h20 : w₂ 0 = v) (h2l : w₂ (Fin.last k₂) = x)
    (h2a : ∀ i : Fin k₂, D.Adj (w₂ i.castSucc) (w₂ i.succ)) :
    ∃ w : Fin (k₁ + k₂ + 1) → V,
      w 0 = u ∧ w (Fin.last (k₁ + k₂)) = x ∧
      ∀ i : Fin (k₁ + k₂), D.Adj (w i.castSucc) (w i.succ) := by
  let w : Fin (k₁ + k₂ + 1) → V := fun i =>
    if h : i.val ≤ k₁ then w₁ ⟨i.val, by omega⟩ else w₂ ⟨i.val - k₁, by omega⟩
  refine ⟨w, ?_, ?_, ?_⟩
  · simp [w, h10]
  · by_cases hk2 : k₂ = 0
    · subst hk2
      simp only [w, Fin.val_last, Nat.add_zero, le_refl, ↓reduceDIte]
      have : w₂ 0 = w₂ (Fin.last 0) := rfl
      rw [show (⟨k₁, by omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ from rfl, h1l, ← h20, this, h2l]
    · have hnot : ¬ (k₁ + k₂ ≤ k₁) := by omega
      simp only [w, Fin.val_last, hnot, ↓reduceDIte]
      have heq : (⟨k₁ + k₂ - k₁, by omega⟩ : Fin (k₂ + 1)) = Fin.last k₂ := by
        ext; simp
      rw [heq, h2l]
  · intro i
    by_cases hlt : i.val < k₁
    · have h1 : i.castSucc.val ≤ k₁ := by simp; omega
      have h2 : i.succ.val ≤ k₁ := by simp; omega
      simp only [w, h1, h2, ↓reduceDIte]
      exact h1a ⟨i.val, hlt⟩
    · by_cases heq : i.val = k₁
      · have h1 : i.castSucc.val ≤ k₁ := by simp; omega
        have h2 : ¬ (i.succ.val ≤ k₁) := by simp; omega
        simp only [w, h1, h2, ↓reduceDIte]
        have hidx1 : (⟨i.castSucc.val, by omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ := by
          ext; simp [heq]
        have hidx2 : (⟨i.succ.val - k₁, by omega⟩ : Fin (k₂ + 1)) = (⟨0, by omega⟩ : Fin k₂).succ := by
          ext; simp [heq]
        rw [hidx1, h1l, ← h20, hidx2]
        exact h2a ⟨0, by omega⟩
      · have h1 : ¬ (i.castSucc.val ≤ k₁) := by simp; omega
        have h2 : ¬ (i.succ.val ≤ k₁) := by simp; omega
        simp only [w, h1, h2, ↓reduceDIte]
        have hidx1 : (⟨i.castSucc.val - k₁, by omega⟩ : Fin (k₂ + 1)) = (⟨i.val - k₁, by omega⟩ : Fin k₂).castSucc := by
          ext; simp
        have hidx2 : (⟨i.succ.val - k₁, by omega⟩ : Fin (k₂ + 1)) = (⟨i.val - k₁, by omega⟩ : Fin k₂).succ := by
          ext; simp; omega
        rw [hidx1, hidx2]
        exact h2a ⟨i.val - k₁, by omega⟩

private lemma odd_cycle_of_odd_closed_walk {V : Type*} {D : Digraph V}
    (hloop : ∀ v, ¬ D.Adj v v) :
    ∀ (L : ℕ), L % 2 = 1 →
      (∃ w : Fin (L + 1) → V, w 0 = w (Fin.last L) ∧
        ∀ i : Fin L, D.Adj (w i.castSucc) (w i.succ)) →
      ∃ (k : ℕ) (c : Fin (2 * k + 3) → V),
        IsDirectedPath D c ∧ D.Adj (c (Fin.last (2 * k + 2))) (c 0) := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro hodd ⟨w, hclosed, hwa⟩
    have hL3 : 3 ≤ L := by
      by_contra hlt
      have hL1 : L = 1 := by omega
      subst hL1
      have h01 : D.Adj (w 0) (w (Fin.last 1)) := hwa 0
      rw [← hclosed] at h01
      exact hloop (w 0) h01
    let c : Fin L → V := fun i => w i.castSucc
    by_cases hinj : Function.Injective c
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, L = 2 * k + 3 := ⟨(L - 3) / 2, by omega⟩
      subst hk
      refine ⟨k, c, ⟨hinj, ?_⟩, ?_⟩
      · intro i
        exact hwa i.castSucc
      · have hlast : D.Adj (w (Fin.last (2 * k + 2)).castSucc) (w (Fin.last (2 * k + 3))) :=
          hwa (Fin.last (2 * k + 2))
        rw [← hclosed] at hlast
        exact hlast
    · rw [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hinj
      have hlt_or : i.val < j.val ∨ j.val < i.val := by
        have : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
        omega
      wlog hlt : i.val < j.val generalizing i j
      · exact this j i hij_eq.symm hij_ne.symm (Or.symm hlt_or) (by omega)
      have hij_w : w i.castSucc = w j.castSucc := hij_eq
      let L₁ : ℕ := j.val - i.val
      let L₂ : ℕ := L - L₁
      have hL1_lt : L₁ < L := by omega
      have hL2_lt : L₂ < L := by omega
      by_cases hodd1 : L₁ % 2 = 1
      · refine ih L₁ hL1_lt hodd1 ?_
        let w₁ : Fin (L₁ + 1) → V := fun t => w ⟨i.val + t.val, by omega⟩
        refine ⟨w₁, ?_, ?_⟩
        · have h1 : (⟨i.val + 0, by omega⟩ : Fin (L + 1)) = i.castSucc := by ext; simp
          have h2 : (⟨i.val + L₁, by omega⟩ : Fin (L + 1)) = j.castSucc := by
            ext; simp [L₁]; omega
          change w ⟨i.val + 0, by omega⟩ = w ⟨i.val + L₁, by omega⟩
          rw [h1, h2]
          exact hij_w
        · intro t
          have hstep := hwa ⟨i.val + t.val, by omega⟩
          have h1 : (⟨i.val + t.val, by omega⟩ : Fin L).castSucc = ⟨i.val + t.castSucc.val, by omega⟩ := by
            ext; simp
          have h2 : (⟨i.val + t.val, by omega⟩ : Fin L).succ = ⟨i.val + t.succ.val, by omega⟩ := by
            ext; simp; omega
          rw [h1, h2] at hstep
          exact hstep
      · have hodd2 : L₂ % 2 = 1 := by omega
        refine ih L₂ hL2_lt hodd2 ?_
        let kA : ℕ := L - j.val
        let kB : ℕ := i.val
        have hsum : kA + kB = L₂ := by omega
        let wA : Fin (kA + 1) → V := fun t => w ⟨j.val + t.val, by omega⟩
        let wB : Fin (kB + 1) → V := fun t => w ⟨t.val, by omega⟩
        have hwA0 : wA 0 = w j.castSucc := rfl
        have hwAl : wA (Fin.last kA) = w 0 := by
          change w ⟨j.val + kA, by omega⟩ = w 0
          have : (⟨j.val + kA, by omega⟩ : Fin (L + 1)) = Fin.last L :=
            Fin.ext (by dsimp [kA]; omega)
          rw [this, ← hclosed]
        have hwAa : ∀ t : Fin kA, D.Adj (wA t.castSucc) (wA t.succ) := by
          intro t
          have hstep := hwa ⟨j.val + t.val, by omega⟩
          have h1 : (⟨j.val + t.val, by omega⟩ : Fin L).castSucc = ⟨j.val + t.castSucc.val, by omega⟩ := by
            ext; simp
          have h2 : (⟨j.val + t.val, by omega⟩ : Fin L).succ = ⟨j.val + t.succ.val, by omega⟩ := by
            ext; simp; omega
          rw [h1, h2] at hstep
          exact hstep
        have hwB0 : wB 0 = w 0 := rfl
        have hwBl : wB (Fin.last kB) = w j.castSucc := by
          change w ⟨kB, by omega⟩ = w j.castSucc
          have : (⟨kB, by omega⟩ : Fin (L + 1)) = i.castSucc := by ext; simp [kB]
          rw [this]
          exact hij_w
        have hwBa : ∀ t : Fin kB, D.Adj (wB t.castSucc) (wB t.succ) := by
          intro t
          have hstep := hwa ⟨t.val, by omega⟩
          have h1 : (⟨t.val, by omega⟩ : Fin L).castSucc = ⟨t.castSucc.val, by omega⟩ := by
            ext; simp
          have h2 : (⟨t.val, by omega⟩ : Fin L).succ = ⟨t.succ.val, by omega⟩ := by
            ext; simp
          rw [h1, h2] at hstep
          exact hstep
        obtain ⟨w2, hw20, hw2l, hw2a⟩ :=
          walk_concat wA hwA0 hwAl hwAa wB hwB0 hwBl hwBa
        refine ⟨fun t => w2 ⟨t.val, by omega⟩, ?_, ?_⟩
        · have h1 : (⟨0, by omega⟩ : Fin (kA + kB + 1)) = 0 := rfl
          have h2 : (⟨L₂, by omega⟩ : Fin (kA + kB + 1)) = Fin.last (kA + kB) := by
            ext; simp [hsum]
          change w2 ⟨0, by omega⟩ = w2 ⟨L₂, by omega⟩
          rw [h1, h2, hw20, hw2l]
        · intro t
          have hstep := hw2a ⟨t.val, by omega⟩
          have h1 : (⟨t.val, by omega⟩ : Fin (kA + kB)).castSucc = ⟨t.castSucc.val, by omega⟩ := by
            ext; simp
          have h2 : (⟨t.val, by omega⟩ : Fin (kA + kB)).succ = ⟨t.succ.val, by omega⟩ := by
            ext; simp
          rw [h1, h2] at hstep
          exact hstep

/-! ### Part 3: Richardson's Theorem (1953) -/

private lemma exists_kernel_of_no_odd_cycle :
    ∀ (N : ℕ) (V : Type*) [Fintype V] (D : Digraph V),
      Fintype.card V = N →
      (∀ v, ¬ D.Adj v v) →
      (¬ ∃ (k : ℕ) (c : Fin (2 * k + 3) → V),
        IsDirectedPath D c ∧ D.Adj (c (Fin.last (2 * k + 2))) (c 0)) →
      ∃ K : Set V, K.Pairwise (fun u v => ¬ D.Adj u v) ∧
        ∀ u, u ∉ K → ∃ w ∈ K, D.Adj u w := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V _ D hcard hloop hno_odd
    classical
    by_cases hN : N = 0
    · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp (hcard.trans hN)
      exact ⟨∅, by simp, fun u => (hempty.false u).elim⟩
    · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      -- Sink strongly connected component via minimizing reachable set cardinality
      let R : V → Finset V := fun u => Finset.univ.filter (fun v => Relation.ReflTransGen D.Adj u v)
      have hex_card : ∃ m : ℕ, ∃ u : V, (R u).card = m :=
        ⟨(R (Classical.arbitrary V)).card, Classical.arbitrary V, rfl⟩
      obtain ⟨u₀, hu₀_eq⟩ := Nat.find_spec hex_card
      have hu₀_min : ∀ u : V, (R u₀).card ≤ (R u).card := fun u => by
        rw [hu₀_eq]
        exact Nat.find_min' hex_card ⟨u, rfl⟩
      have hC_closed : ∀ u v : V, u ∈ R u₀ → D.Adj u v → v ∈ R u₀ := by
        intro u v hu hadj
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.tail hadj
      have hC_strong : ∀ u v : V, u ∈ R u₀ → v ∈ R u₀ → Relation.ReflTransGen D.Adj u v := by
        intro u v hu hv
        have hsub : R u ⊆ R u₀ := by
          intro z hz
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hu hz ⊢
          exact hu.trans hz
        have heq : R u = R u₀ := Finset.eq_of_subset_of_card_le hsub (hu₀_min u)
        have hv' : v ∈ R u := heq ▸ hv
        exact (Finset.mem_filter.mp hv').2
      -- Even-distance subset A of the sink SCC R u₀
      have hu₀C : u₀ ∈ R u₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      let A : Set V := {v | v ∈ R u₀ ∧ ∃ (m : ℕ) (w : Fin (2 * m + 1) → V),
        w 0 = u₀ ∧ w (Fin.last (2 * m)) = v ∧
        ∀ i : Fin (2 * m), D.Adj (w i.castSucc) (w i.succ)}
      have hu₀A : u₀ ∈ A := by
        refine ⟨hu₀C, 0, fun _ => u₀, rfl, rfl, fun i => Fin.elim0 i⟩
      have hA_stable : A.Pairwise (fun x y => ¬ D.Adj x y) := by
        intro x hx y hy _ hadj
        obtain ⟨hxC, m₁, w₁, hw10, hw1l, hw1a⟩ := hx
        obtain ⟨hyC, m₂, w₂, hw20, hw2l, hw2a⟩ := hy
        have hback : Relation.ReflTransGen D.Adj y u₀ :=
          hC_strong y u₀ hyC hu₀C
        obtain ⟨ℓ, wb, hwb0, hwbl, hwba⟩ := walk_of_reflTransGen hback
        by_cases hℓ : ℓ % 2 = 0
        · obtain ⟨w1s, hw1s0, hw1sl, hw1sa⟩ := walk_snoc_step w₁ hw10 hw1l hw1a hadj
          obtain ⟨wc, hwc0, hwcl, hwca⟩ :=
            walk_concat w1s hw1s0 hw1sl hw1sa wb hwb0 hwbl hwba
          exact hno_odd (odd_cycle_of_odd_closed_walk hloop (2 * m₁ + 1 + ℓ) (by omega)
            ⟨wc, hwc0.trans hwcl.symm, hwca⟩)
        · obtain ⟨wc, hwc0, hwcl, hwca⟩ :=
            walk_concat w₂ hw20 hw2l hw2a wb hwb0 hwbl hwba
          exact hno_odd (odd_cycle_of_odd_closed_walk hloop (2 * m₂ + ℓ) (by omega)
            ⟨wc, hwc0.trans hwcl.symm, hwca⟩)
      have hA_abs_C : ∀ b : V, b ∈ R u₀ → b ∉ A → ∃ a ∈ A, D.Adj b a := by
        intro b hbC hbnotA
        have hreach : Relation.ReflTransGen D.Adj u₀ b := (Finset.mem_filter.mp hbC).2
        obtain ⟨ℓ, w, hw0, hwl, hwa⟩ := walk_of_reflTransGen hreach
        have hℓ_odd : ℓ % 2 = 1 := by
          by_contra hev
          have hm : ∃ m : ℕ, ℓ = 2 * m := ⟨ℓ / 2, by omega⟩
          obtain ⟨m, rfl⟩ := hm
          exact hbnotA ⟨hbC, m, w, hw0, hwl, hwa⟩
        have hbne : b ≠ u₀ := by
          intro hbu
          exact hbnotA (hbu ▸ hu₀A)
        have hback : Relation.ReflTransGen D.Adj b u₀ := hC_strong b u₀ hbC hu₀C
        obtain ⟨k, wb, hwb0, hwbl, hwba⟩ := walk_of_reflTransGen hback
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          subst hk0'
          exact hbne (hwb0.symm.trans hwbl)
        let a : V := wb ⟨1, by omega⟩
        have hba : D.Adj b a := by
          have h0 : wb (⟨0, hk_pos⟩ : Fin k).castSucc = b := by
            simpa using hwb0
          have h1 : wb (⟨0, hk_pos⟩ : Fin k).succ = a := rfl
          rw [← h0, ← h1]
          exact hwba ⟨0, hk_pos⟩
        refine ⟨a, ⟨hC_closed b a hbC hba, ?_⟩, hba⟩
        obtain ⟨w', hw'0, hw'l, hw'a⟩ := walk_snoc_step w hw0 hwl hwa hba
        obtain ⟨m, hm⟩ : ∃ m : ℕ, ℓ + 1 = 2 * m := ⟨(ℓ + 1) / 2, by omega⟩
        refine ⟨m, fun i => w' ⟨i.val, by omega⟩, ?_, ?_, ?_⟩
        · simpa using hw'0
        · change w' ⟨2 * m, by omega⟩ = a
          rw [show (⟨2 * m, by omega⟩ : Fin (ℓ + 2)) = Fin.last (ℓ + 1) from Fin.ext (by simp [hm])]
          exact hw'l
        · intro i
          have hstep := hw'a ⟨i.val, by omega⟩
          have h1 : (⟨i.val, by omega⟩ : Fin (ℓ + 1)).castSucc = ⟨i.castSucc.val, by omega⟩ := by
            ext; simp
          have h2 : (⟨i.val, by omega⟩ : Fin (ℓ + 1)).succ = ⟨i.succ.val, by omega⟩ := by
            ext; simp
          rw [h1, h2] at hstep
          exact hstep
      -- Remove U = A ∪ N⁻(A) (which contains all of R u₀, hence u₀) and apply IH
      let U : Set V := A ∪ {v | ∃ a ∈ A, D.Adj v a}
      let V' := {v : V // v ∉ U}
      let D' : Digraph V' := ⟨fun x y => D.Adj x.1 y.1⟩
      have hcard_lt : Fintype.card V' < N := by
        rw [← hcard]
        have hlt : (Finset.univ.filter (fun v : V => v ∉ U)).card < (Finset.univ : Finset V).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          have hu₀_mem : u₀ ∈ Finset.univ.filter (fun v : V => v ∉ U) := by
            rw [heq]; exact Finset.mem_univ u₀
          exact (Finset.mem_filter.mp hu₀_mem).2 (Or.inl hu₀A)
        simpa [V', Fintype.card_subtype] using hlt
      have hloop' : ∀ v : V', ¬ D'.Adj v v := fun v => hloop v.1
      have hno_odd' : ¬ ∃ (k : ℕ) (c : Fin (2 * k + 3) → V'),
          IsDirectedPath D' c ∧ D'.Adj (c (Fin.last (2 * k + 2))) (c 0) := by
        rintro ⟨k, c, hc, hback⟩
        exact hno_odd ⟨k, fun i => (c i).1,
          ⟨fun i j hij => hc.1 (Subtype.ext hij), hc.2⟩, hback⟩
      obtain ⟨K', hK'st, hK'abs⟩ :=
        ih (Fintype.card V') hcard_lt V' D' rfl hloop' hno_odd'
      let K : Set V := A ∪ Subtype.val '' K'
      refine ⟨K, ?_, ?_⟩
      · intro x hx y hy hxy
        rcases hx with hxA | ⟨x', hx'K, rfl⟩
        · rcases hy with hyA | ⟨y', hy'K, rfl⟩
          · exact hA_stable hxA hyA hxy
          · intro hadj
            have hyC : y'.1 ∈ R u₀ := hC_closed x y'.1 hxA.1 hadj
            have hyU : y'.1 ∈ U := by
              by_cases hyA : y'.1 ∈ A
              · exact Or.inl hyA
              · exact Or.inr (hA_abs_C y'.1 hyC hyA)
            exact y'.2 hyU
        · rcases hy with hyA | ⟨y', hy'K, rfl⟩
          · intro hadj
            exact x'.2 (Or.inr ⟨y, hyA, hadj⟩)
          · have hne' : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
            exact hK'st hx'K hy'K hne'
      · intro u huK
        by_cases huU : u ∈ U
        · rcases huU with huA | ⟨a, haA, hadj⟩
          · exact (huK (Or.inl huA)).elim
          · exact ⟨a, Or.inl haA, hadj⟩
        · have hu'not : (⟨u, huU⟩ : V') ∉ K' := by
            intro hmem
            exact huK (Or.inr ⟨⟨u, huU⟩, hmem, rfl⟩)
          obtain ⟨w', hw'K, hadj⟩ := hK'abs ⟨u, huU⟩ hu'not
          exact ⟨w'.1, Or.inr ⟨w', hw'K, rfl⟩, hadj⟩

/-! ### Part 4: Resolution of Maximum Path Length ≤ 2 -/

private lemma path4_of_distinct {V : Type*} {D : Digraph V} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : D.Adj a b) (e2 : D.Adj b c) (e3 : D.Adj c d) :
    ∃ p : Fin 4 → V, IsDirectedPath D p := by
  let p : Fin 4 → V := fun i => match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
    | ⟨3, _⟩ => d
  refine ⟨p, ⟨?_, ?_⟩⟩
  · intro x y hxy
    match x, y with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact (hab hxy).elim
    | ⟨1, _⟩, ⟨0, _⟩ => exact (hab hxy.symm).elim
    | ⟨0, _⟩, ⟨2, _⟩ => exact (hac hxy).elim
    | ⟨2, _⟩, ⟨0, _⟩ => exact (hac hxy.symm).elim
    | ⟨0, _⟩, ⟨3, _⟩ => exact (had hxy).elim
    | ⟨3, _⟩, ⟨0, _⟩ => exact (had hxy.symm).elim
    | ⟨1, _⟩, ⟨2, _⟩ => exact (hbc hxy).elim
    | ⟨2, _⟩, ⟨1, _⟩ => exact (hbc hxy.symm).elim
    | ⟨1, _⟩, ⟨3, _⟩ => exact (hbd hxy).elim
    | ⟨3, _⟩, ⟨1, _⟩ => exact (hbd hxy.symm).elim
    | ⟨2, _⟩, ⟨3, _⟩ => exact (hcd hxy).elim
    | ⟨3, _⟩, ⟨2, _⟩ => exact (hcd hxy.symm).elim
  · intro i
    match i with
    | ⟨0, _⟩ => exact e1
    | ⟨1, _⟩ => exact e2
    | ⟨2, _⟩ => exact e3

private lemma lpx_of_weak_no_path3 {V : Type*} (D : Digraph V)
    (hweak : ∀ u v, Relation.EqvGen D.Adj u v)
    (hno3 : ¬ ∃ p : Fin 4 → V, IsDirectedPath D p)
    (hodd : ∃ (k : ℕ) (c : Fin (2 * k + 3) → V),
      IsDirectedPath D c ∧ D.Adj (c (Fin.last (2 * k + 2))) (c 0)) :
    ∃ S : Set V, S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → V), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m + 1) → V), IsDirectedPath D q → m ≤ n) →
        ∃ i, p i ∈ S := by
  obtain ⟨k, c, hc, hback⟩ := hodd
  have hk0 : k = 0 := by
    by_contra hk
    let p : Fin 4 → V := fun i => c ⟨i.val, by omega⟩
    have hp : IsDirectedPath D p := by
      refine ⟨fun i j hij => Fin.ext (by
        have := congrArg Fin.val (hc.1 hij)
        simpa using this), fun i => ?_⟩
      exact hc.2 ⟨i.val, by omega⟩
    exact hno3 ⟨p, hp⟩
  subst hk0
  have hc01 : D.Adj (c 0) (c 1) := hc.2 0
  have hc12 : D.Adj (c 1) (c 2) := hc.2 1
  have hc20 : D.Adj (c 2) (c 0) := hback
  have h01 : c 0 ≠ c 1 := fun h => absurd (hc.1 h) (by decide)
  have h02 : c 0 ≠ c 2 := fun h => absurd (hc.1 h) (by decide)
  have h12 : c 1 ≠ c 2 := fun h => absurd (hc.1 h) (by decide)
  have hmem_range : ∀ x : V, x ∈ Set.range c := by
    have hclosed_fwd : ∀ u v : V, u ∈ Set.range c → D.Adj u v → v ∈ Set.range c := by
      rintro _ v ⟨i, rfl⟩ huv
      by_contra hv
      have hv0 : v ≠ c 0 := fun h => hv ⟨0, h.symm⟩
      have hv1 : v ≠ c 1 := fun h => hv ⟨1, h.symm⟩
      have hv2 : v ≠ c 2 := fun h => hv ⟨2, h.symm⟩
      match i with
      | ⟨0, _⟩ => exact hno3 (path4_of_distinct h12 h01.symm hv1.symm h02.symm hv2.symm hv0.symm hc12 hc20 huv)
      | ⟨1, _⟩ => exact hno3 (path4_of_distinct h02.symm h12.symm hv2.symm h01 hv0.symm hv1.symm hc20 hc01 huv)
      | ⟨2, _⟩ => exact hno3 (path4_of_distinct h01 h02 hv0.symm h12 hv1.symm hv2.symm hc01 hc12 huv)
    have hclosed_bwd : ∀ u v : V, v ∈ Set.range c → D.Adj u v → u ∈ Set.range c := by
      rintro u _ ⟨i, rfl⟩ huv
      by_contra hu
      have hu0 : u ≠ c 0 := fun h => hu ⟨0, h.symm⟩
      have hu1 : u ≠ c 1 := fun h => hu ⟨1, h.symm⟩
      have hu2 : u ≠ c 2 := fun h => hu ⟨2, h.symm⟩
      match i with
      | ⟨0, _⟩ => exact hno3 (path4_of_distinct hu0 hu1 hu2 h01 h02 h12 huv hc01 hc12)
      | ⟨1, _⟩ => exact hno3 (path4_of_distinct hu1 hu2 hu0 h12 h01.symm h02.symm huv hc12 hc20)
      | ⟨2, _⟩ => exact hno3 (path4_of_distinct hu2 hu0 hu1 h02.symm h12.symm h01 huv hc20 hc01)
    intro x
    have hiff : ∀ a b : V, Relation.EqvGen D.Adj a b → (a ∈ Set.range c ↔ b ∈ Set.range c) := by
      intro a b hab
      induction hab with
      | rel u v huv => exact ⟨fun hu => hclosed_fwd u v hu huv, fun hv => hclosed_bwd u v hv huv⟩
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hiff (c 0) x (hweak (c 0) x)).mp ⟨0, rfl⟩
  refine ⟨{c 0}, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_singleton_iff] at hx hy
    exact (hxy (hx.trans hy.symm)).elim
  · intro n p hp hmax
    have h2le : 2 ≤ n := hmax 2 c hc
    obtain ⟨i0, hi0⟩ := hmem_range (p ⟨0, by omega⟩)
    obtain ⟨i1, hi1⟩ := hmem_range (p ⟨1, by omega⟩)
    obtain ⟨i2, hi2⟩ := hmem_range (p ⟨2, by omega⟩)
    have hne01 : i0 ≠ i1 := fun h => by
      have hp01 := hp.1 (hi0.symm.trans (h ▸ hi1))
      have : (0 : ℕ) = 1 := congrArg Fin.val hp01
      omega
    have hne02 : i0 ≠ i2 := fun h => by
      have hp02 := hp.1 (hi0.symm.trans (h ▸ hi2))
      have : (0 : ℕ) = 2 := congrArg Fin.val hp02
      omega
    have hne12 : i1 ≠ i2 := fun h => by
      have hp12 := hp.1 (hi1.symm.trans (h ▸ hi2))
      have : (1 : ℕ) = 2 := congrArg Fin.val hp12
      omega
    have hval : i0.val = 0 ∨ i1.val = 0 ∨ i2.val = 0 := by
      have hi0lt : i0.val < 3 := i0.isLt
      have hi1lt : i1.val < 3 := i1.isLt
      have hi2lt : i2.val < 3 := i2.isLt
      have h01' : i0.val ≠ i1.val := fun h => hne01 (Fin.ext h)
      have h02' : i0.val ≠ i2.val := fun h => hne02 (Fin.ext h)
      have h12' : i1.val ≠ i2.val := fun h => hne12 (Fin.ext h)
      omega
    rcases hval with h0 | h1 | h2
    · exact ⟨⟨0, by omega⟩, by rw [← hi0, show i0 = 0 from Fin.ext h0]; rfl⟩
    · exact ⟨⟨1, by omega⟩, by rw [← hi1, show i1 = 0 from Fin.ext h1]; rfl⟩
    · exact ⟨⟨2, by omega⟩, by rw [← hi2, show i2 = 0 from Fin.ext h2]; rfl⟩

/-! ### Part 5: Transport, Path-Critical Core, and Weak Component Decomposition -/

private lemma lpx_of_equiv {V W : Type*} (e : V ≃ W) (D : Digraph V)
    (hW : ∃ S : Set W, S.Pairwise (fun u v => ¬ D.Adj (e.symm u) (e.symm v)) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → W),
        IsDirectedPath ⟨fun u v => D.Adj (e.symm u) (e.symm v)⟩ p →
        (∀ (m : ℕ) (q : Fin (m + 1) → W),
          IsDirectedPath ⟨fun u v => D.Adj (e.symm u) (e.symm v)⟩ q → m ≤ n) →
        ∃ i, p i ∈ S) :
    ∃ S : Set V, S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → V), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m + 1) → V), IsDirectedPath D q → m ≤ n) →
        ∃ i, p i ∈ S := by
  let D' : Digraph W := ⟨fun u v => D.Adj (e.symm u) (e.symm v)⟩
  obtain ⟨S, hSst, hSmeet⟩ := hW
  refine ⟨e ⁻¹' S, ?_, ?_⟩
  · intro u hu v hv huv hadj
    have hne : e u ≠ e v := fun h => huv (e.injective h)
    exact hSst hu hv hne (by simpa using hadj)
  · intro n p hp hmax
    have hp' : IsDirectedPath D' (fun i => e (p i)) :=
      ⟨e.injective.comp hp.1, fun i => by simpa [D'] using hp.2 i⟩
    have hmax' : ∀ (m : ℕ) (q : Fin (m + 1) → W), IsDirectedPath D' q → m ≤ n := by
      intro m q hq
      exact hmax m (fun i => e.symm (q i)) ⟨e.symm.injective.comp hq.1, hq.2⟩
    obtain ⟨i, hi⟩ := hSmeet n (fun i => e (p i)) hp' hmax'
    exact ⟨i, hi⟩

private lemma lpx_weak_component (h1 : H1) (h2 : H2)
    {V : Type*} [Fintype V] (D : Digraph V)
    (hloop : ∀ v, ¬ D.Adj v v)
    (hweak : ∀ u v, Relation.EqvGen D.Adj u v)
    (hcrit : ∀ v : V, ∃ (n : ℕ) (p : Fin (n + 1) → V),
      IsDirectedPath D p ∧
      (∀ (m : ℕ) (q : Fin (m + 1) → V), IsDirectedPath D q → m ≤ n) ∧
      ∃ i, p i = v) :
    ∃ S : Set V, S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → V), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m + 1) → V), IsDirectedPath D q → m ≤ n) →
        ∃ i, p i ∈ S := by
  classical
  let e : V ≃ Fin (Fintype.card V) := (Fintype.truncEquivFin V).out
  let N := Fintype.card V
  let D' : Digraph (Fin N) := ⟨fun u v => D.Adj (e.symm u) (e.symm v)⟩
  apply lpx_of_equiv e D
  have hloop' : ∀ v, ¬ D'.Adj v v := fun v => hloop (e.symm v)
  have hweak' : ∀ u v, Relation.EqvGen D'.Adj u v := by
    intro u v
    have h := hweak (e.symm u) (e.symm v)
    have himp : ∀ a b : V, Relation.EqvGen D.Adj a b → Relation.EqvGen D'.Adj (e a) (e b) := by
      intro a b hab
      induction hab with
      | rel x y hxy => exact Relation.EqvGen.rel _ _ (by simpa [D'] using hxy)
      | refl x => exact Relation.EqvGen.refl _
      | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    simpa using himp (e.symm u) (e.symm v) h
  have hcrit' : ∀ v : Fin N, ∃ (n : ℕ) (p : Fin (n + 1) → Fin N),
      IsDirectedPath D' p ∧
      (∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D' q → m ≤ n) ∧
      ∃ i, p i = v := by
    intro v
    obtain ⟨n, p, hp, hmax, i, hi⟩ := hcrit (e.symm v)
    refine ⟨n, fun j => e (p j),
      ⟨e.injective.comp hp.1, fun j => by simpa [D'] using hp.2 j⟩,
      fun m q hq => hmax m (fun j => e.symm (q j)) ⟨e.symm.injective.comp hq.1, hq.2⟩,
      i, by simp [hi]⟩
  by_cases hker : ∃ K : Set (Fin N), K.Pairwise (fun u v => ¬ D'.Adj u v) ∧
      ∀ u, u ∉ K → ∃ w ∈ K, D'.Adj u w
  · obtain ⟨K, hKst, hKabs⟩ := hker
    exact lpx_of_kernel D' K hKst hKabs
  · by_cases hrker : ∃ K : Set (Fin N), K.Pairwise (fun u v => ¬ D'.Adj u v) ∧
        ∀ u, u ∉ K → ∃ w ∈ K, D'.Adj w u
    · obtain ⟨K, hKst, hKabs⟩ := hrker
      exact lpx_of_rev_kernel D' K hKst hKabs
    · have hodd : ∃ (k : ℕ) (c : Fin (2 * k + 3) → Fin N),
          IsDirectedPath D' c ∧ D'.Adj (c (Fin.last (2 * k + 2))) (c 0) := by
        by_contra hno_odd
        exact hker (exists_kernel_of_no_odd_cycle N (Fin N) D' (Fintype.card_fin N) hloop' hno_odd)
      by_cases hp3 : ∃ p : Fin 4 → Fin N, IsDirectedPath D' p
      · obtain ⟨p3, hp3_valid⟩ := hp3
        have hN4 : 4 ≤ N := by
          have := Fintype.card_le_of_injective p3 hp3_valid.1
          simpa using this
        by_cases hsc : ∀ u v, Relation.ReflTransGen D'.Adj u v
        · exact h1 N D' hN4 hloop' hsc hcrit' ⟨p3, hp3_valid⟩ hodd hker hrker
        · exact h2 N D' hN4 hloop' hweak' hsc hcrit' ⟨p3, hp3_valid⟩ hodd hker hrker
      · exact lpx_of_weak_no_path3 D' hweak' hp3 hodd

private lemma lpx_of_path_critical (h1 : H1) (h2 : H2)
    {V : Type*} [Fintype V] (D : Digraph V)
    (hloop : ∀ v, ¬ D.Adj v v)
    (hcrit : ∀ v : V, ∃ (n : ℕ) (p : Fin (n + 1) → V),
      IsDirectedPath D p ∧
      (∀ (m : ℕ) (q : Fin (m + 1) → V), IsDirectedPath D q → m ≤ n) ∧
      ∃ i, p i = v) :
    ∃ S : Set V, S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → V), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m + 1) → V), IsDirectedPath D q → m ≤ n) →
        ∃ i, p i ∈ S := by
  classical
  let s : Setoid V := Relation.EqvGen.setoid D.Adj
  let Q := Quotient s
  have hcomp_lpx : ∀ q : Q,
      ∃ Sq : Set {v : V // Quotient.mk s v = q},
        Sq.Pairwise (fun u v => ¬ D.Adj u.1 v.1) ∧
        ∀ (n : ℕ) (p : Fin (n + 1) → {v : V // Quotient.mk s v = q}),
          IsDirectedPath ⟨fun u v => D.Adj u.1 v.1⟩ p →
          (∀ (m : ℕ) (r : Fin (m + 1) → {v : V // Quotient.mk s v = q}),
            IsDirectedPath ⟨fun u v => D.Adj u.1 v.1⟩ r → m ≤ n) →
          ∃ i, p i ∈ Sq := by
    intro q
    let Cq := {v : V // Quotient.mk s v = q}
    let Dq : Digraph Cq := ⟨fun u v => D.Adj u.1 v.1⟩
    have hloop_q : ∀ v : Cq, ¬ Dq.Adj v v := fun v => hloop v.1
    have hweak_q : ∀ u v : Cq, Relation.EqvGen Dq.Adj u v := by
      intro u v
      have heqv : Relation.EqvGen D.Adj u.1 v.1 := Quotient.exact (u.2.trans v.2.symm)
      have hlift : ∀ a b : V, Relation.EqvGen D.Adj a b →
          ∀ (ha : Quotient.mk s a = q) (hb : Quotient.mk s b = q),
            Relation.EqvGen Dq.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b hab
        induction hab with
        | rel x y hxy =>
          intro hx hy
          exact Relation.EqvGen.rel (⟨x, hx⟩ : Cq) (⟨y, hy⟩ : Cq) hxy
        | refl x =>
          intro hx _
          exact Relation.EqvGen.refl (⟨x, hx⟩ : Cq)
        | symm x y _ ih =>
          intro hx hy
          exact Relation.EqvGen.symm _ _ (ih hy hx)
        | trans x y z hxy _ ih1 ih2 =>
          intro hx hz
          have hy : Quotient.mk s y = q := (Quotient.sound hxy).symm.trans hx
          exact Relation.EqvGen.trans _ (⟨y, hy⟩ : Cq) _ (ih1 hx hy) (ih2 hy hz)
      exact hlift u.1 v.1 heqv u.2 v.2
    have hcrit_q : ∀ v : Cq, ∃ (n : ℕ) (p : Fin (n + 1) → Cq),
        IsDirectedPath Dq p ∧
        (∀ (m : ℕ) (r : Fin (m + 1) → Cq), IsDirectedPath Dq r → m ≤ n) ∧
        ∃ i, p i = v := by
      intro v
      obtain ⟨n, p, hp, hmax, i₀, hi₀⟩ := hcrit v.1
      have hsame_q : ∀ j : Fin (n + 1), Quotient.mk s (p j) = q := by
        have hstep : ∀ k : ℕ, (hk : k ≤ n) → Quotient.mk s (p ⟨k, by omega⟩) = Quotient.mk s (p 0) := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ihk =>
            intro hk
            have hadj : D.Adj (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) := hp.2 ⟨k, by omega⟩
            exact (Quotient.sound (Relation.EqvGen.rel _ _ hadj)).symm.trans (ihk (by omega))
        intro j
        have h0 : Quotient.mk s (p i₀) = Quotient.mk s (p 0) := hstep i₀.val (by omega)
        have hj : Quotient.mk s (p j) = Quotient.mk s (p 0) := hstep j.val (by omega)
        rw [hj, ← h0, hi₀, v.2]
      refine ⟨n, fun j => ⟨p j, hsame_q j⟩,
        ⟨fun a b hab => hp.1 (congrArg Subtype.val hab), hp.2⟩,
        fun m r hr => hmax m (fun j => (r j).1)
          ⟨fun a b hab => hr.1 (Subtype.ext hab), hr.2⟩,
        i₀, Subtype.ext hi₀⟩
    exact lpx_weak_component h1 h2 Dq hloop_q hweak_q hcrit_q
  choose Sq hSq_st hSq_meet using hcomp_lpx
  let S : Set V := {v | ∃ (q : Q) (hv : Quotient.mk s v = q),
    (⟨v, hv⟩ : {x : V // Quotient.mk s x = q}) ∈ Sq q}
  refine ⟨S, ?_, ?_⟩
  · intro u hu v hv huv hadj
    obtain ⟨q₁, hu₁, hmem₁⟩ := hu
    obtain ⟨q₂, hv₂, hmem₂⟩ := hv
    have hq : q₁ = q₂ := hu₁.symm.trans ((Quotient.sound (Relation.EqvGen.rel _ _ hadj)).trans hv₂)
    subst hq
    have hne : (⟨u, hu₁⟩ : {x : V // Quotient.mk s x = q₁}) ≠ ⟨v, hv₂⟩ :=
      fun h => huv (congrArg Subtype.val h)
    exact hSq_st q₁ hmem₁ hmem₂ hne hadj
  · intro n p hp hmax
    let q := Quotient.mk s (p 0)
    have hsame_q : ∀ j : Fin (n + 1), Quotient.mk s (p j) = q := by
      have hstep : ∀ k : ℕ, (hk : k ≤ n) → Quotient.mk s (p ⟨k, by omega⟩) = q := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          have hadj : D.Adj (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) := hp.2 ⟨k, by omega⟩
          exact (Quotient.sound (Relation.EqvGen.rel _ _ hadj)).symm.trans (ihk (by omega))
      intro j
      exact hstep j.val (by omega)
    let p' : Fin (n + 1) → {v : V // Quotient.mk s v = q} := fun j => ⟨p j, hsame_q j⟩
    have hp' : IsDirectedPath ⟨fun u v => D.Adj u.1 v.1⟩ p' :=
      ⟨fun a b hab => hp.1 (congrArg Subtype.val hab), hp.2⟩
    have hmax' : ∀ (m : ℕ) (r : Fin (m + 1) → {v : V // Quotient.mk s v = q}),
        IsDirectedPath ⟨fun u v => D.Adj u.1 v.1⟩ r → m ≤ n :=
      fun m r hr => hmax m (fun j => (r j).1) ⟨fun a b hab => hr.1 (Subtype.ext hab), hr.2⟩
    obtain ⟨i, hi⟩ := hSq_meet q n p' hp' hmax'
    exact ⟨i, q, hsame_q i, hi⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_opg_stable_set_meeting_all_longest_directed_paths.main := by
  intro h1 h2 V _ D hloop
  classical
  let _ : Fintype V := Fintype.ofFinite V
  -- Path-critical core: vertices lying on at least one longest directed path of D
  let V₁ := {v : V // ∃ (n : ℕ) (p : Fin (n + 1) → V),
    IsDirectedPath D p ∧
    (∀ (m : ℕ) (q : Fin (m + 1) → V), IsDirectedPath D q → m ≤ n) ∧
    ∃ i, p i = v}
  let D₁ : Digraph V₁ := ⟨fun u v => D.Adj u.1 v.1⟩
  have hloop₁ : ∀ v : V₁, ¬ D₁.Adj v v := fun v => hloop v.1
  have hcrit₁ : ∀ v : V₁, ∃ (n : ℕ) (p : Fin (n + 1) → V₁),
      IsDirectedPath D₁ p ∧
      (∀ (m : ℕ) (q : Fin (m + 1) → V₁), IsDirectedPath D₁ q → m ≤ n) ∧
      ∃ i, p i = v := by
    intro v
    obtain ⟨n, p, hp, hmax, i₀, hi₀⟩ := v.2
    refine ⟨n, fun j => ⟨p j, ⟨n, p, hp, hmax, j, rfl⟩⟩,
      ⟨fun a b hab => hp.1 (congrArg Subtype.val hab), hp.2⟩,
      fun m q hq => hmax m (fun j => (q j).1) ⟨fun a b hab => hq.1 (Subtype.ext hab), hq.2⟩,
      i₀, Subtype.ext hi₀⟩
  obtain ⟨S₁, hS₁st, hS₁meet⟩ := lpx_of_path_critical h1 h2 D₁ hloop₁ hcrit₁
  refine ⟨Subtype.val '' S₁, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    exact hS₁st hu hv (fun h => huv (congrArg Subtype.val h))
  · intro n p hp hmax
    let p₁ : Fin (n + 1) → V₁ := fun j => ⟨p j, ⟨n, p, hp, hmax, j, rfl⟩⟩
    have hp₁ : IsDirectedPath D₁ p₁ :=
      ⟨fun a b hab => hp.1 (congrArg Subtype.val hab), hp.2⟩
    have hmax₁ : ∀ (m : ℕ) (q : Fin (m + 1) → V₁), IsDirectedPath D₁ q → m ≤ n :=
      fun m q hq => hmax m (fun j => (q j).1) ⟨fun a b hab => hq.1 (Subtype.ext hab), hq.2⟩
    obtain ⟨i, hi⟩ := hS₁meet n p₁ hp₁ hmax₁
    exact ⟨i, ⟨p₁ i, hi, rfl⟩⟩

end OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R1
