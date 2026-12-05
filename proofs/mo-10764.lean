import OMAStatements.S_mo_10764
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
Disproof of `OMA.S_mo_10764.main` (MathOverflow 10764).

There is no functorial rational homology theory on discrete dynamical systems (without further
structure) that has bounded finite-dimensional homology and satisfies the Lefschetz fixed-point
trace formula on all graph walk systems `X(G)`.

Proof sketch:
1. Let `G₂` be the complete directed graph with loops on 2 vertices, and for each `d ≥ 2` let
   `G_d = C₁ ⊔ C_d` be the disjoint union of a self-loop and a directed `d`-cycle.
2. Every `X(G_d)` is a retract of `X(G₂)` in the category of discrete dynamical systems (the
   `d`-cycle embeds as the aperiodic walk `0 1^{d-1}` and its cyclic shifts; the retraction
   collapses all other walks in `X(G₂)` to the fixed point of `C₁`).
3. If `H` is any functorial rational homology theory with finite-dimensional `H_k(X(G₂))`
   vanishing for `k ≥ N`, let `P(T) = ∏_{k < N} χ(f_* | H_k(X(G₂)))` be the monic product of
   characteristic polynomials, of degree `M`.
4. By functoriality and Cayley–Hamilton, `P(f_*) = 0` on every `H_k(X(G_d))` (and `H_k(X(G_d)) = 0`
   for `k ≥ N`), so the fixed-point counts `L_d(n) = Fix(f^n | X(G_d)) = 1 + d · [d ∣ n]` satisfy
   `∑_{j=0}^M c_j L_d(2 + j) = 0` for all `d ≥ 2`.
5. Evaluating at `d = M + 3` gives `∑_{j=0}^M c_j = 0`, while evaluating at `d = M + 2` gives
   `(∑_{j=0}^M c_j) + c_M (M + 2) = 0`. Since `c_M = 1`, we get `M + 2 = 0`, contradiction.
-/

namespace OMA.P_mo_10764

open OMA.S_mo_10764

private lemma walk_ext {G : FinDigraph} {w₁ w₂ : AperiodicClosedWalk G}
    (hlen : w₁.len = w₂.len)
    (hv : ∀ (i : ℕ) (hi₁ : i < w₁.len) (hi₂ : i < w₂.len),
      w₁.vertex ⟨i, hi₁⟩ = w₂.vertex ⟨i, hi₂⟩) :
    w₁ = w₂ := by
  cases w₁
  cases w₂
  dsimp at hlen hv
  subst hlen
  congr
  funext ⟨i, hi⟩
  exact hv i hi hi

private lemma shift_injective {G : FinDigraph} :
    Function.Injective (AperiodicClosedWalk.shift (G := G)) := by
  intro w₁ w₂ h
  have hlen : w₁.len = w₂.len := by
    simpa [AperiodicClosedWalk.shift] using congrArg AperiodicClosedWalk.len h
  apply walk_ext hlen
  intro i hi₁ hi₂
  have hpos₁ : 0 < w₁.len := w₁.len_pos
  have hpos₂ : 0 < w₂.len := w₂.len_pos
  have hstep₁ : ((i + w₁.len - 1) % w₁.len + 1) % w₁.len = i := by
    have hsub : i + w₁.len - 1 + 1 = i + w₁.len := by omega
    rw [Nat.mod_add_mod, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi₁]
  have hstep₂ : ((i + w₂.len - 1) % w₂.len + 1) % w₂.len = i := by
    have hsub : i + w₂.len - 1 + 1 = i + w₂.len := by omega
    rw [Nat.mod_add_mod, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi₂]
  have hv := congrArg (fun w : AperiodicClosedWalk G =>
    w.vertex ⟨(i + w.len - 1) % w.len, Nat.mod_lt _ w.len_pos⟩) h
  dsimp [AperiodicClosedWalk.shift] at hv
  have e₁ : (⟨((i + w₁.len - 1) % w₁.len + 1) % w₁.len, Nat.mod_lt _ hpos₁⟩ : Fin w₁.len) =
      ⟨i, hi₁⟩ := Fin.ext hstep₁
  have e₂ : (⟨((i + w₂.len - 1) % w₂.len + 1) % w₂.len, Nat.mod_lt _ hpos₂⟩ : Fin w₂.len) =
      ⟨i, hi₂⟩ := Fin.ext hstep₂
  rw [e₁, e₂] at hv
  exact hv

private lemma hom_ext {X Y : DiscreteDynSys} {f g : DiscreteDynSys.Hom X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  funext x
  exact h x

/-- The complete directed graph (with loops) on 2 vertices. -/
private def complete2 : FinDigraph where
  numVertices := 2
  adj _ _ := True

/-- The disjoint union of a self-loop (vertex `0`) and a directed `d`-cycle (vertices `1..d`). -/
private def loopAndCycle (d : ℕ) : FinDigraph where
  numVertices := 1 + d
  adj u v :=
    (u.val = 0 ∧ v.val = 0) ∨
    (∃ j : Fin d, u.val = 1 + j.val ∧ v.val = 1 + (j.val + 1) % d)

private def loopWalk (d : ℕ) : AperiodicClosedWalk (loopAndCycle d) where
  len := 1
  len_pos := Nat.one_pos
  vertex _ := ⟨0, by dsimp [loopAndCycle]; omega⟩
  isWalk _ := Or.inl ⟨rfl, rfl⟩
  aperiodic k hk1 hk2 := by omega

private def cycleWalk (d : ℕ) (hd : 2 ≤ d) (j₀ : Fin d) :
    AperiodicClosedWalk (loopAndCycle d) where
  len := d
  len_pos := by omega
  vertex i := ⟨1 + (j₀.val + i.val) % d, by
    dsimp [loopAndCycle]
    have := Nat.mod_lt (j₀.val + i.val) (by omega : 0 < d)
    omega⟩
  isWalk i := by
    refine Or.inr ⟨⟨(j₀.val + i.val) % d, Nat.mod_lt _ (by omega)⟩, rfl, ?_⟩
    dsimp
    congr 1
    rw [Nat.add_mod j₀.val, Nat.mod_mod, ← Nat.add_mod, Nat.mod_add_mod, Nat.add_assoc]
  aperiodic k hk1 hk2 := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    rw [Nat.zero_add, Nat.mod_eq_of_lt hk2, Nat.mod_eq_of_lt j₀.isLt] at hv
    have hmod : (j₀.val + k) % d = j₀.val := by omega
    have hj := j₀.isLt
    by_cases hlt : j₀.val + k < d
    · rw [Nat.mod_eq_of_lt hlt] at hmod
      omega
    · have hlt2 : j₀.val + k - d < d := by omega
      have heq : (j₀.val + k) % d = j₀.val + k - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
      rw [heq] at hmod
      omega

private lemma loopWalk_shift (d : ℕ) : (loopWalk d).shift = loopWalk d := by
  refine walk_ext rfl ?_
  intro i hi₁ hi₂
  rfl

private lemma cycleWalk_shift (d : ℕ) (hd : 2 ≤ d) (j₀ : Fin d) :
    (cycleWalk d hd j₀).shift = cycleWalk d hd ⟨(j₀.val + 1) % d, Nat.mod_lt _ (by omega)⟩ := by
  refine walk_ext rfl ?_
  intro i hi₁ hi₂
  apply Fin.ext
  dsimp [AperiodicClosedWalk.shift, cycleWalk]
  congr 1
  rw [Nat.add_mod j₀.val, Nat.mod_mod, ← Nat.add_mod,
    Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 i]

private lemma cycleWalk_shift_iter (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (j₀ : Fin d) :
    (AperiodicClosedWalk.shift^[n]) (cycleWalk d hd j₀) =
      cycleWalk d hd ⟨(j₀.val + n) % d, Nat.mod_lt _ (by omega)⟩ := by
  induction n generalizing j₀ with
  | zero =>
    refine walk_ext rfl ?_
    intro i hi₁ hi₂
    apply Fin.ext
    dsimp [cycleWalk]
    rw [Nat.mod_eq_of_lt j₀.isLt]
  | succ n ih =>
    rw [Function.iterate_succ_apply, cycleWalk_shift, ih]
    refine walk_ext rfl ?_
    intro i hi₁ hi₂
    apply Fin.ext
    dsimp [cycleWalk]
    congr 1
    rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_assoc ((j₀.val + 1) % d), Nat.mod_add_mod]
    have hnat : j₀.val + 1 + (n + i) = j₀.val + (n + 1) + i := by omega
    rw [hnat]

private lemma loopWalk_shift_iter (d : ℕ) (n : ℕ) :
    (AperiodicClosedWalk.shift^[n]) (loopWalk d) = loopWalk d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, loopWalk_shift, ih]

private lemma loopWalk_ne_cycleWalk (d : ℕ) (hd : 2 ≤ d) (j₀ : Fin d) :
    loopWalk d ≠ cycleWalk d hd j₀ := by
  intro h
  have hlen := congrArg AperiodicClosedWalk.len h
  dsimp [loopWalk, cycleWalk] at hlen
  omega

private lemma cycleWalk_injective (d : ℕ) (hd : 2 ≤ d) :
    Function.Injective (cycleWalk d hd) := by
  intro j₁ j₂ h
  have hv := congrArg (fun w : AperiodicClosedWalk (loopAndCycle d) =>
    (w.vertex ⟨0, w.len_pos⟩).val) h
  dsimp [cycleWalk] at hv
  rw [Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hv
  exact Fin.ext (by omega)

private lemma walk_eq_loop_or_cycle (d : ℕ) (hd : 2 ≤ d)
    (w : AperiodicClosedWalk (loopAndCycle d)) :
    w = loopWalk d ∨ ∃ j₀ : Fin d, w = cycleWalk d hd j₀ := by
  have hpos : 0 < w.len := w.len_pos
  by_cases hv0 : (w.vertex ⟨0, hpos⟩).val = 0
  · left
    have hall : ∀ (m : ℕ) (hm : m < w.len), (w.vertex ⟨m, hm⟩).val = 0 := by
      intro m
      induction m with
      | zero => intro _; exact hv0
      | succ m ih =>
        intro hm
        have hm' : m < w.len := by omega
        have hprev := ih hm'
        have hadj := w.isWalk ⟨m, hm'⟩
        have hmod : (m + 1) % w.len = m + 1 := Nat.mod_eq_of_lt hm
        have e : (⟨(m + 1) % w.len, Nat.mod_lt _ hpos⟩ : Fin w.len) = ⟨m + 1, hm⟩ := Fin.ext hmod
        rw [e] at hadj
        rcases hadj with ⟨_, h2⟩ | ⟨j, h1, _⟩
        · exact h2
        · omega
    have hlen1 : w.len = 1 := by
      by_contra hne
      have hgt : 1 < w.len := by omega
      rcases w.aperiodic 1 Nat.one_pos hgt with ⟨i, hi⟩
      apply hi
      apply Fin.ext
      rw [hall _ _, hall _ _]
    apply walk_ext hlen1
    intro i hi₁ hi₂
    apply Fin.ext
    exact hall i hi₁
  · right
    have hv0_lt : (w.vertex ⟨0, hpos⟩).val < 1 + d := (w.vertex ⟨0, hpos⟩).isLt
    let j₀ : Fin d := ⟨(w.vertex ⟨0, hpos⟩).val - 1, by omega⟩
    have hj₀ : (w.vertex ⟨0, hpos⟩).val = 1 + j₀.val := by
      dsimp [j₀]
      omega
    have hall : ∀ (m : ℕ) (hm : m < w.len),
        (w.vertex ⟨m, hm⟩).val = 1 + (j₀.val + m) % d := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [Nat.add_zero, Nat.mod_eq_of_lt j₀.isLt]
        exact hj₀
      | succ m ih =>
        intro hm
        have hm' : m < w.len := by omega
        have hprev := ih hm'
        have hadj := w.isWalk ⟨m, hm'⟩
        have hmod : (m + 1) % w.len = m + 1 := Nat.mod_eq_of_lt hm
        have e : (⟨(m + 1) % w.len, Nat.mod_lt _ hpos⟩ : Fin w.len) = ⟨m + 1, hm⟩ := Fin.ext hmod
        rw [e] at hadj
        rcases hadj with ⟨h1, _⟩ | ⟨j, h1, h2⟩
        · omega
        · have hj : j.val = (j₀.val + m) % d := by omega
          rw [h2, hj]
          congr 1
          rw [Nat.mod_add_mod, Nat.add_assoc]
    have hlast := w.isWalk ⟨w.len - 1, by omega⟩
    have hwrap : ((w.len - 1) + 1) % w.len = 0 := by
      have hsub : w.len - 1 + 1 = w.len := by omega
      rw [hsub, Nat.mod_self]
    have ewrap : (⟨((w.len - 1) + 1) % w.len, Nat.mod_lt _ hpos⟩ : Fin w.len) = ⟨0, hpos⟩ :=
      Fin.ext hwrap
    rw [ewrap] at hlast
    have hprev_last := hall (w.len - 1) (by omega)
    have hdvd : d ∣ w.len := by
      rcases hlast with ⟨h1, _⟩ | ⟨j, h1, h2⟩
      · omega
      · have hj : j.val = (j₀.val + (w.len - 1)) % d := by omega
        have hEq : (j₀.val + w.len) % d = j₀.val := by
          have hsub : j₀.val + (w.len - 1) + 1 = j₀.val + w.len := by omega
          have h3 : 1 + ((j₀.val + (w.len - 1)) % d + 1) % d = 1 + j₀.val := by
            rw [← hj, ← h2, hj₀]
          rw [Nat.mod_add_mod, hsub] at h3
          omega
        have h4 : (j₀.val + w.len % d) % d = j₀.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          exact hEq
        have hlt_mod : w.len % d < d := Nat.mod_lt _ (by omega)
        have hjlt := j₀.isLt
        have hmod0 : w.len % d = 0 := by
          by_cases hsum : j₀.val + w.len % d < d
          · rw [Nat.mod_eq_of_lt hsum] at h4
            omega
          · have hsub2 : j₀.val + w.len % d - d < d := by omega
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub2] at h4
            omega
        exact Nat.dvd_of_mod_eq_zero hmod0
    have hd_le : d ≤ w.len := Nat.le_of_dvd hpos hdvd
    have hlen_d : w.len = d := by
      by_contra hne
      have hd_lt : d < w.len := by omega
      rcases w.aperiodic d (by omega) hd_lt with ⟨i, hi⟩
      apply hi
      apply Fin.ext
      rw [hall _ _, hall _ _]
      congr 1
      have hmod_eq : ((i.val + d) % w.len) % d = i.val % d := by
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]
      rw [Nat.add_mod j₀.val ((i.val + d) % w.len), hmod_eq, ← Nat.add_mod]
    refine ⟨j₀, ?_⟩
    apply walk_ext hlen_d
    intro i hi₁ hi₂
    apply Fin.ext
    exact hall i hi₁

private lemma fixCount_loopAndCycle (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    fixCount (graphSystem (loopAndCycle d)) n = if d ∣ n then 1 + d else 1 := by
  dsimp [fixCount, fixedSet, graphSystem]
  by_cases hdvd : d ∣ n
  · rw [if_pos hdvd]
    have hset : {x : AperiodicClosedWalk (loopAndCycle d) |
        (AperiodicClosedWalk.shift^[n]) x = x} =
        insert (loopWalk d) (Set.range (cycleWalk d hd)) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_range]
      constructor
      · intro _
        rcases walk_eq_loop_or_cycle d hd w with rfl | ⟨j₀, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j₀, rfl⟩
      · rintro (rfl | ⟨j₀, rfl⟩)
        · exact loopWalk_shift_iter d n
        · rw [cycleWalk_shift_iter]
          refine walk_ext rfl ?_
          intro i hi₁ hi₂
          apply Fin.ext
          dsimp [cycleWalk]
          congr 1
          rcases hdvd with ⟨q, rfl⟩
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j₀.isLt]
    have hnotmem : loopWalk d ∉ Set.range (cycleWalk d hd) := by
      rintro ⟨j₀, hj₀⟩
      exact loopWalk_ne_cycleWalk d hd j₀ hj₀.symm
    rw [hset, Set.ncard_insert_of_notMem hnotmem (Set.finite_range _),
      Set.ncard_range_of_injective (cycleWalk_injective d hd), Nat.card_fin]
    omega
  · rw [if_neg hdvd]
    have hset : {x : AperiodicClosedWalk (loopAndCycle d) |
        (AperiodicClosedWalk.shift^[n]) x = x} = {loopWalk d} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hw
        rcases walk_eq_loop_or_cycle d hd w with rfl | ⟨j₀, rfl⟩
        · rfl
        · exfalso
          rw [cycleWalk_shift_iter] at hw
          have hj := cycleWalk_injective d hd hw
          have hval := congrArg Fin.val hj
          dsimp at hval
          have h4 : (j₀.val + n % d) % d = j₀.val := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            exact hval
          have hlt_mod : n % d < d := Nat.mod_lt _ (by omega)
          have hjlt := j₀.isLt
          have hmod0 : n % d = 0 := by
            by_cases hsum : j₀.val + n % d < d
            · rw [Nat.mod_eq_of_lt hsum] at h4
              omega
            · have hsub2 : j₀.val + n % d - d < d := by omega
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub2] at h4
              omega
          exact hdvd (Nat.dvd_of_mod_eq_zero hmod0)
      · rintro rfl
        exact loopWalk_shift_iter d n
    rw [hset, Set.ncard_singleton]

private def embedLoop : AperiodicClosedWalk complete2 where
  len := 1
  len_pos := Nat.one_pos
  vertex _ := ⟨0, by dsimp [complete2]; omega⟩
  isWalk _ := trivial
  aperiodic k hk1 hk2 := by omega

private def embedCycle (d : ℕ) (hd : 2 ≤ d) (j₀ : Fin d) : AperiodicClosedWalk complete2 where
  len := d
  len_pos := by omega
  vertex i :=
    if (j₀.val + i.val) % d = 0 then ⟨0, by dsimp [complete2]; omega⟩
    else ⟨1, by dsimp [complete2]; omega⟩
  isWalk _ := trivial
  aperiodic k hk1 hk2 := by
    let p : ℕ := (d - j₀.val) % d
    have hp_lt : p < d := Nat.mod_lt _ (by omega)
    refine ⟨⟨p, hp_lt⟩, ?_⟩
    have hp0 : (j₀.val + p) % d = 0 := by
      dsimp [p]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsub : j₀.val + (d - j₀.val) = d := by omega
      rw [hsub, Nat.mod_self]
    have hpk : (j₀.val + (p + k) % d) % d = k := by
      rw [Nat.add_mod j₀.val, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc,
        Nat.add_mod (j₀.val + p), hp0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk2]
    have hpk_ne : (j₀.val + (p + k) % d) % d ≠ 0 := by omega
    dsimp
    rw [if_pos hp0, if_neg hpk_ne]
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega

private lemma embedLoop_shift : embedLoop.shift = embedLoop := by
  refine walk_ext rfl ?_
  intro i hi₁ hi₂
  rfl

private lemma embedCycle_shift (d : ℕ) (hd : 2 ≤ d) (j₀ : Fin d) :
    (embedCycle d hd j₀).shift = embedCycle d hd ⟨(j₀.val + 1) % d, Nat.mod_lt _ (by omega)⟩ := by
  refine walk_ext rfl ?_
  intro i hi₁ hi₂
  dsimp [AperiodicClosedWalk.shift, embedCycle]
  have hmod : (j₀.val + (i + 1) % d) % d = ((j₀.val + 1) % d + i) % d := by
    rw [Nat.add_mod j₀.val, Nat.mod_mod, ← Nat.add_mod,
      Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 i]
  rw [hmod]

private lemma embedCycle_injective (d : ℕ) (hd : 2 ≤ d) :
    Function.Injective (embedCycle d hd) := by
  intro j₁ j₂ h
  let p : ℕ := (d - j₁.val) % d
  have hp_lt : p < d := Nat.mod_lt _ (by omega)
  have hv := congrArg (fun w : AperiodicClosedWalk complete2 =>
    (w.vertex ⟨p % w.len, Nat.mod_lt _ w.len_pos⟩).val) h
  dsimp [embedCycle] at hv
  simp only [Nat.mod_eq_of_lt hp_lt] at hv
  have hp1 : (j₁.val + p) % d = 0 := by
    dsimp [p]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsub : j₁.val + (d - j₁.val) = d := by omega
    rw [hsub, Nat.mod_self]
  have hp2 : (j₂.val + p) % d = 0 := by
    by_contra hne
    rw [if_pos hp1, if_neg hne] at hv
    dsimp at hv
    omega
  have hj1 := j₁.isLt
  have hj2 := j₂.isLt
  have hmod2 : (j₂.val + (d - j₁.val)) % d = 0 := by
    dsimp [p] at hp2
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hp2
    exact hp2
  apply Fin.ext
  by_cases hle : j₁.val ≤ j₂.val
  · have hlt : j₂.val - j₁.val < d := by omega
    have heq : j₂.val + (d - j₁.val) = (j₂.val - j₁.val) + d := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at hmod2
    omega
  · have hlt : j₂.val + (d - j₁.val) < d := by omega
    rw [Nat.mod_eq_of_lt hlt] at hmod2
    omega

private lemma embedLoop_ne_embedCycle (d : ℕ) (hd : 2 ≤ d) (j₀ : Fin d) :
    embedLoop ≠ embedCycle d hd j₀ := by
  intro h
  have hlen := congrArg AperiodicClosedWalk.len h
  dsimp [embedLoop, embedCycle] at hlen
  omega

private noncomputable def retractInclFun (d : ℕ) (hd : 2 ≤ d)
    (w : AperiodicClosedWalk (loopAndCycle d)) : AperiodicClosedWalk complete2 := by
  classical
  exact if h : ∃ j₀ : Fin d, w = cycleWalk d hd j₀ then
    embedCycle d hd (Classical.choose h)
  else embedLoop

private lemma retractInclFun_loop (d : ℕ) (hd : 2 ≤ d) :
    retractInclFun d hd (loopWalk d) = embedLoop := by
  classical
  dsimp [retractInclFun]
  rw [dif_neg]
  rintro ⟨j₀, hj₀⟩
  exact loopWalk_ne_cycleWalk d hd j₀ hj₀

private lemma retractInclFun_cycle (d : ℕ) (hd : 2 ≤ d) (j₀ : Fin d) :
    retractInclFun d hd (cycleWalk d hd j₀) = embedCycle d hd j₀ := by
  classical
  dsimp [retractInclFun]
  have h : ∃ j : Fin d, cycleWalk d hd j₀ = cycleWalk d hd j := ⟨j₀, rfl⟩
  rw [dif_pos h]
  congr 1
  exact (cycleWalk_injective d hd (Classical.choose_spec h)).symm

private noncomputable def retractProjFun (d : ℕ) (hd : 2 ≤ d)
    (w : AperiodicClosedWalk complete2) : AperiodicClosedWalk (loopAndCycle d) := by
  classical
  exact if h : ∃ j₀ : Fin d, w = embedCycle d hd j₀ then
    cycleWalk d hd (Classical.choose h)
  else loopWalk d

private lemma retractProjFun_cycle (d : ℕ) (hd : 2 ≤ d) (j₀ : Fin d) :
    retractProjFun d hd (embedCycle d hd j₀) = cycleWalk d hd j₀ := by
  classical
  dsimp [retractProjFun]
  have h : ∃ j : Fin d, embedCycle d hd j₀ = embedCycle d hd j := ⟨j₀, rfl⟩
  rw [dif_pos h]
  congr 1
  exact (embedCycle_injective d hd (Classical.choose_spec h)).symm

private lemma retractProjFun_of_not_cycle (d : ℕ) (hd : 2 ≤ d)
    (w : AperiodicClosedWalk complete2) (hw : ¬ ∃ j₀ : Fin d, w = embedCycle d hd j₀) :
    retractProjFun d hd w = loopWalk d := by
  classical
  dsimp [retractProjFun]
  rw [dif_neg hw]

private noncomputable def retractIncl (d : ℕ) (hd : 2 ≤ d) :
    DiscreteDynSys.Hom (graphSystem (loopAndCycle d)) (graphSystem complete2) where
  toFun := retractInclFun d hd
  comm w := by
    change retractInclFun d hd w.shift = (retractInclFun d hd w).shift
    rcases walk_eq_loop_or_cycle d hd w with rfl | ⟨j₀, rfl⟩
    · rw [loopWalk_shift, retractInclFun_loop, embedLoop_shift]
    · rw [cycleWalk_shift, retractInclFun_cycle, retractInclFun_cycle, embedCycle_shift]

private noncomputable def retractProj (d : ℕ) (hd : 2 ≤ d) :
    DiscreteDynSys.Hom (graphSystem complete2) (graphSystem (loopAndCycle d)) where
  toFun := retractProjFun d hd
  comm w := by
    change retractProjFun d hd w.shift = (retractProjFun d hd w).shift
    by_cases h1 : ∃ j₀ : Fin d, w = embedCycle d hd j₀
    · rcases h1 with ⟨j₀, rfl⟩
      rw [embedCycle_shift, retractProjFun_cycle, retractProjFun_cycle, cycleWalk_shift]
    · have h2 : ¬ ∃ j₁ : Fin d, w.shift = embedCycle d hd j₁ := by
        rintro ⟨j₁, hj₁⟩
        let j₀ : Fin d := ⟨(j₁.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
        have hj : ((j₁.val + d - 1) % d + 1) % d = j₁.val := by
          have hsub : j₁.val + d - 1 + 1 = j₁.val + d := by omega
          rw [Nat.mod_add_mod, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt j₁.isLt]
        have hsh : (embedCycle d hd j₀).shift = embedCycle d hd j₁ := by
          rw [embedCycle_shift]
          congr 1
          exact Fin.ext hj
        exact h1 ⟨j₀, shift_injective (hj₁.trans hsh.symm)⟩
      rw [retractProjFun_of_not_cycle d hd w.shift h2,
        retractProjFun_of_not_cycle d hd w h1, loopWalk_shift]

private lemma retract_comp (d : ℕ) (hd : 2 ≤ d) :
    DiscreteDynSys.Hom.comp (retractProj d hd) (retractIncl d hd) =
      DiscreteDynSys.Hom.id (graphSystem (loopAndCycle d)) := by
  apply hom_ext
  intro w
  change retractProjFun d hd (retractInclFun d hd w) = w
  rcases walk_eq_loop_or_cycle d hd w with rfl | ⟨j₀, rfl⟩
  · rw [retractInclFun_loop, retractProjFun_of_not_cycle]
    rintro ⟨j₀, hj₀⟩
    exact embedLoop_ne_embedCycle d hd j₀ hj₀
  · rw [retractInclFun_cycle, retractProjFun_cycle]

private lemma linearMap_comm_pow {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (i : V →ₗ[ℚ] W) (S : V →ₗ[ℚ] V) (T : W →ₗ[ℚ] W)
    (hcomm : i.comp S = T.comp i) :
    ∀ n : ℕ, i.comp (S ^ n) = (T ^ n).comp i := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    change i.comp LinearMap.id = LinearMap.id.comp i
    simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change i.comp ((S ^ n).comp S) = ((T ^ n).comp T).comp i
    rw [← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, hcomm, ← LinearMap.comp_assoc]

private lemma linearMap_comm_aeval {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (i : V →ₗ[ℚ] W) (S : V →ₗ[ℚ] V) (T : W →ₗ[ℚ] W)
    (hcomm : i.comp S = T.comp i) (p : Polynomial ℚ) :
    i.comp (Polynomial.aeval S p) = (Polynomial.aeval T p).comp i := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ihp, ihq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      LinearMap.comp_smul, LinearMap.smul_comp, linearMap_comm_pow i S T hcomm n]

end OMA.P_mo_10764

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_10764.main) := by
  open OMA.S_mo_10764 OMA.P_mo_10764 in
  rintro ⟨P, H, hGraph, _⟩
  let X := graphSystem complete2
  rcases hGraph complete2 with ⟨hX, _, hFinX, N, hZeroX, _⟩
  let poly : Polynomial ℚ :=
    ∏ k ∈ Finset.range N,
      (H.map k hX hX (DiscreteDynSys.Hom.stepEnd X)).charpoly
  have hMonic : poly.Monic := by
    apply Polynomial.monic_prod_of_monic
    intro k _
    have := hFinX k
    exact LinearMap.charpoly_monic _
  let M : ℕ := poly.natDegree
  have hLead : poly.coeff M = 1 := hMonic.leadingCoeff
  have hAevalX : ∀ k ∈ Finset.range N,
      Polynomial.aeval (H.map k hX hX (DiscreteDynSys.Hom.stepEnd X)) poly = 0 := by
    intro k hk
    have := hFinX k
    have hdvd : (H.map k hX hX (DiscreteDynSys.Hom.stepEnd X)).charpoly ∣ poly :=
      Finset.dvd_prod_of_mem _ hk
    rcases hdvd with ⟨q, hq⟩
    rw [hq, map_mul, LinearMap.aeval_self_charpoly, zero_mul]
  have hRec : ∀ (d : ℕ) (hd : 2 ≤ d),
      ∑ j ∈ Finset.range (M + 1),
        poly.coeff j * (fixCount (graphSystem (loopAndCycle d)) (2 + j) : ℚ) = 0 := by
    intro d hd
    let Y := graphSystem (loopAndCycle d)
    rcases hGraph (loopAndCycle d) with ⟨hY, _, hFinY, NY, hZeroY, hTraceY⟩
    let ι := retractIncl d hd
    let r := retractProj d hd
    have hret : DiscreteDynSys.Hom.comp r ι = DiscreteDynSys.Hom.id Y := retract_comp d hd
    have hZeroY_N : ∀ k, N ≤ k → Subsingleton (H.obj k Y hY) := by
      intro k hk
      have := hZeroX k hk
      refine ⟨fun a b => ?_⟩
      have hid : (H.map k hX hY r).comp (H.map k hY hX ι) = LinearMap.id := by
        rw [← H.map_comp, hret, H.map_id]
      have ha : (H.map k hX hY r) ((H.map k hY hX ι) a) = a :=
        LinearMap.congr_fun hid a
      have hb : (H.map k hX hY r) ((H.map k hY hX ι) b) = b :=
        LinearMap.congr_fun hid b
      rw [← ha, ← hb, Subsingleton.elim ((H.map k hY hX ι) a) ((H.map k hY hX ι) b)]
    have hTraceY_N : ∀ n : ℕ, 0 < n →
        (fixCount Y n : ℚ) =
          ∑ k ∈ Finset.range N,
            (-1 : ℚ) ^ k *
              LinearMap.trace ℚ (H.obj k Y hY)
                ((H.map k hY hY (DiscreteDynSys.Hom.stepEnd Y)) ^ n) := by
      intro n hn
      rw [hTraceY n hn]
      have hmax : ∀ K : ℕ, K ≤ max NY N → (∀ k, K ≤ k → Subsingleton (H.obj k Y hY)) →
          ∑ k ∈ Finset.range K,
            (-1 : ℚ) ^ k *
              LinearMap.trace ℚ (H.obj k Y hY)
                ((H.map k hY hY (DiscreteDynSys.Hom.stepEnd Y)) ^ n) =
          ∑ k ∈ Finset.range (max NY N),
            (-1 : ℚ) ^ k *
              LinearMap.trace ℚ (H.obj k Y hY)
                ((H.map k hY hY (DiscreteDynSys.Hom.stepEnd Y)) ^ n) := by
        intro K hKle hK
        apply Finset.sum_subset
        · intro k hk
          simp only [Finset.mem_range] at hk ⊢
          omega
        · intro k _ hk
          simp only [Finset.mem_range, not_lt] at hk
          have := hK k hk
          have h0 : (H.map k hY hY (DiscreteDynSys.Hom.stepEnd Y)) ^ n = 0 := by
            ext x
            exact Subsingleton.elim _ _
          rw [h0, map_zero, mul_zero]
      rw [hmax NY (le_max_left _ _) hZeroY, ← hmax N (le_max_right _ _) hZeroY_N]
    have hAevalY : ∀ k ∈ Finset.range N,
        Polynomial.aeval (H.map k hY hY (DiscreteDynSys.Hom.stepEnd Y)) poly = 0 := by
      intro k hk
      have hcommHom : DiscreteDynSys.Hom.comp ι (DiscreteDynSys.Hom.stepEnd Y) =
          DiscreteDynSys.Hom.comp (DiscreteDynSys.Hom.stepEnd X) ι := by
        apply hom_ext
        intro x
        exact ι.comm x
      have hcomm : (H.map k hY hX ι).comp (H.map k hY hY (DiscreteDynSys.Hom.stepEnd Y)) =
          (H.map k hX hX (DiscreteDynSys.Hom.stepEnd X)).comp (H.map k hY hX ι) := by
        rw [← H.map_comp, ← H.map_comp, hcommHom]
      have haev := linearMap_comm_aeval (H.map k hY hX ι)
        (H.map k hY hY (DiscreteDynSys.Hom.stepEnd Y))
        (H.map k hX hX (DiscreteDynSys.Hom.stepEnd X)) hcomm poly
      rw [hAevalX k hk, LinearMap.zero_comp] at haev
      have hid : (H.map k hX hY r).comp (H.map k hY hX ι) = LinearMap.id := by
        rw [← H.map_comp, hret, H.map_id]
      calc
        Polynomial.aeval (H.map k hY hY (DiscreteDynSys.Hom.stepEnd Y)) poly
            = LinearMap.id.comp
                (Polynomial.aeval (H.map k hY hY (DiscreteDynSys.Hom.stepEnd Y)) poly) := by
              rw [LinearMap.id_comp]
        _ = ((H.map k hX hY r).comp (H.map k hY hX ι)).comp
              (Polynomial.aeval (H.map k hY hY (DiscreteDynSys.Hom.stepEnd Y)) poly) := by
              rw [hid]
        _ = (H.map k hX hY r).comp
              ((H.map k hY hX ι).comp
                (Polynomial.aeval (H.map k hY hY (DiscreteDynSys.Hom.stepEnd Y)) poly)) := by
              rw [LinearMap.comp_assoc]
        _ = 0 := by rw [haev, LinearMap.comp_zero]
    calc
      ∑ j ∈ Finset.range (M + 1), poly.coeff j * (fixCount Y (2 + j) : ℚ)
          = ∑ j ∈ Finset.range (M + 1), poly.coeff j *
              ∑ k ∈ Finset.range N,
                (-1 : ℚ) ^ k *
                  LinearMap.trace ℚ (H.obj k Y hY)
                    ((H.map k hY hY (DiscreteDynSys.Hom.stepEnd Y)) ^ (2 + j)) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [hTraceY_N (2 + j) (by omega)]
      _ = ∑ k ∈ Finset.range N, (-1 : ℚ) ^ k *
            ∑ j ∈ Finset.range (M + 1),
              poly.coeff j *
                LinearMap.trace ℚ (H.obj k Y hY)
                  ((H.map k hY hY (DiscreteDynSys.Hom.stepEnd Y)) ^ (2 + j)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            refine Finset.sum_congr rfl (fun j _ => ?_)
            ring
      _ = ∑ k ∈ Finset.range N, (-1 : ℚ) ^ k *
            LinearMap.trace ℚ (H.obj k Y hY)
              (∑ j ∈ Finset.range (M + 1),
                poly.coeff j • ((H.map k hY hY (DiscreteDynSys.Hom.stepEnd Y)) ^ (2 + j))) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            congr 1
            rw [map_sum]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [map_smul, smul_eq_mul]
      _ = ∑ k ∈ Finset.range N, (-1 : ℚ) ^ k *
            LinearMap.trace ℚ (H.obj k Y hY)
              ((H.map k hY hY (DiscreteDynSys.Hom.stepEnd Y)) ^ 2 *
                Polynomial.aeval (H.map k hY hY (DiscreteDynSys.Hom.stepEnd Y)) poly) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            congr 2
            rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Algebra.smul_def, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
              one_mul, ← pow_add]
      _ = 0 := by
            refine Finset.sum_eq_zero (fun k hk => ?_)
            rw [hAevalY k hk, mul_zero, map_zero, mul_zero]
  have h1 := hRec (M + 3) (by omega)
  have h2 := hRec (M + 2) (by omega)
  have hsum1 : ∑ j ∈ Finset.range (M + 1), poly.coeff j = 0 := by
    rw [← h1]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp only [Finset.mem_range] at hj
    rw [fixCount_loopAndCycle (M + 3) (by omega) (2 + j)]
    have hndvd : ¬ (M + 3 ∣ 2 + j) := by
      intro hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [if_neg hndvd]
    norm_num
  have hsum2 : (∑ j ∈ Finset.range (M + 1), poly.coeff j) +
      poly.coeff M * ((M + 2 : ℕ) : ℚ) = 0 := by
    rw [← h2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlt : ∑ j ∈ Finset.range M,
        poly.coeff j * (fixCount (graphSystem (loopAndCycle (M + 2))) (2 + j) : ℚ) =
        ∑ j ∈ Finset.range M, poly.coeff j := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      simp only [Finset.mem_range] at hj
      rw [fixCount_loopAndCycle (M + 2) (by omega) (2 + j)]
      have hndvd : ¬ (M + 2 ∣ 2 + j) := by
        intro hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      rw [if_neg hndvd]
      norm_num
    rw [hlt, fixCount_loopAndCycle (M + 2) (by omega) (2 + M)]
    have hdvdM : M + 2 ∣ 2 + M := ⟨1, by omega⟩
    rw [if_pos hdvdM]
    push_cast
    ring
  rw [hsum1, zero_add, hLead, one_mul] at hsum2
  have hpos : (0 : ℚ) < ((M + 2 : ℕ) : ℚ) := by positivity
  linarith
