import OMAStatements.S_erdos_112
import Mathlib

/-!
# Erdős Problem 112: the recorded upper bounds

Source: https://www.erdosproblems.com/112 (Erdős–Rado 1967).

`k(n, m)` is the least `k` such that every directed graph on `k` vertices contains an independent
set of size `n` or a transitive tournament of size `m`. The problem asks to determine `k(n, m)`;
that question stays open. The statement proved here is the pair of known upper bounds recorded
on the source page, together with the fact that `k(n, m)` is well defined:

* Erdős–Rado: `(2 n - 3) k(n, m) ≤ 2 ^ (m - 1) (n - 1) ^ m + n - 2` for `n ≥ 2`, `m ≥ 1`;
* `k(n, 3) ≤ n ^ 2` (attributed on the source page to Larson–Mitchell 1997).

So this file is a formalization of known results, not a solution of the open problem. The
arguments below are the standard elementary ones (written without consulting the two papers).

## Outline

* `Q n m N`: in every digraph, every set `S` of at least `N` vertices contains an independent
  `n`-set or a transitive tournament on `m` vertices (given as a list).
* `Q_step`: `Q n m N → Q n (m + 1) (2 (n - 1) (N - 1) + n)`. Take a maximum independent subset
  `I` of `S`. If it has fewer than `n` vertices, every other vertex of `S` is joined to `I`, so
  some `v ∈ I` has `N` out-neighbours or `N` in-neighbours outside `I`; a transitive tournament
  on `m` vertices among them extends by `v` (in front, respectively at the end).
* The recurrence `B n 0 = 1`, `B n (j + 1) = 2 (n - 1) (B n j - 1) + n` bounds `k(n, j + 1)` and
  solves to `(2 n - 3) B n j = 2 ^ j (n - 1) ^ (j + 1) + n - 2`: exactly the Erdős–Rado formula.
* `Q_three`: `Q n 3 (n ^ 2)` by induction on `n`, via `k(n + 1, 3) ≤ k(n, 3) + 2 n + 1`: fix a
  vertex `v`; an arc inside its out-neighbourhood or inside its in-neighbourhood gives a
  transitive triangle with `v`; otherwise both are independent, so each has at most `n` vertices
  (or we are done), and the remaining `n ^ 2` vertices, none joined to `v`, contain a transitive
  triangle or an independent `n`-set, to which `v` is added.
-/

namespace OMA.E112

/-- No arc between two distinct members of `T`. -/
def Indep {V : Type} (G : Digraph V) (T : Finset V) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ G.Adj u v

/-- Every set of at least `N` vertices of every digraph contains an independent `n`-set or a
transitive tournament on `m` vertices. -/
def Q (n m N : ℕ) : Prop :=
  ∀ (V : Type) (G : Digraph V) (S : Finset V), N ≤ S.card →
    (∃ T : Finset V, T ⊆ S ∧ T.card = n ∧ Indep G T) ∨
    (∃ l : List V, l.length = m ∧ l.Nodup ∧ l.Pairwise G.Adj ∧ ∀ x ∈ l, x ∈ S)

theorem Indep.mono {V : Type} {G : Digraph V} {T U : Finset V} (h : Indep G U) (hTU : T ⊆ U) :
    Indep G T := fun u hu v hv huv => h u (hTU hu) v (hTU hv) huv

theorem Q_base (n : ℕ) : Q n 1 1 := by
  intro V G S hS
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hS
  exact Or.inr ⟨[x], rfl, List.nodup_singleton x, List.pairwise_singleton _ _, by simpa using hx⟩

/-- The Erdős–Rado step. -/
theorem Q_step {n m N : ℕ} (h : Q n m N) :
    Q n (m + 1) (2 * (n - 1) * (N - 1) + n) := by
  classical
  intro V G S hS
  -- a maximum independent subset of S
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image (S.powerset.filter (fun T => Indep G T))
    Finset.card ⟨∅, by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.empty_subset _, fun u hu => absurd hu (Finset.notMem_empty u)⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hI
  obtain ⟨hIS, hIind⟩ := hI
  by_cases hIc : n ≤ I.card
  · obtain ⟨T, hTI, hTc⟩ := Finset.exists_subset_card_eq hIc
    exact Or.inl ⟨T, hTI.trans hIS, hTc, hIind.mono hTI⟩
  -- every w in S \ I is joined to some v in I
  have hcover : ∀ w ∈ S \ I, ∃ v ∈ I, G.Adj v w ∨ G.Adj w v := by
    intro w hw
    rw [Finset.mem_sdiff] at hw
    by_contra hcon
    have hind : Indep G (insert w I) := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with ha' | ha' <;>
        rcases Finset.mem_insert.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact fun hadj => hcon ⟨b, hb', Or.inr hadj⟩
      · rw [hb']; exact fun hadj => hcon ⟨a, ha', Or.inl hadj⟩
      · exact hIind a ha' b hb' hab
    have hmem : insert w I ∈ S.powerset.filter (fun T => Indep G T) := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset hw.1 hIS, hind⟩
    have hle := hmax _ hmem
    rw [Finset.card_insert_of_notMem hw.2] at hle
    omega
  by_cases hbig : ∃ v ∈ I, N ≤ ((S \ I).filter (fun w => G.Adj v w)).card ∨
      N ≤ ((S \ I).filter (fun w => G.Adj w v)).card
  · obtain ⟨v, hvI, hv | hv⟩ := hbig
    · rcases h V G _ hv with ⟨T, hTS, hTc, hTI⟩ | ⟨l, hl, hnd, hp, hmem⟩
      · exact Or.inl ⟨T, hTS.trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset),
          hTc, hTI⟩
      · refine Or.inr ⟨v :: l, by simp [hl], ?_, ?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨fun hvl => ?_, hnd⟩
          have h1 := hmem v hvl
          rw [Finset.mem_filter, Finset.mem_sdiff] at h1
          exact h1.1.2 hvI
        · rw [List.pairwise_cons]
          refine ⟨fun a ha => ?_, hp⟩
          have h1 := hmem a ha
          rw [Finset.mem_filter] at h1
          exact h1.2
        · intro x hx
          rcases List.mem_cons.mp hx with hx' | hx'
          · rw [hx']; exact hIS hvI
          · have h1 := hmem x hx'
            rw [Finset.mem_filter, Finset.mem_sdiff] at h1
            exact h1.1.1
    · rcases h V G _ hv with ⟨T, hTS, hTc, hTI⟩ | ⟨l, hl, hnd, hp, hmem⟩
      · exact Or.inl ⟨T, hTS.trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset),
          hTc, hTI⟩
      · refine Or.inr ⟨l ++ [v], by simp [hl], ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton v, ?_⟩
          intro a ha b hb hab
          rw [List.mem_singleton] at hb
          have h1 := hmem a ha
          rw [Finset.mem_filter, Finset.mem_sdiff] at h1
          rw [hab, hb] at h1
          exact h1.1.2 hvI
        · rw [List.pairwise_append]
          refine ⟨hp, List.pairwise_singleton _ _, ?_⟩
          intro a ha b hb
          rw [List.mem_singleton] at hb
          have h1 := hmem a ha
          rw [Finset.mem_filter] at h1
          rw [hb]
          exact h1.2
        · intro x hx
          rcases List.mem_append.mp hx with hx' | hx'
          · have h1 := hmem x hx'
            rw [Finset.mem_filter, Finset.mem_sdiff] at h1
            exact h1.1.1
          · rw [List.mem_singleton] at hx'
            rw [hx']; exact hIS hvI
  · exfalso
    have h1 : (S \ I) ⊆ I.biUnion (fun v => (S \ I).filter (fun w => G.Adj v w) ∪
        (S \ I).filter (fun w => G.Adj w v)) := by
      intro w hw
      obtain ⟨v, hvI, hadj⟩ := hcover w hw
      rw [Finset.mem_biUnion]
      refine ⟨v, hvI, ?_⟩
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hadj with h' | h'
      · exact Or.inl ⟨hw, h'⟩
      · exact Or.inr ⟨hw, h'⟩
    have h2 : (S \ I).card ≤ I.card * (2 * (N - 1)) := by
      calc (S \ I).card ≤ (I.biUnion (fun v => (S \ I).filter (fun w => G.Adj v w) ∪
              (S \ I).filter (fun w => G.Adj w v))).card := Finset.card_le_card h1
        _ ≤ ∑ v ∈ I, ((S \ I).filter (fun w => G.Adj v w) ∪
              (S \ I).filter (fun w => G.Adj w v)).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ I, 2 * (N - 1) := by
            apply Finset.sum_le_sum
            intro v hv
            have h3 : ¬ N ≤ ((S \ I).filter (fun w => G.Adj v w)).card :=
              fun hh => hbig ⟨v, hv, Or.inl hh⟩
            have h3' : ¬ N ≤ ((S \ I).filter (fun w => G.Adj w v)).card :=
              fun hh => hbig ⟨v, hv, Or.inr hh⟩
            have h4 := Finset.card_union_le ((S \ I).filter (fun w => G.Adj v w))
              ((S \ I).filter (fun w => G.Adj w v))
            omega
        _ = I.card * (2 * (N - 1)) := by simp
    have h3 : S.card - I.card ≤ (S \ I).card := Finset.le_card_sdiff _ _
    have h4 : I.card * (2 * (N - 1)) ≤ (n - 1) * (2 * (N - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have e : 2 * (n - 1) * (N - 1) = (n - 1) * (2 * (N - 1)) := by ring
    omega

/-- `k(n, 3) ≤ n ^ 2`, by induction on `n`. -/
theorem Q_three (n : ℕ) : Q n 3 (n ^ 2) := by
  classical
  induction n with
  | zero =>
    intro V G S _
    exact Or.inl ⟨∅, Finset.empty_subset _, rfl, by intro u hu; simp at hu⟩
  | succ n ih =>
    intro V G S hS
    have hpos : 0 < S.card := lt_of_lt_of_le (by positivity) hS
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    set A := S.filter (fun a => a ≠ v ∧ G.Adj v a) with hA
    set B := S.filter (fun b => b ≠ v ∧ G.Adj b v) with hB
    by_cases h1 : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ G.Adj a b
    · obtain ⟨a, ha, b, hb, hab, hadj⟩ := h1
      simp only [hA, Finset.mem_filter] at ha hb
      refine Or.inr ⟨[v, a, b], rfl, ?_, ?_, ?_⟩
      · simp [ha.2.1.symm, hb.2.1.symm, hab]
      · simp [ha.2.2, hb.2.2, hadj]
      · simp [hv, ha.1, hb.1]
    by_cases h2 : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ G.Adj a b
    · obtain ⟨a, ha, b, hb, hab, hadj⟩ := h2
      simp only [hB, Finset.mem_filter] at ha hb
      refine Or.inr ⟨[a, b, v], rfl, ?_, ?_, ?_⟩
      · simp [ha.2.1, hb.2.1, hab]
      · simp [ha.2.2, hb.2.2, hadj]
      · simp [hv, ha.1, hb.1]
    have hAI : Indep G A := fun a ha b hb hab hadj => h1 ⟨a, ha, b, hb, hab, hadj⟩
    have hBI : Indep G B := fun a ha b hb hab hadj => h2 ⟨a, ha, b, hb, hab, hadj⟩
    by_cases hAc : n + 1 ≤ A.card
    · obtain ⟨T, hTA, hTc⟩ := Finset.exists_subset_card_eq hAc
      exact Or.inl ⟨T, hTA.trans (Finset.filter_subset _ _), hTc, hAI.mono hTA⟩
    by_cases hBc : n + 1 ≤ B.card
    · obtain ⟨T, hTB, hTc⟩ := Finset.exists_subset_card_eq hBc
      exact Or.inl ⟨T, hTB.trans (Finset.filter_subset _ _), hTc, hBI.mono hTB⟩
    set R := S \ insert v (A ∪ B) with hR
    have hRS : R ⊆ S := Finset.sdiff_subset
    have hcard : n ^ 2 ≤ R.card := by
      have h3 : (insert v (A ∪ B)).card ≤ 1 + (A.card + B.card) := by
        calc (insert v (A ∪ B)).card ≤ (A ∪ B).card + 1 := Finset.card_insert_le _ _
          _ ≤ A.card + B.card + 1 := by gcongr; exact Finset.card_union_le _ _
          _ = 1 + (A.card + B.card) := by ring
      have h4 : S.card - (insert v (A ∪ B)).card ≤ R.card := Finset.le_card_sdiff _ _
      have h5 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      omega
    rcases ih V G R hcard with ⟨T, hTR, hTc, hTI⟩ | ⟨l, hl, hnd, hp, hmem⟩
    · have hvT : v ∉ T := fun h => by
        have := hTR h
        simp [hR] at this
      refine Or.inl ⟨insert v T, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hv
        · exact hRS (hTR hx)
      · rw [Finset.card_insert_of_notMem hvT, hTc]
      · have key : ∀ w ∈ T, ¬ G.Adj v w ∧ ¬ G.Adj w v := by
          intro w hw
          have hwR := hTR hw
          have hwS := hRS hwR
          simp only [hR, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, hA, hB,
            Finset.mem_filter, not_or, not_and] at hwR
          obtain ⟨-, hwv, hwA, hwB⟩ := hwR
          exact ⟨hwA hwS hwv, hwB hwS hwv⟩
        intro u hu w hw huw
        rcases Finset.mem_insert.mp hu with hu' | hu' <;>
          rcases Finset.mem_insert.mp hw with hw' | hw'
        · exact absurd (hu'.trans hw'.symm) huw
        · rw [hu']; exact (key w hw').1
        · rw [hw']; exact (key u hu').2
        · exact hTI u hu' w hw' huw
    · exact Or.inr ⟨l, hl, hnd, hp, fun x hx => hRS (hmem x hx)⟩

/-- `Q n m N` gives the forcing property of the statement on `Fin N`. -/
theorem Q_forces {n m N : ℕ} (h : Q n m N) : OMA.S_erdos_112.Forces n m N := by
  intro G
  rcases h (Fin N) G Finset.univ (by simp) with ⟨T, -, hT, hI⟩ | ⟨l, hl, hnd, hp, -⟩
  · exact Or.inl ⟨T, hT, hI⟩
  · right
    subst hl
    refine ⟨⟨fun i => l.get i, ?_⟩, ?_⟩
    · exact List.nodup_iff_injective_get.mp hnd
    · intro i j hij
      exact List.pairwise_iff_get.mp hp i j hij

/-- The Erdős–Rado bound for `k(n, j + 1)`. -/
def B (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 * (n - 1) * (B n j - 1) + n

theorem B_pos {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : 1 ≤ B n j := by
  cases j with
  | zero => simp [B]
  | succ j => simp only [B]; omega

theorem Q_B (n j : ℕ) : Q n (j + 1) (B n j) := by
  induction j with
  | zero => exact Q_base n
  | succ j ih => exact Q_step ih

/-- Closed form of the recurrence (with `n = t + 2`): the Erdős–Rado formula. -/
theorem B_closed (t j : ℕ) : (2 * t + 1) * B (t + 2) j = 2 ^ j * (t + 1) ^ (j + 1) + t := by
  induction j with
  | zero => simp [B]; ring
  | succ j ih =>
    obtain ⟨b, hb⟩ : ∃ b, B (t + 2) j = b + 1 :=
      ⟨B (t + 2) j - 1, by have := B_pos (n := t + 2) (by omega) j; omega⟩
    simp only [B, hb] at ih ⊢
    have h1 : t + 2 - 1 = t + 1 := by omega
    have h2 : b + 1 - 1 = b := by omega
    rw [h1, h2]
    have e : (2 * t + 1) * (2 * (t + 1) * b + (t + 2))
        = 2 * (t + 1) * ((2 * t + 1) * (b + 1)) - 2 * (t + 1) * (2 * t + 1)
          + (2 * t + 1) * (t + 2) := by
      have : 2 * (t + 1) * (2 * t + 1) ≤ 2 * (t + 1) * ((2 * t + 1) * (b + 1)) := by
        apply Nat.mul_le_mul_left; nlinarith
      zify [this]; ring
    rw [e, ih]
    have h3 : 2 * (t + 1) * (2 * t + 1) ≤ 2 * (t + 1) * (2 ^ j * (t + 1) ^ (j + 1) + t) := by
      have : 2 * t + 1 ≤ 2 ^ j * (t + 1) ^ (j + 1) + t := by
        have := ih
        nlinarith [Nat.zero_le b]
      exact Nat.mul_le_mul_left _ this
    zify [h3]; ring

/-- The statement of Erdős Problem 112 as formalized: `k(n, m)` is well defined, the
Erdős–Rado bound, and `k(n, 3) ≤ n ^ 2`. -/
theorem final :
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → OMA.S_erdos_112.Forces n m (OMA.S_erdos_112.k n m)) ∧
    (∀ n m : ℕ, 2 ≤ n → 1 ≤ m →
      (2 * n - 3) * OMA.S_erdos_112.k n m ≤ 2 ^ (m - 1) * (n - 1) ^ m + n - 2) ∧
    (∀ n : ℕ, 1 ≤ n → OMA.S_erdos_112.k n 3 ≤ n ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m _ hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    exact Nat.sInf_mem (s := {K : ℕ | OMA.S_erdos_112.Forces n (j + 1) K})
      ⟨B n j, Q_forces (Q_B n j)⟩
  · intro n m hn hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
    have hk : OMA.S_erdos_112.k (t + 2) (j + 1) ≤ B (t + 2) j :=
      Nat.sInf_le (Q_forces (Q_B (t + 2) j))
    have h1 : 2 * (t + 2) - 3 = 2 * t + 1 := by omega
    have h2 : j + 1 - 1 = j := by omega
    have h3 : t + 2 - 1 = t + 1 := by omega
    rw [h1, h2, h3]
    calc (2 * t + 1) * OMA.S_erdos_112.k (t + 2) (j + 1)
        ≤ (2 * t + 1) * B (t + 2) j := Nat.mul_le_mul_left _ hk
      _ = 2 ^ j * (t + 1) ^ (j + 1) + t := B_closed t j
      _ = 2 ^ j * (t + 1) ^ (j + 1) + (t + 2) - 2 := by omega
  · intro n _
    exact Nat.sInf_le (Q_forces (Q_three n))

end OMA.E112

theorem OMA.solution : type_of% @OMA.S_erdos_112.main := OMA.E112.final
