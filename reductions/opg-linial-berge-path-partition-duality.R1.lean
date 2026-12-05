import OMAStatements.S_opg_linial_berge_path_partition_duality

-- Reduction opg-linial-berge-path-partition-duality.R1 of Linial-Berge path partition duality
-- Credit: @Mapika

/-!
Linial-Berge path-partition duality, step R1: unconditional resolution of the large-`k` regime, all
Hamiltonian-traceable digraphs, and all tournaments via Redei's 1934 Hamiltonian path theorem,
followed by the Gallai-Milgram (`k = 1`) versus higher-`k` (`2 ≤ k`) split.

What this file proves unconditionally:
1. Large-`k` Singleton Decomposition (`duality_of_card_le`):
   Whenever `Fintype.card V ≤ k` (including `|V| ≤ 1` for every `k ≥ 1`), partitioning `V` into
   `|V|` single-vertex directed paths and colouring `Finset.univ` injectively into `Fin k` achieves
   `k`-norm `|V| = (Finset.univ : Finset V).card`.
2. Traceable Digraph Duality (`duality_of_hamiltonian_path`):
   Whenever `D` has a spanning directed path `p₀ : Fin (m + 1) → V` with `m + 1 = Fintype.card V`,
   the single-path partition `{p₀}` has `k`-norm `min |V| k`, matched by colouring the initial
   segment of `min |V| k` vertices injectively into `Fin k`.
3. Redei's 1934 Tournament Theorem and Tournament Duality (`exists_monotone_cut`,
   `splice_directed_path`, `redei_fin_hamiltonian`, and `duality_of_tournament`):
   Every finite tournament possesses a spanning directed path, resolving Berge-Linial path-partition
   duality unconditionally for all finite loopless tournaments and all `k ≥ 1`.

Remaining two-way split (`k < Fintype.card V`, non-tournament, and no spanning directed path):
* `H1`: `k = 1` — Gallai-Milgram Theorem (1960), expressed directly in terms of independent sets
  `∀ u ∈ S, ∀ v ∈ S, ¬ D.Adj u v` and path count `N ≤ S.card` (proved theorem in graph theory).
* `H2`: `2 ≤ k` — Higher-`k` Berge-Linial path-partition duality on non-traceable non-tournaments.
-/

open OMA.S_opg_linial_berge_path_partition_duality

namespace OMA.R_opg_linial_berge_path_partition_duality_R1

/-- When `Fintype.card V ≤ k`, single-vertex paths and an injective colouring of `Finset.univ`
establish path-partition duality. -/
private lemma duality_of_card_le (V : Type) [Fintype V] (D : Digraph V)
    (hloop : ∀ v, ¬ D.Adj v v) (k : ℕ) (hk : 1 ≤ k) (hle : Fintype.card V ≤ k) :
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ∃ (S : Finset V) (c : V → Fin k), IsProperOn D S c ∧
        ∑ j, min (len j + 1) k ≤ S.card := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨Fintype.card V, fun _ => 0, fun j _ => e.symm j, ?_, ?_, ?_⟩
  · intro _
    refine ⟨fun a b _ => ?_, fun i => Fin.elim0 i⟩
    have ha : a.val < 1 := a.isLt
    have hb : b.val < 1 := b.isLt
    exact Fin.ext (by omega)
  · intro v
    refine ⟨⟨e v, 0⟩, e.symm_apply_apply v, ?_⟩
    rintro ⟨j, idx⟩ hj
    have hjeq : j = e v := by
      calc
        j = e (e.symm j) := (e.apply_symm_apply j).symm
        _ = e v := congrArg e hj
    have hi : idx.val < 1 := idx.isLt
    have hidxeq : idx = 0 := Fin.ext (by change idx.val = 0; omega)
    exact Sigma.ext hjeq (heq_of_eq hidxeq)
  · refine ⟨Finset.univ, fun v => Fin.castLE hle (e v), ?_, ?_⟩
    · intro u _ v _ hadj hceq
      have huv : u = v := e.injective (Fin.castLE_injective hle hceq)
      subst huv
      exact hloop u hadj
    · have hmin : min 1 k = 1 := Nat.min_eq_left hk
      simp [hmin]

/-- Any loopless digraph possessing a spanning directed path satisfies path-partition duality for
every `k ≥ 1`. -/
private lemma duality_of_hamiltonian_path (V : Type) [Fintype V] (D : Digraph V)
    (hloop : ∀ v, ¬ D.Adj v v) (k : ℕ) (hk : 1 ≤ k)
    {m : ℕ} (p₀ : Fin (m + 1) → V) (hm : m + 1 = Fintype.card V) (hp₀ : IsDirectedPath D p₀) :
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ∃ (S : Finset V) (c : V → Fin k), IsProperOn D S c ∧
        ∑ j, min (len j + 1) k ≤ S.card := by
  have hbij : Function.Bijective p₀ :=
    (Fintype.bijective_iff_injective_and_card p₀).mpr ⟨hp₀.1, by simp [hm]⟩
  let e₀ : Fin (m + 1) ≃ V := Equiv.ofBijective p₀ hbij
  refine ⟨1, fun _ => m, fun _ => p₀, fun _ => hp₀, ?_, ?_⟩
  · intro v
    refine ⟨⟨0, e₀.symm v⟩, e₀.apply_symm_apply v, ?_⟩
    rintro ⟨j, idx⟩ hidx
    have hj0 : j = 0 := Subsingleton.elim j 0
    have hidxeq : idx = e₀.symm v := by
      apply e₀.injective
      change p₀ idx = e₀ (e₀.symm v)
      rw [e₀.apply_symm_apply]
      exact hidx
    exact Sigma.ext hj0 (heq_of_eq hidxeq)
  · let r : ℕ := min (m + 1) k
    have hr_m : r ≤ m + 1 := Nat.min_le_left _ _
    have hr_k : r ≤ k := Nat.min_le_right _ _
    let emb : Fin r ↪ V :=
      ⟨fun i => p₀ (Fin.castLE hr_m i), fun i₁ i₂ heq => Fin.castLE_injective hr_m (hp₀.1 heq)⟩
    let S : Finset V := Finset.univ.map emb
    let c : V → Fin k := fun v =>
      if hlt : (e₀.symm v).val < r then ⟨(e₀.symm v).val, Nat.lt_of_lt_of_le hlt hr_k⟩
      else ⟨0, hk⟩
    have hc_emb : ∀ i : Fin r, (c (emb i)).val = i.val := by
      intro i
      have hesymm : e₀.symm (emb i) = Fin.castLE hr_m i := by
        apply e₀.injective
        rw [e₀.apply_symm_apply]
        rfl
      have hlt : (e₀.symm (emb i)).val < r := by
        rw [hesymm]
        exact i.isLt
      simp only [c, dif_pos hlt, hesymm]
      rfl
    refine ⟨S, c, ?_, ?_⟩
    · intro u hu v hv hadj hceq
      rcases Finset.mem_map.mp hu with ⟨i₁, _, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨i₂, _, rfl⟩
      have hval : i₁.val = i₂.val := by
        rw [← hc_emb i₁, ← hc_emb i₂, hceq]
      have hi : i₁ = i₂ := Fin.ext hval
      subst hi
      exact hloop (emb i₁) hadj
    · simp [S, r]

/-- Discrete transition lemma: for any predicate `P : Fin m → Prop`, there is an index `k ≤ m`
such that `P (k - 1)` holds when `0 < k` and `¬ P k` holds when `k < m`. -/
private lemma exists_monotone_cut (m : ℕ) : ∀ P : Fin m → Prop,
    ∃ k : ℕ, ∃ _hk : k ≤ m,
      (∀ h0 : 0 < k, P ⟨k - 1, by omega⟩) ∧
      (∀ hm : k < m, ¬ P ⟨k, by omega⟩) := by
  induction m with
  | zero =>
    intro P
    exact ⟨0, le_rfl, fun h0 => absurd h0 (Nat.not_lt_zero 0),
      fun hm => absurd hm (Nat.not_lt_zero 0)⟩
  | succ m ih =>
    intro P
    obtain ⟨k, hk, hleft, hright⟩ := ih (fun i => P i.castSucc)
    by_cases hkm : k < m
    · exact ⟨k, by omega, fun h0 => hleft h0, fun _ => hright hkm⟩
    · have hkeq : k = m := by omega
      subst k
      by_cases hPm : P ⟨m, by omega⟩
      · exact ⟨m + 1, le_rfl, fun _ => hPm, fun hm => by omega⟩
      · exact ⟨m, by omega, fun h0 => hleft h0, fun _ => hPm⟩

/-- Splicing a fresh vertex `w` into a directed path `q : Fin (m + 1) → V` at cut position `k`
yields a directed path of length `m + 2`. -/
private lemma splice_directed_path {V : Type} (D : Digraph V) {m : ℕ}
    (q : Fin (m + 1) → V) (hq : IsDirectedPath D q) (w : V) (hw : ∀ i, q i ≠ w)
    (k : ℕ) (hk : k ≤ m + 1)
    (hleft : ∀ h0 : 0 < k, D.Adj (q ⟨k - 1, by omega⟩) w)
    (hright : ∀ hm : k < m + 1, D.Adj w (q ⟨k, by omega⟩)) :
    ∃ p : Fin (m + 2) → V, IsDirectedPath D p := by
  let p : Fin (m + 2) → V := fun j =>
    if hj1 : j.val < k then q ⟨j.val, by omega⟩
    else if hj2 : j.val = k then w
    else q ⟨j.val - 1, by omega⟩
  have hp_lt : ∀ (j : Fin (m + 2)) (hj : j.val < k), p j = q ⟨j.val, by omega⟩ := by
    intro j hj
    simp only [p, dif_pos hj]
  have hp_eq : ∀ (j : Fin (m + 2)) (hj : j.val = k), p j = w := by
    intro j hj
    have hnot : ¬ j.val < k := by omega
    simp only [p, dif_neg hnot, dif_pos hj]
  have hp_gt : ∀ (j : Fin (m + 2)) (hj : k < j.val), p j = q ⟨j.val - 1, by omega⟩ := by
    intro j hj
    have hnot1 : ¬ j.val < k := by omega
    have hnot2 : ¬ j.val = k := by omega
    simp only [p, dif_neg hnot1, dif_neg hnot2]
  refine ⟨p, ?_, ?_⟩
  · intro j₁ j₂ heq
    rcases lt_trichotomy j₁.val k with h1lt | h1eq | h1gt <;>
      rcases lt_trichotomy j₂.val k with h2lt | h2eq | h2gt
    · rw [hp_lt j₁ h1lt, hp_lt j₂ h2lt] at heq
      have hv := congrArg Fin.val (hq.1 heq)
      exact Fin.ext (by simpa using hv)
    · rw [hp_lt j₁ h1lt, hp_eq j₂ h2eq] at heq
      exact absurd heq (hw _)
    · rw [hp_lt j₁ h1lt, hp_gt j₂ h2gt] at heq
      have hv := congrArg Fin.val (hq.1 heq)
      simp only at hv
      omega
    · rw [hp_eq j₁ h1eq, hp_lt j₂ h2lt] at heq
      exact absurd heq.symm (hw _)
    · exact Fin.ext (by omega)
    · rw [hp_eq j₁ h1eq, hp_gt j₂ h2gt] at heq
      exact absurd heq.symm (hw _)
    · rw [hp_gt j₁ h1gt, hp_lt j₂ h2lt] at heq
      have hv := congrArg Fin.val (hq.1 heq)
      simp only at hv
      omega
    · rw [hp_gt j₁ h1gt, hp_eq j₂ h2eq] at heq
      exact absurd heq (hw _)
    · rw [hp_gt j₁ h1gt, hp_gt j₂ h2gt] at heq
      have hv := congrArg Fin.val (hq.1 heq)
      simp only at hv
      exact Fin.ext (by omega)
  · intro i
    rcases lt_trichotomy i.val k with hilt | hieq | higt
    · have hcs : (i.castSucc).val < k := hilt
      rw [hp_lt i.castSucc hcs]
      by_cases hi1 : i.val + 1 < k
      · have hsu : (i.succ).val < k := hi1
        rw [hp_lt i.succ hsu]
        exact hq.2 ⟨i.val, by omega⟩
      · have hsueq : (i.succ).val = k := by
          change i.val + 1 = k
          omega
        rw [hp_eq i.succ hsueq]
        have hadj := hleft (by omega : 0 < k)
        convert hadj using 2
        exact Fin.ext (by simp; omega)
    · have hcs : (i.castSucc).val = k := hieq
      have hsu : k < (i.succ).val := by
        change k < i.val + 1
        omega
      rw [hp_eq i.castSucc hcs, hp_gt i.succ hsu]
      have hadj := hright (by omega : k < m + 1)
      convert hadj using 2
      exact Fin.ext (by simp; omega)
    · have hcs : k < (i.castSucc).val := higt
      have hsu : k < (i.succ).val := by
        change k < i.val + 1
        omega
      rw [hp_gt i.castSucc hcs, hp_gt i.succ hsu]
      have heq1 : (⟨(i.castSucc).val - 1, by omega⟩ : Fin (m + 1)) =
          (⟨i.val - 1, by omega⟩ : Fin m).castSucc := Fin.ext rfl
      have heq2 : (⟨(i.succ).val - 1, by omega⟩ : Fin (m + 1)) =
          (⟨i.val - 1, by omega⟩ : Fin m).succ := by
        apply Fin.ext
        change (i.val + 1) - 1 = (i.val - 1) + 1
        omega
      rw [heq1, heq2]
      exact hq.2 ⟨i.val - 1, by omega⟩

/-- Redei's Theorem (1934): every tournament on `Fin (n + 1)` has a spanning directed path. -/
private lemma redei_fin_hamiltonian (n : ℕ) (D : Digraph (Fin (n + 1)))
    (htourn : ∀ u v, u ≠ v → D.Adj u v ∨ D.Adj v u) :
    ∃ p : Fin (n + 1) → Fin (n + 1), IsDirectedPath D p := by
  induction n with
  | zero =>
    exact ⟨id, Function.injective_id, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let D' : Digraph (Fin (n + 1)) := Digraph.mk (fun u v => D.Adj u.castSucc v.castSucc)
    have htourn' : ∀ u v : Fin (n + 1), u ≠ v → D'.Adj u v ∨ D'.Adj v u := by
      intro u v huv
      exact htourn u.castSucc v.castSucc (fun heq => huv (Fin.castSucc_injective (n + 1) heq))
    obtain ⟨q, hq⟩ := ih D' htourn'
    let q' : Fin (n + 1) → Fin (n + 2) := fun i => (q i).castSucc
    have hq' : IsDirectedPath D q' :=
      ⟨(Fin.castSucc_injective (n + 1)).comp hq.1, fun i => hq.2 i⟩
    have hw : ∀ i : Fin (n + 1), q' i ≠ Fin.last (n + 1) :=
      fun i => Fin.castSucc_ne_last (q i)
    obtain ⟨k, hk, hleft, hright⟩ :=
      exists_monotone_cut (n + 1) (fun i => D.Adj (q' i) (Fin.last (n + 1)))
    have hright_adj : ∀ hm : k < n + 1, D.Adj (Fin.last (n + 1)) (q' ⟨k, by omega⟩) := by
      intro hm
      have hnot := hright hm
      rcases htourn (q' ⟨k, by omega⟩) (Fin.last (n + 1)) (hw _) with h1 | h2
      · exact absurd h1 hnot
      · exact h2
    exact splice_directed_path D q' hq' (Fin.last (n + 1)) hw k hk hleft hright_adj

/-- Every finite loopless tournament satisfies Berge-Linial path-partition duality for all `k ≥ 1`. -/
private lemma duality_of_tournament (V : Type) [Fintype V] (D : Digraph V)
    (hloop : ∀ v, ¬ D.Adj v v)
    (htourn : ∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ∃ (S : Finset V) (c : V → Fin k), IsProperOn D S c ∧
        ∑ j, min (len j + 1) k ≤ S.card := by
  by_cases hle : Fintype.card V ≤ k
  · exact duality_of_card_le V D hloop k hk hle
  · have hm : Fintype.card V - 1 + 1 = Fintype.card V := by omega
    let e : Fin (Fintype.card V - 1 + 1) ≃ V := (Fintype.equivFinOfCardEq hm.symm).symm
    let D₀ : Digraph (Fin (Fintype.card V - 1 + 1)) := Digraph.mk (fun u v => D.Adj (e u) (e v))
    have htourn₀ : ∀ u v, u ≠ v → D₀.Adj u v ∨ D₀.Adj v u := by
      intro u v huv
      exact htourn (e u) (e v) (fun heq => huv (e.injective heq))
    obtain ⟨p₀, hp₀⟩ := redei_fin_hamiltonian (Fintype.card V - 1) D₀ htourn₀
    have hpV : IsDirectedPath D (fun i => e (p₀ i)) :=
      ⟨e.injective.comp hp₀.1, fun i => hp₀.2 i⟩
    exact duality_of_hamiltonian_path V D hloop k hk (fun i => e (p₀ i)) hm hpV

/-- Gallai-Milgram Theorem (1960): every loopless non-traceable non-tournament of order at least `2`
has a directed path partition into `N` paths and an independent set `S` with `N ≤ S.card`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (D : Digraph V),
    (∀ v, ¬ D.Adj v v) →
    2 ≤ Fintype.card V →
    (∃ u v : V, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u) →
    (∀ (m : ℕ) (p₀ : Fin (m + 1) → V), m + 1 = Fintype.card V → ¬ IsDirectedPath D p₀) →
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ∃ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ D.Adj u v) ∧ N ≤ S.card

/-- Higher-`k` Berge-Linial path-partition duality (`2 ≤ k < Fintype.card V`) on loopless
non-traceable non-tournaments. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (D : Digraph V),
    (∀ v, ¬ D.Adj v v) →
    ∀ k : ℕ, 2 ≤ k → k < Fintype.card V →
    (∃ u v : V, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u) →
    (∀ (m : ℕ) (p₀ : Fin (m + 1) → V), m + 1 = Fintype.card V → ¬ IsDirectedPath D p₀) →
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ∃ (S : Finset V) (c : V → Fin k), IsProperOn D S c ∧
        ∑ j, min (len j + 1) k ≤ S.card

theorem main : H1 → H2 → type_of% @OMA.S_opg_linial_berge_path_partition_duality.main := by
  intro h1 h2 V _ D hloop k hk
  by_cases hle : Fintype.card V ≤ k
  · exact duality_of_card_le V D hloop k hk hle
  · have hlt : k < Fintype.card V := Nat.lt_of_not_ge hle
    by_cases hham : ∃ (m : ℕ) (p₀ : Fin (m + 1) → V),
        m + 1 = Fintype.card V ∧ IsDirectedPath D p₀
    · rcases hham with ⟨m, p₀, hm, hp₀⟩
      exact duality_of_hamiltonian_path V D hloop k hk p₀ hm hp₀
    · have hnoham : ∀ (m : ℕ) (p₀ : Fin (m + 1) → V),
          m + 1 = Fintype.card V → ¬ IsDirectedPath D p₀ :=
        fun m p₀ hm hp₀ => hham ⟨m, p₀, hm, hp₀⟩
      by_cases hnon_tourn : ∃ u v : V, u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u
      · by_cases hk1 : k = 1
        · subst hk1
          have hcard2 : 2 ≤ Fintype.card V := by omega
          obtain ⟨N, len, p, hpaths, hcov, S, hindep, hNS⟩ :=
            h1 V D hloop hcard2 hnon_tourn hnoham
          refine ⟨N, len, p, hpaths, hcov, S, fun _ => 0, ?_, ?_⟩
          · intro u hu v hv hadj
            exact absurd hadj (hindep u hu v hv)
          · have hsum : ∑ j : Fin N, min (len j + 1) 1 = N := by simp
            rw [hsum]
            exact hNS
        · have hk2 : 2 ≤ k := by omega
          exact h2 V D hloop k hk2 hlt hnon_tourn hnoham
      · have htourn : ∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u := by
          intro u v huv
          apply Classical.byContradiction
          intro hnot
          exact hnon_tourn ⟨u, v, huv, fun h1 => hnot (Or.inl h1), fun h2 => hnot (Or.inr h2)⟩
        exact duality_of_tournament V D hloop htourn k hk

end OMA.R_opg_linial_berge_path_partition_duality_R1
