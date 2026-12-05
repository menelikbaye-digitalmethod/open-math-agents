import OMAStatements.S_mo_432167
import Mathlib
open scoped BigOperators

private theorem counts {R V : Type} [Fintype R] [Fintype V] [DecidableEq V]
    (f g : R → V) (e : ℕ) :
    (∑ v : V, ((Finset.univ.filter (fun r => f r = v)).card -
      (Finset.univ.filter (fun r => g r = v)).card)) ≤ e ↔
    ∀ a : V → Bool, (Finset.univ.filter (fun r => a (f r) = true)).card +
      (Finset.univ.filter (fun r => a (g r) = false)).card ≤ Fintype.card R + e := by
  let m (h : R → V) (v : V) := (Finset.univ.filter (fun r => h r = v)).card
  let d (v : V) := m f v - m g v
  change (∑ v : V, d v) ≤ e ↔ _
  have game (a : V → Bool) :
      (Finset.univ.filter (fun r => a (f r) = true)).card +
      (Finset.univ.filter (fun r => a (g r) = false)).card ≤ Fintype.card R + e ↔
      (∑ v ∈ Finset.univ.filter (fun v => a v = true), m f v) ≤
        (∑ v ∈ Finset.univ.filter (fun v => a v = true), m g v) + e := by
    have fibers (h : R → V) : (∑ v ∈ Finset.univ.filter (fun v => a v = true), m h v) =
        (Finset.univ.filter (fun r => a (h r) = true)).card := by
      simpa [m] using Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ : Finset R) (Finset.univ.filter (fun v => a v = true)) h
    rw [fibers f, fibers g]
    have complement : (Finset.univ.filter (fun r => a (g r) = true)).card +
        (Finset.univ.filter (fun r => a (g r) = false)).card = Fintype.card R := by
      simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset R))
        (fun r => a (g r) = true)
    omega
  constructor
  · intro h a
    apply (game a).mpr
    let t := (Finset.univ : Finset V).filter (fun v => a v = true)
    have hm : (∑ v ∈ t, m f v) ≤ ∑ v ∈ t, (m g v + d v) := by
      apply Finset.sum_le_sum
      intro v hv
      dsimp [d]
      omega
    rw [Finset.sum_add_distrib] at hm
    have hd : (∑ v ∈ t, d v) ≤ ∑ v : V, d v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)
    change (∑ v ∈ t, m f v) ≤ (∑ v ∈ t, m g v) + e
    omega
  · intro h
    let a (v : V) := decide (m g v < m f v)
    let t := (Finset.univ : Finset V).filter (fun v => a v = true)
    have hh := (game a).mp (h a)
    change (∑ v ∈ t, m f v) ≤ (∑ v ∈ t, m g v) + e at hh
    have hsum : (∑ v ∈ t, m f v) = ∑ v ∈ t, (m g v + d v) := by
      apply Finset.sum_congr rfl
      intro v hv
      have hv' : m g v < m f v := by simpa [t, a] using hv
      dsimp [d]
      omega
    rw [Finset.sum_add_distrib] at hsum
    have hd : (∑ v ∈ t, d v) = ∑ v : V, d v := by
      dsimp [t]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hv' : m g v < m f v
      · simp [a, hv']
      · simp [a, hv', d, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hv')]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_432167.main := by
  intro N K M R S _ _ _ _ keys docs sign
  dsimp only
  intro p q e
  exact counts (fun r i => sign (p i) (docs i) i r) (fun r i => sign (q i) (docs i) i r) e
