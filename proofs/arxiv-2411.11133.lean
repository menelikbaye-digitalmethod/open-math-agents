import OMAStatements.S_arxiv_2411_11133
import Mathlib

/-!
Necessity: three nested intervals have three distinct lengths.

Sufficiency: call a position `q` a T-position when a smaller entry appears later. In a permutation
of depth at most 2 the entries at T-positions increase, and so do the entries at the other
positions (S-positions). Every interval at a T-position gets length `L + M` and every interval at
an S-position gets length `L`. Left endpoints `F q` are built by a longest-path recursion over
positions: `F i` exceeds every earlier `F q` by at least `2 ^ (n - i)`, and exceeds `F q + M`
when `q` is a T-position, `i` an S-position and `π q < π i`. The geometric increments keep
`F` below `F p + M` on the stretch of positions where the T-interval at `p` must still contain
the S-intervals, which gives the order of the right endpoints.
-/

open OMA.S_arxiv_2411_11133

namespace Arxiv241111133

open Classical

variable {n : ℕ}

/-- A T-position: a smaller entry appears later. -/
def T (π : Equiv.Perm (Fin n)) (q : Fin n) : Prop := ∃ q', q < q' ∧ π q' < π q

/-- The long edges of the recursion. -/
def C (π : Equiv.Perm (Fin n)) (q i : Fin n) : Prop := T π q ∧ ¬ T π i ∧ π q < π i

/-- Left endpoints, by a longest-path recursion over positions. -/
noncomputable def F (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  ((Finset.univ.filter (· < i)).attach.sup fun q =>
      F π q.1 + if C π q.1 i then 2 ^ (n + 1) else 0) + 2 ^ (n - i.1)
termination_by i.1
decreasing_by
  all_goals simp_wf
  exact (Finset.mem_filter.mp q.2).2

theorem F_eq (π : Equiv.Perm (Fin n)) (i : Fin n) :
    F π i = ((Finset.univ.filter (· < i)).attach.sup fun q =>
      F π q.1 + if C π q.1 i then 2 ^ (n + 1) else 0) + 2 ^ (n - i.1) := by
  rw [F]

theorem F_ge (π : Equiv.Perm (Fin n)) {q i : Fin n} (h : q < i) :
    F π q + (if C π q i then 2 ^ (n + 1) else 0) + 2 ^ (n - i.1) ≤ F π i := by
  rw [F_eq π i]
  have hm : q ∈ Finset.univ.filter (· < i) := by simp [h]
  have := Finset.le_sup (f := fun q : {x // x ∈ Finset.univ.filter (· < i)} =>
      F π q.1 + if C π q.1 i then 2 ^ (n + 1) else 0) (Finset.mem_attach _ ⟨q, hm⟩)
  simp only at this
  omega

theorem F_le (π : Equiv.Perm (Fin n)) (i : Fin n) (E Z : ℕ)
    (h : ∀ q < i, F π q + (if C π q i then 2 ^ (n + 1) else 0) + 2 ^ (n - i.1) + E ≤ Z)
    (h0 : 2 ^ (n - i.1) + E ≤ Z) : F π i + E ≤ Z := by
  rw [F_eq π i]
  have : ((Finset.univ.filter (· < i)).attach.sup fun q =>
      F π q.1 + if C π q.1 i then 2 ^ (n + 1) else 0) ≤ Z - 2 ^ (n - i.1) - E := by
    apply Finset.sup_le
    intro q _
    have hq := (Finset.mem_filter.mp q.2).2
    have := h q.1 hq
    omega
  omega

theorem F_mono (π : Equiv.Perm (Fin n)) {q i : Fin n} (h : q < i) : F π q < F π i := by
  have := F_ge π h
  have : 1 ≤ 2 ^ (n - i.1) := Nat.one_le_two_pow
  omega

theorem F_monotone (π : Equiv.Perm (Fin n)) {q i : Fin n} (h : q ≤ i) : F π q ≤ F π i := by
  rcases h.lt_or_eq with h | h
  · exact (F_mono π h).le
  · rw [h]

theorem S_lt (π : Equiv.Perm (Fin n)) {a b : Fin n} (hb : ¬ T π b) (hba : b < a) :
    π b < π a := by
  by_contra h
  push Not at h
  have hne : π a ≠ π b := fun e => (ne_of_gt hba) (π.injective e)
  exact hb ⟨a, hba, lt_of_le_of_ne h hne⟩

theorem T_lt (π : Equiv.Perm (Fin n)) (hD : DepthAtMostTwo π) {a b : Fin n} (_ha : T π a)
    (hb : T π b) (hab : a < b) : π a < π b := by
  by_contra h
  push Not at h
  have hne : π a ≠ π b := fun e => (ne_of_lt hab) (π.injective e)
  obtain ⟨c, hbc, hcb⟩ := hb
  exact hD ⟨a, b, c, hab, hbc, hcb, lt_of_le_of_ne h (Ne.symm hne)⟩

theorem claim (π : Equiv.Perm (Fin n)) (hD : DepthAtMostTwo π) {p : Fin n} (hp : T π p) :
    ∀ d : ℕ, ∀ j : Fin n, j.1 = p.1 + d →
      (∀ q : Fin n, p < q → q ≤ j → ¬ T π q → π q < π p) →
      F π j + 2 ^ (n - j.1) ≤ F π p + 2 ^ (n + 1) := by
  intro d
  induction d with
  | zero =>
    intro j hj _
    have : j = p := Fin.ext (by omega)
    subst this
    have : 2 ^ (n - j.1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  | succ d ih =>
    intro j hj hyp
    have hjn := j.2
    set j' : Fin n := ⟨p.1 + d, by omega⟩ with hj'
    have hj'j : j' < j := by rw [Fin.lt_def]; simp [hj']; omega
    have IH := ih j' rfl (fun q h1 h2 h3 => hyp q h1 (le_trans h2 hj'j.le) h3)
    have hpow : 2 ^ (n - j'.1) = 2 * 2 ^ (n - j.1) := by
      have : n - j'.1 = (n - j.1) + 1 := by simp [hj']; omega
      rw [this, pow_succ]; ring
    have hpj' : 2 ^ (n - j'.1) ≤ 2 ^ (n - p.1) :=
      Nat.pow_le_pow_right (by norm_num) (by simp [hj']; omega)
    have hM : 2 ^ (n - j'.1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    apply F_le π j
    · intro q hq
      by_cases hc : C π q j
      · rw [if_pos hc]
        obtain ⟨hTq, hTj, hlt⟩ := hc
        have hpj : p < j := by rw [Fin.lt_def]; omega
        have hjp := hyp j hpj le_rfl hTj
        have hqp : q < p := by
          rcases lt_trichotomy q p with h | h | h
          · exact h
          · exact absurd (h ▸ lt_trans hlt hjp) (lt_irrefl _)
          · exact absurd (T_lt π hD hp hTq h) (not_lt.mpr (lt_trans hlt hjp).le)
        have := F_ge π hqp
        omega
      · rw [if_neg hc]
        have hqj' : q ≤ j' := by rw [Fin.le_def]; rw [Fin.lt_def] at hq; simp [hj']; omega
        have := F_monotone π hqj'
        omega
    · omega

theorem sufficiency (π : Equiv.Perm (Fin n)) (hD : DepthAtMostTwo π) : IsKCount 2 π := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 ^ (n + 1) = M := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ q, F π q < L :=
    ⟨Finset.univ.sup (F π) + 1, fun q => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ q))⟩
  refine ⟨fun j => (F π (π.symm j) : ℤ),
    fun j => (F π (π.symm j) : ℤ) + L + (if T π (π.symm j) then (M : ℤ) else 0), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b hab
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact_mod_cast F_mono π hab
  · intro j k hjk
    simp only
    set a := π.symm j with ha'
    set b := π.symm k with hb'
    have ha : π a = j := by simp [ha']
    have hb : π b = k := by simp [hb']
    have hab : a ≠ b := fun e => (ne_of_lt hjk) (by rw [← ha, ← hb, e])
    by_cases hTa : T π a <;> by_cases hTb : T π b
    · rw [if_pos hTa, if_pos hTb]
      have : a < b := by
        rcases lt_or_gt_of_ne hab with h | h
        · exact h
        · have := T_lt π hD hTb hTa h
          rw [ha, hb] at this
          exact absurd hjk (not_lt.mpr this.le)
      have := F_mono π this
      omega
    · rw [if_pos hTa, if_neg hTb]
      have : a < b := by
        rcases lt_or_gt_of_ne hab with h | h
        · exact h
        · have := S_lt π hTb h
          rw [ha, hb] at this
          exact absurd hjk (not_lt.mpr this.le)
      have := F_ge π this
      rw [if_pos ⟨hTa, hTb, by rw [ha, hb]; exact hjk⟩, hM] at this
      have hpos : 0 < 2 ^ (n - b.1) := by positivity
      omega
    · rw [if_neg hTa, if_pos hTb]
      rcases lt_or_gt_of_ne hab with h | h
      · have := F_mono π h
        omega
      · have := claim π hD hTb (a.1 - b.1) a (by rw [Fin.lt_def] at h; omega)
          (fun q h1 h2 h3 => by
            rcases h2.lt_or_eq with h2 | h2
            · have := S_lt π h3 h2
              rw [hb]
              rw [ha] at this
              exact lt_trans this hjk
            · rw [h2, ha, hb]; exact hjk)
        rw [hM] at this
        have hpos : 0 < 2 ^ (n - a.1) := by positivity
        omega
    · rw [if_neg hTa, if_neg hTb]
      have : a < b := by
        rcases lt_or_gt_of_ne hab with h | h
        · exact h
        · have := S_lt π hTb h
          rw [ha, hb] at this
          exact absurd hjk (not_lt.mpr this.le)
      have := F_mono π this
      omega
  · intro i j
    have := hL (π.symm i)
    push_cast
    split_ifs <;> omega
  · have hsub : (Finset.univ.image fun j => ((F π (π.symm j) : ℤ) + L +
        (if T π (π.symm j) then (M : ℤ) else 0)) - (F π (π.symm j) : ℤ)) ⊆
        ({(L : ℤ), (L : ℤ) + M} : Finset ℤ) := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨j, rfl⟩ := hx
      split_ifs
      · simp only [Finset.mem_insert, Finset.mem_singleton]; right; ring
      · simp only [Finset.mem_insert, Finset.mem_singleton]; left; ring
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

theorem necessity (π : Equiv.Perm (Fin n)) (h : IsKCount 2 π) : DepthAtMostTwo π := by
  obtain ⟨l, r, ⟨hl, hr, -⟩, hcard⟩ := h
  rintro ⟨a, b, c, hab, hbc, hcb, hba⟩
  have h1 := hl hab
  have h2 := hl hbc
  have h3 := hr hcb
  have h4 := hr hba
  simp only [Function.comp_apply] at h1 h2
  have hsub : ({r (π c) - l (π c), r (π b) - l (π b), r (π a) - l (π a)} : Finset ℤ) ⊆
      Finset.univ.image fun j => r j - l j := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have h3card : ({r (π c) - l (π c), r (π b) - l (π b), r (π a) - l (π a)} : Finset ℤ).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, by omega, by omega, by omega, rfl⟩
  have := Finset.card_le_card hsub
  omega

theorem main_thm : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), IsKCount 2 π ↔ DepthAtMostTwo π :=
  fun _ π => ⟨necessity π, sufficiency π⟩

end Arxiv241111133

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_11133.main :=
  Arxiv241111133.main_thm
