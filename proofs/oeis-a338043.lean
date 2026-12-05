import OMAStatements.S_oeis_a338043
import Mathlib

/-!
OEIS A338043, edges of two evenly spaced fans.

Write `θ k = 2 π k / n`; for `k` in `indices n` it lies strictly between `0` and `π`. A point with
positive height on the left ray `s` and on the right ray `t` satisfies
`y * sin (θ s + θ t) = -2 * sin (θ s) * sin (θ t)`, so `sin (θ s + θ t) < 0`, that is `n < 2 (s + t)`,
and the point is the explicit point `pt n (s, t)`. Conversely that point is a crossing whenever
`n < 2 (s + t)`, and it determines `s` and `t` (the direction from each centre determines the angle).
Hence the crossings on the left ray `s` correspond to the indices `t` with `n < 2 (s + t)`, and the
same holds for a right ray: there are `s` of them for `n = 2 m + 1` and `s - 1` for `n = 2 m + 2`.
Summing over the rays gives the closed form; the recurrence follows from it by parity, and the
series identity by comparing coefficients.
-/

namespace OMA.A338043

open OMA.S_oeis_a338043 Finset

lemma angle_pos {n s : ℕ} (hn : 0 < n) (hs : s ∈ indices n) : 0 < angle n s := by
  have hs' : s ∈ Icc 1 ((n - 1) / 2) := hs
  have h1 : 1 ≤ s := (Finset.mem_Icc.1 hs').1
  have h2 : (0 : ℝ) < s := by exact_mod_cast h1
  have h3 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold angle
  positivity

lemma angle_lt_pi {n s : ℕ} (hn : 0 < n) (hs : s ∈ indices n) : angle n s < Real.pi := by
  have hs' : s ∈ Icc 1 ((n - 1) / 2) := hs
  have h2 : s ≤ (n - 1) / 2 := (Finset.mem_Icc.1 hs').2
  have h3 : 2 * s < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : (2 * (s : ℝ)) < n := by exact_mod_cast h3
  unfold angle
  rw [div_lt_iff₀ hn']
  nlinarith [Real.pi_pos]

lemma sin_angle_pos {n s : ℕ} (hn : 0 < n) (hs : s ∈ indices n) : 0 < Real.sin (angle n s) :=
  Real.sin_pos_of_pos_of_lt_pi (angle_pos hn hs) (angle_lt_pi hn hs)

lemma angle_inj {n s s' : ℕ} (hn : 0 < n) (h : angle n s = angle n s') : s = s' := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold angle at h
  have h1 : 2 * Real.pi * (s : ℝ) = 2 * Real.pi * (s' : ℝ) := (div_left_inj' hn'.ne').1 h
  have h2 : (s : ℝ) = s' := mul_left_cancel₀ (by positivity) h1
  exact_mod_cast h2

lemma sin_add_neg_iff {n s t : ℕ} (hn : 0 < n) (hs : s ∈ indices n) (ht : t ∈ indices n) :
    Real.sin (angle n s + angle n t) < 0 ↔ n < 2 * (s + t) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : angle n s + angle n t = Real.pi * (2 * ((s : ℝ) + t)) / n := by
    unfold angle
    ring
  constructor
  · intro h
    by_contra hc
    have h1 : 2 * (s + t) ≤ n := Nat.le_of_not_lt hc
    have h1' : (2 * ((s : ℝ) + t)) ≤ n := by exact_mod_cast h1
    have h2 : angle n s + angle n t ≤ Real.pi := by
      rw [e, div_le_iff₀ hn']
      nlinarith [Real.pi_pos]
    have h3 : 0 ≤ angle n s + angle n t := by
      have := angle_pos hn hs
      have := angle_pos hn ht
      linarith
    exact absurd (Real.sin_nonneg_of_nonneg_of_le_pi h3 h2) (not_le.2 h)
  · intro h
    have h' : (n : ℝ) < 2 * ((s : ℝ) + t) := by exact_mod_cast h
    have h1 : Real.pi < angle n s + angle n t := by
      rw [e, lt_div_iff₀ hn']
      nlinarith [Real.pi_pos]
    have h2 : angle n s + angle n t < 2 * Real.pi := by
      have := angle_lt_pi hn hs
      have := angle_lt_pi hn ht
      linarith
    have h3 : Real.sin (angle n s + angle n t - 2 * Real.pi) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    rwa [Real.sin_sub_two_pi] at h3

/-- The crossing point of the left ray with index `q.1` and the right ray with index `q.2`. -/
noncomputable def pt (n : ℕ) (q : ℕ × ℕ) : ℝ × ℝ :=
  (1 + -2 * Real.sin (angle n q.1) / Real.sin (angle n q.1 + angle n q.2) * Real.cos (angle n q.2),
    -2 * Real.sin (angle n q.1) / Real.sin (angle n q.1 + angle n q.2) * Real.sin (angle n q.2))

lemma pt_spec {n s t : ℕ} (hn : 0 < n) (hs : s ∈ indices n) (ht : t ∈ indices n)
    (h : n < 2 * (s + t)) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧
      (pt n (s, t)).1 = -1 - r₁ * Real.cos (angle n s) ∧
      (pt n (s, t)).2 = r₁ * Real.sin (angle n s) ∧
      (pt n (s, t)).1 = 1 + r₂ * Real.cos (angle n t) ∧
      (pt n (s, t)).2 = r₂ * Real.sin (angle n t) := by
  have hD : Real.sin (angle n s + angle n t) < 0 := (sin_add_neg_iff hn hs ht).2 h
  have hss := sin_angle_pos hn hs
  have hst := sin_angle_pos hn ht
  have hadd := Real.sin_add (angle n s) (angle n t)
  refine ⟨-2 * Real.sin (angle n t) / Real.sin (angle n s + angle n t),
    -2 * Real.sin (angle n s) / Real.sin (angle n s + angle n t),
    div_pos_of_neg_of_neg (by linarith) hD, div_pos_of_neg_of_neg (by linarith) hD, ?_, ?_, rfl, rfl⟩
  · show 1 + -2 * Real.sin (angle n s) / Real.sin (angle n s + angle n t) * Real.cos (angle n t) =
      -1 - -2 * Real.sin (angle n t) / Real.sin (angle n s + angle n t) * Real.cos (angle n s)
    have h1 : -2 * Real.sin (angle n s) / Real.sin (angle n s + angle n t) * Real.cos (angle n t) +
        -2 * Real.sin (angle n t) / Real.sin (angle n s + angle n t) * Real.cos (angle n s) = -2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD.ne, hadd]
      ring
    linarith
  · show -2 * Real.sin (angle n s) / Real.sin (angle n s + angle n t) * Real.sin (angle n t) =
      -2 * Real.sin (angle n t) / Real.sin (angle n s + angle n t) * Real.sin (angle n s)
    ring

lemma pt_crossing {n s t : ℕ} (hn : 0 < n) (hs : s ∈ indices n) (ht : t ∈ indices n)
    (h : n < 2 * (s + t)) : UpperCrossing n (pt n (s, t)) := by
  obtain ⟨r₁, r₂, hr₁, hr₂, e1, e2, e3, e4⟩ := pt_spec hn hs ht h
  refine ⟨?_, ⟨s, hs, ?_⟩, ⟨t, ht, ?_⟩⟩
  · rw [e4]
    exact mul_pos hr₂ (sin_angle_pos hn ht)
  · show ∃ r : ℝ, 0 ≤ r ∧ (pt n (s, t)).1 = -1 + r * Real.cos (Real.pi - angle n s) ∧
      (pt n (s, t)).2 = r * Real.sin (Real.pi - angle n s)
    refine ⟨r₁, hr₁.le, ?_, ?_⟩
    · rw [Real.cos_pi_sub, e1]
      ring
    · rw [Real.sin_pi_sub, e2]
  · show ∃ r : ℝ, 0 ≤ r ∧ (pt n (s, t)).1 = 1 + r * Real.cos (angle n t) ∧
      (pt n (s, t)).2 = r * Real.sin (angle n t)
    exact ⟨r₂, hr₂.le, e3, e4⟩

lemma crossing_pt {n : ℕ} (hn : 0 < n) {p : ℝ × ℝ} (hp : UpperCrossing n p) :
    ∃ s ∈ indices n, ∃ t ∈ indices n, n < 2 * (s + t) ∧ p = pt n (s, t) := by
  obtain ⟨hy, ⟨s, hs, r₁, hr₁, e1, e2⟩, ⟨t, ht, r₂, hr₂, e3, e4⟩⟩ := hp
  rw [Real.cos_pi_sub] at e1
  rw [Real.sin_pi_sub] at e2
  have hss := sin_angle_pos hn hs
  have hst := sin_angle_pos hn ht
  have h3 : -1 + r₁ * -Real.cos (angle n s) = 1 + r₂ * Real.cos (angle n t) := e1.symm.trans e3
  have key : p.2 * Real.sin (angle n s + angle n t) =
      -2 * Real.sin (angle n s) * Real.sin (angle n t) := by
    rw [Real.sin_add]
    linear_combination (Real.sin (angle n s) * Real.cos (angle n t)) * e4 +
      (Real.cos (angle n s) * Real.sin (angle n t)) * e2 -
      (Real.sin (angle n s) * Real.sin (angle n t)) * h3
  have hD : Real.sin (angle n s + angle n t) < 0 := by
    by_contra hc
    have hc' : 0 ≤ Real.sin (angle n s + angle n t) := not_lt.1 hc
    nlinarith [mul_nonneg hy.le hc', mul_pos hss hst]
  have hr : r₂ = -2 * Real.sin (angle n s) / Real.sin (angle n s + angle n t) := by
    rw [eq_div_iff hD.ne]
    have h5 : (r₂ * Real.sin (angle n s + angle n t) - -2 * Real.sin (angle n s)) *
        Real.sin (angle n t) = 0 := by
      rw [e4] at key
      linear_combination key
    rcases mul_eq_zero.1 h5 with h6 | h6
    · linarith
    · exact absurd h6 hst.ne'
  refine ⟨s, hs, t, ht, (sin_add_neg_iff hn hs ht).1 hD, ?_⟩
  apply Prod.ext
  · show p.1 = 1 + -2 * Real.sin (angle n s) / Real.sin (angle n s + angle n t) *
      Real.cos (angle n t)
    rw [e3, hr]
  · show p.2 = -2 * Real.sin (angle n s) / Real.sin (angle n s + angle n t) *
      Real.sin (angle n t)
    rw [e4, hr]

lemma angle_unique {θ θ' r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h0 : 0 < θ) (h1 : θ < Real.pi)
    (h0' : 0 < θ') (h1' : θ' < Real.pi) (hc : r * Real.cos θ = r' * Real.cos θ')
    (hs : r * Real.sin θ = r' * Real.sin θ') : θ = θ' := by
  have e1 := Real.sin_sq_add_cos_sq θ
  have e2 := Real.sin_sq_add_cos_sq θ'
  have h2 : (r - r') * (r + r') = 0 := by
    have h3 : (r * Real.sin θ) ^ 2 + (r * Real.cos θ) ^ 2 =
        (r' * Real.sin θ') ^ 2 + (r' * Real.cos θ') ^ 2 := by rw [hc, hs]
    linear_combination h3 - r ^ 2 * e1 + r' ^ 2 * e2
  have hrr : r = r' := by
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · linarith
  rw [hrr] at hc
  exact Real.injOn_cos ⟨h0.le, h1.le⟩ ⟨h0'.le, h1'.le⟩ (mul_left_cancel₀ hr'.ne' hc)

lemma pt_inj {n s t s' t' : ℕ} (hn : 0 < n) (hs : s ∈ indices n) (ht : t ∈ indices n)
    (h : n < 2 * (s + t)) (hs' : s' ∈ indices n) (ht' : t' ∈ indices n) (h' : n < 2 * (s' + t'))
    (he : pt n (s, t) = pt n (s', t')) : s = s' ∧ t = t' := by
  obtain ⟨r₁, r₂, hr₁, hr₂, e1, e2, e3, e4⟩ := pt_spec hn hs ht h
  obtain ⟨r₁', r₂', hr₁', hr₂', e1', e2', e3', e4'⟩ := pt_spec hn hs' ht' h'
  rw [he] at e1 e2 e3 e4
  constructor
  · apply angle_inj hn
    apply angle_unique hr₁ hr₁' (angle_pos hn hs) (angle_lt_pi hn hs) (angle_pos hn hs')
      (angle_lt_pi hn hs')
    · linarith
    · linarith
  · apply angle_inj hn
    apply angle_unique hr₂ hr₂' (angle_pos hn ht) (angle_lt_pi hn ht) (angle_pos hn ht')
      (angle_lt_pi hn ht')
    · linarith
    · linarith

lemma mem_cuts_left {n s : ℕ} {p : ℝ × ℝ} :
    p ∈ geometricCuts n true s ↔ UpperCrossing n p ∧ OnRay (-1) (Real.pi - angle n s) p := by
  unfold geometricCuts
  simp

lemma mem_cuts_right {n s : ℕ} {p : ℝ × ℝ} :
    p ∈ geometricCuts n false s ↔ UpperCrossing n p ∧ OnRay 1 (angle n s) p := by
  unfold geometricCuts
  simp

lemma cuts_left {n s : ℕ} (hn : 0 < n) (hs : s ∈ indices n) :
    (geometricCuts n true s).ncard = ((indices n).filter (fun t => n < 2 * (s + t))).card := by
  have e : geometricCuts n true s = (fun t => pt n (s, t)) ''
      (((indices n).filter (fun t => n < 2 * (s + t)) : Finset ℕ) : Set ℕ) := by
    ext p
    rw [mem_cuts_left]
    constructor
    · rintro ⟨hp, r, hr, f1, f2⟩
      have hy := hp.1
      obtain ⟨s', hs', t', ht', hlt, rfl⟩ := crossing_pt hn hp
      rw [Real.cos_pi_sub] at f1
      rw [Real.sin_pi_sub] at f2
      obtain ⟨r₁, r₂, hr₁, hr₂, e1, e2, e3, e4⟩ := pt_spec hn hs' ht' hlt
      have hrpos : 0 < r := by
        rcases hr.lt_or_eq with h | h
        · exact h
        · exfalso
          rw [← h, zero_mul] at f2
          linarith
      have hss : s = s' := by
        apply angle_inj hn
        apply angle_unique hrpos hr₁ (angle_pos hn hs) (angle_lt_pi hn hs) (angle_pos hn hs')
          (angle_lt_pi hn hs')
        · linarith
        · linarith
      subst hss
      exact ⟨t', Finset.mem_coe.2 (Finset.mem_filter.2 ⟨ht', hlt⟩), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
      refine ⟨pt_crossing hn hs ht1 ht2, ?_⟩
      obtain ⟨r₁, r₂, hr₁, hr₂, e1, e2, e3, e4⟩ := pt_spec hn hs ht1 ht2
      show ∃ r : ℝ, 0 ≤ r ∧ (pt n (s, t)).1 = -1 + r * Real.cos (Real.pi - angle n s) ∧
        (pt n (s, t)).2 = r * Real.sin (Real.pi - angle n s)
      refine ⟨r₁, hr₁.le, ?_, ?_⟩
      · rw [Real.cos_pi_sub, e1]
        ring
      · rw [Real.sin_pi_sub, e2]
  have hinj : Set.InjOn (fun t => pt n (s, t))
      (((indices n).filter (fun t => n < 2 * (s + t)) : Finset ℕ) : Set ℕ) := by
    intro t ht t' ht' he
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
    obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht')
    exact (pt_inj hn hs ht1 ht2 hs ht1' ht2' he).2
  rw [e, hinj.ncard_image, Set.ncard_coe_finset]

lemma cuts_right {n t : ℕ} (hn : 0 < n) (ht : t ∈ indices n) :
    (geometricCuts n false t).ncard = ((indices n).filter (fun s => n < 2 * (s + t))).card := by
  have e : geometricCuts n false t = (fun s => pt n (s, t)) ''
      (((indices n).filter (fun s => n < 2 * (s + t)) : Finset ℕ) : Set ℕ) := by
    ext p
    rw [mem_cuts_right]
    constructor
    · rintro ⟨hp, r, hr, f1, f2⟩
      have hy := hp.1
      obtain ⟨s', hs', t', ht', hlt, rfl⟩ := crossing_pt hn hp
      obtain ⟨r₁, r₂, hr₁, hr₂, e1, e2, e3, e4⟩ := pt_spec hn hs' ht' hlt
      have hrpos : 0 < r := by
        rcases hr.lt_or_eq with h | h
        · exact h
        · exfalso
          rw [← h, zero_mul] at f2
          linarith
      have htt : t = t' := by
        apply angle_inj hn
        apply angle_unique hrpos hr₂ (angle_pos hn ht) (angle_lt_pi hn ht) (angle_pos hn ht')
          (angle_lt_pi hn ht')
        · linarith
        · linarith
      subst htt
      exact ⟨s', Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hs', hlt⟩), rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
      refine ⟨pt_crossing hn hs1 ht hs2, ?_⟩
      obtain ⟨r₁, r₂, hr₁, hr₂, e1, e2, e3, e4⟩ := pt_spec hn hs1 ht hs2
      show ∃ r : ℝ, 0 ≤ r ∧ (pt n (s, t)).1 = 1 + r * Real.cos (angle n t) ∧
        (pt n (s, t)).2 = r * Real.sin (angle n t)
      exact ⟨r₂, hr₂.le, e3, e4⟩
  have hinj : Set.InjOn (fun s => pt n (s, t))
      (((indices n).filter (fun s => n < 2 * (s + t)) : Finset ℕ) : Set ℕ) := by
    intro s hs s' hs' he
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
    obtain ⟨hs1', hs2'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hs')
    exact (pt_inj hn hs1 ht hs2 hs1' ht hs2' he).1
  rw [e, hinj.ncard_image, Set.ncard_coe_finset]

lemma filter_card (m c s : ℕ) (hc : m ≤ c) (hs : s ∈ Icc 1 m) :
    ((Icc 1 m).filter (fun t => c < s + t)).card = s + m - c := by
  have h1 : (Icc 1 m).filter (fun t => c < s + t) = Icc (c + 1 - s) m := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have := Finset.mem_Icc.1 hs
    omega
  rw [h1, Nat.card_Icc]
  have := Finset.mem_Icc.1 hs
  omega

lemma sum_Icc_two (m : ℕ) : ∑ s ∈ Icc 1 m, (2 * s) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

lemma sum_Icc_two' (m : ℕ) : ∑ s ∈ Icc 1 m, (2 * s + 2) = m * (m + 1) + 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

lemma E_odd (m : ℕ) : graphE (2 * m + 1) = 2 + 2 * (m * (m + 1) + 2 * m) := by
  have e1 : indices (2 * m + 1) = Icc 1 m := by
    unfold indices
    congr 1
    omega
  have hterm : ∀ s ∈ Icc 1 m, ((geometricCuts (2 * m + 1) true s).ncard + 1) +
      ((geometricCuts (2 * m + 1) false s).ncard + 1) = 2 * s + 2 := by
    intro s hs
    have hs' : s ∈ indices (2 * m + 1) := by
      rw [e1]
      exact hs
    have hs1 := Finset.mem_Icc.1 hs
    have c1 : ((Icc 1 m).filter (fun t => 2 * m + 1 < 2 * (s + t))).card = s := by
      rw [Finset.filter_congr (q := fun t => m < s + t) (by intro t _; omega),
        filter_card m m s le_rfl hs]
      omega
    have c2 : ((Icc 1 m).filter (fun t => 2 * m + 1 < 2 * (t + s))).card = s := by
      rw [Finset.filter_congr (q := fun t => m < s + t) (by intro t _; omega),
        filter_card m m s le_rfl hs]
      omega
    rw [cuts_left (by omega) hs', cuts_right (by omega) hs', e1, c1, c2]
    ring
  unfold graphE
  rw [if_neg (by omega), if_neg (by omega), e1, Finset.sum_congr rfl hterm, sum_Icc_two']

lemma E_even (m : ℕ) : graphE (2 * m + 2) = 3 + 2 * (m * (m + 1)) := by
  have e1 : indices (2 * m + 2) = Icc 1 m := by
    unfold indices
    congr 1
    omega
  have hterm : ∀ s ∈ Icc 1 m, ((geometricCuts (2 * m + 2) true s).ncard + 1) +
      ((geometricCuts (2 * m + 2) false s).ncard + 1) = 2 * s := by
    intro s hs
    have hs' : s ∈ indices (2 * m + 2) := by
      rw [e1]
      exact hs
    have hs1 := Finset.mem_Icc.1 hs
    have c1 : ((Icc 1 m).filter (fun t => 2 * m + 2 < 2 * (s + t))).card = s - 1 := by
      rw [Finset.filter_congr (q := fun t => m + 1 < s + t) (by intro t _; omega),
        filter_card m (m + 1) s (by omega) hs]
      omega
    have c2 : ((Icc 1 m).filter (fun t => 2 * m + 2 < 2 * (t + s))).card = s - 1 := by
      rw [Finset.filter_congr (q := fun t => m + 1 < s + t) (by intro t _; omega),
        filter_card m (m + 1) s (by omega) hs]
      omega
    rw [cuts_left (by omega) hs', cuts_right (by omega) hs', e1, c1, c2]
    omega
  unfold graphE
  rw [if_neg (by omega), if_pos (by omega), e1, Finset.sum_congr rfl hterm, sum_Icc_two]

lemma closed_odd (m : ℕ) :
    2 * (graphE (2 * m + 1) : ℤ) = (2 * (m : ℤ) + 1) ^ 2 + 4 * (2 * (m : ℤ) + 1) - 1 := by
  rw [E_odd]
  push_cast
  ring

lemma closed_even (m : ℕ) :
    2 * (graphE (2 * m + 2) : ℤ) = (2 * (m : ℤ) + 2) ^ 2 - 2 * (2 * (m : ℤ) + 2) + 6 := by
  rw [E_even]
  push_cast
  ring

lemma rec6 (k : ℕ) : (graphE (k + 6) : ℤ) = graphE (k + 5) + 2 * (graphE (k + 4) : ℤ) -
    2 * (graphE (k + 3) : ℤ) - graphE (k + 2) + graphE (k + 1) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have h6 := closed_even (j + 2)
    have h5 := closed_odd (j + 2)
    have h4 := closed_even (j + 1)
    have h3 := closed_odd (j + 1)
    have h2 := closed_even j
    have h1 := closed_odd j
    have e6 : 2 * j + 6 = 2 * (j + 2) + 2 := by ring
    have e5 : 2 * j + 5 = 2 * (j + 2) + 1 := by ring
    have e4 : 2 * j + 4 = 2 * (j + 1) + 2 := by ring
    have e3 : 2 * j + 3 = 2 * (j + 1) + 1 := by ring
    rw [e6, e5, e4, e3]
    push_cast at h6 h5 h4 h3 h2 h1 ⊢
    linarith
  · have h6 := closed_odd (j + 3)
    have h5 := closed_even (j + 2)
    have h4 := closed_odd (j + 2)
    have h3 := closed_even (j + 1)
    have h2 := closed_odd (j + 1)
    have h1 := closed_even j
    have e6 : 2 * j + 1 + 6 = 2 * (j + 3) + 1 := by ring
    have e5 : 2 * j + 1 + 5 = 2 * (j + 2) + 2 := by ring
    have e4 : 2 * j + 1 + 4 = 2 * (j + 2) + 1 := by ring
    have e3 : 2 * j + 1 + 3 = 2 * (j + 1) + 2 := by ring
    have e2 : 2 * j + 1 + 2 = 2 * (j + 1) + 1 := by ring
    have e1 : 2 * j + 1 + 1 = 2 * j + 2 := by ring
    rw [e6, e5, e4, e3, e2, e1]
    push_cast at h6 h5 h4 h3 h2 h1 ⊢
    linarith

lemma v0 : (graphE 0 : ℤ) = 0 := by
  unfold graphE
  simp

lemma v1 : (graphE 1 : ℤ) = 2 := by
  have := closed_odd 0
  norm_num at this
  linarith

lemma v2 : (graphE 2 : ℤ) = 3 := by
  have := closed_even 0
  norm_num at this
  linarith

lemma v3 : (graphE 3 : ℤ) = 10 := by
  have := closed_odd 1
  norm_num at this
  linarith

lemma v4 : (graphE 4 : ℤ) = 7 := by
  have := closed_even 1
  norm_num at this
  linarith

lemma v5 : (graphE 5 : ℤ) = 22 := by
  have := closed_odd 2
  norm_num at this
  linarith

open PowerSeries in
lemma coeff_mk_mul_C_mul_X_pow (f : ℕ → ℤ) (c : ℤ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

open PowerSeries in
lemma coeff_C_mul_X_pow' (c : ℤ) (k n : ℕ) :
    coeff n (C c * X ^ k : PowerSeries ℤ) = if n = k then c else 0 := by
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

end OMA.A338043

open OMA.S_oeis_a338043 OMA.A338043 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a338043.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have h := closed_even m
      have e : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [e, if_neg (by omega), h]
      push_cast
      ring
    · have h := closed_odd k
      rw [if_pos (by omega), h]
      push_cast
      ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    have e1 : k + 6 - 1 = k + 5 := by omega
    have e2 : k + 6 - 2 = k + 4 := by omega
    have e3 : k + 6 - 3 = k + 3 := by omega
    have e4 : k + 6 - 4 = k + 2 := by omega
    have e5 : k + 6 - 5 = k + 1 := by omega
    rw [e1, e2, e3, e4, e5]
    exact rec6 k
  · show PowerSeries.mk (fun n => (graphE n : ℤ)) * ((1 - (X : PowerSeries ℤ)) ^ 3 * (1 + X) ^ 2) =
      X * (2 + X + 3 * X ^ 2 - 5 * X ^ 3 + 3 * X ^ 4)
    have hP : ((1 - X) ^ 3 * (1 + X) ^ 2 : PowerSeries ℤ) =
        C 1 * X ^ 0 + C (-1) * X ^ 1 + C (-2) * X ^ 2 + C 2 * X ^ 3 + C 1 * X ^ 4 +
          C (-1) * X ^ 5 := by
      simp only [map_neg, map_ofNat, map_one]
      ring
    have hQ : (X * (2 + X + 3 * X ^ 2 - 5 * X ^ 3 + 3 * X ^ 4) : PowerSeries ℤ) =
        C 2 * X ^ 1 + C 1 * X ^ 2 + C 3 * X ^ 3 + C (-5) * X ^ 4 + C 3 * X ^ 5 := by
      simp only [map_neg, map_ofNat, map_one]
      ring
    rw [hP, hQ]
    ext n
    simp only [mul_add, map_add, coeff_mk_mul_C_mul_X_pow, coeff_C_mul_X_pow']
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
      have h0 : 0 ≤ k + 6 := by omega
      have h1 : 1 ≤ k + 6 := by omega
      have h2 : 2 ≤ k + 6 := by omega
      have h3 : 3 ≤ k + 6 := by omega
      have h4 : 4 ≤ k + 6 := by omega
      have h5 : 5 ≤ k + 6 := by omega
      have n1 : ¬ k + 6 = 1 := by omega
      have n2 : ¬ k + 6 = 2 := by omega
      have n3 : ¬ k + 6 = 3 := by omega
      have n4 : ¬ k + 6 = 4 := by omega
      have n5 : ¬ k + 6 = 5 := by omega
      have e0 : k + 6 - 0 = k + 6 := by omega
      have e1 : k + 6 - 1 = k + 5 := by omega
      have e2 : k + 6 - 2 = k + 4 := by omega
      have e3 : k + 6 - 3 = k + 3 := by omega
      have e4 : k + 6 - 4 = k + 2 := by omega
      have e5 : k + 6 - 5 = k + 1 := by omega
      rw [if_pos h0, if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_pos h5, if_neg n1, if_neg n2,
        if_neg n3, if_neg n4, if_neg n5, e0, e1, e2, e3, e4, e5, rec6 k]
      ring
