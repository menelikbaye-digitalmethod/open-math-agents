import FormalConjectures.OEIS.«153330»
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- Credit: @perturbedmuffin

/-!
The candidate nearest-integer law for odd-operation counts separates the
arithmetic of stopping times from frequency estimates. An imbalance at one
exact magnitude is the difference of two cumulative tail imbalances.
-/

namespace OMA.R_OeisA153330_conjecture4_R2

open OeisA153330 (a collatzSteps collatzStep)
open Filter
open scoped Topology

private noncomputable def oddCount (n : ℕ) : Option ℤ :=
  (collatzSteps n).map fun t =>
    (((Finset.range t).filter fun j => ((collatzStep^[j]) n) % 2 = 1).card : ℤ)

private noncomputable def oddDiff (n : ℕ) : Option ℤ :=
  if n < 3 then none
  else match oddCount (n + 1), oddCount n with
    | some p, some q => some (p - q)
    | _, _ => none

private noncomputable def rate : ℝ := Real.log 6 / Real.log 2

private def eligible (m : ℤ) : Prop := m.natAbs ∉ ({1, 3, 6, 16} : Finset ℕ)

private def near (m d : ℤ) : Prop := |(m : ℝ) - rate * (d : ℝ)| < 1 / 2

private def count (f : ℕ → Option ℤ) (d : ℤ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun i => f i = some d).card

private noncomputable def upperSet (f : ℕ → Option ℤ) (d : ℤ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter fun i => ∃ e : ℤ, f i = some e ∧ d ≤ e

private def reverse (f : ℕ → Option ℤ) (i : ℕ) : Option ℤ := (f i).map fun e => -e

private noncomputable def tail (d : ℤ) (n : ℕ) : ℝ :=
  (upperSet oddDiff d n).card - ((upperSet (reverse oddDiff) d n).card : ℝ)

private def occurs (f : ℕ → Option ℤ) (d : ℤ) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ (f i = some d ∨ f i = some (-d))

private noncomputable def mass (d : ℤ) (n : ℕ) : ℝ :=
  (count oddDiff d n : ℝ) + (count oddDiff (-d) n : ℝ)

private theorem upper_split (f : ℕ → Option ℤ) (d : ℤ) (n : ℕ) :
    (upperSet f d n).card = count f d n + (upperSet f (d + 1) n).card := by
  classical
  let exactSet := (Finset.Icc 1 n).filter fun i => f i = some d
  have hdisjoint : Disjoint exactSet (upperSet f (d + 1) n) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have he := (Finset.mem_filter.mp hi).2
    obtain ⟨_, e, he', hl⟩ := Finset.mem_filter.mp hj
    rw [he, Option.some.injEq] at he'
    omega
  have hsplit : upperSet f d n = exactSet ∪ upperSet f (d + 1) n := by
    ext i
    simp only [upperSet, exactSet, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hi, e, he, hl⟩
      by_cases h : e = d
      · exact Or.inl ⟨hi, h ▸ he⟩
      · exact Or.inr ⟨hi, e, he, by omega⟩
    · rintro (⟨hi, he⟩ | ⟨hi, e, he, hl⟩)
      · exact ⟨hi, d, he, le_rfl⟩
      · exact ⟨hi, e, he, by omega⟩
  rw [hsplit, Finset.card_union_of_disjoint hdisjoint]
  rfl

private theorem count_reverse (f : ℕ → Option ℤ) (d : ℤ) (n : ℕ) :
    count (reverse f) d n = count f (-d) n := by
  unfold count
  congr 1
  apply Finset.filter_congr
  intro i _
  cases h : f i <;> simp [reverse, h, neg_eq_iff_eq_neg]

private theorem tail_difference (d : ℤ) (n : ℕ) :
    tail d n - tail (d + 1) n = (count oddDiff d n : ℝ) - count oddDiff (-d) n := by
  have hp := congrArg (fun k : ℕ => (k : ℝ)) (upper_split oddDiff d n)
  have hm := congrArg (fun k : ℕ => (k : ℝ)) (upper_split (reverse oddDiff) d n)
  rw [count_reverse] at hm
  push_cast at hp hm
  unfold tail
  linarith

private theorem separated {a b : ℤ} (h : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - b| := by
  rcases lt_or_gt_of_ne h with hab | hba
  · have h' : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h' : (b : ℝ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a by omega)
    rw [abs_of_nonneg (by linarith)]
    linarith

private theorem rate_gt_one : 1 < rate := by
  unfold rate
  apply (lt_div_iff₀ (Real.log_pos (by norm_num))).mpr
  simpa only [one_mul] using Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 6)

private theorem unique_value {m b d : ℤ} (hm : near m d) (hb : near b d) : m = b := by
  unfold near at hm hb
  by_contra h
  have ht := abs_sub_le (m : ℝ) (rate * (d : ℝ)) (b : ℝ)
  rw [abs_sub_comm (rate * (d : ℝ)) (b : ℝ)] at ht
  exact (not_lt_of_ge (separated h)) (ht.trans_lt (by linarith only [hm, hb]))

private theorem unique_odd {m d e : ℤ} (hd : near m d) (he : near m e) : d = e := by
  unfold near at hd he
  by_contra h
  have ht := abs_sub_le (rate * (d : ℝ)) (m : ℝ) (rate * (e : ℝ))
  rw [abs_sub_comm (rate * (d : ℝ)) (m : ℝ), ← mul_sub, abs_mul,
    abs_of_pos (zero_lt_one.trans rate_gt_one)] at ht
  have hp := mul_le_mul_of_nonneg_left (separated h) (zero_lt_one.trans rate_gt_one).le
  linarith only [ht, hp, hd, he, rate_gt_one]

private theorem neg_near {m d : ℤ} (h : near m d) : near (-m) (-d) := by
  unfold near at h ⊢
  push_cast
  rw [show -(m : ℝ) - rate * -(d : ℝ) = -((m : ℝ) - rate * (d : ℝ)) by ring, abs_neg]
  exact h

private theorem defined_iff (n : ℕ) (hn : 3 ≤ n) :
    (∃ m, a n = some m) ↔ ∃ d, oddDiff n = some d := by
  have hn0 : n ≠ 0 := by omega
  have hn3 : ¬ n < 3 := by omega
  cases h₁ : collatzSteps n <;> cases h₂ : collatzSteps (n + 1) <;>
    simp [a, oddDiff, oddCount, hn0, hn3, h₁, h₂]

private theorem index_ge_three {n : ℕ} {m : ℤ} (hm : eligible m) (h : a n = some m) : 3 ≤ n := by
  by_contra! hn
  interval_cases n
  · simp [OeisA153330.a_0] at h
  · have he : m = 1 := by simpa [OeisA153330.a_1, eq_comm] using h
    exact hm (by simp [he])
  · have he : m = 6 := by simpa [OeisA153330.a_2, eq_comm] using h
    exact hm (by simp [he])

private theorem count_map
    (law : ∀ n : ℕ, 3 ≤ n → ∀ m d, a n = some m → oddDiff n = some d → near m d)
    {m d : ℤ} (hm : eligible m) (hd : near m d) (n : ℕ) :
    count a m n = count oddDiff d n := by
  unfold count
  congr 1
  apply Finset.filter_congr
  intro i _
  constructor
  · intro ha
    have hi := index_ge_three hm ha
    obtain ⟨e, he⟩ := (defined_iff i hi).mp ⟨m, ha⟩
    exact (unique_odd (law i hi m e ha he) hd) ▸ he
  · intro he
    have hi : 3 ≤ i := by
      by_contra! hn
      simp [oddDiff, hn] at he
    obtain ⟨j, hj⟩ := (defined_iff i hi).mpr ⟨d, he⟩
    exact (unique_value (law i hi j d hj he) hd) ▸ hj

private theorem eventually_positive {f : ℕ → Option ℤ} {d : ℤ} (h : occurs f d) :
    ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (count f d n : ℝ) + (count f (-d) n : ℝ) := by
  obtain ⟨i, hi, ha | ha⟩ := h
  · filter_upwards [eventually_ge_atTop i] with n hn
    have hc : 0 < count f d n := Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hn⟩, ha⟩⟩
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast hc) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop i] with n hn
    have hc : 0 < count f (-d) n := Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hn⟩, ha⟩⟩
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by exact_mod_cast hc)

private theorem ratio_of_discrepancy {P Q : ℕ → ℝ}
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < P n + Q n)
    (hlim : Tendsto (fun n : ℕ => (P n - Q n) / (P n + Q n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => P n / Q n) atTop (𝓝 1) := by
  let D := fun n : ℕ => (P n - Q n) / (P n + Q n)
  have hp : Tendsto (fun n => 1 + D n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlim
  have hq : Tendsto (fun n => 1 - D n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  have hratio := hp.div hq one_ne_zero
  rw [div_self one_ne_zero] at hratio
  refine hratio.congr' ?_
  filter_upwards [hpos, hq.eventually_ne one_ne_zero] with n hs hn
  change ((1 + D n) / (1 - D n)) = P n / Q n
  have hQ : Q n ≠ 0 := by
    intro hz
    have hp0 : P n ≠ 0 := by rw [hz, add_zero] at hs; exact hs.ne'
    exact hn (by simp [D, hz, hp0])
  simp only [D] at hn ⊢
  field_simp [hs.ne', hn, hQ]
  ring

/-- The candidate nearest-integer law for adjacent pairs with defined stopping times. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ m d, a n = some m → oddDiff n = some d → near m d

/-- An upper bound on the change in signed imbalance when the tail
threshold advances by one. -/
def H2 : Prop := ∀ d : ℤ, 0 < d → (∃ m, eligible m ∧ near m d) → occurs oddDiff d →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, tail d n ≤ tail (d + 1) n + ε * mass d n

/-- A lower bound on the change in signed imbalance on the same scale. -/
def H3 : Prop := ∀ d : ℤ, 0 < d → (∃ m, eligible m ∧ near m d) → occurs oddDiff d →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, tail (d + 1) n ≤ tail d n + ε * mass d n

theorem main : H1 → H2 → H3 → type_of% @OeisA153330.conjecture4 := by
  intro law upper lower m hm hocc
  change eligible m at hm
  change Tendsto (fun n : ℕ => (count a m n : ℝ) / count a (-m) n) atTop (𝓝 1)
  have hcase (m d : ℤ) (hm : eligible m) (hd : 0 < d) (hmd : near m d) (ho : occurs oddDiff d) :
      Tendsto (fun n : ℕ => (count a m n : ℝ) / count a (-m) n) atTop (𝓝 1) := by
    have hm' : eligible (-m) := by simpa [eligible] using hm
    have hpos := eventually_positive ho
    have hdiscrepancy : Tendsto
        (fun n : ℕ => ((count oddDiff d n : ℝ) - count oddDiff (-d) n) / mass d n)
        atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      have hε' : 0 < ε / 2 := by positivity
      filter_upwards [hpos, upper d hd ⟨m, hm, hmd⟩ ho (ε / 2) hε',
        lower d hd ⟨m, hm, hmd⟩ ho (ε / 2) hε'] with n hp hu hl
      have hp' : 0 < mass d n := hp
      rw [Real.dist_eq, sub_zero, ← tail_difference, abs_div, abs_of_pos hp']
      apply (div_lt_iff₀ hp').mpr
      rw [abs_lt]
      constructor <;> nlinarith only [hu, hl, mul_pos hε hp']
    have hr := ratio_of_discrepancy hpos hdiscrepancy
    exact hr.congr (fun n => by rw [count_map law hm hmd n, count_map law hm' (neg_near hmd) n])
  obtain ⟨i, hi, ha⟩ := hocc
  by_cases hm0 : m = 0
  · subst m
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i] with n hn
    have hcnt : 0 < count a 0 n := Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hn⟩, ha⟩⟩
    have hnz : (count a 0 n : ℝ) ≠ 0 := by exact_mod_cast hcnt.ne'
    simp [hnz]
  have hi' := index_ge_three hm ha
  obtain ⟨d, hd⟩ := (defined_iff i hi').mp ⟨m, ha⟩
  have hmd := law i hi' m d ha hd
  have hd0 : d ≠ 0 := by
    intro he
    subst d
    exact hm0 (unique_value hmd (by norm_num [near]))
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · have hm' : eligible (-m) := by simpa [eligible] using hm
    have hr := hcase (-m) (-d) hm' (by omega) (neg_near hmd)
      ⟨i, hi, Or.inr (by simpa using hd)⟩
    have hInv := hr.inv₀ one_ne_zero
    simpa [inv_div] using hInv
  · exact hcase m d hm hpos hmd ⟨i, hi, Or.inl hd⟩

end OMA.R_OeisA153330_conjecture4_R2
