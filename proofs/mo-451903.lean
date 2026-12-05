import OMAStatements.S_mo_451903
import Mathlib

/-
The answer is no, as on the page. The counterexample used here is simpler than the one reported
there (the triadic example of Anthony Quas): a piecewise constant function whose jumps accumulate
only at `0`.

1. The function. Let `c k = 1 / k` for even integers `k` and `c k = 0` for odd `k`, and
   `f t = c ⌈1 / t⌉`. On each interval `[1 / k, 1 / (k - 1))`, `k ≥ 2`, and on `[1, ∞)` (`k = 1`),
   `f` is constant with value `c k`.
2. One-sided limits (`ceil_right`, `ceil_left`, `f_right`, `f_left`). For `t > 0` one has
   `⌈1 / s⌉ = ⌈1 / t⌉` for `s` slightly bigger than `t`, and `⌈1 / s⌉ = ⌊1 / t⌋ + 1` for `s`
   slightly smaller than `t` (because `1 / s` is then slightly bigger than `1 / t`). So `f` is
   right-continuous at `t` and has the left limit `c (⌊1 / t⌋ + 1)` at `t`. At `0` one has
   `f 0 = 0` and `0 ≤ f s ≤ s` for `s > 0` (`f_right_zero`). Hence `f` is càdlàg (`f_cadlag`).
3. Jumps (`f_p`, `leftLim_p`, `jump_ge`, `p_mem`). At the point `p k = 1 / (k + 1)`,
   `k = 0, 1, 2, ...`, we get `f (p k) = c (k + 1)` and `f (p k -) = c (k + 2)`. Exactly one of
   `k + 1`, `k + 2` is even, so the jump has absolute value `1 / (k + 1)` or `1 / (k + 2)`, in any
   case at least `1 / (k + 2)`. In particular `f` is not continuous at `p k`, so `p k` belongs to
   the index set `𝒟(f)`.
4. No `x`-nice partition exists (`not_summable_jumps`). Let `P` be one. The collection of the
   parts of `P` that contain some `p k` has a least element `I0`; say `p k0 ∈ I0`. For `j ≥ k0`
   the part containing `p j` is `I0`, or lies entirely above `I0`; the latter is impossible since
   `p j ≤ p k0`. So `I0` contains every `p j` with `j ≥ k0`, and the sum over `I0` of the absolute
   values of the jumps is at least `∑_{j ≥ k0} 1 / (j + 2) = ∞`. This contradicts the summability
   that an `x`-nice partition requires of each of its parts. The recursion that defines the sums
   is not needed, and neither is the fact that the parts are intervals.
-/

namespace OMA.P_mo_451903

open OMA.S_mo_451903 Topology Filter

/-- `c k = 1 / k` for even `k` and `c k = 0` for odd `k`. -/
noncomputable def c (k : ℤ) : ℝ := if Even k then (k : ℝ)⁻¹ else 0

/-- The counterexample: `f t = c ⌈1 / t⌉`. -/
noncomputable def f (t : ℝ) : ℝ := c ⌈t⁻¹⌉

theorem ceil_right (t : ℝ) (ht : 0 < t) : ∀ᶠ s in 𝓝[>] t, ⌈s⁻¹⌉ = ⌈t⁻¹⌉ := by
  have h1 : Tendsto (fun s : ℝ => s⁻¹) (𝓝[>] t) (𝓝 t⁻¹) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_inv₀ ht.ne')
  have h0 : ((⌈t⁻¹⌉ : ℤ) : ℝ) - 1 < t⁻¹ := by
    have := Int.ceil_lt_add_one t⁻¹
    linarith
  have h2 : ∀ᶠ s in 𝓝[>] t, ((⌈t⁻¹⌉ : ℤ) : ℝ) - 1 < s⁻¹ := h1.eventually (lt_mem_nhds h0)
  have h3 : ∀ᶠ s in 𝓝[>] t, s ∈ Set.Ioi t := self_mem_nhdsWithin
  filter_upwards [h2, h3] with s hs1 hs2
  rw [Int.ceil_eq_iff]
  refine ⟨hs1, ?_⟩
  have h4 : s⁻¹ ≤ t⁻¹ := inv_anti₀ ht (le_of_lt hs2)
  exact h4.trans (Int.le_ceil _)

theorem ceil_left (t : ℝ) (ht : 0 < t) : ∀ᶠ s in 𝓝[<] t, ⌈s⁻¹⌉ = ⌊t⁻¹⌋ + 1 := by
  have h1 : Tendsto (fun s : ℝ => s⁻¹) (𝓝[<] t) (𝓝 t⁻¹) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_inv₀ ht.ne')
  have h2 : ∀ᶠ s in 𝓝[<] t, s⁻¹ < ((⌊t⁻¹⌋ : ℤ) : ℝ) + 1 :=
    h1.eventually (gt_mem_nhds (Int.lt_floor_add_one _))
  have h3 : ∀ᶠ s in 𝓝[<] t, s ∈ Set.Ioo 0 t := Ioo_mem_nhdsLT ht
  filter_upwards [h2, h3] with s hs1 hs2
  rw [Int.ceil_eq_iff]
  push_cast
  refine ⟨?_, hs1.le⟩
  have h4 : t⁻¹ < s⁻¹ := (inv_lt_inv₀ ht hs2.1).2 hs2.2
  have h5 := Int.floor_le t⁻¹
  linarith

theorem f_right (t : ℝ) (ht : 0 < t) : Tendsto f (𝓝[>] t) (𝓝 (f t)) := by
  have h : (fun _ : ℝ => f t) =ᶠ[𝓝[>] t] f := by
    filter_upwards [ceil_right t ht] with s hs
    simp only [f, hs]
  exact tendsto_const_nhds.congr' h

theorem f_left (t : ℝ) (ht : 0 < t) : Tendsto f (𝓝[<] t) (𝓝 (c (⌊t⁻¹⌋ + 1))) := by
  have h : (fun _ : ℝ => c (⌊t⁻¹⌋ + 1)) =ᶠ[𝓝[<] t] f := by
    filter_upwards [ceil_left t ht] with s hs
    simp only [f, hs]
  exact tendsto_const_nhds.congr' h

theorem c_nonneg (k : ℤ) (hk : 0 ≤ k) : 0 ≤ c k := by
  unfold c
  split_ifs
  · have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact inv_nonneg.2 this
  · exact le_rfl

theorem c_le (k : ℤ) (hk : 0 ≤ k) : c k ≤ (k : ℝ)⁻¹ := by
  unfold c
  split_ifs
  · exact le_rfl
  · have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact inv_nonneg.2 this

theorem f_zero : f 0 = 0 := by
  simp [f, c]

theorem f_right_zero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := by
  rw [f_zero]
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hid ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0 : ℝ) < s := hs
    have h1 : 0 < ⌈s⁻¹⌉ := Int.ceil_pos.2 (inv_pos.2 hs')
    exact c_nonneg _ h1.le
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0 : ℝ) < s := hs
    have h1 : 0 < ⌈s⁻¹⌉ := Int.ceil_pos.2 (inv_pos.2 hs')
    have h2 : f s ≤ ((⌈s⁻¹⌉ : ℤ) : ℝ)⁻¹ := c_le _ h1.le
    have h3 : ((⌈s⁻¹⌉ : ℤ) : ℝ)⁻¹ ≤ (s⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hs') (Int.le_ceil _)
    rw [inv_inv] at h3
    exact h2.trans h3

theorem f_cadlag : IsCadlag f := by
  constructor
  · intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; exact f_right_zero
    · exact f_right t h
  · intro t ht
    exact ⟨_, f_left t ht.1⟩

/-- The points `1 / (k + 1)`. -/
noncomputable def p (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

theorem p_pos (k : ℕ) : 0 < p k := by
  unfold p; positivity

theorem p_le_one (k : ℕ) : p k ≤ 1 := by
  unfold p
  have h : (1 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  exact inv_le_one_of_one_le₀ h

theorem p_inv (k : ℕ) : (p k)⁻¹ = (((k : ℤ) + 1 : ℤ) : ℝ) := by
  unfold p
  rw [inv_inv]
  push_cast
  rfl

theorem f_p (k : ℕ) : f (p k) = c ((k : ℤ) + 1) := by
  unfold f
  rw [p_inv, Int.ceil_intCast]

theorem leftLim_p (k : ℕ) : Function.leftLim f (p k) = c ((k : ℤ) + 1 + 1) := by
  have h := f_left (p k) (p_pos k)
  rw [p_inv, Int.floor_intCast] at h
  exact leftLim_eq_of_tendsto h

theorem jump_ge (k : ℕ) : ((k : ℝ) + 2)⁻¹ ≤ ‖f (p k) - Function.leftLim f (p k)‖ := by
  rw [f_p, leftLim_p]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : (((k : ℤ) + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  have h2 : (((k : ℤ) + 1 + 1 : ℤ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  by_cases he : Even ((k : ℤ) + 1)
  · have he' : ¬ Even ((k : ℤ) + 1 + 1) := fun h => (Int.even_add_one.1 h) he
    unfold c
    rw [if_pos he, if_neg he', sub_zero, h1, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by linarith)
  · have he' : Even ((k : ℤ) + 1 + 1) := Int.even_add_one.2 he
    unfold c
    rw [if_neg he, if_pos he', zero_sub, norm_neg, h2, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]

theorem p_mem (k : ℕ) : p k ∈ discontinuities f := by
  refine ⟨⟨p_pos k, p_le_one k⟩, fun hc => ?_⟩
  have h1 : Set.Icc (0 : ℝ) 1 ∈ 𝓝[<] (p k) :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT (p_pos k))
      (fun s hs => ⟨hs.1.le, (hs.2.le).trans (p_le_one k)⟩)
  have h2 : Tendsto f (𝓝[<] (p k)) (𝓝 (f (p k))) :=
    hc.tendsto.mono_left (nhdsWithin_le_iff.2 h1)
  have h3 : Function.leftLim f (p k) = f (p k) := leftLim_eq_of_tendsto h2
  have h4 := jump_ge k
  rw [h3, sub_self, norm_zero] at h4
  have h5 : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
  linarith

theorem p_anti (j k : ℕ) (h : k ≤ j) : p j ≤ p k := by
  unfold p
  have h1 : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
  exact inv_anti₀ (by positivity) (by linarith)

theorem p_injective : Function.Injective p := by
  intro j k h
  unfold p at h
  have h1 : (j : ℝ) + 1 = (k : ℝ) + 1 := inv_injective h
  have h2 : (j : ℝ) = (k : ℝ) := by linarith
  exact_mod_cast h2

theorem not_summable_jumps :
    ¬ IsSummableFamily (fun t : discontinuities f => f t - Function.leftLim f t) := by
  rintro ⟨P, ⟨⟨hpart, -, hwo⟩, hsum⟩, -⟩
  let q : ℕ → discontinuities f := fun k => ⟨p k, p_mem k⟩
  have hblock : ∀ k, ∃ I, I ∈ P ∧ q k ∈ I := fun k => (hpart.2 (q k)).exists
  let C : Set (Set (discontinuities f)) := {I | I ∈ P ∧ ∃ k, q k ∈ I}
  have hCne : C.Nonempty := by
    obtain ⟨I, hI, hq⟩ := hblock 0
    exact ⟨I, hI, 0, hq⟩
  obtain ⟨I0, ⟨hI0P, k0, hk0⟩, hmin⟩ := hwo C (fun I hI => hI.1) hCne
  have hall : ∀ j, q (j + k0) ∈ I0 := by
    intro j
    obtain ⟨I', hI'P, hq⟩ := hblock (j + k0)
    rcases hmin I' ⟨hI'P, j + k0, hq⟩ with h | h
    · rw [h]; exact hq
    · exfalso
      have h1 : q k0 < q (j + k0) := h (q k0) hk0 (q (j + k0)) hq
      have h2 : p k0 < p (j + k0) := h1
      have h3 : p (j + k0) ≤ p k0 := p_anti (j + k0) k0 (Nat.le_add_left _ _)
      linarith
  have hs := hsum I0 hI0P
  have hinj : Function.Injective (fun j : ℕ => (⟨q (j + k0), hall j⟩ : I0)) := by
    intro j j' h
    have h1 : p (j + k0) = p (j' + k0) := congrArg (fun z : I0 => ((z : discontinuities f) : ℝ)) h
    have h2 := p_injective h1
    omega
  have hs2 := hs.comp_injective hinj
  have hs3 : Summable (fun j : ℕ => (((j + k0 : ℕ) : ℝ) + 2)⁻¹) :=
    Summable.of_nonneg_of_le (fun j => by positivity) (fun j => jump_ge (j + k0)) hs2
  have hs4 : Summable (fun n : ℕ => ((n : ℝ))⁻¹) := by
    rw [← summable_nat_add_iff (k0 + 2)]
    have he : (fun j : ℕ => (((j + (k0 + 2) : ℕ) : ℝ))⁻¹) =
        (fun j : ℕ => (((j + k0 : ℕ) : ℝ) + 2)⁻¹) := by
      funext j
      congr 1
      push_cast
      ring
    rw [he]
    exact hs3
  exact Real.not_summable_natCast_inv hs4

end OMA.P_mo_451903

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451903.main) :=
  fun h => OMA.P_mo_451903.not_summable_jumps (h OMA.P_mo_451903.f OMA.P_mo_451903.f_cadlag)
