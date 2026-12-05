import FormalConjectures.Other.BeaverMathOlympiad

-- Reduction BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set.R3 of Antihydra (4/3-grid two-receipt split)
-- Credit: @simsicon

/-!
# Antihydra, counting form: 150,981,972 finite horizon and sparse 4/3-grid 2/5-density

With `a 0 = 8` and `a (n + 1) = 3 * a n / 2`, define the sparse `4/3`-ratio checkpoint schedule
`t 0 = 100663296`, `t (k + 1) = 4 * t k / 3`.

* `H1`: safety for every `n ≤ 150981972`, together with `2 * 100663296 ≤ 5 * E(100663296)`.
* `H2`: the `2/5` density bound `2 * t k ≤ 5 * E(t k)` at every checkpoint `k ≥ 1`.

By sharp two-endpoint interpolation (`2 * E(s) + E(t) ≥ t` suffices for every `k ∈ [s, t]`),
`H1` and `H2` imply the full Antihydra conjecture.
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R3

private lemma odd_add_even (a : ℕ → ℕ) (n : ℕ) :
    ((Finset.Ico 0 n).filter fun x ↦ Odd (a x)).card +
      ((Finset.Ico 0 n).filter fun x ↦ Even (a x)).card = n := by
  have hiff : ∀ x, Odd (a x) ↔ ¬ Even (a x) := fun x ↦ Nat.not_even_iff_odd.symm
  simp_rw [hiff]
  rw [add_comm, Finset.card_filter_add_card_filter_not, Nat.card_Ico, Nat.sub_zero]

private lemma even_admissible (a : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) :
    ((Finset.Ico 0 s).filter fun x ↦ Even (a x)).card ≤
      ((Finset.Ico 0 t).filter fun x ↦ Even (a x)).card ∧
    ((Finset.Ico 0 t).filter fun x ↦ Even (a x)).card + s ≤
      ((Finset.Ico 0 s).filter fun x ↦ Even (a x)).card + t := by
  constructor
  · exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hst))
  · have hunion : Finset.Ico 0 s ∪ Finset.Ico s t = Finset.Ico 0 t :=
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le s) hst
    have hcard : ((Finset.Ico 0 t).filter fun x ↦ Even (a x)).card ≤
        ((Finset.Ico 0 s).filter fun x ↦ Even (a x)).card +
          ((Finset.Ico s t).filter fun x ↦ Even (a x)).card := by
      rw [← hunion, Finset.filter_union]
      exact Finset.card_union_le _ _
    have hseg : ((Finset.Ico s t).filter fun x ↦ Even (a x)).card ≤ t - s := by
      calc ((Finset.Ico s t).filter fun x ↦ Even (a x)).card
          ≤ (Finset.Ico s t).card := Finset.card_filter_le _ _
        _ = t - s := Nat.card_Ico s t
    omega

private lemma grid_step_ge (k : ℕ) :
    Nat.rec (motive := fun _ ↦ ℕ) 100663296 (fun _ x ↦ 4 * x / 3) k + 1 ≤
      Nat.rec (motive := fun _ ↦ ℕ) 100663296 (fun _ x ↦ 4 * x / 3) (k + 1) := by
  have hge3 : ∀ m : ℕ, 3 ≤ Nat.rec (motive := fun _ ↦ ℕ) 100663296 (fun _ x ↦ 4 * x / 3) m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih => change 3 ≤ 4 * _ / 3; omega
  have hm := hge3 k
  change Nat.rec (motive := fun _ ↦ ℕ) 100663296 (fun _ x ↦ 4 * x / 3) k + 1 ≤
    4 * Nat.rec (motive := fun _ ↦ ℕ) 100663296 (fun _ x ↦ 4 * x / 3) k / 3
  omega

private lemma grid_unbounded (n : ℕ) :
    n ≤ Nat.rec (motive := fun _ ↦ ℕ) 100663296 (fun _ x ↦ 4 * x / 3) n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep := grid_step_ge n
    omega

/-- Certified initial range through `150,981,972` and base `2/5`-density at `100,663,296`. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), a 0 = 8 → (∀ n, a (n + 1) = (3 * a n) / 2) →
    (∀ n : ℕ, n ≤ 150981972 →
      ((Finset.Ico 0 n).filter fun x ↦ Odd (a x)).card ≤
        2 * ((Finset.Ico 0 n).filter fun x ↦ Even (a x)).card) ∧
    2 * 100663296 ≤ 5 * ((Finset.Ico 0 100663296).filter fun x ↦ Even (a x)).card

/-- Open asymptotic core: `2/5`-density along the `4/3`-ratio schedule from `100,663,296`. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), a 0 = 8 → (∀ n, a (n + 1) = (3 * a n) / 2) →
    ∀ k : ℕ, 1 ≤ k →
      let t : ℕ := Nat.rec (motive := fun _ ↦ ℕ) 100663296 (fun _ x ↦ 4 * x / 3) k
      2 * t ≤ 5 * ((Finset.Ico 0 t).filter fun x ↦ Even (a x)).card

theorem main : H1 → H2 → type_of% @BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set := by
  intro h1 h2 a a_ini a_rec n
  have h1' := h1 a a_ini a_rec
  have h2' := h2 a a_ini a_rec
  have hall : ∀ k : ℕ,
      let t : ℕ := Nat.rec (motive := fun _ ↦ ℕ) 100663296 (fun _ x ↦ 4 * x / 3) k
      2 * t ≤ 5 * ((Finset.Ico 0 t).filter fun x ↦ Even (a x)).card := by
    intro k
    cases k with
    | zero => exact h1'.2
    | succ k => exact h2' (k + 1) (by omega)
  have hsafe : ∀ k m : ℕ,
      m ≤ Nat.rec (motive := fun _ ↦ ℕ) 100663296 (fun _ x ↦ 4 * x / 3) k →
      m ≤ 3 * ((Finset.Ico 0 m).filter fun x ↦ Even (a x)).card := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have hcov := h1'.1 m (by change m ≤ 100663296 at hm; omega)
      have hcnt := odd_add_even a m
      omega
    | succ k ih =>
      intro m hm
      let s : ℕ := Nat.rec (motive := fun _ ↦ ℕ) 100663296 (fun _ x ↦ 4 * x / 3) k
      let t : ℕ := Nat.rec (motive := fun _ ↦ ℕ) 100663296 (fun _ x ↦ 4 * x / 3) (k + 1)
      rcases Nat.le_total m s with hlow | hsm
      · exact ih m hlow
      · have hmt : m ≤ t := hm
        have hl := (even_admissible a hsm).1
        have hr := (even_admissible a hmt).2
        have hds : 2 * s ≤ 5 * ((Finset.Ico 0 s).filter fun x ↦ Even (a x)).card := hall k
        have hdt : 2 * t ≤ 5 * ((Finset.Ico 0 t).filter fun x ↦ Even (a x)).card := hall (k + 1)
        have hratio : 3 * t ≤ 4 * s := by
          change 3 * (4 * s / 3) ≤ 4 * s
          omega
        omega
  have hmain := hsafe n n (grid_unbounded n)
  have hcnt := odd_add_even a n
  omega

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R3
