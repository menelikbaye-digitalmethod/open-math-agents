import OMAStatements.S_mo_428780
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_428780 Real

theorem OMA.solution : type_of% @OMA.S_mo_428780.main := by
  rintro ⟨B, hB⟩
  set m : ℕ := B + 1
  have hm0 : (0 : ℝ) < m := by positivity
  set c : ℝ := π * m
  let f : ℝ → ℝ := fun x => cos (c * x)
  have hd1 : deriv f = fun x => -c * sin (c * x) := funext fun x => by
    have h := ((hasDerivAt_id' x).const_mul c).cos; rw [h.deriv]; ring
  have hd2 : iteratedDeriv 2 f = fun x => -(c ^ 2) * cos (c * x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; funext x
    have h := ((hasDerivAt_id' x).const_mul c).sin.const_mul (-c); rw [h.deriv]; ring
  have hd3 : iteratedDeriv 3 f = fun x => c ^ 3 * sin (c * x) := by
    rw [iteratedDeriv_succ, hd2]; funext x
    have h := ((hasDerivAt_id' x).const_mul c).cos.const_mul (-(c ^ 2)); rw [h.deriv]; ring
  have hle := hB f (fun x _ => analyticAt_cos.comp (analyticAt_const.mul analyticAt_id))
    ⟨0, by simp, by simp [f]⟩ (fun x _ => by rw [hd3, hd2, hd1]; dsimp [f]; ring)
  let z : ℕ → ℝ := fun k => ((k : ℝ) + 1 / 2) / m
  have hzmem : ∀ k < m, z k ∈ zeroSet f := fun k hk => by
    have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
    refine ⟨⟨by positivity, (div_le_one hm0).mpr (by linarith)⟩, ?_⟩
    change cos (c * z k) = 0
    rw [show c * z k = (k : ℝ) * π + π / 2 by dsimp [c, z]; field_simp,
      cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]
  let comp : ℕ → Set ℝ := fun k => connectedComponentIn (zeroSet f) (z k)
  have hinj : Set.InjOn comp (Finset.range m) := by
    intro k hk l hl hkl
    by_contra hne
    wlog hlt : k < l generalizing k l
    · exact this hl hk hkl.symm (Ne.symm hne) (by omega)
    have hsub : Set.Icc (z k) (z l) ⊆ zeroSet f :=
      (isPreconnected_connectedComponentIn.Icc_subset
        (mem_connectedComponentIn (hzmem k (Finset.mem_range.mp hk)))
        (by change z l ∈ comp k; rw [hkl]; exact mem_connectedComponentIn (hzmem l (Finset.mem_range.mp hl)))).trans
        (connectedComponentIn_subset _ _)
    have hw : ((k : ℝ) + 1) / m ∈ Set.Icc (z k) (z l) := by
      have : (k : ℝ) + 1 ≤ l := by exact_mod_cast hlt
      exact ⟨div_le_div_of_nonneg_right (by linarith) hm0.le,
        div_le_div_of_nonneg_right (by linarith) hm0.le⟩
    have h0 : cos (c * (((k : ℝ) + 1) / m)) = 0 := (hsub hw).2
    rw [show c * (((k : ℝ) + 1) / m) = ((k + 1 : ℕ) : ℝ) * π by dsimp [c]; field_simp; push_cast; ring,
      cos_nat_mul_pi] at h0
    exact pow_ne_zero _ (by norm_num) h0
  have h1 : (m : ℕ∞) ≤ B := by
    calc (m : ℕ∞) = ((Finset.range m).image comp).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      _ = (((Finset.range m).image comp : Finset (Set ℝ)) : Set (Set ℝ)).encard :=
          (Set.encard_coe_eq_coe_finsetCard _).symm
      _ ≤ (zeroComponents f).encard := Set.encard_le_encard fun C hC => by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hC
          exact ⟨z k, hzmem k (Finset.mem_range.mp hk), rfl⟩
      _ ≤ B := hle
  have : m ≤ B := by exact_mod_cast h1
  omega
