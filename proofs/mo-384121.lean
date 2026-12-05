import OMAStatements.S_mo_384121
import Mathlib

/-! Completing the square puts the elliptic curve in the form Y² = x³ + 1.
For x ≠ 2, the line through (2, -3) and (x, Y) determines a quartic point
with second coordinate one. Its first coordinate is one plus the slope.
Each slope allows only finitely many elliptic points. -/

open OMA.S_mo_384121 Set
namespace OMA.QuarticProof

private lemma quadratic_finite (a b : K) : {w : K | w^2 + a*w + b = 0}.Finite := by
  classical
  by_cases h : ∃ u : K, u^2 + a*u + b = 0
  · obtain ⟨u, hu⟩ := h
    apply (Set.toFinite ({u, -u-a} : Set K)).subset
    intro w (hw : w^2 + a*w + b = 0)
    have H : (w-u)*(w+u+a) = 0 := by linear_combination hw - hu
    rcases mul_eq_zero.mp H with h | h
    · simp [sub_eq_zero.mp h]
    · exact Or.inr (by change w = -u-a; linear_combination h)
  · simp [show {w : K | w^2+a*w+b=0} = ∅ from eq_empty_iff_forall_notMem.mpr (by simpa using h)]

private def slopes : Set K := {t | ∃ z, quartic t 1 z = 0}

private lemma slopes_finite (h : projectivePoints.Finite) : slopes.Finite := by
  classical
  let z (t : K) := if ht : t ∈ slopes then ht.choose else 0
  let line (t : K) := Submodule.span K ({![t,1,z t]} : Set (Fin 3 → K))
  have hL : line '' slopes ⊆ projectivePoints := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨t,1,z t, Or.inr (Or.inl one_ne_zero), ?_, rfl⟩
    simpa [z,ht] using ht.choose_spec
  apply (h.subset hL).of_finite_image
  intro t ht u hu he
  have hm : ![t,1,z t] ∈ line u := he ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  have h1 := congrFun hc (1 : Fin 3)
  have h0 := congrFun hc (0 : Fin 3)
  simp at h1 h0
  simpa [h1] using h0.symm

private noncomputable def qa (t : K) := 2 - (t-1)^2
private noncomputable def qb (t : K) := 4 + 2*(t-1)^2 + 6*(t-1)

private lemma slope_of_point (x y : K) (he : y^2 = x^3+1) (hx : x ≠ 2) :
    ∃ t ∈ slopes, x^2 + qa t * x + qb t = 0 := by
  let t := 1 + (y+3)/(x-2)
  have hline : (t-1)*(x-2)-3 = y := by dsimp [t]; field_simp [sub_ne_zero.mpr hx]; ring
  have hfac : (x-2)*(x^2 + qa t*x + qb t) = 0 := by
    calc
      _ = x^3+1 - ((t-1)*(x-2)-3)^2 := by unfold qa qb; ring
      _ = 0 := by rw [hline, he]; ring
  have hq := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hx)
  refine ⟨t, ?_, hq⟩
  let v := 2*x+1-t^2+2*t
  have hv : v^2 = t^4-4*t^3-6*t^2-4*t+1 := by
    dsimp [v]
    unfold qa qb at hq
    linear_combination 4*hq
  let A := t^2+t+1
  let B := (t+1)*(t^2+4*t+1)
  by_cases hA : A = 0
  · refine ⟨0, ?_⟩
    unfold quartic
    dsimp [A] at hA
    linear_combination 2*t*hA
  · refine ⟨(-B+(t-1)*v)/(4*A), ?_⟩
    unfold quartic
    field_simp [hA]
    dsimp [A,B]
    linear_combination (2*(t^2+t+1)*(t-1)^2)*hv

private lemma affine_finite (hs : slopes.Finite) :
    {p : K × K | EC.Nonsingular p.1 p.2}.Finite := by
  classical
  let roots (t : K) := {x : K | x^2 + qa t*x + qb t = 0}
  let xs := insert (2 : K) (⋃ t ∈ slopes, roots t)
  have hxs : xs.Finite := (hs.biUnion (fun t _ => quadratic_finite (qa t) (qb t))).insert _
  have eqn {x y : K} (hy : EC.Nonsingular x y) :
      y^2 + 2*x*y + 2*y = x^3 - x^2 - 2*x := by
    simpa [EC, sub_eq_add_neg] using (EC.equation_iff x y).mp hy.1
  apply Set.Finite.of_finite_fibers Prod.fst
  · apply hxs.subset
    rintro _ ⟨⟨x,y⟩,hy,rfl⟩
    by_cases hx : x = 2
    · exact Or.inl hx
    · have he : (y+x+1)^2 = x^3+1 := by linear_combination eqn hy
      obtain ⟨t,ht,hr⟩ := slope_of_point x (y+x+1) he hx
      exact Or.inr (mem_iUnion₂.mpr ⟨t,ht,hr⟩)
  · intro x _
    apply ((quadratic_finite (2*x+2) (-(x^3-x^2-2*x))).image (Prod.mk x)).subset
    rintro ⟨u,y⟩ ⟨hy,hx⟩
    change u = x at hx
    subst u
    exact ⟨y, by change y^2 + (2*x+2)*y + _ = 0; linear_combination eqn hy, rfl⟩
end OMA.QuarticProof

open OMA.QuarticProof in
theorem OMA.solution : type_of% @OMA.S_mo_384121.main := by
  rintro ⟨e⟩ h
  have : Finite {p : K × K // EC.Nonsingular p.1 p.2} := (affine_finite (slopes_finite h)).to_subtype
  have : Finite (WithZero {p : K × K // EC.Nonsingular p.1 p.2}) := by
    change Finite (Option {p : K × K // EC.Nonsingular p.1 p.2})
    infer_instance
  have : Finite EC.Point := Finite.of_equiv _ (EC.nonsingularPointEquiv).symm
  have : Finite (ZMod 6 × ℤ) := Finite.of_equiv _ e.toEquiv
  exact _root_.not_finite (ZMod 6 × ℤ)
