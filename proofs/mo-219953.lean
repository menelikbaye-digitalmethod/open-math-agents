import OMAStatements.S_mo_219953
import Mathlib

/-! We use the polynomial relations from Eric Wofsey's example in the linked
question https://mathoverflow.net/questions/219864, over a local power series
ring. Coordinate rescalings followed by fraction-field evaluation distinguish
the idempotents without specializing a power series at a nonzero constant. -/

namespace LocalExample

open Polynomial
noncomputable section

abbrev R := MvPowerSeries ℕ (ZMod 2)
abbrev K := FractionRing R
abbrev y (i : ℕ) : R := MvPowerSeries.X i
def project (i : ℕ) : R →+* R := MvPowerSeries.rescale (fun j => if i = j then 1 else 0)

lemma proj_y (i j : ℕ) : project i (y j) = if i = j then y j else 0 := by
  classical
  apply MvPowerSeries.ext
  intro d
  by_cases hd : d = Finsupp.single j 1
  · subst d
    by_cases h : i = j <;> simp [project, y, MvPowerSeries.coeff_X, h]
  · by_cases h : i = j <;> simp [project, y, MvPowerSeries.coeff_X, hd, h]

lemma y_ne (i : ℕ) : y i ≠ 0 := by
  intro h
  have := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h
  simpa [y, MvPowerSeries.coeff_X] using this

lemma nonnoeth : ¬ IsNoetherianRing R := by
  classical
  intro hn
  let _ : IsNoetherianRing R := hn
  obtain ⟨s,hs,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (Set.range y)).mp
    (IsNoetherian.noetherian _)
  choose f hf using fun x : s => hs x.property
  obtain ⟨i,hi⟩ := Set.infinite_univ (α := ℕ) |>.exists_notMem_finset (Finset.univ.image f)
  have hle : Submodule.span R (s : Set R) ≤ RingHom.ker (project i) := by
    apply Submodule.span_le.mpr
    intro x hx
    let u : s := ⟨x,hx⟩
    have hne : i ≠ f u := fun h => hi.2 (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ u))
    change project i (u : R) = 0
    rw [← hf u, proj_y, if_neg hne]
  have hmem : y i ∈ Submodule.span R (s : Set R) := hspan ▸ Submodule.subset_span (Set.mem_range_self i)
  have hbad : project i (y i) = 0 := hle hmem
  simpa [proj_y, y_ne] using hbad

def z (i : ℕ) : Polynomial R := C (y i) * X
def testAt (i : ℕ) : Polynomial R →+* K := Polynomial.eval₂RingHom
  ((algebraMap R K).comp (project i)) ((algebraMap R K (y i))⁻¹)
def I : Ideal (Polynomial R) := RingHom.ker (Polynomial.evalRingHom (0 : R)) ⊓
  ⨅ i, RingHom.ker (testAt i)

lemma test_z (i j : ℕ) : testAt i (z j) = if i = j then 1 else 0 := by
  have h : algebraMap R K (y i) ≠ 0 :=
    fun he => y_ne i ((IsFractionRing.injective R K) (he.trans (map_zero _).symm))
  by_cases hij : i = j
  · subst j
    simp [testAt,z,Polynomial.eval₂RingHom,proj_y,h]
  · simp [testAt,z,Polynomial.eval₂RingHom,proj_y,hij]

lemma relation (i : ℕ) : z i * z i - z i ∈ I := by
  constructor
  · change Polynomial.eval (0 : R) (z i * z i - z i) = 0
    simp [z]
  · apply (Submodule.mem_iInf _).mpr
    intro j
    rw [RingHom.mem_ker, map_sub, map_mul, test_z]
    split <;> simp

lemma unextended (J : Ideal R) : I ≠ J.map Polynomial.C := by
  intro he
  have hj : J = ⊥ := le_bot_iff.mp fun r hr => by
    have hc : Polynomial.C r ∈ I := he ▸ Ideal.mem_map_of_mem _ hr
    have hv := RingHom.mem_ker.mp hc.1
    simpa using hv
  have h := relation 0
  rw [he,hj,Ideal.map_bot,Ideal.mem_bot] at h
  have hz : z 0 ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (y_ne _)) Polynomial.X_ne_zero
  have h1 : z 0 = 1 := ((IsIdempotentElem.iff_eq_zero_or_one).mp (sub_eq_zero.mp h)).resolve_left hz
  have := congrArg (Polynomial.eval (0 : R)) h1
  simpa [z] using this

def e (i : ℕ) := Ideal.Quotient.mk I (z i)

lemma idempotent (i : ℕ) : IsIdempotentElem (e i) := by
  change _ * _ = _
  rw [e, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact relation i

lemma inj : Function.Injective e := by
  intro i j hij
  by_contra hne
  have hm : z i - z j ∈ I := by
    simpa only [e, Ideal.Quotient.mk_eq_mk_iff_sub_mem] using hij
  have ht := (Submodule.mem_iInf (fun n => RingHom.ker (testAt n))).mp hm.2 i
  have hh : testAt i (z i - z j) = 0 := ht
  simp [test_z,hne] at hh

end
end LocalExample

open LocalExample in
theorem OMA.solution : type_of% @OMA.S_mo_219953.main := by
  refine ⟨R, inferInstance, inferInstance, nonnoeth, ?_, I, unextended, ?_⟩
  · apply (Set.toFinite ({0,1} : Set R)).subset
    intro x hx
    simpa using IsIdempotentElem.iff_eq_zero_or_one.mp hx
  · apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨i,rfl⟩
    exact idempotent i
