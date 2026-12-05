import OMAStatements.S_mo_54600
import Mathlib
open OMA.S_mo_54600 PrimeSpectrum MvPolynomial

private noncomputable def S : Submonoid A := Submonoid.closure (Set.range X)
private theorem xmem (i : ℕ) : (X i : A) ∈ S := Submonoid.subset_closure ⟨i,rfl⟩
private theorem allunits {B : Type} [CommRing B] (f : A →+* B) (h : ∀ i : ℕ, IsUnit (f (X i))) (y : S) : IsUnit (f y.val) := by
  have hh : ∀ x ∈ S, IsUnit (f x) := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
    | one => simp
    | mul x y hx hy ih jh => simpa using ih.mul jh
  exact hh y.val y.property

private noncomputable def pt (v : ℕ → ℤ) : PrimeSpectrum A :=
  ⟨RingHom.ker (eval₂Hom (RingHom.id ℤ) v), RingHom.ker_isPrime _⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_54600.main) := by
  intro H
  let j := algebraMap A (Localization S)
  have hop := H (Localization S) j (by
    intro B inst
    constructor
    · intro g k h; exact IsLocalization.ringHom_ext S h
    · intro f
      rw [Pi.isUnit_iff]
      constructor
      · rintro ⟨g,rfl⟩ i
        exact (IsLocalization.map_units (Localization S) (⟨X i,xmem i⟩ : S)).map g
      · intro h; exact ⟨IsLocalization.lift (allunits f h), IsLocalization.lift_comp _⟩)
  have ho := hop Set.univ isOpen_univ
  change IsOpen ((comap (algebraMap A (Localization S))) '' Set.univ) at ho
  rw [Set.image_univ, localization_comap_range (Localization S) S] at ho
  let u : ℕ → ℤ := fun _ => 1
  have hu : Disjoint (S : Set A) ((pt u).asIdeal : Set A) := by
    apply Set.disjoint_left.mpr
    intro x hx
    change ¬ (eval₂Hom (RingHom.id ℤ) u) x = 0
    exact (allunits _ (by intro i; simp [u]) ⟨x,hx⟩).ne_zero
  obtain ⟨_, ⟨f,rfl⟩, hf, hsub⟩ := isTopologicalBasis_basic_opens.isOpen_iff.mp ho (pt u) hu
  obtain ⟨n, hn⟩ := f.vars.exists_notMem
  let v : ℕ → ℤ := fun i => if i = n then 0 else 1
  have he : eval₂ (RingHom.id ℤ) v f = eval₂ (RingHom.id ℤ) u f := by
    apply eval₂_congr
    intro i c hi hc
    have hi' := (mem_vars_iff_mem_support (p := f) i).mpr ⟨c, mem_support_iff.mpr hc, hi⟩
    have hn' : i ≠ n := by rintro rfl; exact hn hi'
    simp [v,u,hn']
  have hq : pt v ∈ basicOpen f := by
    change eval₂ (RingHom.id ℤ) v f ≠ 0
    rw [he]; exact hf
  have hd := Set.disjoint_left.mp (hsub hq) (xmem n)
  apply hd
  change eval₂ (RingHom.id ℤ) v (X n) = 0
  simp [v]
