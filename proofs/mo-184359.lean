import OMAStatements.S_mo_184359
import Mathlib
open OMA.S_mo_184359
private theorem localEq {B : Type*} [CommRing B] (e h : B) (he : Function.Injective (e * ·))
    (hh : ∀ y : B ⧸ Ideal.span {e}, h • y = 0 → y = 0) : Ideal.span {h} = closureIdeal e h := by
  let K : Ideal B := Ideal.span {h}
  have step (x : B) (hx : e*x ∈ K) : x ∈ K := by
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hx
    have hz' : Ideal.Quotient.mk (Ideal.span {e}) z = 0 := by
      apply hh
      change Ideal.Quotient.mk _ (h*z) = 0
      rw [← hz, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz')
    apply Ideal.mem_span_singleton.mpr
    refine ⟨w, he ?_⟩
    change e*x = e*(h*w)
    rw [hz, hw]
    ring
  apply le_antisymm Ideal.le_comap_map
  intro x hx
  obtain ⟨m, ⟨n,rfl⟩, hm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers e) (Localization.Away e) K x).mp hx
  induction n with
  | zero => simpa using hm
  | succ n ih => apply ih; apply step; simpa [pow_succ',mul_assoc] using hm

theorem OMA.solution : type_of% @OMA.S_mo_184359.main := by
  intro k V ι _ _ _ _ B _ _ _ e he L hL
  classical
  let M := fun i => B i ⧸ Ideal.span {e i}
  let P := fun i => associatedPrimes (B i) (M i)
  let W := fun i (p : Ideal (B i)) => (p.restrictScalars k).comap (L i)
  refine ⟨⋃ i, W i '' P i, Set.finite_iUnion (fun i => ?_), ?_, ?_⟩
  · apply Set.Finite.image
    exact associatedPrimes.finite _ _
  · intro U hU ht
    obtain ⟨i,p,hp,rfl⟩ := Set.mem_iUnion.mp hU
    obtain ⟨v,hv⟩ := hL i
    have hm : v ∈ W i p := ht.symm ▸ Submodule.mem_top
    change L i v ∈ p at hm
    rw [hv] at hm
    change IsAssociatedPrime p (M i) at hp
    apply hp.isPrime.ne_top
    apply (Ideal.eq_top_iff_one p).2
    exact hm
  · intro v hv i
    apply localEq _ _ (he i)
    intro y hy
    by_contra hn
    have hm : L i v ∈ ⋃ p ∈ P i, (p : Set (B i)) := by
      rw [show P i = associatedPrimes (B i) (M i) from rfl, biUnion_associatedPrimes_eq_zero_divisors]
      exact ⟨y,hn,hy⟩
    obtain ⟨p,hp,hm⟩ := Set.mem_iUnion₂.mp hm
    exact hv (W i p) (Set.mem_iUnion.mpr ⟨i,p,hp,rfl⟩) hm
