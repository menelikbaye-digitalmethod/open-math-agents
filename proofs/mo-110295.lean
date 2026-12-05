import OMAStatements.S_mo_110295
import Mathlib
open PrimeSpectrum OMA.S_mo_110295
private def pointFilter {X : Type*} [TopologicalSpace X] (p : X) : FixedPrimeFilter X where
  sets := {Z | IsClosed Z ∧ p ∈ Z}
  closed _ h := h.1
  univ_mem := ⟨isClosed_univ, Set.mem_univ _⟩
  empty_not_mem := fun h => h.2
  upward h hc hs := ⟨hc, hs h.2⟩
  inter_mem h h' := ⟨h.1.inter h'.1, h.2, h'.2⟩
  prime h h' hu := hu.2.elim (fun hp => Or.inl ⟨h, hp⟩) (fun hp => Or.inr ⟨h', hp⟩)
  fixed := ⟨closure {p}, ⟨isClosed_closure, subset_closure (by simp)⟩,
    fun W h => closure_minimal (Set.singleton_subset_iff.mpr h.2) h.1⟩
private theorem fixedFilter_ext {X : Type*} [TopologicalSpace X] {F G : FixedPrimeFilter X}
    (h : F.sets = G.sets) : F = G := by cases F; cases G; cases h; rfl
private theorem mem_single {R : Type*} [CommRing R] (p : PrimeSpectrum R) (f : R) :
    p ∈ zeroLocus ({f} : Set R) ↔ f ∈ p.asIdeal := by
  rw [mem_zeroLocus, Set.singleton_subset_iff]; rfl
private def filterIdeal {R : Type*} [CommRing R]
    (F : FixedPrimeFilter (PrimeSpectrum R)) : Ideal R where
  carrier := {f | zeroLocus ({f} : Set R) ∈ F.sets}
  zero_mem' := by
    change zeroLocus ({0} : Set R) ∈ F.sets
    have h : zeroLocus ({0} : Set R) = Set.univ := by ext p; simp
    rw [h]; exact F.univ_mem
  add_mem' := by
    intro f g hf hg
    exact F.upward (F.inter_mem hf hg) (isClosed_zeroLocus _) fun p hp =>
      (mem_single p _).mpr (p.asIdeal.add_mem ((mem_single p _).mp hp.1) ((mem_single p _).mp hp.2))
  smul_mem' := by
    intro r f hf
    exact F.upward hf (isClosed_zeroLocus _) fun p hp =>
      (mem_single p _).mpr (p.asIdeal.smul_mem r ((mem_single p _).mp hp))
private def filterPoint {R : Type*} [CommRing R]
    (F : FixedPrimeFilter (PrimeSpectrum R)) : PrimeSpectrum R :=
  ⟨filterIdeal F, ⟨by
    intro h
    have h1 : (1 : R) ∈ filterIdeal F := by rw [h]; trivial
    change zeroLocus ({1} : Set R) ∈ F.sets at h1
    have he : zeroLocus ({1} : Set R) = ∅ := by
      ext p
      rw [mem_single]
      exact iff_of_false (fun hp => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hp isUnit_one)) (by simp)
    exact F.empty_not_mem (he ▸ h1), by
    intro f g h
    change zeroLocus ({f * g} : Set R) ∈ F.sets at h
    rw [zeroLocus_singleton_mul] at h
    exact F.prime (isClosed_zeroLocus _) (isClosed_zeroLocus _) h⟩⟩
private theorem right_inv {R : Type*} [CommRing R]
    (F : FixedPrimeFilter (PrimeSpectrum R)) : pointFilter (filterPoint F) = F := by
  obtain ⟨Z, hZ, hleast⟩ := F.fixed
  have hmem (W : Set (PrimeSpectrum R)) (hW : IsClosed W) : W ∈ F.sets ↔ Z ⊆ W :=
    ⟨hleast W, F.upward hZ hW⟩
  have hzero : zeroLocus (↑(filterIdeal F) : Set R) = Z := by
    ext p
    constructor
    · intro hp
      obtain ⟨s, hs⟩ := (isClosed_iff_zeroLocus Z).mp (F.closed Z hZ)
      rw [hs, mem_zeroLocus]
      intro f hf
      apply (mem_zeroLocus p _).mp hp
      exact (hmem _ (isClosed_zeroLocus _)).mpr (fun q hq =>
        (mem_single q f).mpr ((mem_zeroLocus q s).mp (hs ▸ hq) hf))
    · intro hp
      apply (mem_zeroLocus p _).mpr
      intro f hf
      exact (mem_single p f).mp ((hleast _ hf) hp)
  apply fixedFilter_ext
  ext W
  change (IsClosed W ∧ filterPoint F ∈ W) ↔ W ∈ F.sets
  constructor
  · rintro ⟨hc, hp⟩
    obtain ⟨s, hs⟩ := (isClosed_iff_zeroLocus W).mp hc
    apply (hmem W hc).mpr
    rw [← hzero, hs]
    exact fun q hq => (mem_zeroLocus q s).mpr
      (fun f hf => (mem_zeroLocus q _).mp hq ((mem_zeroLocus (filterPoint F) s).mp (hs ▸ hp) hf))
  · intro hw
    refine ⟨F.closed W hw, hleast _ hw ?_⟩
    rw [← hzero, mem_zeroLocus]
    exact Set.Subset.rfl

theorem OMA.solution : type_of% @OMA.S_mo_110295.main := by
  intro R _
  let e : PrimeSpectrum R ≃ FixedPrimeFilter (PrimeSpectrum R) :=
    ⟨pointFilter, filterPoint, fun p => by
      apply PrimeSpectrum.ext
      ext f
      change (IsClosed (zeroLocus ({f} : Set R)) ∧ p ∈ zeroLocus ({f} : Set R)) ↔ f ∈ p.asIdeal
      simp [isClosed_zeroLocus], right_inv⟩
  refine ⟨{ toEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }, ?_, ?_⟩
  · apply continuous_generateFrom_iff.mpr
    rintro U ⟨Z, hc, rfl⟩
    change IsOpen {p : PrimeSpectrum R | ¬ (IsClosed Z ∧ p ∈ Z)}
    simp only [hc, true_and]
    exact hc.isOpen_compl
  · rw [isTopologicalBasis_basic_opens.continuous_iff]
    rintro U ⟨f, rfl⟩
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    exact ⟨zeroLocus {f}, isClosed_zeroLocus _, rfl⟩
  · intro p Z; rfl
  · intro F f; rfl
