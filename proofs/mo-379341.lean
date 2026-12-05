import OMAStatements.S_mo_379341
import Mathlib
open OMA.S_mo_379341
private theorem apart_iff (f g : A) : Apart f g ↔ ∀ t, f t = 0 → g t ≠ 0 := by
  rw [Apart, ContinuousMap.isUnit_iff_forall_isUnit]
  simp only [isUnit_iff_ne_zero, ContinuousMap.add_apply, ContinuousMap.mul_apply]
  constructor
  · intro h t hf hg
    simpa [hf, hg] using h t
  · intro h t he
    have hf : f t = 0 := by
      by_contra hn
      nlinarith [sq_pos_of_ne_zero hn, sq_nonneg (g t)]
    exact h t hf (by simpa [hf] using he)
private theorem sub_iff (f g : A) : SubZeros f g ↔ ∀ t, f t = 0 → g t = 0 := by
  constructor
  · intro h t hf
    by_contra hg
    let k : A := ⟨fun s => dist s t, by fun_prop⟩
    have hk : Apart g k := (apart_iff g k).2 (by
      intro s hs
      change dist s t ≠ 0
      exact dist_ne_zero.mpr (by rintro rfl; contradiction))
    exact ((apart_iff f k).1 (h k hk)) t hf (dist_self t)
  · intro h k hk
    exact (apart_iff f k).2 fun t ht => (apart_iff g k).1 hk t (h t ht)
private theorem represent (S : Set unitInterval) (hs : IsClosed S) : ∃ f : A, ∀ t, f t = 0 ↔ t ∈ S := by
  rcases Set.eq_empty_or_nonempty S with rfl | hn
  · exact ⟨1, by simp⟩
  · refine ⟨⟨fun t => Metric.infDist t S, by exact Metric.continuous_infDist_pt S⟩, ?_⟩
    intro t
    exact (hs.mem_iff_infDist_zero hn).symm

theorem OMA.solution : type_of% @OMA.S_mo_379341.main := by
  intro R _ p q _ _
  constructor
  · rintro ⟨γ⟩
    have ex (a : R) : ∃ f : A, ∀ t, f t = 0 ↔ a ∈ (γ t).asIdeal := by
      apply represent {t | a ∈ (γ t).asIdeal}
      have heq : {t | a ∈ (γ t).asIdeal} =
          (γ ⁻¹' (↑(PrimeSpectrum.basicOpen a) : Set (PrimeSpectrum R)))ᶜ := by
        ext t
        simp
      rw [heq]
      exact ((PrimeSpectrum.basicOpen a).isOpen.preimage γ.continuous).isClosed_compl
    choose F hF using ex
    refine ⟨F, (sub_iff ..).2 (fun t _ => (hF ..).2 (Ideal.zero_mem _)),
      (apart_iff ..).2 ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      exact False.elim ((γ t).isPrime.one_notMem ((hF ..).1 ht))
    · intro a b
      apply (sub_iff ..).2
      intro t ht
      change F a t * F a t + F b t * F b t = 0 at ht
      have ha : F a t = 0 := by
        by_contra hn
        nlinarith [sq_pos_of_ne_zero hn, sq_nonneg (F b t)]
      have hb : F b t = 0 := by simpa [ha] using ht
      exact (hF ..).2 (Ideal.add_mem _ ((hF ..).1 ha) ((hF ..).1 hb))
    · intro a b
      have eqv (t : unitInterval) : F (a*b) t = 0 ↔ (F a * F b) t = 0 := by
        simp only [ContinuousMap.mul_apply, mul_eq_zero, hF, Ideal.IsPrime.mul_mem_iff_mem_or_mem]
      exact ⟨(sub_iff ..).2 fun t => (eqv t).1, (sub_iff ..).2 fun t => (eqv t).2⟩
    · intro a; simpa using hF a 0
    · intro a; simpa using hF a 1
  · rintro ⟨F,h0,h1,ha,hm,hp,hq⟩
    have hzero : ∀ t : unitInterval, F 0 t = 0 := by
      intro t
      exact (sub_iff ..).1 h0 t rfl
    have hone : ∀ t : unitInterval, F 1 t ≠ 0 := by
      intro t ht
      exact (apart_iff ..).1 h1 t ht rfl
    let I (t : unitInterval) : Ideal R :=
      { carrier := {a | F a t = 0}
        zero_mem' := hzero t
        add_mem' := by
          intro a b ha' hb'
          change F a t = 0 at ha'
          change F b t = 0 at hb'
          apply (sub_iff ..).1 (ha a b) t
          simp [ha', hb']
        smul_mem' := by
          intro a b hb'
          change F b t = 0 at hb'
          have hz : (F a * F b) t = 0 := by simp [hb']
          exact (sub_iff ..).1 (hm a b).2 t hz }
    let g (t : unitInterval) : PrimeSpectrum R :=
      ⟨I t, ⟨by
        intro he
        have hmem : (1:R) ∈ I t := by rw [he]; exact Set.mem_univ _
        exact hone t hmem,
        by
          intro a b hab
          have hz : (F a * F b) t = 0 := (sub_iff ..).1 (hm a b).1 t hab
          exact (mul_eq_zero.mp hz : F a t = 0 ∨ F b t = 0)⟩⟩
    have hg : Continuous g := PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.2 (by
      rintro _ ⟨a,rfl⟩
      change IsOpen {t : unitInterval | F a t ≠ 0}
      exact isOpen_ne_fun (F a).continuous continuous_const)
    refine ⟨⟨⟨g,hg⟩, ?_, ?_⟩⟩
    · apply PrimeSpectrum.ext
      exact Ideal.ext (fun a => by simpa [g, I] using hp a)
    · apply PrimeSpectrum.ext
      exact Ideal.ext (fun a => by simpa [g, I] using hq a)
