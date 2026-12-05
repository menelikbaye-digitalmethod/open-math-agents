import OMAStatements.S_mo_459241
import Mathlib

namespace W281

noncomputable def swapE (k : Type) [Field k] : (Fin 3 → k) ≃ₐ[k] (Fin 3 → k) where
  toFun f := f ∘ Equiv.swap (1 : Fin 3) 2
  invFun f := f ∘ Equiv.swap (1 : Fin 3) 2
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem swapE_apply (k : Type) [Field k] (f : Fin 3 → k) (i : Fin 3) :
    swapE k f i = f (Equiv.swap (1 : Fin 3) 2 i) := rfl

end W281

theorem OMA.solution : type_of% @OMA.S_mo_459241.main := by
  intro k _ _ p _ _
  refine ⟨Fin 3 → k, inferInstance, inferInstance, inferInstance, W281.swapE k, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun g => (g (Pi.single 1 1)) 1) h
    simp only [W281.swapE_apply] at this
    simp [Equiv.swap_apply_left] at this
  · ext f i
    simp only [AlgEquiv.mul_apply, W281.swapE_apply, Equiv.swap_apply_self, AlgEquiv.one_apply]
  · intro U hU hD
    set x : (Fin 3 → k) →ₐ[k] k := Pi.evalAlgHom k (fun _ => k) 0 with hx
    refine ⟨x, ?_, ?_⟩
    · set e : Fin 3 → k := Pi.single 0 1
      have hpe : PrimeSpectrum.comap x.toRingHom ⟨⊥, Ideal.isPrime_bot⟩ ∈
          PrimeSpectrum.basicOpen e := by
        rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal]
        simp [x, e]
      obtain ⟨q, hqe, hqU⟩ := hD.inter_open_nonempty _ (PrimeSpectrum.isOpen_basicOpen (a := e))
        ⟨_, hpe⟩
      have hmax : (PrimeSpectrum.comap x.toRingHom ⟨⊥, Ideal.isPrime_bot⟩).asIdeal.IsMaximal := by
        have : (PrimeSpectrum.comap x.toRingHom ⟨⊥, Ideal.isPrime_bot⟩).asIdeal =
            RingHom.ker x.toRingHom := by
          ext f; rw [PrimeSpectrum.comap_asIdeal]; simp
        rw [this]
        exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨fun _ => c, rfl⟩)
      have hle : (PrimeSpectrum.comap x.toRingHom ⟨⊥, Ideal.isPrime_bot⟩).asIdeal ≤ q.asIdeal := by
        intro f hf
        have hf0 : f 0 = 0 := by
          rw [PrimeSpectrum.comap_asIdeal] at hf
          simpa [x] using hf
        have hfe : f * e = 0 := by
          funext i
          by_cases hi : i = 0
          · subst hi; simp [hf0]
          · simp [e, hi]
        have : f * e ∈ q.asIdeal := hfe ▸ q.asIdeal.zero_mem
        rcases q.isPrime.mem_or_mem this with h | h
        · exact h
        · exact absurd h hqe
      have heq : PrimeSpectrum.comap x.toRingHom ⟨⊥, Ideal.isPrime_bot⟩ = q :=
        PrimeSpectrum.ext (hmax.eq_of_le q.isPrime.ne_top hle)
      rw [heq]; exact hqU
    · ext f
      simp only [x, AlgHom.comp_apply, Pi.evalAlgHom_apply]
      exact congrArg f (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
