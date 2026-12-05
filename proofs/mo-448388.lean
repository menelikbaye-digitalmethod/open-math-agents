import OMAStatements.S_mo_448388
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448388.main := by
  intro K X _ I W V _ _ _ _ c g h gg hh gc hc
  let T : (x : X) → I x → I x → (W →ₗ[K] V) ≃ₗ[K] (W →ₗ[K] V) :=
    fun x i j => (g x i j).arrowCongr (h x i j)
  have E : ∀ x i j (f : W →ₗ[K] V) w, T x i j f (g x i j w) = h x i j (f w) := by
    intros
    simp [T, LinearEquiv.arrowCongr]
  refine ⟨T, E, ?_, ?_, ?_, ?_⟩
  · intro x i f
    ext w
    simpa [gg, hh] using E x i i f w
  · intro x i j k f
    ext u
    obtain ⟨w, rfl⟩ := (g x i k).surjective u
    have H := E x i j (T x j k f) (g x j k w)
    rw [E x j k, gc, hc, map_smul] at H
    exact (smul_right_injective V (Units.ne_zero (c x i j k))) (H.trans (congrArg ((c x i j k : K) • ·) (E x i k f w).symm))
  · intro s
    constructor
    · intro hs x i j w
      rw [← hs x i j, E]
    · intro hs x i j
      ext u
      obtain ⟨w, rfl⟩ := (g x i j).surjective u
      rw [E, hs]
  · intro s hs x i j k hn
    have H := hc x i j k (s x k)
    rw [hs x j k, hs x i j, hs x i k] at H
    by_contra hz
    apply hn
    apply Units.ext
    exact (smul_left_injective K hz) (H.symm.trans (one_smul K (s x i)).symm)
