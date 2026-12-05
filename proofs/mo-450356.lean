import OMAStatements.S_mo_450356
import Mathlib

open OMA.S_mo_450356

private theorem vanish (S : Pages) (r : ℕ) (hr : 1 ≤ r)
    (hs : ∀ p q, q ≠ p → Subsingleton (S.E r p q)) (p q : ℤ) :
    S.d r p q = 0 := by
  ext x
  by_cases h : q = p
  · have hh : q + 1 - (r : ℤ) ≠ p + r := by omega
    exact (hs _ _ hh).elim _ _
  · rw [(hs _ _ h).elim x 0, map_zero]
    rfl

private theorem pageIso (S : Pages) (r : ℕ) (hr : 1 ≤ r)
    (hs : ∀ p q, q ≠ p → Subsingleton (S.E r p q)) (p q : ℤ) :
    Nonempty (S.E r p q ≃+ S.E (r + 1) p q) := by
  obtain ⟨i, hi, f, hf, hk⟩ := S.next r hr p q
  have hi0 (y : S.E r (p - r) (q - 1 + r)) : i y = 0 := by
    have h := hi y
    rw [vanish S r hr hs] at h
    change HEq (i y) (0 : S.E r ((p - r) + r) ((q - 1 + r) + 1 - r)) at h
    have hp : (p - (r : ℤ)) + r = p := by omega
    have hq : (q - 1 + (r : ℤ)) + 1 - r = q := by omega
    have hz : HEq (0 : S.E r ((p - r) + r) ((q - 1 + r) + 1 - r)) (0 : S.E r p q) := by rw [hp, hq]
    exact eq_of_heq (h.trans hz)
  let g : S.E r p q →+ (S.d r p q).ker :=
    { toFun := fun x => ⟨x, by rw [AddMonoidHom.mem_ker, vanish S r hr hs]; rfl⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨AddEquiv.ofBijective (f.comp g) ⟨?_, ?_⟩⟩
  · intro x y h
    have h0 : f (g (x - y)) = 0 := by simp only [map_sub, sub_eq_zero]; exact h
    obtain ⟨z, hz⟩ := (hk _).mp h0
    rw [hi0] at hz
    exact sub_eq_zero.mp hz.symm
  · intro z
    obtain ⟨x, rfl⟩ := hf z
    exact ⟨x.val, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_450356.main := by
  classical
  intro I dim Hc S hE ht hc
  have hs (n : ℕ) : ∀ p q, q ≠ p → Subsingleton (S.E (n + 1) p q) := by
    induction n with
    | zero =>
      intro p q h
      haveI (i : {i : I // (dim i : ℤ) = p}) : Subsingleton (Hc i.val (p + q)) :=
        hc _ _ (by have := i.property; omega)
      obtain ⟨e⟩ := hE p q
      exact e.injective.subsingleton
    | succ n ih =>
      intro p q h
      haveI := ih p q h
      obtain ⟨e⟩ := pageIso S (n + 1) (by omega) ih p q
      exact e.symm.injective.subsingleton
  constructor
  · intro p q
    obtain ⟨e⟩ := hE p q
    obtain ⟨e'⟩ := pageIso S 1 (by omega) (hs 0) p q
    letI (i : {i : I // (dim i : ℤ) = p}) : Module.IsTorsionFree ℤ (Hc i.val (p + q)) := ht _ _
    let t := e'.symm.trans e
    exact t.injective.moduleIsTorsionFree t (fun r m => map_zsmul t r m)
  · intro r hr p q
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = n + 1 := ⟨r - 1, by omega⟩
    exact vanish S (n + 1) (by omega) (hs n) p q
