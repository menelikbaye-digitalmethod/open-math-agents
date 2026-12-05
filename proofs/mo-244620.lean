import OMAStatements.S_mo_244620

open OMA.S_mo_244620

theorem OMA.solution : type_of% @OMA.S_mo_244620.main := by
  intro K _ c hc
  dsimp only
  let A := shift K c
  let L := TensorProduct.map A A
  have sq : L^2 = 0 := by
    apply TensorProduct.ext'
    intro x y
    simp [L, A, shift, pow_two, Module.End.mul_apply, ← Prod.zero_eq_mk]
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    let e : Plane K := (1,0)
    let s := LinearMap.snd K K K
    let obs := (TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map s s)
    have z := congrArg (fun M : Module.End K (Square K) =>
      obs (M (TensorProduct.tmul K e e))) h
    simpa [obs,s,e,shift,hc] using z
  · apply TensorProduct.ext_threefold
    intro x y z
    simp [braid,LinearMap.comp_apply,shift, ← Prod.zero_eq_mk]
  · intro m
    change L^(2+m) = _ * L^2
    simp [pow_add, sq]
  · rintro b ⟨f,hf⟩
    have h := congrArg (fun M : Module.End K (Square K) => M (b 0)) sq
    change L (L (b 0)) = 0 at h
    rw [hf,hf] at h
    exact b.ne_zero _ h

