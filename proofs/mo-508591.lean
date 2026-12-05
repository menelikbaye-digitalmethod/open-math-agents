import OMAStatements.S_mo_508591

open OMA.S_mo_508591
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable (encode)

theorem OMA.solution : type_of% @OMA.S_mo_508591.main := by
  intro h hh extendsEval
  let index (c : Code) (e : ℕ) := encode (curry c e)
  have hindex : Computable₂ index :=
    Computable.encode.comp primrec₂_curry.to_comp
  have heval : Partrec evalZero :=
    eval_part.comp (Computable.ofNat Code) (Computable.const 0)
  have hsucc : Partrec (fun p : Code × ℕ => (h (index p.1 p.2)).map Nat.succ) :=
    (hh.comp hindex).map (Computable.succ.comp Computable.snd).to₂
  -- Following the proof in https://mathoverflow.net/questions/508591, race the two computations.
  obtain ⟨race, hrace, spec⟩ := Partrec.merge' (heval.comp (Computable.snd (α := Code))) hsucc
  -- Specializing the fixed point at e gives the program whose index the race uses.
  have hbody : Partrec₂ (fun c (n : ℕ) => race (c, n.unpair.1)) :=
    hrace.comp (Computable.fst.pair
      (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
  obtain ⟨c, hfix⟩ := fixed_point₂ hbody
  refine ⟨index c, hindex.comp (Computable.const c) Computable.id, ?_⟩
  intro e
  have hself : evalZero (index c e) = race (c, e) := by
    simp [evalZero, index, eval_curry, hfix]
  have hresult : ∀ v ∈ race (c, e), v ∈ h (index c e) := by
    intro v hv
    exact extendsEval _ _ (hself.symm ▸ hv)
  obtain ⟨output, domain⟩ := spec (c, e)
  have horiginal : ∀ v ∈ race (c, e), v ∈ evalZero e := by
    intro v hv
    rcases output v hv with hfirst | hsecond
    · exact hfirst
    · obtain ⟨w, hw, rfl⟩ := (Part.mem_map_iff Nat.succ).mp hsecond
      exact (Nat.succ_ne_self w (Part.mem_unique (hresult _ hv) hw)).elim
  apply Part.ext
  intro v
  constructor
  · intro hv
    have hd := domain.mpr (Or.inr (Part.mem_map Nat.succ hv).1)
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp hd
    exact Part.mem_unique (hresult w hw) hv ▸ horiginal w hw
  · intro hv
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp (domain.mpr (Or.inl hv.1))
    exact Part.mem_unique (horiginal w hw) hv ▸ hresult w hw
