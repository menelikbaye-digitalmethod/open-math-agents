import OMAStatements.S_mo_145023
import Mathlib

open OMA.S_mo_145023 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_145023.main := by
  intro G E T _ _ _ _ _ A hA B q χ ψ
  let V := indLalg A B q χ ψ
  let R (g : G) := LinearMap.funLeft E E (fun x : G => x * g)
  have stable (g : G) (f : G → E) (hf : f ∈ V) : R g f ∈ V := by
    constructor
    · have h : f ∈ algSmooth A := hf.1
      clear hf
      induction h using Submodule.span_induction with
      | mem f h =>
        obtain ⟨a, ha, s, hs, rfl⟩ := h
        apply Submodule.subset_span
        exact ⟨_, hA a ha g, _, hs.comp_continuous (continuous_mul_const g), rfl⟩
      | zero => simpa using (algSmooth A).zero_mem
      | add f h _ _ hf hh => simpa using (algSmooth A).add_mem hf hh
      | smul c f _ hf => simpa using (algSmooth A).smul_mem c hf
    · intro b x
      change f (b.val * x * g) = _ * f (x * g)
      rw [mul_assoc]; exact hf.2 b (x * g)
  let act (g : G) : V →ₗ[E] V := (R g).restrict (stable g)
  refine ⟨⟨{ toFun := act, map_one' := ?_, map_mul' := ?_ }, fun _ _ _ => rfl⟩, ?_, ?_⟩
  · ext f x; change f.val (x * 1) = f.val x; rw [mul_one]
  · intro g h; ext f x; change f.val (x * (g * h)) = f.val (x * g * h); rw [mul_assoc]
  · intro f hf x
    have h : f ∈ algSmooth A := hf.1
    clear hf
    induction h using Submodule.span_induction with
    | mem f h =>
      obtain ⟨a, ha, s, hs, rfl⟩ := h
      refine ⟨s x • a, A.smul_mem ha _, ?_⟩
      filter_upwards [(hs.isOpen_fiber (s x)).mem_nhds (show x ∈ {y | s y = s x} from rfl)] with y hy
      change a y * s y = s x * a y
      rw [show s y = s x from hy, mul_comm]
    | zero => exact ⟨0, A.zero_mem, .rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha', ea⟩ := ha; obtain ⟨b', hb', eb⟩ := hb
      exact ⟨a' + b', A.add_mem ha' hb', ea.add eb⟩
    | smul c a _ ha =>
      obtain ⟨a', ha', e⟩ := ha
      exact ⟨c • a', A.smul_mem ha' c, e.const_smul c⟩
  · intro s hs hl a ha hA'
    refine ⟨Submodule.subset_span ⟨a, hA', s, hl, rfl⟩, ?_⟩
    intro b x
    change a _ * s _ = ((χ (q b) : E) * (ψ (q b) : E)) * (a x * s x)
    rw [ha b x, hs b x]; change ((ψ (q b) : E) * a x) * ((χ (q b) : E) * s x) = _; ring
