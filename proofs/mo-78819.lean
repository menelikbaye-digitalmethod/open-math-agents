import OMAStatements.S_mo_78819
import Mathlib
open OMA.S_mo_78819 Nat.Partrec.Code
private def rules : Rules := fun s b n v => bif b == 0 then !(v == 0) else decide (evaln s (Denumerable.ofNat _ n) n = some v)
private noncomputable def bit (n : ℕ) : ℕ := by classical exact if 0 ∈ (Denumerable.ofNat Nat.Partrec.Code n).eval n then 1 else 0
private noncomputable def q : ℕ → ℕ | 0 => 1 | n+1 => bit n
private theorem zm : Model rules (Fin 2) (fun _ => 0) := ⟨⟨Equiv.refl _⟩, by simp, by intro s n v h e; subst v; contradiction⟩
private abbrev X := ℕ × ℕ × ℕ × ℕ
set_option maxHeartbeats 1000000 in
private theorem rc : Computable (fun x : X => rules x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have b : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have n : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have v : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have ev := primrec_evaln.comp ((Primrec.fst.pair ((Primrec.ofNat _).comp n)).pair n)
  have h := Primrec.cond (Primrec.beq.comp b (Primrec.const 0)) (Primrec.not.comp (Primrec.beq.comp v (Primrec.const 0))) (Primrec.beq.comp ev (Primrec.option_some.comp v))
  convert Primrec.to_comp h using 1
  funext x
  simp only [rules, beq_eq_decide]
theorem OMA.solution : type_of% @OMA.S_mo_78819.main := by
  classical
  refine ⟨rules, rc, ?_, ?_, ?_⟩
  · refine ⟨_, q, zm, ⟨⟨Equiv.refl _⟩, ?_, ?_⟩, by decide⟩
    · intro i
      cases i with
      | zero => decide
      | succ n => change bit n ≤ 1; unfold bit; split <;> decide
    · intro s n v h
      simp [rules,q] at h
      have hv := evaln_complete.mpr (show ∃ k, v ∈ evaln k (Denumerable.ofNat _ n) n from ⟨s,h⟩)
      change bit n ≠ v
      unfold bit
      split
      · rename_i hz
        have := Part.mem_unique hz hv
        omega
      · intro e
        subst v
        contradiction
  · refine ⟨_, Computable.const _, zm, ?_⟩
    intro D p hp hc
    refine ⟨hp.1, ?_⟩
    have h0 : p 0 = 0 := by
      by_contra hn
      have hh : Computable (fun n => p (n+1)) := hc.comp Computable.succ
      obtain ⟨c,he⟩ := exists_code.mp (Partrec.nat_iff.mp hh.partrec)
      let n := Encodable.encode c
      have hm : p (n+1) ∈ c.eval n := by rw [he]; exact Part.mem_some _
      obtain ⟨s,hs⟩ := evaln_complete.mp hm
      apply hp.2.2 s n (p (n+1)) _ rfl
      simpa [rules,hn,n] using hs
    funext i
    cases i with
    | zero => exact h0
    | succ n =>
      by_contra h
      exact hp.2.2 0 n (p (n+1)) (by simp [rules,h0,h]) rfl
  · intro D p hp ⟨k,U,e,f,hi,hs⟩
    letI : Finite D := Finite.of_equiv _ hp.1.some.symm
    exact hs ((Finite.injective_iff_surjective).mp hi)
