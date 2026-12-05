import OMAStatements.S_mo_222645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_222645.main := by
  classical
  intro A v r refl tr fix tail ⟨s, hs, sep⟩ dec
  let P := fun x d : ℕ => ¬ r (v (x+d)) (v ((x+d)+1))
  have chain (x d : ℕ) (h : ∀ m < d, ¬ P x m) : r (v x) (v (x+d)) := by
    induction d with
    | zero => simpa using refl (v x)
    | succ d ih =>
      apply tr _ (v (x+d)) _ (ih (fun m hm => h m (by omega)))
      exact not_not.mp (h d (by omega))
  have ex (x : ℕ) : ∃ d, P x d := by
    by_contra! h
    obtain ⟨i,j,hi,hj,bad⟩ := tail x
    apply bad
    have H := chain i (j-i) (by
      intro m hm
      have hh := h (i-x+m)
      simpa [P, show x+(i-x+m)=i+m by omega] using hh)
    simpa [show i+(j-i)=j by omega] using H
  have addc : Computable (fun p : ℕ × ℕ => p.1+p.2) := Primrec.nat_add.to_comp
  have pc : ComputablePred (fun p : ℕ × ℕ => P p.1 p.2) := by
    exact (dec.not.decide.comp addc).computablePred
  let b := fun x => x + Nat.find (ex x)
  have bc : Computable b := Primrec.nat_add.to_comp.comp Computable.id (Computable.find pc ex)
  have sc : Partrec (fun x => s (b x) (b x + 1)) := hs.comp bc (Computable.succ.comp bc)
  have out (x : ℕ) := sep (b x) (b x+1) (Nat.find_spec (ex x))
  let f := fun x => (out x).choose
  have fc : Computable f := sc.of_eq (fun x => Part.eq_some_iff.mpr (out x).choose_spec.1)
  obtain ⟨x,hx⟩ := fix f fc
  apply (out x).choose_spec.2
  change r (v (f x)) (v (b x))
  rw [← hx]
  exact chain _ _ (fun m hm => Nat.find_min (ex x) hm)
