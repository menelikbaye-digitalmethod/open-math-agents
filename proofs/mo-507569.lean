import OMAStatements.S_mo_507569
import Mathlib

open OMA.S_mo_507569

theorem OMA.solution : type_of% @OMA.S_mo_507569.main := by
  intro p ℓ n _ _ _ _ hp
  haveI : NeZero (n : AlgebraicClosure (ZMod p)) := NeZero.of_not_dvd _ hp
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod p)) n
  let g : Fin n → Points p n := fun i => ⟨z ^ i.val, by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j hij
      apply Fin.ext
      exact hz.pow_inj i.isLt j.isLt (congrArg Subtype.val hij)
    · intro x
      obtain ⟨i, hi, he⟩ := hz.eq_pow_of_pow_eq_one x.property
      exact ⟨⟨i, hi⟩, Subtype.ext he⟩
  refine ⟨Equiv.ofBijective g hg, ?_⟩
  intro f i
  apply congrArg f
  apply Subtype.ext
  change (z ^ i.val) ^ p = z ^ ((i.val * p) % n)
  rw [← pow_mul]
  simpa only [← hz.eq_orderOf] using (pow_mod_orderOf z (i.val * p)).symm
