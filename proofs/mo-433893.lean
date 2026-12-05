import OMAStatements.S_mo_433893
import Mathlib
open OMA.S_mo_433893

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433893.main) := by
  classical
  intro H
  obtain ⟨r,hr⟩ := H (OnePoint ℕ) ℕ OnePoint.some OnePoint.isOpenEmbedding_coe
  let enc (a : weights (OnePoint ℕ)) : OnePoint ℕ →₀ ℤ :=
    Finsupp.ofSupportFinite a.val (by simpa using a.property Set.univ isCompact_univ)
  have hinj : Function.Injective enc := by
    intro a b hab
    exact Subtype.ext (congrArg DFunLike.coe hab)
  have : Countable (weights (OnePoint ℕ)) := hinj.countable
  have : Countable (weights ℕ) := hr.countable
  have hs : Function.Surjective (fun a : weights ℕ => a.val) := by
    intro f
    exact ⟨⟨f, fun K hK => hK.finite_of_discrete.subset Set.inter_subset_left⟩,rfl⟩
  have : Countable (ℕ → ℤ) := hs.countable
  letI := Encodable.ofCountable (ℕ → ℤ)
  let d : ℕ → ℤ := fun n => ((Encodable.decode (α := ℕ → ℤ) n).getD 0) n + 1
  have e : d (Encodable.encode d) = d (Encodable.encode d) + 1 := by
    change ((Encodable.decode (Encodable.encode d)).getD (0 : ℕ → ℤ)) _ + 1 = _
    rw [Encodable.encodek]
    rfl
  omega
