import OMAStatements.S_mo_409037
import Mathlib

namespace MV409037

open Cardinal

lemma core {β : Type*} (A' C' X : Set β) (hA : A' ⊆ C') (hX : X ⊆ C') (hle : #A' ≤ #X) :
    ∃ B' : Set β, A' ⊆ B' ∧ B' ⊆ C' ∧ #B' = #X := by
  have hsum : #(C' \ A' : Set β) + #A' = #C' := mk_sdiff_add_mk hA
  have hXC : #X ≤ #C' := mk_le_mk_of_subset hX
  have key : ∃ E : Set β, E ⊆ C' \ A' ∧ #A' + #E = #X := by
    rcases lt_or_ge (#X) ℵ₀ with hfin | hinf
    · obtain ⟨n, hn⟩ := lt_aleph0.1 hfin
      obtain ⟨a, ha⟩ := lt_aleph0.1 (lt_of_le_of_lt hle hfin)
      have han : a ≤ n := by
        have := hle; rw [ha, hn] at this; exact_mod_cast this
      have hD : ((n - a : ℕ) : Cardinal) ≤ #(C' \ A' : Set β) := by
        rcases lt_or_ge (#(C' \ A' : Set β)) ℵ₀ with hd | hd
        · obtain ⟨d, hd'⟩ := lt_aleph0.1 hd
          have h1 : ((n : ℕ) : Cardinal) ≤ ((d + a : ℕ) : Cardinal) := by
            rw [← hn, Nat.cast_add, ← hd', ← ha, hsum]; exact hXC
          have h2 : n ≤ d + a := by exact_mod_cast h1
          rw [hd']; exact_mod_cast (by omega : n - a ≤ d)
        · exact natCast_lt_aleph0.le.trans hd
      obtain ⟨E, hE, hEc⟩ := le_mk_iff_exists_subset.1 hD
      refine ⟨E, hE, ?_⟩
      rw [hEc, ha, hn, ← Nat.cast_add]
      congr 1
      omega
    · rcases eq_or_lt_of_le hle with heq | hlt
      · refine ⟨∅, Set.empty_subset _, ?_⟩
        simp [heq]
      · have hD : #X ≤ #(C' \ A' : Set β) := by
          by_contra hcon
          push Not at hcon
          have := add_lt_of_lt hinf hcon hlt
          rw [hsum] at this
          exact absurd hXC (not_le.2 this)
        obtain ⟨E, hE, hEc⟩ := le_mk_iff_exists_subset.1 hD
        exact ⟨E, hE, by rw [hEc]; exact add_eq_right hinf hle⟩
  obtain ⟨E, hE, hEc⟩ := key
  refine ⟨A' ∪ E, Set.subset_union_left, Set.union_subset hA (hE.trans Set.sdiff_subset), ?_⟩
  rw [mk_union_of_disjoint, hEc]
  exact Set.disjoint_left.2 fun x hx hxE => (hE hxE).2 hx

theorem solution {α : Type*} {β : Type*} (A B C : Set α) (A' C' : Set β)
    (hAB : A ⊆ B) (hBC : B ⊆ C) (hAC' : A' ⊆ C') (f : A ≃ A') (g : C ≃ C') :
    ∃ B' : Set β, A' ⊆ B' ∧ B' ⊆ C' ∧ Nonempty (B ≃ B') := by
  let φ : B → β := fun b => (g ⟨b.1, hBC b.2⟩).1
  have hφ : Function.Injective φ := by
    intro x y h
    have := g.injective (Subtype.ext h)
    exact Subtype.ext (by simpa using congrArg Subtype.val this)
  let X : Set β := Set.range φ
  have hX : X ⊆ C' := by
    rintro _ ⟨b, rfl⟩
    exact (g ⟨b.1, hBC b.2⟩).2
  let ψ : A' → X := fun a' => ⟨φ ⟨(f.symm a').1, hAB (f.symm a').2⟩, ⟨_, rfl⟩⟩
  have hψ : Function.Injective ψ := by
    intro x y h
    have h1 := hφ (by simpa [ψ] using congrArg Subtype.val h)
    have h2 : f.symm x = f.symm y := Subtype.ext (by simpa using congrArg Subtype.val h1)
    exact f.symm.injective h2
  obtain ⟨B', h1, h2, h3⟩ := core A' C' X hAC' hX (mk_le_of_injective hψ)
  obtain ⟨e⟩ := Cardinal.eq.1 h3
  exact ⟨B', h1, h2, ⟨(Equiv.ofInjective φ hφ).trans e.symm⟩⟩

end MV409037

theorem OMA.solution : type_of% @OMA.S_mo_409037.main := by
  intro α β A B C A' C' hAB hBC hAC' f g
  exact MV409037.solution A B C A' C' hAB hBC hAC' f g
