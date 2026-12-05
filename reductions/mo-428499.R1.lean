import OMAStatements.S_mo_428499

/-! Reduction of the quantitative upper bound to uniqueness of unfolding and
the orbit count for edge-compatible spanning trees, and correctness of the finite development algorithm. -/

namespace OMA.R_mo_428499_R1

open OMA.S_mo_428499

/-- Every mesh is described by a tree orbit, and an orbit has at most one planar development. -/
def H1 : Prop :=
  (∀ m : Mesh, ∃ t, describes t m) ∧
  (∀ t m n, describes t m → describes t n → m = n)

/-- Exact combinatorial count, before testing planar collisions. -/
def H2 : Prop :=
  Finite TreeOrbit ∧ Nat.card TreeOrbit = 66487028062294

/-- Soundness, completeness and deduplication for the explicitly computed key set. -/
def H3 : Prop :=
  (∀ m : Mesh, ∃! k : {k // k ∈ computedKeys}, encodes m k.val) ∧
  (∀ k : {k // k ∈ computedKeys}, ∃! m : Mesh, encodes m k.val)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_428499.main := by
  rintro ⟨hex, huni⟩ ⟨hfin, hcount⟩ ⟨hmesh, hkey⟩
  letI : Finite TreeOrbit := hfin
  choose tree htree using hex
  have hinj : Function.Injective tree := by
    intro m n e
    apply huni (tree n) m n
    · simpa only [← e] using htree m
    · exact htree n
  classical
  let code := fun m : Mesh => Classical.choose (hmesh m).exists
  have hc (m : Mesh) : encodes m (code m).val := Classical.choose_spec (hmesh m).exists
  have inj : Function.Injective code := by
    intro m n e
    apply (hkey (code n)).unique
    · simpa only [← e] using hc m
    · exact hc n
  have surj : Function.Surjective code := by
    intro k
    obtain ⟨m, hm⟩ := (hkey k).exists
    exact ⟨m, (hmesh m).unique (hc m) hm⟩
  have count := Nat.card_congr (Equiv.ofBijective code ⟨inj, surj⟩)
  refine ⟨Finite.of_injective tree hinj, ?_, hcount ▸ Nat.card_le_card_of_injective tree hinj⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using count

end OMA.R_mo_428499_R1
