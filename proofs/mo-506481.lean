import OMAStatements.S_mo_506481
import Mathlib

namespace OMA_mo_506481

open commutatorElement

private lemma eq_one_of_mem_lowerCentralSeries {H : Type*} [Group H]
    (hres : OMA.S_mo_506481.IsResiduallyNilpotent H) (x : H)
    (hx : ∀ n : ℕ, x ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup H) n) : x = 1 := by
  by_contra hx1
  obtain ⟨N, _, hnilp, hxN⟩ := hres x hx1
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnilp
  have hmap : ((⊤ : Subgroup H).lowerCentralSeries n).map (QuotientGroup.mk' N) = ⊥ := by
    rw [Subgroup.map_lowerCentralSeries]
    have htop : (⊤ : Subgroup H).map (QuotientGroup.mk' N) = ⊤ :=
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)
    rw [htop, hn]
  have hmem : QuotientGroup.mk' N x ∈ (⊥ : Subgroup (H ⧸ N)) := by
    rw [← hmap]
    exact Subgroup.mem_map_of_mem _ (hx n)
  rw [Subgroup.mem_bot] at hmem
  have hker : x ∈ (QuotientGroup.mk' N).ker := hmem
  rw [QuotientGroup.ker_mk'] at hker
  exact hxN hker

private def singleElem {A G : Type*} [Group A] [Group G] [DecidableEq G] (a : A) :
    OMA.S_mo_506481.RestrictedWreathProduct A G :=
  ⟨⟨fun h => if h = 1 then a else 1, 1⟩,
    (Set.finite_singleton (1 : G)).subset fun g hg => by
      by_contra hne
      exact hg (if_neg hne)⟩

private def mkRight {A G : Type*} [Group A] [Group G] (g : G) :
    OMA.S_mo_506481.RestrictedWreathProduct A G :=
  ⟨⟨1, g⟩, show { h : G | (1 : G → A) h ≠ 1 }.Finite by simp⟩

private lemma comm_mkRight_right {A G : Type*} [Group A] [Group G]
    {w : OMA.S_mo_506481.RestrictedWreathProduct A G} (hw : w.1.right = 1) (g : G) :
    (⁅w, mkRight (A := A) g⁆ : OMA.S_mo_506481.RestrictedWreathProduct A G).1.right = 1 := by
  simp [commutatorElement_def, hw, mkRight]

private lemma comm_mkRight_left_one {A G : Type*} [Group A] [Group G]
    {w : OMA.S_mo_506481.RestrictedWreathProduct A G} (hw : w.1.right = 1) (g : G) :
    (⁅w, mkRight (A := A) g⁆ : OMA.S_mo_506481.RestrictedWreathProduct A G).1.left 1 =
      w.1.left 1 * (w.1.left g⁻¹)⁻¹ := by
  simp [commutatorElement_def, hw, mkRight]

private lemma exists_mem_lowerCentralSeries {A G : Type*} [Group A] [Group G] [Infinite G]
    [DecidableEq G] (a : A) (n : ℕ) :
    ∃ w : OMA.S_mo_506481.RestrictedWreathProduct A G,
      w ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (OMA.S_mo_506481.RestrictedWreathProduct A G)) n ∧
      w.1.right = 1 ∧
      w.1.left 1 = a := by
  induction n with
  | zero =>
    exact ⟨singleElem a, Subgroup.mem_top _, rfl, by simp [singleElem]⟩
  | succ n ih =>
    obtain ⟨w, hw_mem, hw_r, hw_1⟩ := ih
    obtain ⟨u, _, hu⟩ := (Set.infinite_univ.sdiff w.2).nonempty
    have hwu : w.1.left u = 1 := by
      by_contra hne
      exact hu hne
    refine ⟨⁅w, mkRight (A := A) u⁻¹⁆,
      Subgroup.commutator_mem_commutator hw_mem (Subgroup.mem_top _),
      comm_mkRight_right hw_r u⁻¹, ?_⟩
    rw [comm_mkRight_left_one hw_r u⁻¹, inv_inv, hw_1, hwu, inv_one, mul_one]

private lemma comm_singleElem {A G : Type*} [Group A] [Group G] [DecidableEq G]
    {w : OMA.S_mo_506481.RestrictedWreathProduct A G} {a : A}
    (hw_r : w.1.right = 1) (hw_1 : w.1.left 1 = a) (b : A) :
    ⁅w, singleElem (G := G) b⁆ = singleElem (G := G) ⁅a, b⁆ := by
  apply Subtype.ext
  ext h
  · by_cases h1 : h = 1
    · subst h1
      simp [commutatorElement_def, hw_r, hw_1, singleElem]
    · simp [commutatorElement_def, hw_r, singleElem, h1]
  · simp [commutatorElement_def, hw_r, singleElem]

private lemma mul_comm_of_residuallyNilpotent {A G : Type*} [Group A] [Group G] [Infinite G]
    (hres : OMA.S_mo_506481.IsResiduallyNilpotent (OMA.S_mo_506481.RestrictedWreathProduct A G))
    (a b : A) : a * b = b * a := by
  classical
  have hmem : ∀ n : ℕ,
      singleElem (G := G) ⁅a, b⁆ ∈
        Subgroup.lowerCentralSeries
          (⊤ : Subgroup (OMA.S_mo_506481.RestrictedWreathProduct A G)) n := by
    intro n
    obtain ⟨w, hw_mem, hw_r, hw_1⟩ := exists_mem_lowerCentralSeries (G := G) a n
    have hcomm : ⁅w, singleElem (G := G) b⁆ ∈
        Subgroup.lowerCentralSeries
          (⊤ : Subgroup (OMA.S_mo_506481.RestrictedWreathProduct A G)) (n + 1) :=
      Subgroup.commutator_mem_commutator hw_mem (Subgroup.mem_top _)
    rw [comm_singleElem hw_r hw_1 b] at hcomm
    exact Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup _) (Nat.le_succ n) hcomm
  have h1 : singleElem (G := G) ⁅a, b⁆ = 1 :=
    eq_one_of_mem_lowerCentralSeries hres _ hmem
  have hcomm1 : ⁅a, b⁆ = 1 := by
    have := congrArg (fun w : OMA.S_mo_506481.RestrictedWreathProduct A G => w.1.left 1) h1
    simpa [singleElem] using this
  exact commutatorElement_eq_one_iff_mul_comm.mp hcomm1

end OMA_mo_506481

theorem OMA.solution : type_of% @OMA.S_mo_506481.main := by
  intro A G _ _ _ hres a b
  exact OMA_mo_506481.mul_comm_of_residuallyNilpotent hres a b
