import OMAStatements.S_arxiv_2408_01461
import Mathlib

open Topology Set

theorem cont_of_fibers {X : Type} [TopologicalSpace X] (g : X → ℕ)
    (h : ∀ n, IsOpen (g ⁻¹' {n})) : Continuous g := by
  rw [continuous_def]
  intro s _
  have : g ⁻¹' s = ⋃ n ∈ s, g ⁻¹' {n} := by
    ext x; simp
  rw [this]
  exact isOpen_biUnion fun n _ => h n

noncomputable def chi {X : Type} [TopologicalSpace X] (V : Set X) (hV : IsClopen V) : C(X, ℕ) :=
  ⟨V.indicator (fun _ => 1), cont_of_fibers _ fun n => by
    by_cases h1 : n = 1
    · subst h1
      have : V.indicator (fun _ => (1 : ℕ)) ⁻¹' {1} = V := by
        ext z; by_cases hz : z ∈ V <;> simp [hz]
      rw [this]; exact hV.isOpen
    by_cases h0 : n = 0
    · subst h0
      have : V.indicator (fun _ => (1 : ℕ)) ⁻¹' {0} = Vᶜ := by
        ext z; by_cases hz : z ∈ V <;> simp [hz]
      rw [this]; exact hV.compl.isOpen
    · have : V.indicator (fun _ => (1 : ℕ)) ⁻¹' {n} = ∅ := by
        ext z; by_cases hz : z ∈ V <;> simp [hz] <;> omega
      rw [this]; exact isOpen_empty⟩

theorem chi_in {X : Type} [TopologicalSpace X] (V : Set X) (hV : IsClopen V) (z : X) (hz : z ∈ V) :
    chi V hV z = 1 := by
  show V.indicator (fun _ => 1) z = 1
  rw [Set.indicator_of_mem hz]

theorem chi_out {X : Type} [TopologicalSpace X] (V : Set X) (hV : IsClopen V) (z : X) (hz : z ∉ V) :
    chi V hV z = 0 := by
  show V.indicator (fun _ => 1) z = 0
  rw [Set.indicator_of_notMem hz]

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_01461.main := by
  intro X _ _ _ hB
  classical
  set e : X → (C(X, ℕ) → ℕ) := fun x f => f x with he
  have hcont : Continuous e := continuous_pi fun f => f.continuous
  -- separating clopen sets
  have hsep : ∀ x : X, ∀ C : Set X, IsClosed C → x ∉ C → ∃ V : Set X, ∃ hV : IsClopen V,
      x ∈ V ∧ Disjoint V C := by
    intro x C hC hx
    obtain ⟨V, hVB, hxV, hVsub⟩ := hB.exists_subset_of_mem_open (mem_compl hx) hC.isOpen_compl
    exact ⟨V, hVB, hxV, Set.disjoint_left.2 fun z hz1 hz2 => hVsub hz1 hz2⟩
  have hinj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    obtain ⟨V, hV, hxV, hVd⟩ := hsep x {y} isClosed_singleton (by simpa using hne)
    have := congrFun hxy (chi V hV)
    change chi V hV x = chi V hV y at this
    have hyV : y ∉ V := fun h => Set.disjoint_left.1 hVd h rfl
    rw [chi_in V hV x hxV, chi_out V hV y hyV] at this
    exact one_ne_zero this
  -- approximation property
  have happrox : ∀ (C : Set X) (φ : C(X, ℕ) → ℕ), φ ∈ closure (e '' C) →
      ∀ f₁ f₂ : C(X, ℕ), ∃ y ∈ C, f₁ y = φ f₁ ∧ f₂ y = φ f₂ := by
    intro C φ hφ f₁ f₂
    have hO : IsOpen {ψ : C(X, ℕ) → ℕ | ψ f₁ = φ f₁ ∧ ψ f₂ = φ f₂} :=
      ((continuous_apply (A := fun _ : C(X, ℕ) => ℕ) f₁).isOpen_preimage {φ f₁}
        (isOpen_discrete _)).inter
        ((continuous_apply (A := fun _ : C(X, ℕ) => ℕ) f₂).isOpen_preimage {φ f₂}
          (isOpen_discrete _))
    obtain ⟨ψ, hψO, ⟨y, hyC, rfl⟩⟩ := mem_closure_iff.1 hφ _ hO ⟨rfl, rfl⟩
    exact ⟨y, hyC, hψO.1, hψO.2⟩
  have hclosed : IsClosedMap e := by
    intro C hC
    apply isClosed_of_closure_subset
    intro φ hφ
    by_contra hnot
    -- every point is separated from φ by some function
    have hF : ∀ x : X, ∃ f : C(X, ℕ), f x ≠ φ f := by
      intro x
      by_cases hxC : x ∈ C
      · by_contra hall
        push_neg at hall
        exact hnot ⟨x, hxC, funext fun f => hall f⟩
      · obtain ⟨V, hV, hxV, hVd⟩ := hsep x C hC hxC
        refine ⟨chi V hV, ?_⟩
        obtain ⟨y, hyC, h1, -⟩ := happrox C φ hφ (chi V hV) (chi V hV)
        have hyV : y ∉ V := fun h => Set.disjoint_left.1 hVd h hyC
        rw [chi_out V hV y hyV] at h1
        rw [chi_in V hV x hxV, ← h1]
        exact one_ne_zero
    choose F hF using hF
    let U : X → Set X := fun x => F x ⁻¹' {F x x}
    have hUo : ∀ x, IsOpen (U x) := fun x => (F x).continuous.isOpen_preimage _ (isOpen_discrete _)
    have hUc : ∀ x, IsClosed (U x) := fun x => (isClosed_singleton).preimage (F x).continuous
    obtain ⟨r, hrc, hrcov⟩ := isLindelof_univ.elim_countable_subcover U hUo
      (fun x _ => mem_iUnion.2 ⟨x, rfl⟩)
    -- X is nonempty since φ is in the closure of the image
    have hne : Nonempty X := by
      by_contra hX
      rw [not_nonempty_iff] at hX
      have : e '' C = ∅ := by
        ext z; simp only [mem_image, mem_empty_iff_false, iff_false]
        rintro ⟨x, _, _⟩; exact hX.elim x
      rw [this, closure_empty] at hφ
      exact hφ
    obtain ⟨x0⟩ := hne
    have hrne : r.Nonempty := by
      have := hrcov (mem_univ x0)
      simp only [mem_iUnion] at this
      obtain ⟨i, hi, _⟩ := this
      exact ⟨i, hi⟩
    haveI : Countable r := hrc.to_subtype
    haveI : Nonempty r := hrne.to_subtype
    obtain ⟨s, hs⟩ := exists_surjective_nat r
    have hcov : ∀ y, ∃ n, y ∈ U (s n) := by
      intro y
      have := hrcov (mem_univ y)
      simp only [mem_iUnion] at this
      obtain ⟨i, hi, hyi⟩ := this
      obtain ⟨n, hn⟩ := hs ⟨i, hi⟩
      exact ⟨n, by rw [hn]; exact hyi⟩
    let g : X → ℕ := fun y => Nat.find (hcov y)
    have hg : Continuous g := by
      apply cont_of_fibers
      intro n
      have : g ⁻¹' {n} = U (s n) ∩ ⋂ m ∈ Finset.range n, (U (s m))ᶜ := by
        ext y
        simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, Finset.mem_range,
          mem_compl_iff, g]
        rw [Nat.find_eq_iff]
      rw [this]
      exact (hUo _).inter (isOpen_biInter_finset fun m _ => (hUc _).isOpen_compl)
    let G : C(X, ℕ) := ⟨g, hg⟩
    set n0 := φ G
    obtain ⟨y, -, hy1, hy2⟩ := happrox C φ hφ G (F (s n0))
    have hgy : g y = n0 := hy1
    have hyU : y ∈ U (s n0) := by
      have := Nat.find_spec (hcov y)
      rw [show Nat.find (hcov y) = n0 from hgy] at this
      exact this
    exact hF (s n0) (by rw [← hy2]; exact hyU.symm)
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj hclosed
