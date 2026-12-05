import OMAStatements.S_mo_316767
import Mathlib

namespace OMA.P_mo_316767

/-- Two copies of the naturals; open sets are those that are downward closed on each copy. -/
abbrev tau : TopologicalSpace (ℕ × Bool) where
  IsOpen s := ∀ m n : ℕ, ∀ b : Bool, m ≤ n → (n, b) ∈ s → (m, b) ∈ s
  isOpen_univ := by intros; trivial
  isOpen_inter := by
    intro s t hs ht m n b h hn
    exact ⟨hs m n b h hn.1, ht m n b h hn.2⟩
  isOpen_sUnion := by
    intro S hS m n b h hn
    obtain ⟨t, htS, hnt⟩ := hn
    exact ⟨t, htS, hS t htS m n b h hnt⟩

theorem tau_open {s : Set (ℕ × Bool)} (hs : @IsOpen _ tau s) :
    ∀ m n : ℕ, ∀ b : Bool, m ≤ n → (n, b) ∈ s → (m, b) ∈ s := hs

/-- If two disjoint open sets of a coarser topology cover the space, the second is nonempty and
the first contains `(0, b)`, then the first is exactly the copy `b`. -/
theorem copy_open (σ : TopologicalSpace (ℕ × Bool)) (hle : tau ≤ σ) (b : Bool)
    (u v : Set (ℕ × Bool)) (hu : @IsOpen _ σ u) (hv : @IsOpen _ σ v)
    (hcov : ∀ p, p ∈ u ∨ p ∈ v) (hdis : ∀ p, p ∈ u → p ∉ v) (hne : v.Nonempty)
    (h0 : ((0 : ℕ), b) ∈ u) : @IsOpen _ σ {p : ℕ × Bool | p.2 = b} := by
  have hul := tau_open (TopologicalSpace.le_def.1 hle u hu)
  have hvl := tau_open (TopologicalSpace.le_def.1 hle v hv)
  have hrow : ∀ d : Bool, ((0 : ℕ), d) ∈ u → ∀ k : ℕ, (k, d) ∈ u := fun d h k =>
    (hcov (k, d)).resolve_right (fun hk => hdis _ h (hvl 0 k d (Nat.zero_le k) hk))
  have hEq : u = {p : ℕ × Bool | p.2 = b} := by
    ext ⟨n, c⟩
    constructor
    · intro hn
      by_contra hc
      obtain ⟨⟨k, d⟩, hkd⟩ := hne
      have hc0 : ((0 : ℕ), c) ∈ u := hul 0 n c (Nat.zero_le n) hn
      have hd : d = b ∨ d = c := by
        have hc' : ¬ c = b := hc
        revert hc'
        cases b <;> cases c <;> cases d <;> simp
      rcases hd with hd | hd
      · exact hdis _ (hrow b h0 k) (hd ▸ hkd)
      · exact hdis _ (hrow c hc0 k) (hd ▸ hkd)
    · intro hc
      have hc' : c = b := hc
      subst hc'
      exact hrow c h0 n
  exact hEq ▸ hu

theorem preconn (σ : TopologicalSpace (ℕ × Bool)) (hle : tau ≤ σ) (b : Bool)
    (hb : ¬ @IsOpen _ σ {p : ℕ × Bool | p.2 = b}) : @PreconnectedSpace (ℕ × Bool) σ := by
  refine @PreconnectedSpace.mk _ σ ?_
  intro u v hu hv hcov hnu hnv
  by_contra hcon
  have hdis : ∀ p, p ∈ u → p ∉ v := fun p hpu hpv => hcon ⟨p, Set.mem_univ p, hpu, hpv⟩
  have hc : ∀ p, p ∈ u ∨ p ∈ v := fun p => hcov (Set.mem_univ p)
  obtain ⟨q, _, hq⟩ := hnv
  obtain ⟨r, _, hr⟩ := hnu
  rcases hc ((0 : ℕ), b) with h0 | h0
  · exact hb (copy_open σ hle b u v hu hv hc hdis ⟨q, hq⟩ h0)
  · exact hb (copy_open σ hle b v u hv hu (fun p => (hc p).symm)
      (fun p hpv hpu => hdis p hpu hpv) ⟨r, hr⟩ h0)

/-- Adjoining a set that misses the point `x` does not create new neighbourhoods of `x`. -/
theorem gen_nhd (σ : TopologicalSpace (ℕ × Bool)) (V : Set (ℕ × Bool)) (x : ℕ × Bool)
    (hx : x ∉ V) (W : Set (ℕ × Bool))
    (hW : TopologicalSpace.GenerateOpen ({U | @IsOpen _ σ U} ∪ {V}) W) :
    x ∈ W → ∃ U, @IsOpen _ σ U ∧ x ∈ U ∧ U ⊆ W := by
  induction hW with
  | basic s hs =>
    intro hxs
    rcases hs with hs | hs
    · exact ⟨s, hs, hxs, subset_rfl⟩
    · have hsV : s = V := hs
      exact absurd (hsV ▸ hxs) hx
  | univ => intro _; exact ⟨Set.univ, @isOpen_univ _ σ, trivial, subset_rfl⟩
  | inter s t _ _ ihs iht =>
    intro hxst
    obtain ⟨U1, hU1, hx1, hs1⟩ := ihs hxst.1
    obtain ⟨U2, hU2, hx2, hs2⟩ := iht hxst.2
    exact ⟨U1 ∩ U2, @IsOpen.inter _ σ _ _ hU1 hU2, ⟨hx1, hx2⟩,
      fun y hy => ⟨hs1 hy.1, hs2 hy.2⟩⟩
  | sUnion S _ ih =>
    intro hxS
    obtain ⟨t, htS, hxt⟩ := hxS
    obtain ⟨U, hU, hxU, hUt⟩ := ih t htS hxt
    exact ⟨U, hU, hxU, fun y hy => ⟨t, htS, hUt hy⟩⟩

end OMA.P_mo_316767

theorem OMA.solution : type_of% @OMA.S_mo_316767.main := by
  intro H
  obtain ⟨σ, hσ, hconn, hmax⟩ := H (ℕ × Bool) OMA.P_mo_316767.tau
  -- one of the two copies is not open in σ
  have h1 : ∃ b : Bool, ¬ @IsOpen _ σ {p : ℕ × Bool | p.2 = b} := by
    by_contra hne
    push Not at hne
    have hpre := @PreconnectedSpace.isPreconnected_univ _ σ hconn
    obtain ⟨p, _, hp1, hp2⟩ := hpre _ _ (hne true) (hne false)
      (fun p _ => by
        rcases p with ⟨n, c⟩
        cases c
        · exact Or.inr rfl
        · exact Or.inl rfl)
      ⟨((0 : ℕ), true), trivial, rfl⟩ ⟨((0 : ℕ), false), trivial, rfl⟩
    have hp1' : p.2 = true := hp1
    have hp2' : p.2 = false := hp2
    rw [hp1'] at hp2'
    exact Bool.noConfusion hp2'
  obtain ⟨b, hb⟩ := h1
  -- some point (m, b) lies in no σ-open subset of copy b
  have h2 : ∃ m : ℕ, ∀ U : Set (ℕ × Bool), @IsOpen _ σ U → U ⊆ {p : ℕ × Bool | p.2 = b} →
      (m, b) ∉ U := by
    by_contra hne
    push Not at hne
    choose U hU hUsub hUm using hne
    apply hb
    have hEq : {p : ℕ × Bool | p.2 = b} = ⋃ m, U m := by
      ext ⟨n, c⟩
      constructor
      · intro hc
        have hc' : c = b := hc
        subst hc'
        exact Set.mem_iUnion.2 ⟨n, hUm n⟩
      · intro hn
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hn
        exact hUsub m hm
    rw [hEq]
    exact @isOpen_iUnion _ _ σ _ hU
  obtain ⟨m, hm⟩ := h2
  let V : Set (ℕ × Bool) := {p | p.1 ≤ m ∧ p.2 = b}
  have hVsub : V ⊆ {p : ℕ × Bool | p.2 = b} := fun p hp => hp.2
  have hmV : (m, b) ∈ V := ⟨le_rfl, rfl⟩
  have hxV : (m + 1, b) ∉ V := fun h => absurd h.1 (by simp)
  let σ' : TopologicalSpace (ℕ × Bool) :=
    TopologicalSpace.generateFrom ({U | @IsOpen _ σ U} ∪ {V})
  have hle' : OMA.P_mo_316767.tau ≤ σ' := by
    apply le_generateFrom
    intro s hs
    rcases hs with hs | hs
    · exact TopologicalSpace.le_def.1 hσ s hs
    · have hsV : s = V := hs
      rw [hsV]
      intro k n c hkn hn
      exact ⟨le_trans hkn hn.1, hn.2⟩
  have hσ'σ : σ' ≤ σ := by
    rw [TopologicalSpace.le_def]
    intro s hs
    exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl hs)
  have hbσ' : ¬ @IsOpen _ σ' {p : ℕ × Bool | p.2 = b} := by
    intro hopen
    obtain ⟨U, hU, hxU, hUsub⟩ :=
      OMA.P_mo_316767.gen_nhd σ V (m + 1, b) hxV _ hopen rfl
    have hUl := OMA.P_mo_316767.tau_open (TopologicalSpace.le_def.1 hσ U hU)
    exact hm U hU hUsub (hUl m (m + 1) b (Nat.le_succ m) hxU)
  have hEq : σ' = σ := hmax σ' hle' hσ'σ (OMA.P_mo_316767.preconn σ' hle' b hbσ')
  have hVσ : @IsOpen _ σ V := by
    rw [← hEq]
    exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr rfl)
  exact hm V hVσ hVsub hmV
