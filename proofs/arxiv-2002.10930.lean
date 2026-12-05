import OMAStatements.S_arxiv_2002_10930
import Mathlib

open OMA.S_arxiv_2002_10930

namespace X2B

open OMA.S_arxiv_2002_10930 Finset

theorem down {n : ℕ} (N : Fin n → Finset (Fin n)) (hN : ∀ a, (N a).card ≤ 2) (k : ℕ) :
    ∀ d (X : Finset (Fin n)), X.card = k + d → (X.biUnion N).card ≤ X.card + 1 →
      ∃ X' ⊆ X, X'.card = k ∧ (X'.biUnion N).card ≤ k + 1 := by
  intro d
  induction d with
  | zero => intro X hX h; exact ⟨X, subset_refl _, by omega, by omega⟩
  | succ d ih =>
    intro X hX h
    have key : ∃ e ∈ X, ((X.erase e).biUnion N).card ≤ (X.erase e).card + 1 := by
      have hne : X.Nonempty := by rw [← card_pos]; omega
      by_cases h2 : (X.biUnion N).card ≤ X.card
      · obtain ⟨e, he⟩ := hne
        refine ⟨e, he, ?_⟩
        rw [card_erase_of_mem he]
        have : ((X.erase e).biUnion N).card ≤ (X.biUnion N).card :=
          card_le_card (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _))
        omega
      · by_contra hcon
        push Not at hcon
        have cov : ∀ v ∈ X.biUnion N, 2 ≤ (X.filter fun e => v ∈ N e).card := by
          intro v hv
          rw [mem_biUnion] at hv
          obtain ⟨e, he, hve⟩ := hv
          by_contra hlt
          push Not at hlt
          have hsing : ∀ e' ∈ X, v ∈ N e' → e' = e := by
            intro e' he' hve'
            by_contra hne'
            have hsub : ({e, e'} : Finset (Fin n)) ⊆ X.filter fun e => v ∈ N e := by
              intro z hz
              rw [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact mem_filter.2 ⟨he, hve⟩
              · exact mem_filter.2 ⟨he', hve'⟩
            have h2' : ({e, e'} : Finset (Fin n)).card = 2 := card_pair (Ne.symm hne')
            have := card_le_card hsub
            omega
          have hsub : (X.erase e).biUnion N ⊆ (X.biUnion N).erase v := by
            intro w hw
            rw [mem_biUnion] at hw
            obtain ⟨e', he', hw'⟩ := hw
            rw [mem_erase] at he' ⊢
            refine ⟨?_, mem_biUnion.2 ⟨e', he'.2, hw'⟩⟩
            rintro rfl
            exact he'.1 (hsing e' he'.2 hw')
          have h3 := card_le_card hsub
          rw [card_erase_of_mem (mem_biUnion.2 ⟨e, he, hve⟩)] at h3
          have h4 := hcon e he
          rw [card_erase_of_mem he] at h4
          omega
        have dc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X)
          (t := X.biUnion N) (r := fun e v => v ∈ N e)
        have lhs : ∑ e ∈ X, ((X.biUnion N).bipartiteAbove (fun e v => v ∈ N e) e).card ≤
            ∑ _e ∈ X, 2 := by
          apply sum_le_sum
          intro e _
          refine le_trans (card_le_card ?_) (hN e)
          intro v hv
          rw [mem_bipartiteAbove] at hv
          exact hv.2
        have rhs : ∑ _v ∈ X.biUnion N, 2 ≤
            ∑ v ∈ X.biUnion N, (X.bipartiteBelow (fun e v => v ∈ N e) v).card := by
          apply sum_le_sum
          intro v hv
          exact cov v hv
        simp only [sum_const, smul_eq_mul] at lhs rhs
        omega
    obtain ⟨e, he, hb⟩ := key
    obtain ⟨X', hX', h1, h2⟩ := ih (X.erase e) (by rw [card_erase_of_mem he]; omega) hb
    exact ⟨X', hX'.trans (erase_subset _ _), h1, h2⟩

theorem lower (n : ℕ) (hn : 1 ≤ n) (adj : Fin n → Fin n → Prop)
    (hdeg : ∀ a, {b | adj a b}.ncard ≤ 2) : HasBiHole n adj ((n + 1) / 2 - 1) := by
  classical
  let N : Fin n → Finset (Fin n) := fun a => univ.filter (adj a)
  have hN : ∀ a, (N a).card ≤ 2 := by
    intro a
    have h := hdeg a
    rw [Set.ncard_eq_toFinset_card'] at h
    convert h using 2
    ext b
    simp [N]
  have hmn : 2 * ((n + 1) / 2 - 1) + 1 ≤ n := by omega
  obtain ⟨X, -, hXc, hXN⟩ := down N hN ((n + 1) / 2 - 1) (n - ((n + 1) / 2 - 1)) univ
    (by rw [card_univ, Fintype.card_fin]; omega)
    (by
      have := card_le_univ (univ.biUnion N)
      rw [Fintype.card_fin] at this
      rw [card_univ, Fintype.card_fin]
      omega)
  have hcard : (n + 1) / 2 - 1 ≤ (univ \ X.biUnion N).card := by
    have := le_card_sdiff (X.biUnion N) univ
    rw [card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨Y, hY, hYc⟩ := exists_subset_card_eq hcard
  refine ⟨X, Y, hXc, hYc, ?_⟩
  intro x hx y hy hxy
  have h := hY hy
  rw [mem_sdiff] at h
  exact h.2 (mem_biUnion.2 ⟨x, hx, by simp [N, hxy]⟩)

def sc {n : ℕ} (a : Fin n) : Fin n := ⟨(a.val + 1) % n, Nat.mod_lt _ a.pos⟩

theorem orbit {n : ℕ} (X : Finset (Fin n)) (hX : ∀ x ∈ X, sc x ∈ X) (x : Fin n)
    (hx : x ∈ X) : ∀ j : ℕ, (⟨(x.val + j) % n, Nat.mod_lt _ x.pos⟩ : Fin n) ∈ X := by
  intro j
  induction j with
  | zero =>
    convert hx using 1
    ext
    simp [Nat.mod_eq_of_lt x.isLt]
  | succ j ih =>
    have := hX _ ih
    convert this using 1
    ext
    simp only [sc, Nat.mod_add_mod, add_assoc]

theorem all_of_closed {n : ℕ} (X : Finset (Fin n)) (hX : ∀ x ∈ X, sc x ∈ X) (x : Fin n)
    (hx : x ∈ X) (y : Fin n) : y ∈ X := by
  have := orbit X hX x hx (y.val + n - x.val)
  convert this using 1
  ext
  have e1 : x.val + (y.val + n - x.val) = y.val + n := by have := x.isLt; omega
  simp only [e1, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]

theorem upper (n : ℕ) (hn : 1 ≤ n) (k : ℕ)
    (hk : k ∈ {k : ℕ | ∀ adj : Fin n → Fin n → Prop, (∀ a, {b | adj a b}.ncard ≤ 2) →
      HasBiHole n adj k}) : k ≤ (n + 1) / 2 - 1 := by
  classical
  have hdeg : ∀ a : Fin n, {b | b = a ∨ b = sc a}.ncard ≤ 2 := by
    intro a
    have e : {b | b = a ∨ b = sc a} = ({a, sc a} : Set (Fin n)) := by
      ext b
      simp
    rw [e]
    have := Set.ncard_insert_le a ({sc a} : Set (Fin n))
    rw [Set.ncard_singleton] at this
    exact this
  obtain ⟨X, Y, hXc, hYc, hno⟩ := hk (fun a b => b = a ∨ b = sc a) hdeg
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · omega
  have hdisj : Disjoint Y (X ∪ X.image sc) := by
    rw [disjoint_left]
    intro y hy hy'
    rw [mem_union, mem_image] at hy'
    rcases hy' with hyX | ⟨x, hx, rfl⟩
    · exact hno y hyX y hy (Or.inl rfl)
    · exact hno x hx (sc x) hy (Or.inr rfl)
  have hbig : k + 1 ≤ (X ∪ X.image sc).card := by
    by_contra hlt
    push Not at hlt
    have heq : X ∪ X.image sc = X :=
      (eq_of_subset_of_card_le subset_union_left (by omega)).symm
    have hcl : ∀ x ∈ X, sc x ∈ X := by
      intro x hx
      rw [← heq]
      exact mem_union_right _ (mem_image_of_mem _ hx)
    obtain ⟨x0, hx0⟩ : X.Nonempty := by rw [← card_pos]; omega
    obtain ⟨y0, hy0⟩ : Y.Nonempty := by rw [← card_pos]; omega
    exact hno y0 (all_of_closed X hcl x0 hx0 y0) y0 hy0 (Or.inl rfl)
  have hu := card_union_of_disjoint hdisj
  have hle := card_le_univ (Y ∪ (X ∪ X.image sc))
  rw [Fintype.card_fin] at hle
  omega

end X2B

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_10930.main := by
  intro n hn
  unfold OMA.S_arxiv_2002_10930.f
  apply IsGreatest.csSup_eq
  exact ⟨fun adj h => X2B.lower n hn adj h, fun k hk => X2B.upper n hn k hk⟩
