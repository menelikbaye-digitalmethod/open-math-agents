import OMAStatements.S_arxiv_2409_05039
import Mathlib

-- Problem: a loopless digraph with n > 1 vertices and a spanning arborescence has a k-kernel of
-- size at most 1 + (n - 2)/(k - 1) for k >= 2 (arXiv:2409.05039, result 1.5, Nguyen, Scott
-- and Seymour).
-- Upstream: statements/arxiv-2409.05039.lean (declaration OMA.S_arxiv_2409_05039.main)
-- Proof: let d be the distance from the root and order vertices by (d, index). Forward edges A
-- form an acyclic digraph in which every non-root vertex has its breadth-first parent as an
-- in-neighbour; backward edges B are acyclic too. For each residue c modulo K = k - 1 the set
-- X_c of the root and the vertices with d + c divisible by K (k-2)-covers through parent
-- chains. A kernel Y of A on X_c is a (k-1)-kernel of A, and a kernel Z of B on Y is a k-kernel
-- of the digraph (paper, 4.2 and 4.3). The class containing the out-neighbours of the root is
-- not A-stable, which saves one vertex; averaging over the K classes gives the bound.

namespace OMA.P_arxiv_2409_05039

open Finset OMA.S_arxiv_2409_05039

variable {n : ℕ}

theorem reach_mono {D D' : Digraph (Fin n)} (h : ∀ x y, D.Adj x y → D'.Adj x y) :
    ∀ m x y, ReachIn D m x y → ReachIn D' m x y
  | 0, _, _, hxy => hxy
  | m + 1, x, y, ⟨z, hz, hzy⟩ => ⟨z, reach_mono h m x z hz, h z y hzy⟩

theorem reach_append {D : Digraph (Fin n)} :
    ∀ m₂ m₁ x y z, ReachIn D m₁ x y → ReachIn D m₂ y z → ReachIn D (m₁ + m₂) x z
  | 0, m₁, x, y, z, h1, h2 => by
    have h2' : y = z := h2
    subst h2'
    simpa using h1
  | m₂ + 1, m₁, x, y, z, h1, ⟨w, hw, hwz⟩ => ⟨w, reach_append m₂ m₁ x y w h1 hw, hwz⟩

theorem reach_one {D : Digraph (Fin n)} {x y : Fin n} (h : D.Adj x y) : ReachIn D 1 x y :=
  ⟨x, rfl, h⟩

theorem reach_first {D : Digraph (Fin n)} :
    ∀ m x y, ReachIn D (m + 1) x y → ∃ w, D.Adj x w ∧ ReachIn D m w y
  | 0, x, y, ⟨z, hz, hzy⟩ => by
    have hz' : x = z := hz
    subst hz'
    exact ⟨y, hzy, rfl⟩
  | m + 1, x, y, ⟨z, hz, hzy⟩ => by
    obtain ⟨w, hxw, hw⟩ := reach_first m x z hz
    exact ⟨w, hxw, ⟨z, hw, hzy⟩⟩

/-- Every relation that increases an integer key along edges has a kernel on every set. -/
theorem kernel_exists (E : Digraph (Fin n)) (key : Fin n → ℤ)
    (hkey : ∀ x y, E.Adj x y → key x < key y) :
    ∀ X : Finset (Fin n), ∃ Y ⊆ X, (∀ y ∈ Y, ∀ y' ∈ Y, ¬ E.Adj y y') ∧
      ∀ x ∈ X, x ∈ Y ∨ ∃ y ∈ Y, E.Adj y x := by
  classical
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
    rcases X.eq_empty_or_nonempty with hX | hne
    · exact ⟨∅, empty_subset _, by simp, by simp [hX]⟩
    · obtain ⟨s, hsX, hsmin⟩ := X.exists_min_image key hne
      set X' := X.filter (fun x => x ≠ s ∧ ¬ E.Adj s x) with hX'
      have hlt : X' ⊂ X := filter_ssubset.2 ⟨s, hsX, by simp⟩
      obtain ⟨Y', hY'X', hY'st, hY'cov⟩ := ih X' hlt
      have hY'X : Y' ⊆ X := hY'X'.trans (filter_subset _ _)
      refine ⟨insert s Y', insert_subset hsX hY'X, ?_, ?_⟩
      · intro y hy y' hy' hadj
        rw [mem_insert] at hy hy'
        rcases hy with rfl | hy <;> rcases hy' with rfl | hy'
        · exact lt_irrefl _ (hkey _ _ hadj)
        · exact (mem_filter.1 (hY'X' hy')).2.2 hadj
        · have h1 := hkey _ _ hadj
          have h2 := hsmin y (hY'X hy)
          exact absurd h1 (not_lt.2 h2)
        · exact hY'st y hy y' hy' hadj
      · intro x hx
        by_cases hxs : x = s
        · exact Or.inl (hxs ▸ mem_insert_self _ _)
        by_cases hsx : E.Adj s x
        · exact Or.inr ⟨s, mem_insert_self _ _, hsx⟩
        have hxX' : x ∈ X' := mem_filter.2 ⟨hx, hxs, hsx⟩
        rcases hY'cov x hxX' with h | ⟨y, hy, hyx⟩
        · exact Or.inl (mem_insert_of_mem h)
        · exact Or.inr ⟨y, mem_insert_of_mem hy, hyx⟩

theorem modstep {K s : ℕ} (hK : 0 < K) (h : (s + 1) % K ≠ 0) : (s + 1) % K = s % K + 1 := by
  have h1 := Nat.mod_add_div s K
  have h2 := Nat.mod_lt s hK
  rcases Nat.lt_or_ge (s % K + 1) K with h3 | h3
  · have e : s + 1 = (s % K + 1) + K * (s / K) := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
  · exfalso
    apply h
    have e : s + 1 = K * (s / K + 1) := by rw [Nat.mul_succ]; omega
    rw [e, Nat.mul_mod_right]

theorem cls {K t c : ℕ} (hK : 0 < K) (hc : c < K) :
    (t + c) % K = 0 ↔ (K - t % K) % K = c := by
  have hρ := Nat.mod_lt t hK
  have hadd : (t + c) % K = (t % K + c) % K := Nat.add_mod _ _ _ |>.trans (by
    rw [Nat.mod_eq_of_lt hc])
  rw [hadd]
  rcases Nat.lt_or_ge (t % K + c) K with h | h
  · rw [Nat.mod_eq_of_lt h]
    constructor
    · intro h0
      have : t % K = 0 := by omega
      rw [this, Nat.sub_zero, Nat.mod_self]
      omega
    · intro h1
      by_cases h0 : t % K = 0
      · rw [h0, Nat.sub_zero, Nat.mod_self] at h1
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1
        omega
  · have e : (t % K + c) % K = t % K + c - K := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    constructor
    · intro h0
      have hpos : 0 < t % K := by omega
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · intro h1
      by_cases h0 : t % K = 0
      · rw [h0, Nat.sub_zero, Nat.mod_self] at h1
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1
        omega

end OMA.P_arxiv_2409_05039

open OMA.P_arxiv_2409_05039 OMA.S_arxiv_2409_05039 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_05039.main := by
  intro n k hk hn G hloop hroot
  classical
  obtain ⟨r, hr⟩ := hroot
  set K := k - 1 with hKdef
  have hK : 0 < K := by omega
  obtain ⟨d, hd_spec, hd_min⟩ : ∃ d : Fin n → ℕ, (∀ v, ReachIn G (d v) r v) ∧
      ∀ v m, ReachIn G m r v → d v ≤ m :=
    ⟨fun v => Nat.find (hr v), fun v => Nat.find_spec (hr v), fun v m h => Nat.find_min' _ h⟩
  have hd_r : d r = 0 := Nat.le_zero.1 (hd_min r 0 rfl)
  have hd_zero : ∀ v, d v = 0 → v = r := by
    intro v hv
    have := hd_spec v
    rw [hv] at this
    exact this.symm
  have hd_edge : ∀ u v, G.Adj u v → d v ≤ d u + 1 := fun u v h =>
    hd_min v (d u + 1) ⟨u, hd_spec u, h⟩
  have hd_parent : ∀ v, v ≠ r → ∃ u, G.Adj u v ∧ d u + 1 = d v := by
    intro v hv
    obtain ⟨t, ht⟩ : ∃ t, d v = t + 1 := ⟨d v - 1, by
      have : d v ≠ 0 := fun h => hv (hd_zero v h)
      omega⟩
    have h := hd_spec v
    rw [ht] at h
    obtain ⟨u, hu, huv⟩ := h
    have h1 := hd_min u t hu
    have h2 := hd_edge u v huv
    exact ⟨u, huv, by omega⟩
  -- the lexicographic key
  let key : Fin n → ℤ := fun v => ((d v * n + v.val : ℕ) : ℤ)
  have hkey_lt : ∀ u v, d u + 1 = d v → key u < key v := by
    intro u v h
    simp only [key]
    have e : d v * n = d u * n + n := by rw [← h, Nat.succ_mul]
    have := u.isLt
    omega
  have hkey_ne : ∀ u v, u ≠ v → key u ≠ key v := by
    intro u v huv h
    simp only [key, Nat.cast_inj] at h
    have h' : (d u * n + u.val) % n = (d v * n + v.val) % n := by rw [h]
    rw [Nat.mul_add_mod_of_lt u.isLt, Nat.mul_add_mod_of_lt v.isLt] at h'
    exact huv (Fin.ext h')
  let A : Digraph (Fin n) := ⟨fun u v => G.Adj u v ∧ key u < key v⟩
  let B : Digraph (Fin n) := ⟨fun u v => G.Adj u v ∧ key v < key u⟩
  have hAG : ∀ x y, A.Adj x y → G.Adj x y := fun x y h => h.1
  have hBG : ∀ x y, B.Adj x y → G.Adj x y := fun x y h => h.1
  -- the classes
  let X : ℕ → Finset (Fin n) := fun c => univ.filter (fun v => v = r ∨ (d v + c) % K = 0)
  have hcover : ∀ c, c < K → ∀ t v, d v = t → ∃ x ∈ X c, ∃ m, m ≤ (t + c) % K ∧ ReachIn A m x v := by
    intro c hc t
    induction t with
    | zero =>
      intro v hv
      rw [hd_zero v hv]
      exact ⟨r, mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩, 0, Nat.zero_le _, rfl⟩
    | succ t ih =>
      intro v hv
      by_cases h0 : (t + 1 + c) % K = 0
      · exact ⟨v, mem_filter.2 ⟨mem_univ _, Or.inr (by rw [hv]; exact h0)⟩, 0, Nat.zero_le _, rfl⟩
      · have hvr : v ≠ r := by
          intro h
          rw [h, hd_r] at hv
          omega
        obtain ⟨u, huv, hdu⟩ := hd_parent v hvr
        obtain ⟨x, hx, m, hm, hw⟩ := ih u (by omega)
        refine ⟨x, hx, m + 1, ?_, reach_append 1 m x u v hw (reach_one ⟨huv, hkey_lt u v hdu⟩)⟩
        have := modstep (s := t + c) hK (by rwa [show t + c + 1 = t + 1 + c by ring])
        rw [show t + 1 + c = t + c + 1 by ring, this]
        omega
  -- kernels for each class
  have hZ : ∀ c, c < K → ∃ Z : Finset (Fin n), IsKKernel G k Z ∧ Z.card ≤ (X c).card ∧
      (c = (K - 1 % K) % K → Z.card + 1 ≤ (X c).card) := by
    intro c hc
    obtain ⟨Y, hYX, hYst, hYcov⟩ := kernel_exists A key (fun x y h => h.2) (X c)
    obtain ⟨Z, hZY, hZst, hZcov⟩ := kernel_exists B (fun v => -key v)
      (fun x y h => by simp only [neg_lt_neg_iff]; exact h.2) Y
    refine ⟨Z, ⟨?_, ?_⟩, (card_le_card hZY).trans (card_le_card hYX), ?_⟩
    · intro z hz z' hz' hadj
      have hne : z ≠ z' := fun h => hloop z (h ▸ hadj)
      rcases lt_or_gt_of_ne (hkey_ne z z' hne) with h | h
      · exact hYst z (hZY hz) z' (hZY hz') ⟨hadj, h⟩
      · exact hZst z hz z' hz' ⟨hadj, h⟩
    · intro v
      obtain ⟨x, hx, m, hm, hw⟩ := hcover c hc (d v) v rfl
      have hmK : m ≤ K - 1 := by
        have := Nat.mod_lt (d v + c) hK
        omega
      obtain ⟨y, hy, m₁, hm₁, hw₁⟩ : ∃ y ∈ Y, ∃ m₁, m₁ ≤ K ∧ ReachIn A m₁ y v := by
        rcases hYcov x hx with h | ⟨y, hy, hyx⟩
        · exact ⟨x, h, m, by omega, hw⟩
        · refine ⟨y, hy, 1 + m, by omega, reach_append m 1 y x v (reach_one hyx) hw⟩
      rcases hZcov y hy with h | ⟨z, hz, hzy⟩
      · exact ⟨y, h, m₁, by omega, reach_mono hAG m₁ y v hw₁⟩
      · refine ⟨z, hz, 1 + m₁, by omega, ?_⟩
        exact reach_append m₁ 1 z y v (reach_one (hBG z y hzy)) (reach_mono hAG m₁ y v hw₁)
    · intro hc1
      -- the root and one of its out-neighbours both lie in this class
      obtain ⟨v0, hv0⟩ : ∃ v0 : Fin n, v0 ≠ r := by
        by_contra h
        push Not at h
        have : (univ : Finset (Fin n)).card ≤ 1 := card_le_one.2 (fun a _ b _ => (h a).trans (h b).symm)
        simp at this
        omega
      obtain ⟨t, ht⟩ : ∃ t, d v0 = t + 1 := ⟨d v0 - 1, by
        have : d v0 ≠ 0 := fun h => hv0 (hd_zero v0 h)
        omega⟩
      have hw0 := hd_spec v0
      rw [ht] at hw0
      obtain ⟨w, hrw, -⟩ := reach_first t r v0 hw0
      have hwr : w ≠ r := fun h => hloop r (h ▸ hrw)
      have hdw : d w = 1 := by
        have h1 := hd_edge r w hrw
        have h2 : d w ≠ 0 := fun h => hwr (hd_zero w h)
        rw [hd_r] at h1
        omega
      have hrX : r ∈ X c := mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩
      have hwX : w ∈ X c := mem_filter.2 ⟨mem_univ _, Or.inr (by
        rw [hdw]
        exact (cls hK hc).2 hc1.symm)⟩
      have hA : A.Adj r w := ⟨hrw, hkey_lt r w (by rw [hd_r, hdw])⟩
      have hYne : Y ≠ X c := by
        intro h
        exact hYst r (h ▸ hrX) w (h ▸ hwX) hA
      have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hYX, hYne⟩)
      have := card_le_card hZY
      omega
  choose! Z hZk hZle hZ1 using hZ
  -- the class sizes add up to n - 1
  let s : ℕ → ℕ := fun c => ((univ.erase r).filter (fun v => (d v + c) % K = 0)).card
  have hXcard : ∀ c, (X c).card = s c + 1 := by
    intro c
    have e : X c = insert r ((univ.erase r).filter (fun v => (d v + c) % K = 0)) := by
      ext v
      simp only [X, mem_filter, mem_univ, true_and, mem_insert, mem_erase, and_true]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · by_cases hv : v = r
          · exact Or.inl hv
          · exact Or.inr ⟨hv, h⟩
      · rintro (h | ⟨-, h⟩)
        · exact Or.inl h
        · exact Or.inr h
    rw [e, card_insert_of_notMem (by simp)]
  have hsum : ∑ c ∈ range K, s c = n - 1 := by
    have h := card_eq_sum_card_fiberwise (s := univ.erase r) (t := range K)
      (f := fun v => (K - d v % K) % K) (fun v _ => mem_range.2 (Nat.mod_lt _ hK))
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
    rw [h]
    apply sum_congr rfl
    intro c hc
    simp only [s]
    apply congrArg Finset.card
    ext v
    simp only [mem_filter]
    rw [cls hK (mem_range.1 hc)]
  -- pick the best class
  set c1 := (K - 1 % K) % K with hc1def
  have hc1 : c1 < K := Nat.mod_lt _ hK
  have hbest : ∃ c, c < K ∧ K * (Z c).card ≤ n - 2 + K := by
    by_contra hcon
    push Not at hcon
    have hle : ∀ c ∈ range K, (if c = c1 then n - 1 + K else n - 1) ≤ K * s c := by
      intro c hc
      have hcK := mem_range.1 hc
      have h1 := hcon c hcK
      have h2 := hZle c hcK
      rw [hXcard] at h2
      split_ifs with hcc
      · have h3 := hZ1 c hcK hcc
        rw [hXcard] at h3
        have : K * ((Z c).card + 1) ≤ K * (s c + 1) := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add, Nat.mul_add] at this
        omega
      · have : K * (Z c).card ≤ K * (s c + 1) := Nat.mul_le_mul_left _ h2
        rw [Nat.mul_add] at this
        omega
    have hs1 := sum_le_sum hle
    rw [← mul_sum, hsum, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hs1
    have hf1 : (filter (fun c => c = c1) (range K)).card = 1 := by
      rw [filter_eq' (range K) c1, if_pos (mem_range.2 hc1), card_singleton]
    have hf2 : (filter (fun c => ¬ c = c1) (range K)).card = K - 1 := by
      have := card_filter_add_card_filter_not (s := range K) (fun c => c = c1)
      rw [hf1, card_range] at this
      omega
    rw [hf1, hf2] at hs1
    have e1 : K * (n - 1) = (K - 1) * (n - 1) + (n - 1) := by
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hK) with ⟨j, hj⟩
      rw [hj, Nat.succ_sub_one, Nat.succ_mul]
    omega
  obtain ⟨c, hc, hcb⟩ := hbest
  refine ⟨Z c, hZk c hc, ?_⟩
  have hKq : ((k : ℚ) - 1) = (K : ℚ) := by
    rw [hKdef, Nat.cast_sub (by omega)]
    simp
  rw [hKq]
  have hKpos : (0 : ℚ) < K := by exact_mod_cast hK
  have hn2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hcbq : (K : ℚ) * (Z c).card ≤ ((n - 2 : ℕ) : ℚ) + K := by exact_mod_cast hcb
  rw [hn2] at hcbq
  rw [← sub_le_iff_le_add', le_div_iff₀ hKpos]
  linarith
