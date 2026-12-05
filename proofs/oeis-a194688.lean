import OMAStatements.S_oeis_a194688

-- Problem: A194688: first differences of A036554 (numbers whose binary representation ends in an odd number of zeros).
-- Upstream: formal-conjectures statements/oeis-a194688.lean:0 (declaration OMA.S_oeis_a194688.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let S be the set of positive m with odd 2-adic valuation; odd numbers are not in S and
2k is in S exactly when k > 0 and k is not in S. Write b(i) for the i-th element of S (from 0)
and G(i) = b(i+1) - b(i). Then b(0) = 2, b(1) = 6, and for x = b(i) the next element is x+2 if
x+2 is in S and x+4 otherwise. The key observation is the doubling map x -> 2x - 2: if
b(beta) = 2x - 2 then the elements of S after 2x - 2 are 2x+2 (when the next element after x
is x+2), respectively 2x+2, 2x+4, 2x+6 (when it is x+4). So the gaps of S starting at index
beta are mu(G(i)), and the next block starts at 2*b(i+1) - 2. By induction the list
mu(G(0), ..., G(N-1)) is the list of the first gaps up to some index, hence so is every
iterate mu^k(4) (as G(0) = 4), and mu^n(4) has more than n letters. -/

namespace A194688Aux

open OMA.S_oeis_a194688

/-- Positive integers with odd 2-adic valuation. -/
def S (m : ℕ) : Prop := 0 < m ∧ Odd (padicValNat 2 m)

instance : DecidablePred S := fun m => inferInstanceAs (Decidable (0 < m ∧ Odd (padicValNat 2 m)))

theorem S_odd {m : ℕ} (h : m % 2 = 1) : ¬ S m := by
  rintro ⟨_, hv⟩
  have h0 : padicValNat 2 m = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  rw [h0] at hv
  exact absurd hv (by decide)

theorem S_two_mul (k : ℕ) : S (2 * k) ↔ (0 < k ∧ ¬ S k) := by
  constructor
  · rintro ⟨h0, hv⟩
    have hk : k ≠ 0 := by omega
    rw [padicValNat.mul (by norm_num) hk, padicValNat_self] at hv
    refine ⟨Nat.pos_of_ne_zero hk, ?_⟩
    rintro ⟨_, hv'⟩
    rw [Nat.odd_iff] at hv hv'
    omega
  · rintro ⟨hk, hns⟩
    refine ⟨by omega, ?_⟩
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat_self]
    have h1 : ¬ Odd (padicValNat 2 k) := fun h => hns ⟨hk, h⟩
    rw [Nat.not_odd_iff_even, Nat.even_iff] at h1
    rw [Nat.odd_iff]
    omega

theorem S_even {m : ℕ} (h : S m) : m % 2 = 0 := by
  by_contra h'
  exact S_odd (by omega) h

theorem S_pos {m : ℕ} (h : S m) : 0 < m := by
  obtain ⟨h0, -⟩ := h
  exact h0

theorem S_inf : (Set.ofPred S).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  have hmem : 2 * (2 * M + 1) ∈ Set.ofPred S :=
    (S_two_mul (2 * M + 1)).mpr ⟨by omega, S_odd (by omega)⟩
  have := hM hmem
  omega

theorem nextOf (i x y : ℕ) (hx : Nat.nth S i = x) (hy : S y) (hxy : x < y)
    (hb : ∀ j, x < j → j < y → ¬ S j) : Nat.nth S (i + 1) = y := by
  have cx : Nat.count S x = i := by
    rw [← hx]
    exact Nat.count_nth_of_infinite S_inf i
  have px : S x := by
    rw [← hx]
    exact Nat.nth_mem_of_infinite S_inf i
  have key : ∀ d, x + 1 + d ≤ y → Nat.count S (x + 1 + d) = i + 1 := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.add_zero, Nat.count_succ, cx, if_pos px]
    | succ d ih =>
      intro h
      rw [show x + 1 + (d + 1) = (x + 1 + d) + 1 by ring, Nat.count_succ, ih (by omega),
        if_neg (hb (x + 1 + d) (by omega) (by omega)), Nat.add_zero]
  have cy : Nat.count S y = i + 1 := by
    have := key (y - x - 1) (by omega)
    rwa [show x + 1 + (y - x - 1) = y by omega] at this
  have h := Nat.nth_count hy
  rw [cy] at h
  exact h

theorem S2 : S 2 := (S_two_mul 1).mpr ⟨by norm_num, S_odd (by norm_num)⟩

theorem b0 : Nat.nth S 0 = 2 := by
  rw [Nat.nth_zero]
  apply le_antisymm
  · exact Nat.sInf_le S2
  · apply le_csInf ⟨2, S2⟩
    intro m hm
    have hS : S m := hm
    by_contra hlt
    have hm2 : m < 2 := by omega
    interval_cases m
    · exact absurd (S_pos hS) (by norm_num)
    · exact S_odd (by norm_num) hS

theorem b1 : Nat.nth S 1 = 6 := by
  apply nextOf 0 2 6 b0 ((S_two_mul 3).mpr ⟨by norm_num, S_odd (by norm_num)⟩) (by norm_num)
  intro j h1 h2
  have h3 : j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases h3 with rfl | rfl | rfl
  · exact S_odd (by norm_num)
  · intro h
    exact ((S_two_mul 2).mp h).2 S2
  · exact S_odd (by norm_num)

theorem block (i x β : ℕ) (hx : Nat.nth S i = x) (hβ : Nat.nth S β = 2 * x - 2) :
    (S (x + 2) ∧ Nat.nth S (i + 1) = x + 2 ∧ Nat.nth S (β + 1) = 2 * x + 2) ∨
    (¬ S (x + 2) ∧ Nat.nth S (i + 1) = x + 4 ∧ Nat.nth S (β + 1) = 2 * x + 2 ∧
      Nat.nth S (β + 1 + 1) = 2 * x + 4 ∧ Nat.nth S (β + 1 + 1 + 1) = 2 * x + 6) := by
  have px : S x := by
    rw [← hx]
    exact Nat.nth_mem_of_infinite S_inf i
  have hxe : x % 2 = 0 := S_even px
  have hx0 : 0 < x := S_pos px
  have hβ1 : Nat.nth S (β + 1) = 2 * x + 2 := by
    apply nextOf β (2 * x - 2) (2 * x + 2) hβ
    · have := (S_two_mul (x + 1)).mpr ⟨by omega, S_odd (by omega)⟩
      rwa [show 2 * (x + 1) = 2 * x + 2 by ring] at this
    · omega
    · intro j h1 h2
      rcases (by omega : j = 2 * x - 1 ∨ j = 2 * x ∨ j = 2 * x + 1) with rfl | rfl | rfl
      · exact S_odd (by omega)
      · intro h
        exact ((S_two_mul x).mp h).2 px
      · exact S_odd (by omega)
  by_cases h2 : S (x + 2)
  · left
    refine ⟨h2, ?_, hβ1⟩
    apply nextOf i x (x + 2) hx h2 (by omega)
    intro j h1 h3
    have : j = x + 1 := by omega
    subst this
    exact S_odd (by omega)
  · right
    have h4 : S (x + 4) := by
      obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
      have ht1 : S (t + 1) := by
        by_contra hc
        apply h2
        have := (S_two_mul (t + 1)).mpr ⟨by omega, hc⟩
        rwa [show 2 * (t + 1) = 2 * t + 2 by ring] at this
      have hte := S_even ht1
      have := (S_two_mul (t + 2)).mpr ⟨by omega, S_odd (by omega)⟩
      rwa [show 2 * (t + 2) = 2 * t + 4 by ring] at this
    have hβ2 : Nat.nth S (β + 1 + 1) = 2 * x + 4 := by
      apply nextOf (β + 1) (2 * x + 2) (2 * x + 4) hβ1
      · have := (S_two_mul (x + 2)).mpr ⟨by omega, h2⟩
        rwa [show 2 * (x + 2) = 2 * x + 4 by ring] at this
      · omega
      · intro j h1 h3
        have : j = 2 * x + 3 := by omega
        subst this
        exact S_odd (by omega)
    have hβ3 : Nat.nth S (β + 1 + 1 + 1) = 2 * x + 6 := by
      apply nextOf (β + 1 + 1) (2 * x + 4) (2 * x + 6) hβ2
      · have := (S_two_mul (x + 3)).mpr ⟨by omega, S_odd (by omega)⟩
        rwa [show 2 * (x + 3) = 2 * x + 6 by ring] at this
      · omega
      · intro j h1 h3
        have : j = 2 * x + 5 := by omega
        subst this
        exact S_odd (by omega)
    refine ⟨h2, ?_, hβ1, hβ2, hβ3⟩
    apply nextOf i x (x + 4) hx h4 (by omega)
    intro j h1 h3
    rcases (by omega : j = x + 1 ∨ j = x + 2 ∨ j = x + 3) with rfl | rfl | rfl
    · exact S_odd (by omega)
    · exact h2
    · exact S_odd (by omega)

/-- The gaps of S. -/
noncomputable def G (i : ℕ) : ℕ := Nat.nth S (i + 1) - Nat.nth S i

/-- The list of the first N gaps. -/
noncomputable def Gl (N : ℕ) : List ℕ := (List.range N).map G

theorem Gl_succ (N : ℕ) : Gl (N + 1) = Gl N ++ [G N] := by
  simp [Gl, List.range_succ]

theorem mu_append (l1 l2 : List ℕ) : mu (l1 ++ l2) = mu l1 ++ mu l2 := by
  simp [mu, List.flatMap_append]

theorem Gl_getD (i L : ℕ) (h : i < L) : (Gl L).getD i 0 = G i := by
  unfold Gl
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  simp

theorem mainInd (N : ℕ) : ∃ β, mu (Gl N) = Gl β ∧ Nat.nth S β = 2 * Nat.nth S N - 2 := by
  induction N with
  | zero => exact ⟨0, rfl, by simp [b0]⟩
  | succ N ih =>
    obtain ⟨β, hmu, hβ⟩ := ih
    have hx2 : 2 ≤ Nat.nth S N := by
      rw [← b0]
      exact Nat.nth_monotone S_inf (Nat.zero_le N)
    rcases block N (Nat.nth S N) β rfl hβ with ⟨h2, hN1, hβ1⟩ | ⟨h2, hN1, hβ1, hβ2, hβ3⟩
    · refine ⟨β + 1, ?_, ?_⟩
      · have hG : G N = 2 := by
          unfold G
          rw [hN1]
          omega
        have hGβ : G β = 4 := by
          unfold G
          rw [hβ1, hβ]
          omega
        rw [Gl_succ N, mu_append, hmu, hG, Gl_succ β, hGβ]
        simp [mu]
      · rw [hβ1, hN1]
        omega
    · refine ⟨β + 1 + 1 + 1, ?_, ?_⟩
      · have hG : G N = 4 := by
          unfold G
          rw [hN1]
          omega
        have hGβ : G β = 4 := by
          unfold G
          rw [hβ1, hβ]
          omega
        have hGβ1 : G (β + 1) = 2 := by
          unfold G
          rw [hβ2, hβ1]
          omega
        have hGβ2 : G (β + 1 + 1) = 2 := by
          unfold G
          rw [hβ3, hβ2]
          omega
        rw [Gl_succ N, mu_append, hmu, hG, Gl_succ (β + 1 + 1), Gl_succ (β + 1), Gl_succ β, hGβ,
          hGβ1, hGβ2]
        simp [mu]
      · rw [hβ3, hN1]
        omega

theorem iterInd (k : ℕ) : ∃ L, mu^[k] [4] = Gl L ∧ k + 1 ≤ L := by
  induction k with
  | zero =>
    refine ⟨1, ?_, le_refl _⟩
    have hG0 : G 0 = 4 := by
      show Nat.nth S 1 - Nat.nth S 0 = 4
      rw [b1, b0]
    simp [Gl, hG0]
  | succ k ih =>
    obtain ⟨L, hL, hk⟩ := ih
    obtain ⟨β, hmu, hβ⟩ := mainInd L
    refine ⟨β, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hL, hmu]
    · have h6 : 6 ≤ Nat.nth S L := by
        rw [← b1]
        exact Nat.nth_monotone S_inf (by omega)
      have hlt : Nat.nth S L < Nat.nth S β := by
        rw [hβ]
        omega
      have := (Nat.nth_lt_nth S_inf).mp hlt
      omega

end A194688Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a194688.main := by
  intro n hn
  obtain ⟨L, hL, hk⟩ := A194688Aux.iterInd n
  show Nat.nth A194688Aux.S n - Nat.nth A194688Aux.S (n - 1) = _
  rw [hL, A194688Aux.Gl_getD (n - 1) L (by omega)]
  unfold A194688Aux.G
  rw [show n - 1 + 1 = n by omega]
