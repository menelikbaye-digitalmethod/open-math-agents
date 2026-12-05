import OMAStatements.S_oeis_a333406
import Mathlib

open OMA.S_oeis_a333406

theorem OMA.sum_range_card_le (T : Finset ℕ) :
    ∑ i ∈ Finset.range T.card, i ≤ ∑ x ∈ T, x := by
  refine Finset.induction_on_max T ?_ ?_
  · simp
  · intro a s hs ih
    have hnot : a ∉ s := fun h => lt_irrefl a (hs a h)
    rw [Finset.card_insert_of_notMem hnot, Finset.sum_range_succ, Finset.sum_insert hnot]
    have hcard : s.card ≤ a := by
      have hsub : s ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (hs x hx)
      have := Finset.card_le_card hsub
      simpa using this
    omega

theorem OMA.no_cover (b : ℕ → ℕ) (hb : Function.Injective b) (P : ℕ)
    (h : ∀ n, P ≤ n → ∃ k, k < n ∧ k + b k = n) : False := by
  have h' : ∀ n, ∃ k, P ≤ n → (k < n ∧ k + b k = n) := by
    intro n
    by_cases hn : P ≤ n
    · obtain ⟨k, hk⟩ := h n hn
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose g hg using h'
  have hginj : Set.InjOn g (Finset.Ico P (3 * P + 2) : Finset ℕ) := by
    intro x hx y hy hxy
    have hx' := (hg x (Finset.mem_Ico.mp hx).1).2
    have hy' := (hg y (Finset.mem_Ico.mp hy).1).2
    rw [← hx', ← hy', hxy]
  have hbginj : Set.InjOn (fun n => b (g n)) (Finset.Ico P (3 * P + 2) : Finset ℕ) := by
    intro x hx y hy hxy
    exact hginj hx hy (hb hxy)
  have hsum : ∑ n ∈ Finset.Ico P (3 * P + 2), n
      = ∑ n ∈ Finset.Ico P (3 * P + 2), g n + ∑ n ∈ Finset.Ico P (3 * P + 2), b (g n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    exact ((hg n (Finset.mem_Ico.mp hn).1).2).symm
  have hcardS : (Finset.Ico P (3 * P + 2)).card = 2 * P + 2 := by
    rw [Nat.card_Ico]; omega
  have h1 : ∑ i ∈ Finset.range (2 * P + 2), i ≤ ∑ n ∈ Finset.Ico P (3 * P + 2), g n := by
    have := OMA.sum_range_card_le ((Finset.Ico P (3 * P + 2)).image g)
    rw [Finset.card_image_of_injOn hginj, Finset.sum_image hginj, hcardS] at this
    exact this
  have h2 : ∑ i ∈ Finset.range (2 * P + 2), i ≤ ∑ n ∈ Finset.Ico P (3 * P + 2), b (g n) := by
    have := OMA.sum_range_card_le ((Finset.Ico P (3 * P + 2)).image (fun n => b (g n)))
    rw [Finset.card_image_of_injOn hbginj, Finset.sum_image hbginj, hcardS] at this
    exact this
  have h3 : ∑ n ∈ Finset.Ico P (3 * P + 2), n
      = (2 * P + 2) * P + ∑ i ∈ Finset.range (2 * P + 2), i := by
    rw [Finset.sum_Ico_eq_sum_range]
    have : 3 * P + 2 - P = 2 * P + 2 := by omega
    rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h4 := Finset.sum_range_id_mul_two (2 * P + 2)
  have h5 : (2 * P + 2) * (2 * P + 2 - 1) = 4 * (P * P) + 6 * P + 2 := by
    have : 2 * P + 2 - 1 = 2 * P + 1 := by omega
    rw [this]; ring
  have h6 : (2 * P + 2) * P = 2 * (P * P) + 2 * P := by ring
  rw [h5] at h4
  rw [h6] at h3
  omega

theorem OMA.len (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms, ih]

theorem OMA.mem_terms (k x : ℕ) : x ∈ terms k ↔ ∃ j, j < k ∧ x = next (terms j) := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    simp only [terms]
    rw [List.mem_append, ih]
    constructor
    · rintro (⟨j, hj, rfl⟩ | h)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨k, by omega, by simpa using h⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases h : j < k
      · exact Or.inl ⟨j, h, rfl⟩
      · have : j = k := by omega
        subst this
        exact Or.inr (by simp)

theorem OMA.terms_mono {i j x : ℕ} (hij : i ≤ j) (hx : x ∈ terms i) : x ∈ terms j := by
  rw [OMA.mem_terms] at hx ⊢
  obtain ⟨k, hk, rfl⟩ := hx
  exact ⟨k, by omega, rfl⟩

theorem OMA.getD_terms : ∀ k j, j < k → (terms k).getD j 0 = next (terms j) := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    simp only [terms]
    by_cases h : j < k
    · rw [List.getD_append _ _ _ _ (by rw [OMA.len]; exact h)]
      exact ih j h
    · have : j = k := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (by rw [OMA.len])]
      simp [OMA.len]

theorem OMA.lead_pow (e : ℕ) : lead (10 ^ e) = 1 := by
  unfold lead
  have h : Nat.digits 10 (10 ^ e) = List.replicate e 0 ++ [1] := by
    have := Nat.digits_base_pow_mul (b := 10) (k := e) (m := 1) (by norm_num) (by norm_num)
    simpa using this
  rw [h]
  simp

theorem OMA.exists_bound (L : List ℕ) : ∃ B, ∀ x ∈ L, x < B := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (a + 1), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact lt_max_of_lt_right (Nat.lt_succ_self _)
    · exact lt_max_of_lt_left (hB x h)

theorem OMA.next_mem (L : List ℕ) : 0 < next L ∧ next L ∉ L ∧
    ((∃ k, k < L.length ∧ k + L.getD k 0 = L.length) → ¬ (lead (next L)).Prime) := by
  have hne : {m : ℕ | 0 < m ∧ m ∉ L ∧
      ((∃ k, k < L.length ∧ k + L.getD k 0 = L.length) → ¬ (lead m).Prime)}.Nonempty := by
    obtain ⟨B, hB⟩ := OMA.exists_bound L
    refine ⟨10 ^ B, by positivity, ?_, ?_⟩
    · intro h
      have h1 := hB _ h
      have h2 : B < 10 ^ B := Nat.lt_pow_self (by norm_num)
      omega
    · intro _
      rw [OMA.lead_pow]
      exact Nat.not_prime_one
  exact Nat.sInf_mem hne

theorem OMA.next_le (L : List ℕ) (m : ℕ) (h1 : 0 < m) (h2 : m ∉ L)
    (h3 : (∃ k, k < L.length ∧ k + L.getD k 0 = L.length) → ¬ (lead m).Prime) : next L ≤ m :=
  Nat.sInf_le ⟨h1, h2, h3⟩

theorem OMA.b_inj : Function.Injective (fun j => next (terms j)) := by
  intro i j hij
  simp only at hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hmem : next (terms i) ∈ terms j := (OMA.mem_terms j _).mpr ⟨i, h, rfl⟩
    rw [hij] at hmem
    exact (OMA.next_mem (terms j)).2.1 hmem
  · have hmem : next (terms j) ∈ terms i := (OMA.mem_terms i _).mpr ⟨j, h, rfl⟩
    rw [← hij] at hmem
    exact (OMA.next_mem (terms i)).2.1 hmem

theorem OMA.all_appear : ∀ m : ℕ, ∃ n0, ∀ m', 1 ≤ m' → m' ≤ m → m' ∈ terms n0 := by
  intro m
  induction m with
  | zero => exact ⟨0, fun m' h1 h2 => by omega⟩
  | succ m ih =>
    obtain ⟨n0, hn0⟩ := ih
    have hex : ∃ n1, m + 1 ∈ terms n1 := by
      by_contra hcon
      push_neg at hcon
      have hcons : ∀ n, n0 ≤ n → ∃ k, k < n ∧ k + next (terms k) = n := by
        intro n hn
        by_contra hnc
        have hle : next (terms n) ≤ m + 1 := by
          apply OMA.next_le _ _ (by omega) (hcon n)
          rintro ⟨k, hk, hk2⟩
          exfalso
          rw [OMA.len] at hk hk2
          rw [OMA.getD_terms n k hk] at hk2
          exact hnc ⟨k, hk, hk2⟩
        have hpos := (OMA.next_mem (terms n)).1
        have hnot := (OMA.next_mem (terms n)).2.1
        have hgt : m < next (terms n) := by
          by_contra hle2
          push_neg at hle2
          exact hnot (OMA.terms_mono hn (hn0 _ hpos hle2))
        have heq : next (terms n) = m + 1 := by omega
        apply hcon (n + 1)
        rw [OMA.mem_terms]
        exact ⟨n, by omega, heq.symm⟩
      exact OMA.no_cover _ OMA.b_inj n0 hcons
    obtain ⟨n1, hn1⟩ := hex
    refine ⟨max n0 n1, ?_⟩
    intro m' h1 h2
    by_cases h : m' ≤ m
    · exact OMA.terms_mono (le_max_left _ _) (hn0 m' h1 h)
    · have : m' = m + 1 := by omega
      subst this
      exact OMA.terms_mono (le_max_right _ _) hn1

theorem OMA.solution : type_of% @OMA.S_oeis_a333406.main := by
  have ha : ∀ n, 1 ≤ n → a n = next (terms (n - 1)) := by
    intro n hn
    unfold a
    exact OMA.getD_terms n (n - 1) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp only [Set.mem_setOf_eq] at hn ⊢
    rw [ha n hn]
    exact (OMA.next_mem _).1
  · intro x hx y hy hxy
    simp only [Set.mem_setOf_eq] at hx hy
    rw [ha x hx, ha y hy] at hxy
    have := OMA.b_inj hxy
    omega
  · intro m hm
    simp only [Set.mem_setOf_eq] at hm
    obtain ⟨n0, hn0⟩ := OMA.all_appear m
    have h := hn0 m hm le_rfl
    rw [OMA.mem_terms] at h
    obtain ⟨j, hj, hjm⟩ := h
    refine ⟨j + 1, by simp, ?_⟩
    rw [ha (j + 1) (by omega)]
    simpa using hjm.symm
