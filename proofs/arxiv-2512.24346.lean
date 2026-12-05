import OMAStatements.S_arxiv_2512_24346
import Mathlib

namespace OMA.S_arxiv_2512_24346

private def compSplitEquiv {m : ℕ} (hm : 1 ≤ m) :
    Composition m ≃ Σ k : Fin m, Composition (m - (k.1 + 1)) where
  toFun c :=
    match h : c.blocks with
    | [] => absurd (by rw [← c.blocks_sum, h]; rfl) (by omega : 0 ≠ m)
    | a :: t =>
      have ha_pos : 0 < a := c.blocks_pos (by rw [h]; exact List.mem_cons_self ..)
      have hsum : a + t.sum = m := by simpa [h] using c.blocks_sum
      ⟨⟨a - 1, by omega⟩,
        ⟨t, fun hi => c.blocks_pos (by rw [h]; exact List.mem_cons_of_mem a hi), by dsimp; omega⟩⟩
  invFun p :=
    ⟨(p.1.1 + 1) :: p.2.blocks,
      fun hi => by
        rcases List.mem_cons.mp hi with rfl | ht
        · omega
        · exact p.2.blocks_pos ht,
      by
        simp only [List.sum_cons, p.2.blocks_sum]
        have := p.1.2
        omega⟩
  left_inv c := by
    rcases c with ⟨bs, hpos, hsum⟩
    cases bs with
    | nil =>
      simp only [List.sum_nil] at hsum
      omega
    | cons a t =>
      have ha_pos : 0 < a := hpos (List.mem_cons_self ..)
      apply Composition.ext
      dsimp only
      congr 1
      omega
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨bs, hpos, hsum⟩⟩
    apply Sigma.ext
    · apply Fin.ext
      simp
    · exact HEq.rfl

private lemma length_le_of_comp {n : ℕ} (c : Composition n) : c.length ≤ n := by
  have h1 : ∀ l : List ℕ, (∀ i ∈ l, 1 ≤ i) → l.length ≤ l.sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro h
      have ha : 1 ≤ a := h a (List.mem_cons_self ..)
      have ht : t.length ≤ t.sum := ih fun i hi => h i (List.mem_cons_of_mem a hi)
      simp only [List.length_cons, List.sum_cons]
      omega
  have h2 := h1 c.blocks (fun i hi => c.blocks_pos hi)
  rw [c.blocks_sum] at h2
  exact h2

private lemma sum_comp_all (m : ℕ) :
    ∑ c : Composition m,
        (-1 : ℚ) ^ (m - c.length) / ((c.blocks.map Nat.factorial).prod : ℚ) =
      1 / (m.factorial : ℚ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · have huniq : ∀ c : Composition 0, c = ⟨[], fun hi => by simp at hi, rfl⟩ := by
        intro c
        apply Composition.ext
        cases h : c.blocks with
        | nil => rfl
        | cons a t =>
          have ha : 0 < a := c.blocks_pos (by rw [h]; exact List.mem_cons_self ..)
          have hsum := c.blocks_sum
          rw [h, List.sum_cons] at hsum
          omega
      have huniv : (Finset.univ : Finset (Composition 0)) =
          {⟨[], fun hi => by simp at hi, rfl⟩} := by
        ext c
        simp [huniq c]
      rw [huniv, Finset.sum_singleton]
      simp [Composition.length]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      rw [← Equiv.sum_comp (compSplitEquiv hm1).symm]
      rw [Fintype.sum_sigma]
      have hinner : ∀ k : Fin m,
          (∑ c' : Composition (m - (k.1 + 1)),
            (-1 : ℚ) ^ (m - ((compSplitEquiv hm1).symm ⟨k, c'⟩).length) /
              ((((compSplitEquiv hm1).symm ⟨k, c'⟩).blocks.map Nat.factorial).prod : ℚ)) =
          ((-1 : ℚ) ^ k.1 / ((k.1 + 1).factorial : ℚ)) *
            (1 / ((m - (k.1 + 1)).factorial : ℚ)) := by
        intro k
        have hlt : m - (k.1 + 1) < m := by omega
        rw [← ih (m - (k.1 + 1)) hlt, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ => ?_
        have hlen_c' : c'.length ≤ m - (k.1 + 1) := length_le_of_comp c'
        have hlen_eq : ((compSplitEquiv hm1).symm ⟨k, c'⟩).length = c'.length + 1 := by
          simp [compSplitEquiv, Composition.length]
        have hblocks_eq : ((compSplitEquiv hm1).symm ⟨k, c'⟩).blocks = (k.1 + 1) :: c'.blocks := rfl
        have hexp : m - (c'.length + 1) = k.1 + (m - (k.1 + 1) - c'.length) := by
          have := k.2
          omega
        rw [hlen_eq, hexp, pow_add, hblocks_eq, List.map_cons, List.prod_cons, Nat.cast_mul]
        ring
      simp_rw [hinner]
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        ((-1 : ℚ) ^ j / ((j + 1).factorial : ℚ)) * (1 / ((m - (j + 1)).factorial : ℚ)))]
      have hterm : ∀ j ∈ Finset.range m,
          ((-1 : ℚ) ^ j / ((j + 1).factorial : ℚ)) * (1 / ((m - (j + 1)).factorial : ℚ)) =
            (1 / (m.factorial : ℚ)) * ((-1 : ℚ) ^ j * (m.choose (j + 1) : ℚ)) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hch : (m.choose (j + 1) : ℚ) * ((j + 1).factorial : ℚ) * ((m - (j + 1)).factorial : ℚ) =
            (m.factorial : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j + 1 ≤ m)
        have hf1 : ((j + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have hf2 : ((m - (j + 1)).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have hfm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        field_simp [hf1, hf2, hfm]
        linear_combination -hch
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hbinom : ∑ j ∈ Finset.range m, (-1 : ℚ) ^ j * (m.choose (j + 1) : ℚ) = 1 := by
        have h0 : ((-1 : ℚ) + 1) ^ m = 0 := by
          rw [neg_add_cancel, zero_pow hm0]
        rw [add_pow, Finset.sum_range_succ'] at h0
        simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at h0
        have hneg : ∑ j ∈ Finset.range m, (-1 : ℚ) ^ (j + 1) * (m.choose (j + 1) : ℚ) =
            -(∑ j ∈ Finset.range m, (-1 : ℚ) ^ j * (m.choose (j + 1) : ℚ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ]
          ring
        linarith
      rw [hbinom, mul_one]

lemma solution_aux :
    ∀ m : ℕ, 1 ≤ m →
      ∑ c : Composition m,
          (-1 : ℚ) ^ (m - c.length) / ((c.blocks.map Nat.factorial).prod : ℚ) =
        1 / (m.factorial : ℚ) := fun m _ => sum_comp_all m

end OMA.S_arxiv_2512_24346

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24346.main := OMA.S_arxiv_2512_24346.solution_aux
