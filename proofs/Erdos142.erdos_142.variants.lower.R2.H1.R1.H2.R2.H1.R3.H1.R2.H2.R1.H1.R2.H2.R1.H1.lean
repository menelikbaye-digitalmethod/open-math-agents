import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R1.H1.R2.H2.R1
-- Credit: @C3lly91

open Finset
open scoped BigOperators

namespace OMA.GrokBlockLag

/-- Three-term progression starts with common difference `s`. -/
def tri (A : Finset ℕ) (s : ℕ) : Finset ℕ := A.filter fun x => x+s∈A ∧ x+2*s∈A

lemma joint_eq (A : Finset ℕ) (s d : ℕ) :
    A.filter (fun x => x+s∈A ∧ x+2*s∈A ∧ x+d∈A ∧ x+d+s∈A ∧ x+d+2*s∈A) =
      (tri A s).filter (fun x => x + d ∈ tri A s) := by
  ext x
  simp only [tri, mem_filter]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Positive lags: each ordered pair `x < y` is hit at most once. -/
lemma two_sum_le_sq (T D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) :
    2 * ∑ d ∈ D, (T.filter (fun x => x + d ∈ T)).card ≤ T.card ^ 2 := by
  classical
  set L := (T ×ˢ T).filter (fun p : ℕ × ℕ => p.1 < p.2) with hL
  set M := (T ×ˢ T).filter (fun p : ℕ × ℕ => p.2 < p.1) with hM
  have h1 : ∑ d ∈ D, (T.filter (fun x => x + d ∈ T)).card ≤ L.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun p => (p.2, p.2 + p.1)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_sigma, mem_filter] at hp
      simp only [Finset.mem_coe, hL, mem_filter, mem_product]
      have := hD _ hp.1
      exact ⟨⟨hp.2.1, hp.2.2⟩, by omega⟩
    · intro p _ p' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨a, b⟩ := p
      obtain ⟨a', b'⟩ := p'
      simp only at h
      have hb : b = b' := h.1
      subst hb
      have ha : a = a' := by omega
      subst ha
      rfl
  have h2 : L.card = M.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [hL, hM, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _ p' _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, by simp⟩
      simp only [hL, hM, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have h3 : L.card + M.card ≤ T.card ^ 2 := by
    rw [← Finset.card_union_of_disjoint]
    · calc (L ∪ M).card ≤ (T ×ˢ T).card := by
            apply Finset.card_le_card
            intro p hp
            rcases Finset.mem_union.1 hp with hp | hp
            · exact (mem_filter.1 hp).1
            · exact (mem_filter.1 hp).1
        _ = T.card ^ 2 := by rw [card_product, sq]
    · rw [Finset.disjoint_left]
      intro p hp hp'
      have := (mem_filter.1 hp).2
      have := (mem_filter.1 hp').2
      omega
  omega

/-- Legal lags: there are at least `(Q/q) * |G|` of them. -/
lemma lag_card (Q q : ℕ) (G : Finset ℕ) (hq : 0 < q) (hG : G ⊆ range q) :
    (Q / q) * G.card ≤ ((Icc 1 Q).filter (fun d => (d-1)%q ∈ G)).card := by
  classical
  rw [← Finset.card_range (Q / q), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => p.2 + q * p.1 + 1) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, mem_product, Finset.mem_range] at hp
    have hg : p.2 < q := Finset.mem_range.1 (hG hp.2)
    have hk : (p.1 + 1) * q ≤ Q := by
      calc (p.1 + 1) * q ≤ (Q / q) * q := Nat.mul_le_mul_right _ (by omega)
        _ ≤ Q := Nat.div_mul_le_self Q q
    simp only [Finset.mem_coe, mem_filter, mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have : (p.1 + 1) * q = q * p.1 + q := by ring
      omega
    · have : p.2 + q * p.1 + 1 - 1 = p.2 + q * p.1 := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
      exact hp.2
  · intro p hp p' hp' h
    simp only [Finset.mem_coe, mem_product, Finset.mem_range] at hp hp'
    have hg : p.2 < q := Finset.mem_range.1 (hG hp.2)
    have hg' : p'.2 < q := Finset.mem_range.1 (hG hp'.2)
    have h' : p.2 + q * p.1 = p'.2 + q * p'.1 := by simp only at h; omega
    have e2 : p.2 = p'.2 := by
      have := congrArg (· % q) h'
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt hg'] at this
      exact this
    have e1 : p.1 = p'.1 := by
      have := congrArg (· / q) h'
      simp only [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hg, Nat.div_eq_of_lt hg'] at this
      omega
    exact Prod.ext e1 e2

/-- Screened shifts: a legal lag sends a screened start to an unscreened one. -/
lemma screened_bound (T : Finset ℕ) (P q d : ℕ) (Rs : ℕ → Finset ℕ)
    (hP : 0 < P) (hdP : d ≤ P)
    (hlag : ∀ b, ∀ a ∈ Rs b, (a+d)%q ∉ Rs b ∧ (a+d)%q ∉ Rs (b+1)) :
    (T.filter (fun x => x + d ∈ T)).card ≤
      2 * (T.filter fun x => x%q ∉ Rs (x/P)).card := by
  classical
  set U := T.filter fun x => x%q ∉ Rs (x/P) with hU
  set W := T.filter (fun x => x + d ∈ T) with hW
  set V := W.filter (fun x => x%q ∈ Rs (x/P)) with hV
  have hsub : W ⊆ U ∪ V := by
    intro x hx
    by_cases h : x%q ∈ Rs (x/P)
    · exact Finset.mem_union_right _ (mem_filter.2 ⟨hx, h⟩)
    · exact Finset.mem_union_left _ (mem_filter.2 ⟨(mem_filter.1 hx).1, h⟩)
  have hVU : V.card ≤ U.card := by
    refine Finset.card_le_card_of_injOn (fun x => x + d) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, hV, hW, mem_filter] at hx
      obtain ⟨⟨_, hxd⟩, hscr⟩ := hx
      simp only [Finset.mem_coe, hU, mem_filter]
      refine ⟨hxd, ?_⟩
      have hmod : (x + d) % q = (x % q + d) % q := (Nat.mod_add_mod x q d).symm
      have hlo : x / P ≤ (x + d) / P := Nat.div_le_div_right (by omega)
      have hhi : (x + d) / P ≤ x / P + 1 := by
        calc (x + d) / P ≤ (x + P) / P := Nat.div_le_div_right (by omega)
          _ = x / P + 1 := Nat.add_div_right x hP
      have hl := hlag (x / P) (x % q) hscr
      rw [hmod]
      rcases (show (x + d) / P = x / P ∨ (x + d) / P = x / P + 1 by omega) with h | h
      · rw [h]; exact hl.1
      · rw [h]; exact hl.2
    · intro x _ y _ h
      simp only at h
      omega
  calc W.card ≤ (U ∪ V).card := Finset.card_le_card hsub
    _ ≤ U.card + V.card := Finset.card_union_le _ _
    _ ≤ 2 * U.card := by omega

theorem core : ∀ (A : Finset ℕ) (Q : ℕ) (Z : ℝ),
    (∃ (P q : ℕ) (G S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ),
    0 < q ∧ q ≤ Q ∧ Q ≤ P ∧ G⊆range q ∧ G.Nonempty ∧ 1 ≤ Z ∧
    (∀ s∈S, (1+(2*((tri A s).filter fun x => x%q∉R s (x/P)).card : ℕ) : ℝ) ≤ Z) ∧
    (∀ d ∈ (Icc 1 Q).filter (fun d => (d-1)%q∈G), ∀ s∈S, ∀ b, ∀ a∈R s b,
      (a+d)%q ∉ R s b ∧ (a+d)%q ∉ R s (b+1)) ∧
    (∑ s ∈ Icc 1 4 \ S, ((((tri A s).card)^2 : ℕ):ℝ)) ≤
      2 * (((Q/q)*G.card : ℕ):ℝ) * (Z-1)) →
    ∃ d : ℕ, 0 < d ∧ d ≤ Q ∧ ∀ s : ℕ, 0 < s → s ≤ 4 →
      1+(A.filter (fun x => x+s∈A ∧ x+2*s∈A ∧ x+d∈A ∧
        x+d+s∈A ∧ x+d+2*s∈A)).card ≤ Z := by
  classical
  intro A Q Z ⟨P, q, G, S, R, hq, hqQ, hQP, hG, hGne, hZ, hS, hlag, hsum⟩
  set D := (Icc 1 Q).filter (fun d => (d-1)%q ∈ G) with hDdef
  set N := (Q / q) * G.card with hN
  have hDpos : ∀ d ∈ D, 0 < d := fun d hd => by
    have := (mem_Icc.1 (mem_filter.1 hd).1).1; omega
  have hND : N ≤ D.card := lag_card Q q G hq hG
  have hNpos : 0 < N := Nat.mul_pos (Nat.div_pos hqQ hq) (Finset.card_pos.2 hGne)
  have hDne : D.Nonempty := Finset.card_pos.1 (by omega)
  set c : ℕ → ℕ → ℕ := fun s d => ((tri A s).filter (fun x => x + d ∈ tri A s)).card with hc
  set f : ℕ → ℝ := fun d => ∑ s ∈ Icc 1 4 \ S, (c s d : ℝ) with hf
  have hsumf : ∑ d ∈ D, f d ≤ ∑ d ∈ D, (Z - 1) := by
    have hpair : ∀ s, 2 * (∑ d ∈ D, (c s d : ℝ)) ≤ (((tri A s).card ^ 2 : ℕ) : ℝ) := by
      intro s
      have := two_sum_le_sq (tri A s) D hDpos
      exact_mod_cast this
    have e : ∑ d ∈ D, f d = ∑ s ∈ Icc 1 4 \ S, ∑ d ∈ D, (c s d : ℝ) := by
      simp only [hf]; exact Finset.sum_comm
    have h2 : 2 * ∑ d ∈ D, f d ≤ ∑ s ∈ Icc 1 4 \ S, ((((tri A s).card)^2 : ℕ):ℝ) := by
      rw [e, Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => hpair s
    have hNDr : ((N : ℕ) : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hND
    have hZ1 : (0 : ℝ) ≤ Z - 1 := by linarith
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (N : ℝ) * (Z - 1) ≤ (D.card : ℝ) * (Z - 1) := mul_le_mul_of_nonneg_right hNDr hZ1
    linarith
  obtain ⟨d, hdD, hfd⟩ := Finset.exists_le_of_sum_le hDne hsumf
  have hdI := mem_Icc.1 (mem_filter.1 hdD).1
  refine ⟨d, by omega, hdI.2, ?_⟩
  intro s hs0 hs4
  rw [joint_eq]
  change 1 + ((c s d : ℕ) : ℝ) ≤ Z
  by_cases hsS : s ∈ S
  · have hb := screened_bound (tri A s) P q d (R s) (by omega) (by omega) (hlag d hdD s hsS)
    have := hS s hsS
    have hb' : ((c s d : ℕ) : ℝ) ≤ ((2 * ((tri A s).filter fun x => x%q∉R s (x/P)).card : ℕ) : ℝ) := by
      exact_mod_cast hb
    push_cast at this hb'
    linarith
  · have hmem : s ∈ Icc 1 4 \ S := Finset.mem_sdiff.2 ⟨mem_Icc.2 ⟨by omega, hs4⟩, hsS⟩
    have : (c s d : ℝ) ≤ f d :=
      Finset.single_le_sum (f := fun s => (c s d : ℝ)) (fun _ _ => Nat.cast_nonneg _) hmem
    linarith

end OMA.GrokBlockLag

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1.H1 := by
  intro A Q Z
  exact OMA.GrokBlockLag.core A Q Z
