import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2

/-!
# Pigeonhole subchain purification and sharp `2 * r * (r + 2)` drop for nested branching chains

We reduce `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R2.H2` (uniformly bounding the length of
connected chains `l` of high branching marks `e = (q, r)` with `Relation.ReflTransGen edge e.2 f.1`
and `f.2 ^ 2 ≤ e.2`):

1. **Strict parent descent along chains**: for every step `e → f` in `l`, `f.1 ≤ e.2 < e.1`, so
   `l.map Prod.fst` is strictly decreasing (hence `Nodup`).
2. **Pigeonhole contiguous-subchain lemma** (`exists_clean_contiguous_subchain`, proved below):
   any chain `l` of length `> (M + 1) * B + M` containing at most `M` bad entries admits a
   contiguous subchain `l'` of length `> B` with zero bad entries.
3. **`H1` (Even-valuation + `{3, core}`-sieve exception bound & sharp fork-product bound)**:
   - The set of parents `q ∈ S` (`3 < q`) with even `(1 + q).factorization 2` or divisible in
     `1 + q` by `{3} ∪ (c.primeFactors \ {2})` has size bounded in terms of `c` alone.
   - Any odd prime fork `r < s` dividing `1 + q` (`q ∈ S`) satisfies `2 * r * (r + 2) ≤ 1 + q`.
4. **`H2` (Pure odd-valuation clean branching chains)**: bounds `l.length` when every parent `e.1`
   along `l` has `Odd ((1 + e.1).factorization 2)`, `e.1 % 3 = 1`, avoids `{3} ∪ (c.primeFactors \ {2})`
   in `1 + e.1`, and satisfies `2 * e.2 * (e.2 + 2) ≤ 1 + e.1`. Formal necessity `target → H2`
   is proved in `hypotheses_necessary`.
-/

-- uses note #244062
-- uses note #286469
-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R2.H2
-- Credit: @keiichisince1986-bot

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1

open scoped Classical BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2 (fibre_mem path_le)

/-- Boundedness of even-valuation / `{3, core}`-hitting shifts in `S`, together with the sharp
`2 * r * (r + 2) ≤ 1 + q` product lower bound at every binary odd-prime fork. -/
def H1 : Prop :=
  (∀ (a c : ℕ) (S : Finset ℕ), Odd c →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    (S.filter (fun q => 3 < q ∧
      ((1 + q).factorization 2 % 2 = 0 ∨
        ∃ w ∈ insert 3 (c.primeFactors.erase 2), w ∣ 1 + q))).card ≤
      2 * (c.factorization 3 + 1) + ∑ w ∈ c.primeFactors.erase 2, (c.factorization w + 1)) ∧
  (∀ q r s : ℕ, q.Prime → r.Prime → s.Prime → 3 ≤ q → 3 ≤ r → r < s →
    r ∣ 1 + q → s ∣ 1 + q → 2 * r * (r + 2) ≤ 1 + q)

/-- Uniformly bound connected chains of high branching marks whose parents all have odd `2`-adic
shift valuation, residue `1 (mod 3)`, avoid `{3} ∪ (c.primeFactors \ {2})` in `1 + q`, and satisfy
`2 * r * (r + 2) ≤ 1 + q`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let children := fun q => S.filter (fun r => r ∣ 1 + q)
      let smaller := fun q => (children q).filter (fun r => ∃ s ∈ children q, r < s)
      let marked := S.biUnion (fun q => (smaller q).image (Prod.mk q))
      let high := marked.filter (fun e => c < e.2)
      let edge := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1 + x
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ l : List (ℕ × ℕ),
        (∀ e ∈ l, e ∈ high ∧ Odd ((1 + e.1).factorization 2) ∧ e.1 % 3 = 1 ∧
          (∀ w ∈ insert 3 (c.primeFactors.erase 2), ¬ w ∣ 1 + e.1) ∧
          2 * e.2 * (e.2 + 2) ≤ 1 + e.1) →
        l.IsChain (fun e f => Relation.ReflTransGen edge e.2 f.1 ∧ f.2 ^ 2 ≤ e.2) →
        l.length ≤ B

theorem isChain_append_left {α : Type*} {R : α → α → Prop} :
    ∀ u v : List α, (u ++ v).IsChain R → u.IsChain R := by
  intro u
  induction u with
  | nil => intro _ _; exact .nil
  | cons x t ih =>
    intro v h
    cases t with
    | nil => exact .singleton x
    | cons y t' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h ⊢
      exact ⟨h.1, ih v h.2⟩

theorem isChain_append_right {α : Type*} {R : α → α → Prop} :
    ∀ u v : List α, (u ++ v).IsChain R → v.IsChain R := by
  intro u
  induction u with
  | nil => intro _ h; simpa using h
  | cons a t ih =>
    intro v h
    apply ih v
    rcases htv : t ++ v with _ | ⟨b, w⟩
    · exact .nil
    · rw [List.cons_append, htv, List.isChain_cons_cons] at h
      exact h.2

theorem split_first_bad {α : Type*} (P : α → Bool) :
    ∀ l : List α, (∃ x ∈ l, P x = true) →
      ∃ u x v, l = u ++ x :: v ∧ (∀ y ∈ u, P y = false) ∧ P x = true := by
  intro l
  induction l with
  | nil =>
    rintro ⟨_, hx, _⟩
    cases hx
  | cons a t ih =>
    intro hex
    cases ha : P a
    · have hex_t : ∃ x ∈ t, P x = true := by
        obtain ⟨x, hx, hpx⟩ := hex
        rcases List.mem_cons.mp hx with rfl | hxt
        · simp [ha] at hpx
        · exact ⟨x, hxt, hpx⟩
      obtain ⟨u, x, v, rfl, hu, hx⟩ := ih hex_t
      refine ⟨a :: u, x, v, rfl, ?_, hx⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hyu
      · exact ha
      · exact hu y hyu
    · exact ⟨[], a, t, rfl, (fun _ h => by cases h), ha⟩

/-- Pigeonhole subchain lemma: if `l` has at most `M` bad elements (`P x = true`) and
`l.length > (M + 1) * B + M`, then `l` contains a contiguous clean subchain of length `> B`. -/
theorem exists_clean_contiguous_subchain {α : Type*} {R : α → α → Prop} (P : α → Bool) :
    ∀ (M B : ℕ) (l : List α),
      l.IsChain R → (l.filter P).length ≤ M → (M + 1) * B + M < l.length →
      ∃ l' : List α, (∀ x ∈ l', x ∈ l ∧ P x = false) ∧ l'.IsChain R ∧ B < l'.length := by
  intro M
  induction M with
  | zero =>
    intro B l hch hbad hlen
    have hnil : l.filter P = [] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨l, ?_, hch, by omega⟩
    intro x hx
    have hnot : ¬ P x = true := List.filter_eq_nil_iff.mp hnil x hx
    exact ⟨hx, by cases hpx : P x <;> simp_all⟩
  | succ M ih =>
    intro B l hch hbad hlen
    by_cases hall : ∀ x ∈ l, P x = false
    · refine ⟨l, fun x hx => ⟨hx, hall x hx⟩, hch, ?_⟩
      have : B ≤ (M + 1 + 1) * B + (M + 1) := by nlinarith
      omega
    · push Not at hall
      obtain ⟨x₀, hx₀, hpx₀⟩ := hall
      have htrue : P x₀ = true := by cases h : P x₀ <;> simp_all
      obtain ⟨u, x, v, rfl, hu_clean, hx_bad⟩ := split_first_bad P l ⟨x₀, hx₀, htrue⟩
      by_cases hu_len : B < u.length
      · refine ⟨u, ?_, isChain_append_left u (x :: v) hch, hu_len⟩
        intro y hy
        exact ⟨List.mem_append_left _ hy, hu_clean y hy⟩
      · have hv_ch : v.IsChain R := by
          have hxv := isChain_append_right u (x :: v) hch
          cases v with
          | nil => exact .nil
          | cons y v' => exact (List.isChain_cons_cons.mp hxv).2
        have hu_filt : u.filter P = [] :=
          List.filter_eq_nil_iff.mpr fun y hy => by simp [hu_clean y hy]
        have hfilt_len : (v.filter P).length ≤ M := by
          rw [List.filter_append, hu_filt, List.nil_append, List.filter_cons_of_pos hx_bad,
            List.length_cons] at hbad
          omega
        have hv_len : (M + 1) * B + M < v.length := by
          rw [List.length_append, List.length_cons] at hlen
          have hexpand : (M + 1 + 1) * B + (M + 1) = (M + 1) * B + M + B + 1 := by ring
          omega
        obtain ⟨l', hl'_mem, hl'_ch, hl'_len⟩ := ih B v hv_ch hfilt_len hv_len
        refine ⟨l', ?_, hl'_ch, hl'_len⟩
        intro y hy
        obtain ⟨hyv, hyp⟩ := hl'_mem y hy
        exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ hyv), hyp⟩

theorem strictAnti_fst_nodup :
    ∀ l : List (ℕ × ℕ), l.IsChain (fun e f => f.1 < e.1) →
      (∀ e ∈ l, ∀ f ∈ l, f.1 < e.1 → f ≠ e) ∧ (l.map Prod.fst).Nodup := by
  intro l hch
  refine ⟨fun _ _ _ _ hlt heq => by rw [heq] at hlt; omega, ?_⟩
  have haux : ∀ m : List ℕ, m.IsChain (fun a b => b < a) →
      m.Nodup ∧ ∀ a b, m = a :: b → ∀ z ∈ b, z < a := by
    intro m
    induction m with
    | nil => exact fun _ => ⟨List.nodup_nil, fun _ _ h => by cases h⟩
    | cons x t ih =>
      intro hch_m
      cases t with
      | nil =>
        exact ⟨List.nodup_singleton x, fun a b h z hz => by cases h; cases hz⟩
      | cons y t' =>
        rw [List.isChain_cons_cons] at hch_m
        obtain ⟨hyx, ht_ch⟩ := hch_m
        obtain ⟨ht_nodup, ht_lt⟩ := ih ht_ch
        have hall_lt : ∀ z ∈ y :: t', z < x := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hzt'
          · exact hyx
          · exact (ht_lt y t' rfl z hzt').trans hyx
        have hx_not_mem : x ∉ y :: t' := fun hmem => (hall_lt x hmem).ne rfl
        exact ⟨List.nodup_cons.mpr ⟨hx_not_mem, ht_nodup⟩,
          fun a b heq z hz => by injection heq with ha hb; subst ha; subst hb; exact hall_lt z hz⟩
  have hmap_ch : (l.map Prod.fst).IsChain (fun a b => b < a) := by
    clear * - hch
    induction l with
    | nil => exact .nil
    | cons e t ih =>
      cases t with
      | nil => exact .singleton e.1
      | cons f t' =>
        simp only [List.map_cons, List.isChain_cons_cons] at hch ⊢
        exact ⟨hch.1, ih hch.2⟩
  exact (haux (l.map Prod.fst) hmap_ch).1

/-- `H2` is formally necessary from the target. -/
theorem hypotheses_necessary
    (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.H2) : H2 := by
  intro c hc hpow
  obtain ⟨B, hB⟩ := h c hc hpow
  refine ⟨B, ?_⟩
  intro a S b u children smaller marked high edge ha hS hsub hp hbal l hl_mem hl_ch
  exact hB a S ha hS hsub hp hbal l (fun e he => (hl_mem e he).1) hl_ch

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.H2 := by
  intro haux hclean c hc hpow
  obtain ⟨B, hB⟩ := hclean c hc hpow
  let M := 2 * (c.factorization 3 + 1) + ∑ w ∈ c.primeFactors.erase 2, (c.factorization w + 1)
  refine ⟨(M + 1) * B + M, ?_⟩
  intro a S b u children smaller marked high edge ha hS hsub hp hbal l hl_high hl_ch
  by_contra! hlong
  have hlo (t : ℕ) (ht : t ∈ S) : 3 ≤ t := (Finset.mem_Icc.mp (hsub ht)).1
  have hdata (e : ℕ × ℕ) (he : e ∈ high) :
      e.1 ∈ S ∧ e.2 ∈ S ∧ e.2 ∣ 1 + e.1 ∧ ∃ s ∈ S, s ∣ 1 + e.1 ∧ e.2 < s := by
    obtain ⟨hm, _⟩ := Finset.mem_filter.mp he
    obtain ⟨hq, hr⟩ := fibre_mem (F := smaller) hm
    obtain ⟨hc', s, hs, hlt⟩ := Finset.mem_filter.mp hr
    exact ⟨hq, (Finset.mem_filter.mp hc').1, (Finset.mem_filter.mp hc').2,
      s, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2, hlt⟩
  have he1_gt3 (e : ℕ × ℕ) (he : e ∈ high) : 3 < e.1 := by
    obtain ⟨hqS, hrS, hrd, _⟩ := hdata e he
    have hr3 := hlo e.2 hrS
    have hle := Nat.le_of_dvd (by omega : 0 < 1 + e.1) hrd
    have hqp := (hp e.1 hqS).1
    have hrp := (hp e.2 hrS).1
    obtain ⟨i, hi⟩ := hqp.odd_of_ne_two (by have := hlo e.1 hqS; omega)
    obtain ⟨j, hj⟩ := hrp.odd_of_ne_two (by omega)
    have hne : e.2 ≠ e.1 := by
      intro heq
      exact hqp.not_dvd_one ((Nat.dvd_add_iff_left dvd_rfl).mpr (heq ▸ hrd))
    omega
  have hfst_ch : l.IsChain (fun e f => f.1 < e.1) := by
    apply hl_ch.imp_of_mem_imp
    intro e f he _ hstep
    obtain ⟨hqS, hrS, hrd, _⟩ := hdata e (hl_high e he)
    have hf_le : f.1 ≤ e.2 := path_le (fun t ht => by have := hlo t ht; omega)
      (fun t ht => (hp t ht).1) hstep.1
    have hle := Nat.le_of_dvd (by omega : 0 < 1 + e.1) hrd
    have hqp := (hp e.1 hqS).1
    obtain ⟨i, hi⟩ := hqp.odd_of_ne_two (by have := hlo e.1 hqS; omega)
    obtain ⟨j, hj⟩ := (hp e.2 hrS).1.odd_of_ne_two (by have := hlo e.2 hrS; omega)
    have hne : e.2 ≠ e.1 := fun heq =>
      hqp.not_dvd_one ((Nat.dvd_add_iff_left dvd_rfl).mpr (heq ▸ hrd))
    omega
  have hmap_nodup : (l.map Prod.fst).Nodup := (strictAnti_fst_nodup l hfst_ch).2
  let BadQ := S.filter (fun q => 3 < q ∧
    ((1 + q).factorization 2 % 2 = 0 ∨
      ∃ w ∈ insert 3 (c.primeFactors.erase 2), w ∣ 1 + q))
  have hBadQ_le : BadQ.card ≤ M := haux.1 a c S hc hp hbal
  let P (e : ℕ × ℕ) : Bool := decide (e.1 ∈ BadQ)
  have hfilt_le : (l.filter P).length ≤ M := by
    have hmap_eq : (l.filter P).map Prod.fst = (l.map Prod.fst).filter (fun q => decide (q ∈ BadQ)) := by
      clear * -
      induction l with
      | nil => rfl
      | cons e t ih =>
        dsimp [P] at ih ⊢
        by_cases h : e.1 ∈ BadQ <;> simp [h, ih]
    have hnd : ((l.map Prod.fst).filter (fun q => decide (q ∈ BadQ))).Nodup :=
      hmap_nodup.filter _
    have hsub_bad : ((l.map Prod.fst).filter (fun q => decide (q ∈ BadQ))).toFinset ⊆ BadQ := by
      intro q hq
      have hmem := List.mem_toFinset.mp hq
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    have hcard_eq : ((l.map Prod.fst).filter (fun q => decide (q ∈ BadQ))).toFinset.card =
        ((l.map Prod.fst).filter (fun q => decide (q ∈ BadQ))).length :=
      List.toFinset_card_of_nodup hnd
    have hlen_eq : (l.filter P).length = ((l.filter P).map Prod.fst).length :=
      (List.length_map _).symm
    rw [hlen_eq, hmap_eq, ← hcard_eq]
    exact (Finset.card_le_card hsub_bad).trans hBadQ_le
  obtain ⟨l', hl'_mem, hl'_ch, hl'_len⟩ :=
    exists_clean_contiguous_subchain P M B l hl_ch hfilt_le hlong
  have hl'_props : ∀ e ∈ l', e ∈ high ∧ Odd ((1 + e.1).factorization 2) ∧ e.1 % 3 = 1 ∧
      (∀ w ∈ insert 3 (c.primeFactors.erase 2), ¬ w ∣ 1 + e.1) ∧
      2 * e.2 * (e.2 + 2) ≤ 1 + e.1 := by
    intro e he
    obtain ⟨hel, hpe⟩ := hl'_mem e he
    have he_high : e ∈ high := hl_high e hel
    obtain ⟨hqS, hrS, hrd, s, hsS, hsd, hr_lt_s⟩ := hdata e he_high
    have hq3 : 3 < e.1 := he1_gt3 e he_high
    have hnot_bad : e.1 ∉ BadQ := by
      intro hmem
      have : P e = true := decide_eq_true hmem
      rw [hpe] at this
      cases this
    have hclean_q : ¬ ((1 + e.1).factorization 2 % 2 = 0 ∨
        ∃ w ∈ insert 3 (c.primeFactors.erase 2), w ∣ 1 + e.1) :=
      fun hor => hnot_bad (Finset.mem_filter.mpr ⟨hqS, hq3, hor⟩)
    push Not at hclean_q
    obtain ⟨hnot_ev, hsieve⟩ := hclean_q
    have hodd_v : Odd ((1 + e.1).factorization 2) := Nat.odd_iff.mpr (by omega)
    have hnot3q : ¬ 3 ∣ e.1 := fun hd => by
      have := ((hp e.1 hqS).1.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd
      omega
    have hnot3shift : ¬ 3 ∣ 1 + e.1 := hsieve 3 (Finset.mem_insert_self _ _)
    have hq_mod3 : e.1 % 3 = 1 := by omega
    have hdrop := haux.2 e.1 e.2 s (hp e.1 hqS).1 (hp e.2 hrS).1 (hp s hsS).1
      (hlo e.1 hqS) (hlo e.2 hrS) hr_lt_s hrd hsd
    exact ⟨he_high, hodd_v, hq_mod3, hsieve, hdrop⟩
  have hle_B := hB a S ha hS hsub hp hbal l' hl'_props hl'_ch
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1
