import OMAReductions.R_mo_515645_R1
import Mathlib

/-!
Reduction mo-515645.R1.H2.R1 of step mo-515645.R1.H2 (the capped proportional electrical
correction from rank k+1 down to rank k on ordered-partition shapes).

H1 and H2 are the remaining hard cases. main proves every rank pair with 8n ≤ 11k + 2,
where the proportional baseline itself is feasible (mu = 1, zero potential):
lemma H2_high_ranks.

* H1: the remaining pairs 11k + 2 < 8n with n ≤ 34. A finite check: finitely many pairs,
  each one a finite rational linear system.
* H2: the remaining pairs 11k + 2 < 8n with n ≥ 35.

Tested ranges (same as the original step): exact rational interval certificates of positivity
for all 561 adjacent rank pairs through n = 34.

Context: Rossi, arXiv 2611.34537, Theorem 1.1 and Conjecture 1.2; the window around the mode
is the open part.

The lemmas come from research legs by the same owner (branch oma/mo-515645.R1-research,
ShapeCuts, EasyUp, CompositionBounds and EasyDown), with their helper definitions written out
in full, since a reduction file may declare nothing but its hypotheses.
-/

-- Reduction mo-515645.R1.H2.R1 of step mo-515645.R1.H2
-- main proves the high ranks 8n ≤ 11k + 2; H1 (n ≤ 34) and H2 (n ≥ 35) are the remaining ranks.


open Finset

namespace OMA.R_mo_515645_R1_H2_R1

open OMA.R_mo_515645_R1

lemma adjacent_rank_surjection_fibers {k : ℕ} (g : Fin (k + 1) → Fin k)
    (hg : Function.Surjective g) :
    ∃ a : Fin k, ((univ.filter fun i => g i = a).card = 2) ∧
      ∀ b, b ≠ a → (univ.filter fun i => g i = b).card = 1 := by
  classical
  let c (a : Fin k) := (univ.filter fun i => g i = a).card
  let e (a : Fin k) := c a - 1
  have hp (a : Fin k) : 1 ≤ c a := by
    obtain ⟨i, hi⟩ := hg a
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hsum : ∑ a, c a = k + 1 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (univ : Finset (Fin (k + 1)))) (f := g) (t := (univ : Finset (Fin k)))
      fun i _ => mem_univ (g i)
    simpa only [Finset.card_univ, Fintype.card_fin] using h.symm
  have htotal : (∑ a, e a) + k = k + 1 := by
    calc
      _ = (∑ a : Fin k, e a) + ∑ _a : Fin k, 1 := by simp
      _ = ∑ a : Fin k, (e a + 1) := (sum_add_distrib).symm
      _ = ∑ a : Fin k, c a := sum_congr rfl fun a _ => by
        have hpa := hp a
        dsimp only [e]
        omega
      _ = k + 1 := hsum
  have he : ∑ a, e a = 1 := by omega
  obtain ⟨a, ha⟩ : ∃ a, 0 < e a := by
    by_contra hn
    have hz (a : Fin k) : e a = 0 := by
      by_contra h
      exact hn ⟨a, by omega⟩
    simp [hz] at he
  have he₁ : e a = 1 := by
    have hl : e a ≤ ∑ a, e a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
    omega
  have hrest : (∑ b ∈ univ.erase a, e b) = 0 := by
    have h := Finset.sum_erase_add univ e (mem_univ a)
    omega
  refine ⟨a, ?_, ?_⟩
  · change c a = 2
    dsimp only [e] at he₁
    omega
  · intro b hba
    change c b = 1
    have hb : e b ≤ ∑ j ∈ univ.erase a, e j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hba, mem_univ _⟩)
    have hc := hp b
    rw [hrest] at hb
    dsimp only [e] at hb
    omega

lemma adjacent_rank_monotone_surjection_fibers {k : ℕ} (g : Fin (k + 1) → Fin k)
    (hmon : Monotone g) (hg : Function.Surjective g) :
    ∃ (a : Fin k) (i j : Fin (k + 1)),
      i.val + 1 = j.val ∧
      (univ.filter fun x => g x = a) = {i, j} ∧
      ∀ b, b ≠ a → (univ.filter fun i => g i = b).card = 1 := by
  classical
  obtain ⟨a, ha, hb⟩ := adjacent_rank_surjection_fibers g hg
  obtain ⟨i₀, j₀, hn, he⟩ := Finset.card_eq_two.mp ha
  let i := min i₀ j₀
  let j := max i₀ j₀
  have hij : i < j := by
    rcases lt_or_gt_of_ne hn with h | h
    · simpa [i, j, min_eq_left h.le, max_eq_right h.le] using h
    · simpa [i, j, min_eq_right h.le, max_eq_left h.le] using h
  have hpair : (univ.filter fun x => g x = a) = {i, j} := by
    rcases le_total i₀ j₀ with h | h
    · simpa [i, j, min_eq_left h, max_eq_right h] using he
    · simpa [i, j, min_eq_right h, max_eq_left h, Finset.pair_comm] using he
  have hi : i ∈ (univ.filter fun x => g x = a) := by rw [hpair]; simp
  have hj : j ∈ (univ.filter fun x => g x = a) := by rw [hpair]; simp
  have hgi : g i = a := (mem_filter.mp hi).2
  have hgj : g j = a := (mem_filter.mp hj).2
  refine ⟨a, i, j, ?_, hpair, hb⟩
  by_contra hgap
  have hlt : i.val < j.val := hij
  let m : Fin (k + 1) := ⟨i.val + 1, by omega⟩
  have him : i < m := by change i.val < i.val + 1; omega
  have hmj : m < j := by change i.val + 1 < j.val; omega
  have hgm : g m = a := le_antisymm (hgj ▸ hmon hmj.le) (hgi ▸ hmon him.le)
  have hm : m ∈ (univ.filter fun x => g x = a) := mem_filter.mpr ⟨mem_univ _, hgm⟩
  rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hm
  exact hm.elim (ne_of_gt him) (ne_of_lt hmj)

lemma monotone_eq_of_fiber_count_eq {D K : Type*} [Fintype D] [LinearOrder D]
    [LinearOrder K] {f h : D → K} (hf : Monotone f) (hh : Monotone h)
    (hc : ∀ j, (univ.filter fun i => f i = j).card = (univ.filter fun i => h i = j).card) :
    f = h := by
  classical
  have not_strict (f h : D → K) (hf : Monotone f) (hh : Monotone h)
      (hc : ∀ j, (univ.filter fun i => f i = j).card = (univ.filter fun i => h i = j).card)
      (i : D) : ¬ f i < h i := by
    intro hlt
    let T (j : K) : Bool := decide (j ≤ f i)
    let F := univ.filter fun x => T (f x) = true
    let H := univ.filter fun x => T (h x) = true
    have hcard : F.card = H.card := fiber_count_merge_congr T hc true
    have hsub : H ⊆ F := by
      intro x hx
      have hxh : h x ≤ f i := of_decide_eq_true (mem_filter.mp hx).2
      have hxi : x ≤ i := by
        by_contra hn
        exact (not_le_of_gt hlt) ((hh (le_of_lt (lt_of_not_ge hn))).trans hxh)
      exact mem_filter.mpr ⟨mem_univ _, decide_eq_true (hf hxi)⟩
    have he : H = F := Finset.eq_of_subset_of_card_le hsub hcard.le
    have hi : i ∈ F := mem_filter.mpr ⟨mem_univ _, decide_eq_true le_rfl⟩
    have hinH : i ∈ H := he.symm ▸ hi
    have hhi : h i ≤ f i := of_decide_eq_true (mem_filter.mp hinH).2
    exact (not_le_of_gt hlt) hhi
  funext i
  exact le_antisymm (le_of_not_gt (not_strict h f hh hf (fun j => (hc j).symm) i))
    (le_of_not_gt (not_strict f h hf hh hc i))

lemma monotone_succ_rank_merge_unique {k : ℕ}
    {g h : Fin (k + 1) → Fin k} (hg : Monotone g) (hh : Monotone h) (a : Fin k)
    (hga : (univ.filter fun i => g i = a).card = 2)
    (hha : (univ.filter fun i => h i = a).card = 2)
    (hgb : ∀ b, b ≠ a → (univ.filter fun i => g i = b).card = 1)
    (hhb : ∀ b, b ≠ a → (univ.filter fun i => h i = b).card = 1) : g = h := by
  apply monotone_eq_of_fiber_count_eq hg hh
  intro b
  by_cases hba : b = a
  · subst b
    exact hga.trans hha.symm
  · exact (hgb b hba).trans (hhb b hba).symm

end OMA.R_mo_515645_R1_H2_R1

namespace OMA.R_mo_515645_R1_H2_R1

variable {n k : ℕ}

open Finset
open OMA.R_mo_515645_R1

open scoped Classical in
lemma proportional_baseline_capacity {S T : Type*} [Fintype S] [Fintype T]
    (w : S → ℚ) (v : T → ℚ) (edge : S → T → Prop) (k : ℕ)
    (hv : ∀ t, 0 ≤ v t)
    (he : ∀ s t, edge s t → 0 < w s)
    (hd : ∀ t, (univ.filter fun s => edge s t).card ≤ k)
    (hw : ∀ s, 0 < w s →
      (k : ℚ) * w s ≤ ∑ t, if edge s t then v t else 0) :
    let b (s : S) (t : T) :=
      if edge s t then w s * v t / (∑ u, if edge s u then v u else 0) else 0
    ∀ t, ∑ s, b s t ≤ v t := by
  intro b t
  by_cases hk : 0 < k
  · have hk' : (0 : ℚ) < k := by exact_mod_cast hk
    let denom (s : S) := ∑ t, if edge s t then v t else 0
    have hbound (s : S) (hs : edge s t) : w s * v t / denom s ≤ v t / (k : ℚ) := by
      have hw' := hw s (he s t hs)
      have hp : 0 < denom s := (mul_pos hk' (he s t hs)).trans_le hw'
      apply (div_le_iff₀ hp).mpr
      have hi : 0 ≤ v t / (k : ℚ) := div_nonneg (hv t) hk'.le
      calc
        w s * v t = ((k : ℚ) * w s) * (v t / (k : ℚ)) := by
          field_simp [hk'.ne']
        _ ≤ denom s * (v t / (k : ℚ)) := mul_le_mul_of_nonneg_right hw' hi
        _ = _ := mul_comm _ _
    change (∑ s, if edge s t then w s * v t / denom s else 0) ≤ v t
    rw [← sum_filter]
    calc
      _ ≤ ∑ s ∈ univ.filter (fun s => edge s t), v t / (k : ℚ) :=
        sum_le_sum fun s hs => hbound s (mem_filter.mp hs).2
      _ ≤ (k : ℚ) * (v t / (k : ℚ)) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd t) (div_nonneg (hv t) hk'.le)
      _ = v t := by field_simp [hk'.ne']
  · have hk0 : k = 0 := by omega
    have hn (s : S) : ¬edge s t := by
      intro hs
      have hp : 0 < (univ.filter fun s => edge s t).card :=
        card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
      have hdt := hd t
      omega
    simpa only [b, hn, if_false, sum_const_zero] using hv t

open scoped Classical in
lemma zero_potential_of_baseline {S T : Type*} [Fintype S] [Fintype T]
    (w : S → ℚ) (v : T → ℚ) (edge : S → T → Prop)
    (hb : ∀ t, (∑ s, if edge s t then w s * v t /
      (∑ u, if edge s u then v u else 0) else 0) ≤ v t) :
    let c s t := if edge s t then w s * v t / (∑ u, if edge s u then v u else 0) else 0
    let L t := ∑ s, c s t
    let m (q : T → ℚ) s := (∑ t, c s t * q t) / w s
    ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, edge s t → q t ≤ 1 + m q s) ∧
      ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t) := by
  intro c L m
  refine ⟨1, le_rfl, fun _ => 0, fun _ _ _ => ?_, fun t => ?_⟩
  · simp [m]
  · have hL : L t ≤ v t := hb t
    simp only [m, mul_zero, sum_const_zero, zero_div, add_zero, sub_zero, mul_one, one_mul,
      min_eq_right hL]
    rfl

lemma weighted_prefix_sum_eq {D K : Type*} [Fintype D] [Fintype K]
    [LinearOrder K] (g : D → K) (w : D → ℕ) (j : K) :
    (∑ i ∈ univ.filter (fun i => g i ≤ j), w i) =
      ∑ b ∈ univ.filter (fun b => b ≤ j), ∑ i ∈ univ.filter (fun i => g i = b), w i := by
  classical
  have hmap (i : D) (hi : i ∈ univ.filter (fun i => g i ≤ j)) :
      g i ∈ univ.filter (fun b => b ≤ j) := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  rw [← sum_fiberwise_of_maps_to hmap w]
  apply sum_congr rfl
  intro b hb
  have hb' := (mem_filter.mp hb).2
  have heq : ((univ.filter fun i => g i ≤ j).filter fun i => g i = b) =
      univ.filter fun i => g i = b := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun hi => ⟨hi ▸ hb', hi⟩⟩
  rw [heq]

lemma monotone_eq_of_weighted_fiber_sums {D K : Type*}
    [Fintype D] [Fintype K] [LinearOrder D] [LinearOrder K]
    (w : D → ℕ) (hw : ∀ i, 0 < w i) {g h : D → K}
    (hg : Monotone g) (hh : Monotone h)
    (hc : ∀ j, (∑ i ∈ univ.filter (fun i => g i = j), w i) =
      ∑ i ∈ univ.filter (fun i => h i = j), w i) : g = h := by
  classical
  have less_than_impossible (g h : D → K) (hg : Monotone g) (hh : Monotone h)
      (hc : ∀ j, (∑ i ∈ univ.filter (fun i => g i = j), w i) =
        ∑ i ∈ univ.filter (fun i => h i = j), w i) (x : D) : ¬ g x < h x := by
    intro hlt
    let U := univ.filter fun i => g i ≤ g x
    let V := univ.filter fun i => h i ≤ g x
    have hUV : (∑ i ∈ U, w i) = ∑ i ∈ V, w i := by
      dsimp only [U, V]
      rw [weighted_prefix_sum_eq g, weighted_prefix_sum_eq h]
      exact sum_congr rfl fun j _ => hc j
    have hsub : V ⊆ U := by
      intro i hi
      have hih : h i ≤ g x := (mem_filter.mp hi).2
      have hix : i ≤ x := by
        by_contra hn
        exact (not_le_of_gt hlt) ((hh (lt_of_not_ge hn).le).trans hih)
      exact mem_filter.mpr ⟨mem_univ _, hg hix⟩
    have hx : x ∈ U \ V :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, le_rfl⟩, fun hx => (not_le_of_gt hlt) (mem_filter.mp hx).2⟩
    have hpos : 0 < ∑ i ∈ U \ V, w i :=
      (hw x).trans_le (single_le_sum (fun _ _ => Nat.zero_le _) hx)
    have ht := sum_sdiff (f := w) hsub
    omega
  funext x
  exact le_antisymm (le_of_not_gt (less_than_impossible h g hh hg (fun j => (hc j).symm) x))
    (le_of_not_gt (less_than_impossible g h hg hh hc x))

open scoped Classical in
lemma incoming_shape_degree_le (t : (Fin (k + 1) → Fin (n + 1))) :
    (univ.filter fun s : (Fin k → Fin (n + 1)) => (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)).card ≤ k := by
  let P := (univ.filter fun s : (Fin k → Fin (n + 1)) => (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val))
  have hjoin (s : P) : (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s.1).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s.1) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val) := (mem_filter.mp s.2).2
  have hg' (s : P) := (hjoin s).2.2
  choose g hmon hsurj hins using hg'
  have hcount (s : P) := adjacent_rank_surjection_fibers (g s) (hsurj s)
  choose a hdouble hsingle using hcount
  have hinj : Function.Injective a := by
    intro s u hsu
    have huDouble : (univ.filter fun i => g u i = a s).card = 2 := hsu ▸ hdouble u
    have huSingle (b : Fin k) (hb : b ≠ a s) :
        (univ.filter fun i => g u i = b).card = 1 := hsingle u b (hsu ▸ hb)
    have heq := monotone_succ_rank_merge_unique (hmon s) (hmon u) (a s)
      (hdouble s) huDouble (hsingle s) huSingle
    apply Subtype.ext
    funext j
    apply Fin.ext
    exact (hins s j).trans (heq ▸ (hins u j).symm)
  have hCard := Fintype.card_le_of_injective a hinj
  simpa only [P, Fintype.card_coe, Fintype.card_fin] using hCard

lemma als_nonempty {k : ℕ} (a : Fin k) : Nonempty ({C : (Fin (k + 1) → Fin k) × (Fin k → Fin (k + 1)) × Fin (k + 1) // Monotone C.1 ∧ (∀ j, C.1 (C.2.1 j) = j) ∧ C.1 C.2.2 = a ∧ (∀ i, i ≠ C.2.2 → C.2.1 (C.1 i) = i) ∧ ∀ j, C.2.1 j ≠ C.2.2}) := by
  obtain ⟨g, s, e, hm, hgs, he, hg, hs⟩ := duplicate_label_exists a
  exact ⟨⟨(g, s, e), hm, hgs, he, hg, hs⟩⟩

lemma adjacent_split_same_label {a b : Fin k}
    (P : {C : (Fin (k + 1) → Fin k) × (Fin k → Fin (k + 1)) × Fin (k + 1) // Monotone C.1 ∧ (∀ j, C.1 (C.2.1 j) = j) ∧ C.1 C.2.2 = a ∧ (∀ i, i ≠ C.2.2 → C.2.1 (C.1 i) = i) ∧ ∀ j, C.2.1 j ≠ C.2.2}) (Q : {C : (Fin (k + 1) → Fin k) × (Fin k → Fin (k + 1)) × Fin (k + 1) // Monotone C.1 ∧ (∀ j, C.1 (C.2.1 j) = j) ∧ C.1 C.2.2 = b ∧ (∀ i, i ≠ C.2.2 → C.2.1 (C.1 i) = i) ∧ ∀ j, C.2.1 j ≠ C.2.2}) (h : P.1.1 = Q.1.1) : a = b := by
  by_contra hab
  have hs : Q.1.1 (P.1.2.1 a) = a := by rw [← h]; exact P.2.2.1 a
  have he : Q.1.1 P.1.2.2 = a := by rw [← h]; exact P.2.2.2.1
  have hsne : P.1.2.1 a ≠ Q.1.2.2 := by
    intro h'
    rw [h', Q.2.2.2.1] at hs
    exact hab hs.symm
  have hene : P.1.2.2 ≠ Q.1.2.2 := by
    intro h'
    rw [h', Q.2.2.2.1] at he
    exact hab he.symm
  have hps := Q.2.2.2.2.1 (P.1.2.1 a) hsne
  have hpe := Q.2.2.2.2.1 P.1.2.2 hene
  rw [hs] at hps
  rw [he] at hpe
  exact P.2.2.2.2.2 a (hps.symm.trans hpe)

lemma merge_splitOffWordFn (f : Fin n → Fin k) (p : Fin n) (b : Bool)
    (C : {C : (Fin (k + 1) → Fin k) × (Fin k → Fin (k + 1)) × Fin (k + 1) // Monotone C.1 ∧ (∀ j, C.1 (C.2.1 j) = j) ∧ C.1 C.2.2 = (f p) ∧ (∀ i, i ≠ C.2.2 → C.2.1 (C.1 i) = i) ∧ ∀ j, C.2.1 j ≠ C.2.2}) :
    C.1.1 ∘ (fun ii => if f ii = f p then (if ii = p then (if b then (C).1.2.1 (f p) else (C).1.2.2) else (if b then (C).1.2.2 else (C).1.2.1 (f p))) else (C).1.2.1 (f ii)) = f := by
  funext i
  by_cases hii : i = p
  · subst i
    cases b <;> simp [C.2.2.2.1, C.2.2.1]
  · by_cases hfi : f i = f p
    · cases b <;> simp [hii, hfi, C.2.2.2.1, C.2.2.1]
    · simp [hfi, C.2.2.1]

lemma surjective_splitOffWordFn (f : Fin n → Fin k) (r : Fin k → Fin n)
    (hr : ∀ j, f (r j) = j) (p : Fin n) (hp : p ≠ r (f p)) (b : Bool)
    (C : {C : (Fin (k + 1) → Fin k) × (Fin k → Fin (k + 1)) × Fin (k + 1) // Monotone C.1 ∧ (∀ j, C.1 (C.2.1 j) = j) ∧ C.1 C.2.2 = (f p) ∧ (∀ i, i ≠ C.2.2 → C.2.1 (C.1 i) = i) ∧ ∀ j, C.2.1 j ≠ C.2.2}) :
    Function.Surjective ((fun ii => if f ii = f p then (if ii = p then (if b then (C).1.2.1 (f p) else (C).1.2.2) else (if b then (C).1.2.2 else (C).1.2.1 (f p))) else (C).1.2.1 (f ii))) := by
  intro j
  by_cases hj : j = C.1.2.2
  · subst j
    cases b
    · exact ⟨p, by simp []⟩
    · exact ⟨r (f p), by simp [hr, hp.symm]⟩
  · have heq := C.2.2.2.2.1 j hj
    by_cases hg : C.1.1 j = f p
    · rw [hg] at heq
      cases b
      · exact ⟨r (f p), by simp [hr, hp.symm, heq]⟩
      · exact ⟨p, by simp [heq]⟩
    · refine ⟨r (C.1.1 j), ?_⟩
      simp [hr, hg, heq]

lemma splitOffWord_injective (f : {f : Fin n → Fin k // Function.Surjective f}) (r : Fin k → Fin n)
    (hr : ∀ j, f.1 (r j) = j) :
    Function.Injective (fun (p : {i : Fin n // i ≠ r (f.1 i)} × Bool) =>
      (⟨(fun ii => if (f).1 ii = (f).1 (p.1).1 then (if ii = (p.1).1 then (if p.2 then ((Classical.choice (als_nonempty ((f).1 (p.1).1)))).1.2.1 ((f).1 (p.1).1) else ((Classical.choice (als_nonempty ((f).1 (p.1).1)))).1.2.2) else (if p.2 then ((Classical.choice (als_nonempty ((f).1 (p.1).1)))).1.2.2 else ((Classical.choice (als_nonempty ((f).1 (p.1).1)))).1.2.1 ((f).1 (p.1).1))) else ((Classical.choice (als_nonempty ((f).1 (p.1).1)))).1.2.1 ((f).1 ii)), surjective_splitOffWordFn (f).1 r hr (p.1).1 (p.1).2 p.2 (Classical.choice (als_nonempty ((f).1 (p.1).1)))⟩ : {f : Fin n → Fin (_ + 1) // Function.Surjective f})) := by
  rintro ⟨⟨p, hp⟩, bp⟩ ⟨⟨q, hq⟩, bq⟩ he
  let P := (Classical.choice (als_nonempty (f.1 p)))
  let Q := (Classical.choice (als_nonempty (f.1 q)))
  have hfun : (fun ii => if f.1 ii = f.1 p then (if ii = p then (if bp then (P).1.2.1 (f.1 p) else (P).1.2.2) else (if bp then (P).1.2.2 else (P).1.2.1 (f.1 p))) else (P).1.2.1 (f.1 ii)) = (fun ii => if f.1 ii = f.1 q then (if ii = q then (if bq then (Q).1.2.1 (f.1 q) else (Q).1.2.2) else (if bq then (Q).1.2.2 else (Q).1.2.1 (f.1 q))) else (Q).1.2.1 (f.1 ii)) :=
    congrArg Subtype.val he
  have hmerge : P.1.1 = Q.1.1 := by
    funext j
    obtain ⟨i, hi⟩ := surjective_splitOffWordFn f.1 r hr p hp bp P j
    rw [← hi]
    have hP := congrFun (merge_splitOffWordFn f.1 p bp P) i
    have hQ := congrFun (merge_splitOffWordFn f.1 q bq Q) i
    change P.1.1 ((fun ii => if f.1 ii = f.1 p then (if ii = p then (if bp then (P).1.2.1 (f.1 p) else (P).1.2.2) else (if bp then (P).1.2.2 else (P).1.2.1 (f.1 p))) else (P).1.2.1 (f.1 ii)) i) = f.1 i at hP
    change Q.1.1 ((fun ii => if f.1 ii = f.1 q then (if ii = q then (if bq then (Q).1.2.1 (f.1 q) else (Q).1.2.2) else (if bq then (Q).1.2.2 else (Q).1.2.1 (f.1 q))) else (Q).1.2.1 (f.1 ii)) i) = f.1 i at hQ
    rw [hfun] at hP ⊢
    exact hP.trans hQ.symm
  have hlabel : f.1 p = f.1 q := adjacent_split_same_label P Q hmerge
  have hslot : ((Classical.choice (als_nonempty (f.1 q)))).1.2.1 = ((Classical.choice (als_nonempty (f.1 p)))).1.2.1 :=
    congrArg (fun a => ((Classical.choice (als_nonempty a))).1.2.1) hlabel.symm
  have hextra : ((Classical.choice (als_nonempty (f.1 q)))).1.2.2 = ((Classical.choice (als_nonempty (f.1 p)))).1.2.2 :=
    congrArg (fun a => ((Classical.choice (als_nonempty a))).1.2.2) hlabel.symm
  have hb : bp = bq := by
    have hrp := congrFun hfun (r (f.1 p))
    have hrq : r (f.1 p) ≠ q := by rw [hlabel]; exact hq.symm
    dsimp only [P, Q] at hrp
    simp [hr, ← hlabel, hslot, hextra, hp.symm, hrq] at hrp
    cases bp <;> cases bq
    · rfl
    · exact False.elim (((Classical.choice (als_nonempty (f.1 p)))).2.2.2.2.2 _ (by simpa using hrp))
    · exact False.elim (((Classical.choice (als_nonempty (f.1 p)))).2.2.2.2.2 _ (by simpa using hrp.symm))
    · rfl
  have hpq : p = q := by
    by_contra hpq
    have htest := congrFun hfun p
    dsimp only [P, Q] at htest
    simp [← hlabel, hslot, hextra, hpq, ← hb] at htest
    cases bp
    · exact ((Classical.choice (als_nonempty (f.1 p)))).2.2.2.2.2 _ (by simpa using htest.symm)
    · exact ((Classical.choice (als_nonempty (f.1 p)))).2.2.2.2.2 _ (by simpa using htest)
  exact Prod.ext (Subtype.ext hpq) hb

open scoped Classical in
lemma card_nonrepresentatives (f : {f : Fin n → Fin k // Function.Surjective f}) (r : Fin k → Fin n)
    (hr : ∀ j, f.1 (r j) = j) :
    Fintype.card {i : Fin n // i ≠ r (f.1 i)} = n - k := by
  rw [Fintype.card_subtype]
  have hI : Function.Injective r := by
    intro i j hij
    simpa only [hr] using congrArg f.1 hij
  have hset : (univ.filter fun i : Fin n => i ≠ r (f.1 i)) = univ \ univ.image r := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_image]
    constructor
    · intro h
      rintro ⟨j, rfl⟩
      exact h (by rw [hr])
    · intro h hi
      exact h ⟨f.1 i, hi.symm⟩
  rw [hset, Finset.card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hI]
  simp only [card_univ, Fintype.card_fin]

lemma positive_block_shape_count (u : {f : Fin n → Fin k // Function.Surjective f}) : 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))).card :=
  card_pos.mpr ⟨u, by simp⟩

lemma positive_shape_entries {s : (Fin k → Fin (n + 1))} (hs : 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card) :
    ∀ j, 0 < (s j).val := by
  obtain ⟨u, hu⟩ := card_pos.mp hs
  have he := (mem_filter.mp hu).2
  rw [← he]
  intro j
  obtain ⟨i, hi⟩ := u.2 j
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

lemma actual_merge_joins (f : {f : Fin n → Fin k // Function.Surjective f}) (u : {f : Fin n → Fin (k + 1) // Function.Surjective f})
    (g : Fin (k + 1) → Fin k) (hgM : Monotone g) (hgS : Function.Surjective g)
    (he : g ∘ u.1 = f.1) : (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => (f).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (f).1 ii = jj))⟩ : Fin (n + 1))))).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((((fun jj => (⟨(univ.filter fun ii => (f).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (f).1 ii = jj))⟩ : Fin (n + 1))))) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))) ii).val) := by
  refine ⟨positive_block_shape_count f, positive_block_shape_count u, g, hgM, hgS, fun j => ?_⟩
  change (univ.filter fun i => f.1 i = j).card =
    ∑ i ∈ univ.filter (fun i => g i = j), (univ.filter fun p => u.1 p = i).card
  rw [← he]
  exact fiber_count_comp_eq_sum u.1 g j

lemma shape_merge_map_spec (s : (Fin k → Fin (n + 1))) (u : {f : Fin n → Fin (k + 1) // Function.Surjective f})
    (h : (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))) ii).val)) :
    Monotone ((Classical.choose (h).2.2)) ∧ Function.Surjective ((Classical.choose (h).2.2)) ∧
      ∀ j, (s j).val = ∑ i ∈ univ.filter (fun i => (Classical.choose (h).2.2) i = j),
        ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) i).val := Classical.choose_spec h.2.2

lemma shape_of_mergeToShape (s : (Fin k → Fin (n + 1))) (u : {f : Fin n → Fin (k + 1) // Function.Surjective f})
    (h : (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))) ii).val)) : (fun jj => (⟨(univ.filter fun ii => (((⟨(Classical.choose (h).2.2) ∘ (u).1, (shape_merge_map_spec s u h).2.1.comp (u).2⟩ : {f : Fin n → Fin _ // Function.Surjective f}))).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (((⟨(Classical.choose (h).2.2) ∘ (u).1, (shape_merge_map_spec s u h).2.1.comp (u).2⟩ : {f : Fin n → Fin _ // Function.Surjective f}))).1 ii = jj))⟩ : Fin (n + 1))) = s := by
  funext j
  apply Fin.ext
  change (univ.filter fun i => (Classical.choose (h).2.2) (u.1 i) = j).card = (s j).val
  rw [fiber_count_comp_eq_sum u.1 ((Classical.choose (h).2.2)) j]
  exact ((shape_merge_map_spec s u h).2.2 j).symm

lemma merge_to_shape_eq_of_word_merge (f : {f : Fin n → Fin k // Function.Surjective f}) (u : {f : Fin n → Fin (k + 1) // Function.Surjective f})
    (h : (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => (f).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (f).1 ii = jj))⟩ : Fin (n + 1))))).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((((fun jj => (⟨(univ.filter fun ii => (f).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (f).1 ii = jj))⟩ : Fin (n + 1))))) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))) ii).val))
    (g : Fin (k + 1) → Fin k) (hgM : Monotone g) (he : g ∘ u.1 = f.1) :
    (⟨(Classical.choose (h).2.2) ∘ (u).1, (shape_merge_map_spec ((fun jj => (⟨(univ.filter fun ii => (f).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (f).1 ii = jj))⟩ : Fin (n + 1)))) u h).2.1.comp (u).2⟩ : {f : Fin n → Fin _ // Function.Surjective f}) = f := by
  have hspec := shape_merge_map_spec ((fun jj => (⟨(univ.filter fun ii => (f).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (f).1 ii = jj))⟩ : Fin (n + 1)))) u h
  have hwpos := positive_shape_entries (positive_block_shape_count u)
  have hg' : g = (Classical.choose (h).2.2) := by
    apply monotone_eq_of_weighted_fiber_sums (fun i => ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) i).val) hwpos hgM hspec.1
    intro j
    rw [← hspec.2.2 j]
    change ∑ i ∈ univ.filter (fun i => g i = j), (univ.filter fun p => u.1 p = i).card =
      (univ.filter fun i => f.1 i = j).card
    rw [← he]
    exact (fiber_count_comp_eq_sum u.1 g j).symm
  apply Subtype.ext
  exact (congrArg (fun g' => g' ∘ u.1) hg').symm.trans he

open scoped Classical in
lemma outgoing_shape_mass_ge (s : (Fin k → Fin (n + 1))) :
    2 * (n - k) * (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ≤
      ∑ t ∈ univ.filter (fun t : (Fin (k + 1) → Fin (n + 1)) => (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)), (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card := by
  let U := univ.filter fun u : {f : Fin n → Fin (k + 1) // Function.Surjective f} => (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))) ii).val)
  let V := univ.filter fun f : {f : Fin n → Fin k // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (f).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (f).1 ii = jj))⟩ : Fin (n + 1))) = s
  let T := univ.filter fun t : (Fin (k + 1) → Fin (n + 1)) => (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)
  let merge (u : U) : {f : Fin n → Fin k // Function.Surjective f} := (⟨(Classical.choose ((mem_filter.mp u.2).2).2.2) ∘ (u.1).1, (shape_merge_map_spec s u.1 (mem_filter.mp u.2).2).2.1.comp (u.1).2⟩ : {f : Fin n → Fin _ // Function.Surjective f})
  have hmap (u : U) (_ : u ∈ univ) : merge u ∈ V :=
    mem_filter.mpr ⟨mem_univ _, shape_of_mergeToShape s u.1 (mem_filter.mp u.2).2⟩
  have hdeg (f : {f : Fin n → Fin k // Function.Surjective f}) (hf : f ∈ V) :
      2 * (n - k) ≤ (univ.filter fun u : U => merge u = f).card := by
    have hfshape : (fun jj => (⟨(univ.filter fun ii => (f).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (f).1 ii = jj))⟩ : Fin (n + 1))) = s := (mem_filter.mp hf).2
    obtain ⟨r, hr⟩ : ∃ r : Fin k → Fin n, ∀ j, f.1 (r j) = j :=
      ⟨fun j => Classical.choose (f.2 j), fun j => Classical.choose_spec (f.2 j)⟩
    let P := {i : Fin n // i ≠ r (f.1 i)} × Bool
    let make (p : P) := (⟨(fun ii => if (f).1 ii = (f).1 (p.1).1 then (if ii = (p.1).1 then (if p.2 then ((Classical.choice (als_nonempty ((f).1 (p.1).1)))).1.2.1 ((f).1 (p.1).1) else ((Classical.choice (als_nonempty ((f).1 (p.1).1)))).1.2.2) else (if p.2 then ((Classical.choice (als_nonempty ((f).1 (p.1).1)))).1.2.2 else ((Classical.choice (als_nonempty ((f).1 (p.1).1)))).1.2.1 ((f).1 (p.1).1))) else ((Classical.choice (als_nonempty ((f).1 (p.1).1)))).1.2.1 ((f).1 ii)), surjective_splitOffWordFn (f).1 r hr (p.1).1 (p.1).2 p.2 (Classical.choice (als_nonempty ((f).1 (p.1).1)))⟩ : {f : Fin n → Fin (_ + 1) // Function.Surjective f})
    have hm (p : P) : (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => (f).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (f).1 ii = jj))⟩ : Fin (n + 1))))).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => ((make p)).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => ((make p)).1 ii = jj))⟩ : Fin (n + 1))))).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((((fun jj => (⟨(univ.filter fun ii => (f).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (f).1 ii = jj))⟩ : Fin (n + 1))))) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((((fun jj => (⟨(univ.filter fun ii => ((make p)).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => ((make p)).1 ii = jj))⟩ : Fin (n + 1))))) ii).val) := by
      exact actual_merge_joins f (make p) _ ((Classical.choice (als_nonempty (f.1 p.1.1)))).2.1
        (fun j => ⟨_, ((Classical.choice (als_nonempty (f.1 p.1.1)))).2.2.1 j⟩)
        (merge_splitOffWordFn f.1 p.1.1 p.2 ((Classical.choice (als_nonempty (f.1 p.1.1)))))
    have hμ (p : P) : make p ∈ U := mem_filter.mpr ⟨mem_univ _, hfshape ▸ hm p⟩
    have hmf (p : P) : merge ⟨make p, hμ p⟩ = f := by
      change (⟨(Classical.choose ((mem_filter.mp (hμ p)).2).2.2) ∘ ((make p)).1, (shape_merge_map_spec s (make p) (mem_filter.mp (hμ p)).2).2.1.comp ((make p)).2⟩ : {f : Fin n → Fin _ // Function.Surjective f}) = f
      have hg := merge_to_shape_eq_of_word_merge f (make p) (hm p)
        ((Classical.choice (als_nonempty (f.1 p.1.1)))).1.1
        ((Classical.choice (als_nonempty (f.1 p.1.1)))).2.1
        (merge_splitOffWordFn f.1 p.1.1 p.2 ((Classical.choice (als_nonempty (f.1 p.1.1)))))
      cases hfshape
      exact hg
    let emb (p : P) : {u : U // merge u = f} :=
      ⟨⟨make p, hμ p⟩, hmf p⟩
    have hinj : Function.Injective emb := by
      intro p q hpq
      apply splitOffWord_injective f r hr
      exact congrArg (fun z : {u : U // merge u = f} => z.1.1) hpq
    have hcard := Fintype.card_le_of_injective emb hinj
    simpa only [P, Fintype.card_prod, card_nonrepresentatives f r hr, Fintype.card_bool,
      Fintype.card_subtype, mul_comm] using hcard
  have hbound := Finset.mul_card_image_le_card_of_maps_to
    (s := (univ : Finset U)) (t := V) hmap (2 * (n - k)) hdeg
  have hmass : U.card = ∑ t ∈ T, (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card := by
    have hmap' (u : {f : Fin n → Fin (k + 1) // Function.Surjective f}) (hu : u ∈ U) : (fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) ∈ T :=
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap']
    apply sum_congr rfl
    intro t ht
    change (U.filter fun u => (fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) = t).card = (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card
    have ht' := (mem_filter.mp ht).2
    have hU : (U.filter fun u => (fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) = t) =
        univ.filter fun u : {f : Fin n → Fin (k + 1) // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) = t := by
      ext u
      simp only [U, mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun hu => ⟨by subst hu; exact ht', hu⟩⟩
    rw [hU]
  change 2 * (n - k) * V.card ≤ _
  simpa only [card_univ, Fintype.card_coe, hmass, T, V] using hbound

open scoped Classical in
lemma upward_baseline_feasible (n k : ℕ) (hk : k ≤ 2 * (n - k)) :
    let w (s : (Fin k → Fin (n + 1))) : ℚ := (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card
    let v (t : (Fin (k + 1) → Fin (n + 1))) : ℚ := (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card
    let b (s : (Fin k → Fin (n + 1))) (t : (Fin (k + 1) → Fin (n + 1))) :=
      @ite ℚ ((0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)) (Classical.propDecidable _)
        (w s * v t / (∑ u, @ite ℚ ((0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = u).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((u) ii).val)) (Classical.propDecidable _) (v u) 0)) 0
    ∀ t, ∑ s, b s t ≤ v t := by
  intro w v b
  apply proportional_baseline_capacity w v (fun s t => (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)) k (fun _ => Nat.cast_nonneg _)
  · intro s t h
    change (0 : ℚ) < ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card : ℚ)
    exact_mod_cast h.1
  · intro t
    convert incoming_shape_degree_le (n := n) (k := k) t
  · intro s _
    change (k : ℚ) * ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card : ℚ) ≤
      ∑ t : (Fin (k + 1) → Fin (n + 1)), @ite ℚ ((0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)) (Classical.propDecidable _)
        ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card : ℚ) 0
    have hm : (k : ℚ) * (((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card : ℕ) : ℚ) ≤
        ((∑ t ∈ univ.filter (fun t : (Fin (k + 1) → Fin (n + 1)) => (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)), (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_le_mul_right _ hk).trans (outgoing_shape_mass_ge s)
    rw [Nat.cast_sum, sum_filter] at hm
    convert hm

lemma block_shape_count_formula (s : (Fin k → Fin (n + 1))) :
    (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card =
      if (∀ j, 0 < (s j).val) ∧ ∑ j, (s j).val = n then
        n.factorial / (∏ j, (s j).val.factorial) else 0 :=
  bounded_shape_weight n k s

open scoped Classical in
lemma H1_low_ranks (n k : ℕ) (hk : k ≤ 2 * (n - k)) :
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := a
  let v := b
  let E := joins
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin (k + 1) → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
    ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t) := by

  intro a b joins w v E c L m
  have ha : a = (fun s : (Fin k → Fin (n + 1)) => ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card : ℚ)) := by
    funext s
    exact congrArg (fun x : ℕ => (x : ℚ)) (block_shape_count_formula s).symm
  have hb : b = (fun t : (Fin (k + 1) → Fin (n + 1)) => ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card : ℚ)) := by
    funext t
    exact congrArg (fun x : ℕ => (x : ℚ)) (block_shape_count_formula t).symm
  have hE : E = (fun (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) => (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)) := by
    funext s t
    apply propext
    change (0 < a s ∧ 0 < b t ∧ _) ↔ (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)
    simp only [ha, hb, Nat.cast_pos]
  have hc : ∀ t, L t ≤ v t := by
    simpa only [L, c, w, v, hE, ha, hb] using upward_baseline_feasible n k hk
  refine ⟨1, le_rfl, fun _ => 0, fun _ _ _ => ?_, fun t => ?_⟩
  · simp [m]
  · simp only [m, mul_zero, sum_const_zero, zero_div, add_zero, sub_zero, mul_one, one_mul,
      min_eq_right (hc t)]
    rfl

end OMA.R_mo_515645_R1_H2_R1


namespace OMA.R_mo_515645_R1_H2_R1

open Finset

/-- A merge involving a total of e non-singleton extras loses at most e/6
relative to the two-singleton inverse binomial weight. -/
theorem inverse_binomial_drop (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (1 : ℚ) / 2 - 1 / (Nat.choose (a + b) a : ℚ) ≤
      ((a : ℚ) + (b : ℚ) - 2) / 6 := by
  by_cases h : 5 ≤ a + b
  · have hsum : (5 : ℚ) ≤ (a : ℚ) + b := by exact_mod_cast h
    have hn : (0 : ℚ) ≤ 1 / (Nat.choose (a+b) a : ℚ) :=
      div_nonneg (by decide) (Nat.cast_nonneg _)
    calc
      _ ≤ (1 : ℚ) / 2 := sub_le_self _ hn
      _ = (5 - 2) / 6 := by decide +kernel
      _ ≤ _ := div_le_div_of_nonneg_right (sub_le_sub_right hsum 2) (by decide)
  have hsmall :
      (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
        (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by omega
  rcases hsmall with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

/-- The number of ways of splitting one block into two ordered blocks is
at least twice the total excess size over singleton blocks. -/
theorem split_degree_ge {ι : Type} (s : Finset ι) (g : ι → ℕ)
    (hg : ∀ i ∈ s, 1 ≤ g i) :
    2 * (∑ i ∈ s, g i) ≤ (∑ i ∈ s, (2 ^ g i - 2)) + 2 * s.card := by
  have pow_ge (a : ℕ) (ha : 1 ≤ a) : 2 * a ≤ 2 ^ a := by
    induction a with
    | zero => omega
    | succ a ih =>
        by_cases hap : 1 ≤ a
        · have h := ih hap
          rw [pow_succ]
          omega
        · have haz : a = 0 := by omega
          subst a
          decide
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ s, (2 ^ g i - 2 + 2) := by
      apply sum_le_sum
      intro i hi
      have h := pow_ge (g i) (hg i hi)
      omega
    _ = _ := by
      rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul]
      exact congrArg (fun z => (∑ x ∈ s, (2 ^ g x - 2)) + z) (Nat.mul_comm s.card 2)

/-- The total inverse-binomial conductance available to a fine composition. -/
theorem inverse_binomial_total_lower (k : ℕ) (g : ℕ → ℕ) (hg : ∀ i ≤ k, 0 < g i) :
    (5 * (k : ℚ) - 2 * (∑ i ∈ range (k + 1), (g i : ℚ)) + 2) / 6 ≤
      ∑ i ∈ range k, 1 / (Nat.choose (g i + g (i + 1)) (g i) : ℚ) := by
  let e (i : ℕ) : ℚ := (g i : ℚ) - 1
  have he (i : ℕ) (hi : i ≤ k) : 0 ≤ e i := by
    apply sub_nonneg.mpr
    exact_mod_cast hg i hi
  have hpre : ∑ i ∈ range k, e i ≤ ∑ i ∈ range (k+1), e i := by
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (he k le_rfl)
  have hsuc : ∑ i ∈ range k, e (i+1) ≤ ∑ i ∈ range (k+1), e i := by
    rw [sum_range_succ']
    exact le_add_of_nonneg_right (he 0 (Nat.zero_le _))
  have hpair : ∑ i ∈ range k, (e i + e (i+1)) ≤ 2 * ∑ i ∈ range (k+1), e i := by
    rw [sum_add_distrib, two_mul]
    exact add_le_add hpre hsuc
  have heq : ∑ i ∈ range (k+1), e i = (∑ i ∈ range (k+1), (g i : ℚ)) - (k+1) := by
    simp [e, sum_sub_distrib, nsmul_eq_mul]
  have hterms (i : ℕ) (hi : i ∈ range k) :
      (1 : ℚ) / 2 - (e i + e (i+1)) / 6 ≤
        1 / (Nat.choose (g i + g (i + 1)) (g i) : ℚ) := by
    have hi' := mem_range.mp hi
    have h := inverse_binomial_drop (g i) (g (i+1)) (hg i hi'.le) (hg _ hi')
    have hn : (g i : ℚ) + (g (i+1) : ℚ) - 2 = e i + e (i+1) := by
      dsimp [e]
      ring
    rw [hn] at h
    exact sub_le_comm.mp h
  calc
    _ = (k : ℚ) / 2 - (2 * ∑ i ∈ range (k+1), e i) / 6 := by
      rw [heq]
      ring
    _ ≤ (k : ℚ) / 2 - (∑ i ∈ range k, (e i + e (i+1))) / 6 := by
      exact sub_le_sub_left (div_le_div_of_nonneg_right hpair (by decide)) _
    _ = ∑ i ∈ range k, ((1 : ℚ) / 2 - (e i + e (i+1)) / 6) := by
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_range, div_eq_mul_inv, one_mul, sum_mul]
    _ ≤ _ := sum_le_sum hterms

end OMA.R_mo_515645_R1_H2_R1


namespace OMA.R_mo_515645_R1_H2_R1

variable {n k : ℕ}

open Finset
open OMA.R_mo_515645_R1

lemma block_shape_sum_of_positive {s : (Fin k → Fin (n + 1))} (hs : 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card) :
    ∑ j, (s j).val = n := by
  obtain ⟨u, hu⟩ := card_pos.mp hs
  have he := (mem_filter.mp hu).2
  rw [← he]
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (univ : Finset (Fin n))) (f := u.1) (t := (univ : Finset (Fin k)))
    fun i _ => mem_univ (u.1 i)
  change (∑ j, (univ.filter fun i => u.1 i = j).card) = n
  simpa only [Finset.card_univ, Fintype.card_fin] using h.symm

lemma block_shape_card_prod {s : (Fin k → Fin (n + 1))} (hs : 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card) :
    (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card * (∏ j, (s j).val.factorial) = n.factorial := by
  have hf := card_surjective_shape_mul_factorial n k (fun j => (s j).val)
      (positive_shape_entries hs) (block_shape_sum_of_positive hs)
  have heq : (univ.filter fun u : {f : Fin n → Fin k // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) = s) =
        univ.filter fun u : {f : Fin n → Fin k // Function.Surjective f} =>
          ∀ j, (univ.filter fun i => u.1 i = j).card = (s j).val := by
    ext u
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun he j => congrArg (fun (x : (Fin k → Fin (n + 1))) => (x j).val) he,
      fun hf => funext fun j => Fin.ext (hf j)⟩
  rwa [heq]

lemma factorial_product_positive (t : (Fin k → Fin (n + 1))) : 0 < ∏ j, (t j).val.factorial := by
  have h (W : Finset (Fin k)) : 0 < ∏ j ∈ W, (t j).val.factorial := by
    induction W using Finset.induction_on with
    | empty => simp
    | @insert j W hj ih =>
      rw [Finset.prod_insert hj]
      exact Nat.mul_pos (Nat.factorial_pos _) ih
  exact h univ

lemma merge_binomial_weight_eq {s : (Fin k → Fin (n + 1))} {t : (Fin (k + 1) → Fin (n + 1))}
    (hs : 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card) (ht : 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card)
    (g : Fin (k + 1) → Fin k)
    (hcomp : ∀ j, (s j).val = ∑ i ∈ univ.filter (fun i => g i = j), (t i).val)
    (a : Fin k) (i j : Fin (k + 1)) (hij : i ≠ j)
    (hpair : (univ.filter fun m => g m = a) = {i, j})
    (hother : ∀ b, b ≠ a → (univ.filter fun m => g m = b).card = 1) :
    (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card =
      Nat.choose ((t i).val + (t j).val) (t i).val * (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card := by
  classical
  let M (b : Fin k) := ∏ m ∈ univ.filter (fun m => g m = b), (t m).val.factorial
  let N := Nat.choose ((t i).val + (t j).val) (t i).val
  have hprod : (∏ m, (t m).val.factorial) = ∏ b, M b := by
    exact (Finset.prod_fiberwise_of_maps_to
      (s := (univ : Finset (Fin (k + 1)))) (t := (univ : Finset (Fin k)))
      (g := g) (fun m _ => mem_univ (g m)) (fun m => (t m).val.factorial)).symm
  have hsingle (b : Fin k) (hba : b ≠ a) : (s b).val.factorial = M b := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hother b hba)
    dsimp only [M]
    rw [hcomp b, hx, sum_singleton, prod_singleton]
  have ha : (s a).val.factorial = N * M a := by
    dsimp only [M, N]
    rw [hcomp a, hpair, sum_insert (by simpa using hij), sum_singleton,
      prod_insert (by simpa using hij), prod_singleton, ← mul_assoc]
    have hh := Nat.choose_mul_factorial_mul_factorial
      (n := (t i).val + (t j).val) (k := (t i).val) (Nat.le_add_right _ _)
    simpa only [Nat.add_sub_cancel_left] using hh.symm
  have hST : (∏ b, (s b).val.factorial) = N * (∏ m, (t m).val.factorial) := by
    rw [hprod, ← prod_erase_mul univ (fun b => (s b).val.factorial) (mem_univ a),
      ← prod_erase_mul univ M (mem_univ a), ha]
    rw [show (∏ b ∈ (univ : Finset (Fin k)).erase a, (s b).val.factorial) =
      ∏ b ∈ (univ : Finset (Fin k)).erase a, M b from
        prod_congr rfl fun b hb => hsingle b (mem_erase.mp hb).1]
    ring
  apply Nat.eq_of_mul_eq_mul_right (factorial_product_positive t)
  calc
    _ = n.factorial := block_shape_card_prod ht
    _ = (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card * (∏ b, (s b).val.factorial) := (block_shape_card_prod hs).symm
    _ = _ := by rw [hST]; ring

lemma standard_merge_monotone (a : Fin k) : Monotone ((fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k))) := by
  intro x y h
  change x.val ≤ y.val at h
  change (if x.val ≤ a.val then x.val else x.val - 1) ≤
    (if y.val ≤ a.val then y.val else y.val - 1)
  split <;> split <;> omega

lemma standard_merge_surjective (a : Fin k) : Function.Surjective ((fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k))) := by
  intro b
  by_cases hb : b.val ≤ a.val
  · refine ⟨b.castSucc, Fin.ext ?_⟩
    change (if b.val ≤ a.val then b.val else b.val - 1) = b.val
    simp [hb]
  · refine ⟨b.succ, Fin.ext ?_⟩
    change (if b.val + 1 ≤ a.val then b.val + 1 else b.val + 1 - 1) = b.val
    split <;> omega

lemma standard_merge_double_fiber (a : Fin k) :
    (univ.filter fun i => (fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) i = a) = {a.castSucc, a.succ} := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro hi
    have h := congrArg Fin.val hi
    change (if i.val ≤ a.val then i.val else i.val - 1) = a.val at h
    split at h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by change i.val = a.val + 1; omega))
  · rintro (rfl | rfl) <;> apply Fin.ext
    · change (if a.val ≤ a.val then a.val else a.val - 1) = a.val
      simp
    · change (if a.val + 1 ≤ a.val then a.val + 1 else a.val + 1 - 1) = a.val
      split <;> omega

lemma standard_merge_single_fiber (a b : Fin k) (hab : b ≠ a) :
    (univ.filter fun i => (fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) i = b).card = 1 := by
  let q : Fin (k + 1) := if b.val ≤ a.val then b.castSucc else b.succ
  apply Finset.card_eq_one.mpr
  refine ⟨q, ?_⟩
  have hba : b.val ≠ a.val := fun h => hab (Fin.ext h)
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hi
    have h := congrArg Fin.val hi
    change (if i.val ≤ a.val then i.val else i.val - 1) = b.val at h
    split at h
    · have hb : b.val ≤ a.val := by omega
      simpa only [q, if_pos hb] using (Fin.ext h : i = b.castSucc)
    · have hb : ¬ b.val ≤ a.val := by omega
      simpa only [q, if_neg hb] using (Fin.ext (by change i.val = b.val + 1; omega) : i = b.succ)
  · rintro rfl
    apply Fin.ext
    by_cases hb : b.val ≤ a.val
    · have hc : q = b.castSucc := if_pos hb
      rw [hc]
      change (if b.val ≤ a.val then b.val else b.val - 1) = b.val
      simp [hb]
    · have hc : q = b.succ := if_neg hb
      rw [hc]
      change (if b.val + 1 ≤ a.val then b.val + 1 else b.val + 1 - 1) = b.val
      split <;> omega

lemma standard_merge_double_card (a : Fin k) : (univ.filter fun i => (fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) i = a).card = 2 := by
  rw [standard_merge_double_fiber]
  apply Finset.card_eq_two.mpr
  refine ⟨a.castSucc, a.succ, ?_, rfl⟩
  intro h
  have hh := congrArg Fin.val h
  change a.val = a.val + 1 at hh
  omega

lemma standard_merge_eq_only (a b : Fin k) (h : (fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) = (fun ii : Fin (k + 1) => (⟨if ii.val ≤ (b).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k))) : a = b := by
  by_contra hab
  have h1 := standard_merge_single_fiber b a hab
  rw [← h, standard_merge_double_card] at h1
  omega

lemma joins_standard_merge {s : (Fin k → Fin (n + 1))} {t : (Fin (k + 1) → Fin (n + 1))}
    (h : (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)) :
    ∃ a : Fin k, ∀ j, (s j).val =
      ∑ i ∈ univ.filter (fun i => (fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) i = j), (t i).val := by
  obtain ⟨_, _, g, hgM, hgS, hcomp⟩ := h
  obtain ⟨a, ha, hs⟩ := adjacent_rank_surjection_fibers g hgS
  have he := monotone_succ_rank_merge_unique hgM (standard_merge_monotone a) a ha
    (standard_merge_double_card a) hs (fun b hba => standard_merge_single_fiber a b hba)
  exact ⟨a, fun j => he ▸ hcomp j⟩

lemma standard_parent_shape_sum (u : {f : Fin n → Fin (k + 1) // Function.Surjective f}) (a j : Fin k) :
    ((fun jj => (⟨(univ.filter fun ii => (((⟨(fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) ∘ (u).1, (standard_merge_surjective a).comp (u).2⟩ : {f : Fin n → Fin k // Function.Surjective f}))).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (((⟨(fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) ∘ (u).1, (standard_merge_surjective a).comp (u).2⟩ : {f : Fin n → Fin k // Function.Surjective f}))).1 ii = jj))⟩ : Fin (n + 1))) j).val =
      ∑ i ∈ univ.filter (fun i => (fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) i = j), ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) i).val :=
  fiber_count_comp_eq_sum u.1 ((fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k))) j

lemma standard_parent_shape_joins (u : {f : Fin n → Fin (k + 1) // Function.Surjective f}) (a : Fin k) :
    (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => (((⟨(fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) ∘ (u).1, (standard_merge_surjective a).comp (u).2⟩ : {f : Fin n → Fin k // Function.Surjective f}))).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (((⟨(fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) ∘ (u).1, (standard_merge_surjective a).comp (u).2⟩ : {f : Fin n → Fin k // Function.Surjective f}))).1 ii = jj))⟩ : Fin (n + 1))))).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((((fun jj => (⟨(univ.filter fun ii => (((⟨(fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) ∘ (u).1, (standard_merge_surjective a).comp (u).2⟩ : {f : Fin n → Fin k // Function.Surjective f}))).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (((⟨(fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) ∘ (u).1, (standard_merge_surjective a).comp (u).2⟩ : {f : Fin n → Fin k // Function.Surjective f}))).1 ii = jj))⟩ : Fin (n + 1))))) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))) ii).val) :=
  actual_merge_joins _ u _ (standard_merge_monotone a) (standard_merge_surjective a) rfl

lemma standard_parent_shape_injective (u : {f : Fin n → Fin (k + 1) // Function.Surjective f}) :
    Function.Injective (fun a : Fin k => (fun jj => (⟨(univ.filter fun ii => (((⟨(fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) ∘ (u).1, (standard_merge_surjective a).comp (u).2⟩ : {f : Fin n → Fin k // Function.Surjective f}))).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (((⟨(fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) ∘ (u).1, (standard_merge_surjective a).comp (u).2⟩ : {f : Fin n → Fin k // Function.Surjective f}))).1 ii = jj))⟩ : Fin (n + 1)))) := by
  intro a b h
  apply standard_merge_eq_only a b
  apply monotone_eq_of_weighted_fiber_sums (fun i => ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) i).val)
    (positive_shape_entries (positive_block_shape_count u)) (standard_merge_monotone a)
    (standard_merge_monotone b)
  intro j
  rw [← standard_parent_shape_sum u a j, ← standard_parent_shape_sum u b j]
  exact congrArg (fun (r : (Fin k → Fin (n + 1))) => (r j).val) h

open scoped Classical in
lemma incoming_shape_neighbors_as_image (u : {f : Fin n → Fin (k + 1) // Function.Surjective f}) :
    (univ.filter fun s : (Fin k → Fin (n + 1)) => (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))) ii).val)) =
      (univ : Finset (Fin k)).image (fun a => (fun jj => (⟨(univ.filter fun ii => (((⟨(fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) ∘ (u).1, (standard_merge_surjective a).comp (u).2⟩ : {f : Fin n → Fin k // Function.Surjective f}))).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (((⟨(fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) ∘ (u).1, (standard_merge_surjective a).comp (u).2⟩ : {f : Fin n → Fin k // Function.Surjective f}))).1 ii = jj))⟩ : Fin (n + 1)))) := by
  ext s
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro hs
    obtain ⟨a, ha⟩ := joins_standard_merge hs
    refine ⟨a, funext fun j => Fin.ext ?_⟩
    exact (standard_parent_shape_sum u a j).trans (ha j).symm
  · rintro ⟨a, rfl⟩
    exact standard_parent_shape_joins u a

lemma standard_parent_shape_binomial (u : {f : Fin n → Fin (k + 1) // Function.Surjective f}) (a : Fin k) :
    (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))).card =
      Nat.choose (((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) a.castSucc).val + ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) a.succ).val)
        ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) a.castSucc).val * (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => (((⟨(fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) ∘ (u).1, (standard_merge_surjective a).comp (u).2⟩ : {f : Fin n → Fin k // Function.Surjective f}))).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (((⟨(fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) ∘ (u).1, (standard_merge_surjective a).comp (u).2⟩ : {f : Fin n → Fin k // Function.Surjective f}))).1 ii = jj))⟩ : Fin (n + 1))))).card := by
  apply merge_binomial_weight_eq (positive_block_shape_count ((⟨(fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) ∘ (u).1, (standard_merge_surjective a).comp (u).2⟩ : {f : Fin n → Fin k // Function.Surjective f})))
    (positive_block_shape_count u) ((fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k))) (standard_parent_shape_sum u a)
    a a.castSucc a.succ
  · intro h
    have hh := congrArg Fin.val h
    change a.val = a.val + 1 at hh
    omega
  · exact standard_merge_double_fiber a
  · exact fun b hba => standard_merge_single_fiber a b hba

open scoped Classical in
lemma incoming_shape_weight_exact (t : (Fin (k + 1) → Fin (n + 1))) (ht : 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card) :
    (∑ s ∈ univ.filter (fun s : (Fin k → Fin (n + 1)) => (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)), ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card : ℚ)) =
      ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card : ℚ) * ∑ i : Fin k, 1 /
        (Nat.choose ((t i.castSucc).val + (t i.succ).val) (t i.castSucc).val : ℚ) := by
  obtain ⟨u, hu⟩ := card_pos.mp ht
  have hEq : (fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) = t := (mem_filter.mp hu).2
  subst t
  rw [incoming_shape_neighbors_as_image u, sum_image (standard_parent_shape_injective u).injOn, mul_sum]
  apply sum_congr rfl
  intro a _
  let C := Nat.choose (((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) a.castSucc).val + ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) a.succ).val)
    ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) a.castSucc).val
  have hC : (0 : ℚ) < (C : ℚ) := by
    have hh := Nat.choose_pos (n := ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) a.castSucc).val + ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) a.succ).val)
      (k := ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))) a.castSucc).val) (Nat.le_add_right _ _)
    exact_mod_cast hh
  change ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => (((⟨(fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) ∘ (u).1, (standard_merge_surjective a).comp (u).2⟩ : {f : Fin n → Fin k // Function.Surjective f}))).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (((⟨(fun ii : Fin (k + 1) => (⟨if ii.val ≤ (a).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) ∘ (u).1, (standard_merge_surjective a).comp (u).2⟩ : {f : Fin n → Fin k // Function.Surjective f}))).1 ii = jj))⟩ : Fin (n + 1))))).card : ℚ) =
    ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = ((fun jj => (⟨(univ.filter fun ii => (u).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (u).1 ii = jj))⟩ : Fin (n + 1))))).card : ℚ) * (1 / (C : ℚ))
  rw [mul_one_div]
  apply (eq_div_iff hC.ne').mpr
  rw [mul_comm]
  exact_mod_cast (standard_parent_shape_binomial u a).symm

lemma fine_inverse_binomial_total_lower (t : (Fin (k + 1) → Fin (n + 1))) (ht : 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card) :
    (5 * (k : ℚ) - 2 * n + 2) / 6 ≤
      ∑ i : Fin k, 1 / (Nat.choose ((t i.castSucc).val + (t i.succ).val) (t i.castSucc).val : ℚ) := by
  classical
  let e (i : Fin (k + 1)) : ℚ := ((t i).val : ℚ) - 1
  have he (i) : 0 ≤ e i := by
    apply sub_nonneg.mpr
    have h : 1 ≤ (t i).val := positive_shape_entries ht i
    exact_mod_cast h
  have hp : (∑ i : Fin k, e i.castSucc) ≤ ∑ i : Fin (k + 1), e i := by
    let g : Fin k → Fin (k + 1) := Fin.castSucc
    have hg : Function.Injective g := fun i j hij => Fin.ext (congrArg (fun z : Fin (k + 1) => z.val) hij)
    change (∑ i : Fin k, e (g i)) ≤ _
    rw [← sum_image hg.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => he i
  have hs : (∑ i : Fin k, e i.succ) ≤ ∑ i : Fin (k + 1), e i := by
    let g : Fin k → Fin (k + 1) := Fin.succ
    have hg : Function.Injective g := fun i j hij => Fin.succ_injective _ hij
    change (∑ i : Fin k, e (g i)) ≤ _
    rw [← sum_image hg.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => he i
  have hpair : (∑ i : Fin k, (e i.castSucc + e i.succ)) ≤ 2 * ∑ i : Fin (k + 1), e i := by
    rw [sum_add_distrib, two_mul]
    exact add_le_add hp hs
  have htotal : (∑ i : Fin (k + 1), ((t i).val : ℚ)) = n := by
    exact_mod_cast block_shape_sum_of_positive ht
  have heq : (∑ i : Fin (k + 1), e i) = (n : ℚ) - (k + 1) := by
    simp only [e, sum_sub_distrib, htotal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, mul_one]
  calc
    _ = (k : ℚ) / 2 - (2 * ∑ i : Fin (k + 1), e i) / 6 := by
      rw [heq]
      ring
    _ ≤ (k : ℚ) / 2 - (∑ i : Fin k, (e i.castSucc + e i.succ)) / 6 :=
      sub_le_sub_left (div_le_div_of_nonneg_right hpair (by decide)) _
    _ = ∑ i : Fin k, ((1 : ℚ) / 2 - (e i.castSucc + e i.succ) / 6) := by
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
        div_eq_mul_inv, one_mul, sum_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have h := inverse_binomial_drop (t i.castSucc).val (t i.succ).val
        (positive_shape_entries ht i.castSucc) (positive_shape_entries ht i.succ)
      have he' : ((t i.castSucc).val : ℚ) + ((t i.succ).val : ℚ) - 2 =
          e i.castSucc + e i.succ := by
        dsimp [e]
        ring
      rw [he'] at h
      exact sub_le_comm.mp h

open scoped Classical in
lemma downward_source_mass_ge (t : (Fin (k + 1) → Fin (n + 1))) (ht : 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card)
    (hkn : k ≤ n) (hk : 8 * n ≤ 11 * k + 2) :
    ((n - k : ℕ) : ℚ) * ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card : ℚ) ≤
      ∑ s ∈ univ.filter (fun s : (Fin k → Fin (n + 1)) => (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)), ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card : ℚ) := by
  have hh : (8 : ℚ) * n ≤ 11 * k + 2 := by exact_mod_cast hk
  have hc : ((n - k : ℕ) : ℚ) ≤ (5 * (k : ℚ) - 2 * n + 2) / 6 := by
    rw [Nat.cast_sub hkn]
    apply (le_div_iff₀ (by decide : (0 : ℚ) < 6)).mpr
    apply sub_nonneg.mp
    calc
      _ = (11 * (k : ℚ) + 2) - 8 * n := by ring
      _ ≥ 0 := sub_nonneg.mpr hh
  rw [incoming_shape_weight_exact t ht, mul_comm ((n - k : ℕ) : ℚ)]
  exact mul_le_mul_of_nonneg_left (hc.trans (fine_inverse_binomial_total_lower t ht)) (Nat.cast_nonneg _)

open scoped Classical in
lemma outgoing_shape_degree_le (s : (Fin k → Fin (n + 1))) :
    (univ.filter fun t : (Fin (k + 1) → Fin (n + 1)) => (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)).card ≤ n - k := by
  let P := univ.filter fun t : (Fin (k + 1) → Fin (n + 1)) => (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)
  change P.card ≤ n - k
  by_cases hP : P.Nonempty
  · have hjoin (t : P) : (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t.1).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t.1) ii).val) := (mem_filter.mp t.2).2
    obtain ⟨t₀, ht₀⟩ := hP
    have hs := (hjoin ⟨t₀, ht₀⟩).1
    have hsPos := positive_shape_entries hs
    have htPos (t : P) := positive_shape_entries (hjoin t).2.1
    have hh (t : P) := joins_standard_merge (hjoin t)
    choose a hcomp using hh
    have hsplit (t : P) : (s (a t)).val =
        (t.1 (a t).castSucc).val + (t.1 (a t).succ).val := by
      rw [hcomp t, standard_merge_double_fiber, sum_insert, sum_singleton]
      intro h
      have h' := congrArg Fin.val (mem_singleton.mp h)
      change (a t).val = (a t).val + 1 at h'
      omega
    let code (t : P) : Σ b : Fin k, Fin ((s b).val - 1) :=
      ⟨a t, ⟨(t.1 (a t).castSucc).val - 1, by
        have h1 := htPos t (a t).castSucc
        have h2 := htPos t (a t).succ
        have h := hsplit t
        omega⟩⟩
    have hinj : Function.Injective code := by
      intro t u he
      have ha : a t = a u := congrArg Sigma.fst he
      have hi : (t.1 (a t).castSucc).val = (u.1 (a t).castSucc).val := by
        have hc := congrArg (fun z : Σ b : Fin k, Fin ((s b).val - 1) => z.2.val) he
        change (t.1 (a t).castSucc).val - 1 = (u.1 (a u).castSucc).val - 1 at hc
        rw [← ha] at hc
        have ht := htPos t (a t).castSucc
        have hu := htPos u (a t).castSucc
        omega
      apply Subtype.ext
      funext x
      apply Fin.ext
      by_cases hi' : x = (a t).castSucc
      · subst x
        exact hi
      by_cases hj' : x = (a t).succ
      · subst x
        have ht := hsplit t
        have hu := hsplit u
        rw [← ha] at hu
        omega
      let b := (fun ii : Fin (k + 1) => (⟨if ii.val ≤ ((a t)).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) x
      have hb : b ≠ a t := by
        intro h
        have hx : x ∈ univ.filter fun y => (fun ii : Fin (k + 1) => (⟨if ii.val ≤ ((a t)).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) y = a t :=
          mem_filter.mpr ⟨mem_univ _, h⟩
        rw [standard_merge_double_fiber, mem_insert, mem_singleton] at hx
        exact hx.elim hi' hj'
      obtain ⟨y, hy⟩ := card_eq_one.mp (standard_merge_single_fiber (a t) b hb)
      have hx : x = y := by
        have hm : x ∈ univ.filter (fun y => (fun ii : Fin (k + 1) => (⟨if ii.val ≤ ((a t)).val then ii.val else ii.val - 1, by split <;> omega⟩ : Fin k)) y = b) :=
          mem_filter.mpr ⟨mem_univ _, rfl⟩
        rw [hy, mem_singleton] at hm
        exact hm
      have hct := hcomp t b
      have hcu := hcomp u b
      rw [← ha] at hcu
      rw [hy, sum_singleton, ← hx] at hct hcu
      exact hct.symm.trans hcu
    have hcode := Fintype.card_le_of_injective code hinj
    rw [Fintype.card_coe, Fintype.card_sigma] at hcode
    simp only [Fintype.card_fin] at hcode
    have hsum : (∑ b : Fin k, ((s b).val - 1)) + k = n := calc
      _ = (∑ b : Fin k, ((s b).val - 1)) + ∑ _b : Fin k, 1 := by simp
      _ = ∑ b : Fin k, ((s b).val - 1 + 1) := sum_add_distrib.symm
      _ = ∑ b : Fin k, (s b).val :=
        sum_congr rfl fun b _ => Nat.sub_add_cancel (hsPos b)
      _ = n := block_shape_sum_of_positive hs
    omega
  · have h := Finset.not_nonempty_iff_eq_empty.mp hP
    simp [h]

open scoped Classical in
lemma downward_baseline_feasible (n k : ℕ) (hkn : k ≤ n) (hk : 8 * n ≤ 11 * k + 2) :
    let w (t : (Fin (k + 1) → Fin (n + 1))) : ℚ := (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card
    let v (s : (Fin k → Fin (n + 1))) : ℚ := (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card
    let b (t : (Fin (k + 1) → Fin (n + 1))) (s : (Fin k → Fin (n + 1))) :=
      @ite ℚ ((0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)) (Classical.propDecidable _)
        (w t * v s / (∑ u, @ite ℚ ((0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = u).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((u) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)) (Classical.propDecidable _) (v u) 0)) 0
    ∀ s, ∑ t, b t s ≤ v s := by
  intro w v b
  apply proportional_baseline_capacity w v (fun t s => (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)) (n - k)
    (fun _ => Nat.cast_nonneg _)
  · intro t s h
    change (0 : ℚ) < ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card : ℚ)
    exact_mod_cast h.2.1
  · intro s
    convert outgoing_shape_degree_le (n := n) (k := k) s
  · intro t ht
    change (0 : ℚ) < ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card : ℚ) at ht
    change ((n - k : ℕ) : ℚ) * ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card : ℚ) ≤
      ∑ s : (Fin k → Fin (n + 1)), @ite ℚ ((0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)) (Classical.propDecidable _)
        ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card : ℚ) 0
    have hm := downward_source_mass_ge t (by exact_mod_cast ht) hkn hk
    rw [sum_filter] at hm
    convert hm

open scoped Classical in
lemma H2_high_ranks (n k : ℕ) (hkn : k ≤ n) (hk : 8 * n ≤ 11 * k + 2) :
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := b
  let v := a
  let E := fun t s => joins s t
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin k → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
    ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t) := by

  intro a b joins w v E c L m
  have ha : a = (fun s : (Fin k → Fin (n + 1)) => ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card : ℚ)) := by
    funext s
    exact congrArg (fun x : ℕ => (x : ℚ)) (block_shape_count_formula s).symm
  have hb : b = (fun t : (Fin (k + 1) → Fin (n + 1)) => ((univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card : ℚ)) := by
    funext t
    exact congrArg (fun x : ℕ => (x : ℚ)) (block_shape_count_formula t).symm
  have hE : E = fun t s => (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val) := by
    funext t s
    apply propext
    change (0 < a s ∧ 0 < b t ∧ _) ↔ (0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = s).card ∧ 0 < (univ.filter fun uu : {f : Fin n → Fin _ // Function.Surjective f} => (fun jj => (⟨(univ.filter fun ii => (uu).1 ii = jj).card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun ii => (uu).1 ii = jj))⟩ : Fin (n + 1))) = t).card ∧ ∃ gg : Fin (_ + 1) → Fin _, Monotone gg ∧ Function.Surjective gg ∧ ∀ jj, ((s) jj).val = ∑ ii ∈ univ.filter (fun ii => gg ii = jj), ((t) ii).val)
    simp only [ha, hb, Nat.cast_pos]
  have hc : ∀ s, L s ≤ v s := by
    simpa only [L, c, w, v, hE, ha, hb] using downward_baseline_feasible n k hkn hk
  refine ⟨1, le_rfl, fun _ => 0, fun _ _ _ => ?_, fun s => ?_⟩
  · simp [m]
  · simp only [m, mul_zero, sum_const_zero, zero_div, add_zero, sub_zero, mul_one, one_mul,
      min_eq_right (hc s)]
    rfl

end OMA.R_mo_515645_R1_H2_R1

namespace OMA.R_mo_515645_R1_H2_R1

open Finset

/- The remaining ranks 11k + 2 < 8n for n ≤ 34: a finite check. -/
open scoped Classical in
def H1 : Prop :=
  ∀ (n k : ℕ), k < n →
    (k + 1).factorial * Nat.stirlingSecond n (k + 1) ≤ k.factorial * Nat.stirlingSecond n k →
    11 * k + 2 < 8 * n → n ≤ 34 →
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := b
  let v := a
  let E := fun t s => joins s t
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin k → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
    ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t)

/- The remaining ranks 11k + 2 < 8n for n ≥ 35. -/
open scoped Classical in
def H2 : Prop :=
  ∀ (n k : ℕ), k < n →
    (k + 1).factorial * Nat.stirlingSecond n (k + 1) ≤ k.factorial * Nat.stirlingSecond n k →
    11 * k + 2 < 8 * n → 35 ≤ n →
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := b
  let v := a
  let E := fun t s => joins s t
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin k → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
    ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t)

theorem main : H1 → H2 → OMA.R_mo_515645_R1.H2 := by
  intro h1 h2 n k hkn hst
  by_cases hk : 8 * n ≤ 11 * k + 2
  · exact H2_high_ranks n k (le_of_lt hkn) hk
  · by_cases hn : n ≤ 34
    · exact h1 n k hkn hst (by omega) hn
    · exact h2 n k hkn hst (by omega) (by omega)

end OMA.R_mo_515645_R1_H2_R1
