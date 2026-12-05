import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R3

-- Step Erdos142.erdos_142.variants.lower.R7.H1.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R7.H1.R3
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R7_H1_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden): basic facts about `Erdos142.r` (max AP-free subset of `[1, N]`). -/

private lemma od_free_empty (k : ℕ) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
  intro t ht hap
  have h0 : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
  subst h0
  obtain ⟨a, d, hc, -⟩ := hap
  rw [← hc]
  change Set.encard (∅ : Set ℕ) ≤ 1
  simp

private lemma od_free_mono {s t : Set ℕ} {l : ℕ∞} (h : t ⊆ s) (hs : s.IsAPOfLengthFree l) :
    t.IsAPOfLengthFree l :=
  fun u hu hap => hs u (hu.trans h) hap

private lemma od_ap_shift {t : Set ℕ} {l : ℕ∞} (c : ℕ) (h : t.IsAPOfLength l) :
    ((· + c) '' t).IsAPOfLength l := by
  obtain ⟨a, d, hcard, heq⟩ := h
  refine ⟨a + c, d, ?_, ?_⟩
  · rw [← hcard]
    first
    | exact (add_left_injective c).encard_image t
    | exact Function.Injective.encard_image (add_left_injective c) t
    | (change Set.encard _ = Set.encard _; exact (add_left_injective c).encard_image t)
  · rw [heq]
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, by simp only [smul_eq_mul]; ring⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨a + n • d, ⟨n, hn, rfl⟩, by simp only [smul_eq_mul]; ring⟩

private lemma od_r_le {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) : S.card ≤ Erdos142.r k N := by
  show S.card ≤ Set.IsAPOfLengthFree.maxCard k N
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro x ⟨T, hT, -, rfl⟩
    simpa using Finset.card_le_card hT
  · exact ⟨S, hS, hf, rfl⟩

private lemma od_r_leN (k N : ℕ) : Erdos142.r k N ≤ N := by
  show Set.IsAPOfLengthFree.maxCard k N ≤ _
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · exact ⟨0, ∅, Finset.empty_subset _, od_free_empty k, rfl⟩
  · rintro x ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS

private lemma od_r_mono (k : ℕ) {N N' : ℕ} (h : N ≤ N') : Erdos142.r k N ≤ Erdos142.r k N' := by
  show Set.IsAPOfLengthFree.maxCard k N ≤ _
  conv_lhs => unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · exact ⟨0, ∅, Finset.empty_subset _, od_free_empty k, rfl⟩
  · rintro x ⟨S, hS, hf, rfl⟩
    exact od_r_le (hS.trans (Finset.Icc_subset_Icc le_rfl h)) hf

private lemma od_r_add (k n m : ℕ) : Erdos142.r k (n + m) ≤ Erdos142.r k n + Erdos142.r k m := by
  show Set.IsAPOfLengthFree.maxCard k (n + m) ≤ _
  conv_lhs => unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · exact ⟨0, ∅, Finset.empty_subset _, od_free_empty k, rfl⟩
  · rintro x ⟨S, hS, hf, rfl⟩
    have hsplit : (S.filter (fun x => x ≤ n)).card + (S.filter (fun x => ¬ x ≤ n)).card = S.card := by
      first
      | exact Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ n)
      | exact Finset.filter_card_add_filter_neg_card_eq_card (fun x => x ≤ n)
      | exact Finset.card_filter_add_card_filter_compl (s := S) (fun x => x ≤ n)
    have h1 : (S.filter (fun x => x ≤ n)).card ≤ Erdos142.r k n := by
      apply od_r_le
      · intro x hx
        obtain ⟨hxS, hxn⟩ := Finset.mem_filter.mp hx
        have := Finset.mem_Icc.mp (hS hxS)
        exact Finset.mem_Icc.mpr ⟨this.1, hxn⟩
      · refine od_free_mono ?_ hf
        intro x hx
        exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
    have h2 : (S.filter (fun x => ¬ x ≤ n)).card ≤ Erdos142.r k m := by
      have hinj : Set.InjOn (fun x => x - n) ((S.filter (fun x => ¬ x ≤ n) : Finset ℕ) : Set ℕ) := by
        intro a ha b hb hab
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        simp only at hab
        omega
      rw [← Finset.card_image_of_injOn hinj]
      apply od_r_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have h := Finset.mem_filter.mp hx
        have := Finset.mem_Icc.mp (hS h.1)
        rw [Finset.mem_Icc]
        omega
      · intro t ht hap
        apply hf ((· + n) '' t)
        · rintro _ ⟨y, hy, rfl⟩
          have hy' := ht hy
          rw [Finset.coe_image] at hy'
          obtain ⟨x, hx, rfl⟩ := hy'
          have h := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
          have hx' : x - n + n = x := by omega
          show x - n + n ∈ (S : Set ℕ)
          rw [hx']
          exact Finset.mem_coe.mpr h.1
        · exact od_ap_shift n hap
    omega

private lemma od_r_mul (k q b : ℕ) : Erdos142.r k (q * b) ≤ q * Erdos142.r k b := by
  induction q with
  | zero => simpa using od_r_leN k 0
  | succ q ih =>
    rw [add_mul, one_mul, add_mul, one_mul]
    exact (od_r_add k _ _).trans (Nat.add_le_add_right ih _)

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3.H1
  intro k b N hk hb hbN
  have hda := Nat.div_add_mod N b
  have hml := Nat.mod_lt N hb
  have h1 : N ≤ (N / b + 1) * b := by
    rw [add_mul, one_mul, mul_comm]
    generalize b * (N / b) = A at hda ⊢
    generalize N % b = R at hda hml ⊢
    omega
  have h2 : (N / b + 1) * b ≤ 2 * N := by
    rw [add_mul, one_mul, mul_comm]
    generalize b * (N / b) = A at hda ⊢
    generalize N % b = R at hda hml ⊢
    omega
  have h3 : Erdos142.r k N ≤ (N / b + 1) * Erdos142.r k b := (od_r_mono k h1).trans (od_r_mul k _ b)
  calc Erdos142.r k N * b ≤ (N / b + 1) * Erdos142.r k b * b := Nat.mul_le_mul_right _ h3
    _ = ((N / b + 1) * b) * Erdos142.r k b := by ring
    _ ≤ 2 * N * Erdos142.r k b := Nat.mul_le_mul_right _ h2

end ODStep_Erdos142_erdos_142_variants_lower_R7_H1_R3_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3.H1 := ODStep_Erdos142_erdos_142_variants_lower_R7_H1_R3_H1.leaf
