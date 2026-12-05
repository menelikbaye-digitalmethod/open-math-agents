import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R2.H2.R3.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R2.H2.R3.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R1_H2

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

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R1.H2
  intro k p hk hp E hE
  classical
  haveI : NeZero p := ⟨by omega⟩
  have hcard : (E.image (fun x : ZMod p => x.val + 1)).card = E.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    have h : x.val = y.val := by simpa using hxy
    exact ZMod.val_injective p h
  rw [← hcard]
  apply od_r_le
  · intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    have := ZMod.val_lt x
    simp only [Finset.mem_Icc]
    omega
  · intro t ht hap
    obtain ⟨a, d, htc0, heq⟩ := hap
    have htc : t.encard = (k : ℕ∞) := htc0
    have mem : ∀ n : ℕ, n < k → a + n * d ∈ E.image (fun x : ZMod p => x.val + 1) := by
      intro n hn
      have hmt : a + n * d ∈ t := by
        rw [heq]
        exact ⟨n, by exact_mod_cast hn, by simp [smul_eq_mul]⟩
      exact Finset.mem_coe.mp (ht hmt)
    have hd : d ≠ 0 := by
      rintro rfl
      have hsub : t ⊆ {a} := by
        rw [heq]
        rintro x ⟨n, -, rfl⟩
        simp
      have h1 : t.encard ≤ ({a} : Set ℕ).encard := by
        first
          | exact Set.encard_le_encard hsub
          | exact Set.encard_le_card hsub
          | exact Set.encard_mono hsub
      rw [htc, Set.encard_singleton] at h1
      have : k ≤ 1 := by exact_mod_cast h1
      omega
    have bound : ∀ n, n < k → 1 ≤ a + n * d ∧ a + n * d ≤ p := by
      intro n hn
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (mem n hn)
      have := ZMod.val_lt x
      omega
    have h0 := bound 0 (by omega)
    have h1 := bound 1 (by omega)
    simp only [zero_mul, one_mul, add_zero] at h0 h1
    have hD : ((d : ℕ) : ZMod p) ≠ 0 := by
      intro h
      rw [CharP.cast_eq_zero_iff (ZMod p) p] at h
      have := Nat.le_of_dvd (by omega) h
      omega
    exfalso
    apply hE
    refine ⟨((a - 1 : ℕ) : ZMod p), ((d : ℕ) : ZMod p), hD, fun i hi => ?_⟩
    obtain ⟨x, hxE, hx⟩ := Finset.mem_image.mp (mem i hi)
    have hxv : x.val = (a - 1) + i * d := by omega
    have hxeq : x = ((a - 1 : ℕ) : ZMod p) + ((i : ℕ) : ZMod p) * ((d : ℕ) : ZMod p) := by
      have hc : ((x.val : ℕ) : ZMod p) = x := by
        first
          | exact ZMod.natCast_zmod_val x
          | exact ZMod.natCast_val_eq_self x
          | simp
      rw [← hc, hxv, Nat.cast_add, Nat.cast_mul]
    rw [← hxeq]
    exact hxE

end ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R1.H2 := ODStep_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R1_H2.leaf
