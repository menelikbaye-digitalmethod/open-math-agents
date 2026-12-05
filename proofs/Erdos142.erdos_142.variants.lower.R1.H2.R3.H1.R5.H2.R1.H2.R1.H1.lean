import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1_H2_R1
import Mathlib

-- Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R5.H2.R1.H2.R1.H1
-- Credit: @TheBarLab

/-!
# Proof of Varnavides Interval Supersaturation via Bertrand Prime Embedding

We prove `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1_H2_R1.H1` by:
1. Choosing a Bertrand prime `p ∈ (2 * k * N, 4 * k * N]` and embedding `D ⊆ Icc 1 N` injectively
   as `A = D.image (Nat.cast : ℕ → ZMod p)`;
2. Proving no-wraparound `|AP_k^*(A)| ≤ 2 * edges D` (forward and reverse integer `k`-APs);
3. Applying Varnavides affine subprogression averaging in `ZMod p` at scale `L ≤ 2 * k * N < p`.
-/

namespace OMA.R_Erdos142_R5_H2_R1_H2_R1_H1Helper

open Finset
open scoped Classical

lemma nat_cast_injOn_Icc {p N : ℕ} (hp : N < p) :
    Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.Icc 1 N : Set ℕ) := by
  have : NeZero p := ⟨by omega⟩
  intro x hx y hy heq
  have hxN : x < p := lt_of_le_of_lt (Finset.mem_Icc.mp (Finset.mem_coe.mp hx)).2 hp
  have hyN : y < p := lt_of_le_of_lt (Finset.mem_Icc.mp (Finset.mem_coe.mp hy)).2 hp
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt hyN] at hval
  exact hval

lemma varnavides_zmod {k p L M : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hL2 : 2 ≤ L) (hLp : L ≤ p)
    (hM : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 L →
      (∀ a d : ℕ, 0 < d → ∃ i : Fin k, a + i.val * d ∉ S) → S.card ≤ M)
    (A : Finset (ZMod p)) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (p - 1) * L * A.card ≤
      (p - 1) * p * M +
        L ^ 3 * (univ.filter fun u : ZMod p × ZMod p =>
          u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A).card := by
  have : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let Pairs : Finset (ZMod p × ZMod p) := univ ×ˢ ((univ : Finset (ZMod p)).erase 0)
  have hPairs_card : Pairs.card = p * (p - 1) := by
    dsimp only [Pairs]
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card]
  let S : ZMod p × ZMod p → Finset ℕ :=
    fun q => (Finset.Icc 1 L).filter (fun j => q.1 + (j : ZMod p) * q.2 ∈ A)
  have hsum : ∑ q ∈ Pairs, (S q).card = (p - 1) * L * A.card := by
    simp_rw [S, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.Icc 1 L,
        ∑ q ∈ Pairs, (if q.1 + (j : ZMod p) * q.2 ∈ A then 1 else 0) = (p - 1) * A.card := by
      intro j _
      dsimp only [Pairs]
      rw [Finset.sum_product_right]
      have hinner2 : ∀ y ∈ (univ : Finset (ZMod p)).erase 0,
          ∑ x : ZMod p, (if x + (j : ZMod p) * y ∈ A then 1 else 0) = A.card := by
        intro y _
        rw [← Finset.card_filter]
        have hbij : (univ.filter fun x : ZMod p => x + (j : ZMod p) * y ∈ A) =
            A.image (fun z => z - (j : ZMod p) * y) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro h; exact ⟨x + (j : ZMod p) * y, h, by ring⟩
          · rintro ⟨z, hz, rfl⟩; simpa [sub_add_cancel] using hz
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => by linear_combination h)]
      rw [Finset.sum_congr rfl hinner2, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
    have hLsub : L + 1 - 1 = L := by omega
    rw [hLsub]
    ring
  let Rich : Finset (ZMod p × ZMod p) := Pairs.filter (fun q => M < (S q).card)
  have hsplit : (p - 1) * L * A.card ≤ (p - 1) * p * M + L * Rich.card := by
    have h1 : ∑ q ∈ Pairs, (S q).card =
        ∑ q ∈ Rich, (S q).card + ∑ q ∈ Pairs.filter (fun q => ¬ M < (S q).card), (S q).card :=
      (Finset.sum_filter_add_sum_filter_not Pairs (fun q => M < (S q).card) _).symm
    have h2 : ∑ q ∈ Rich, (S q).card ≤ Rich.card * L := by
      calc ∑ q ∈ Rich, (S q).card
          ≤ ∑ _q ∈ Rich, L := Finset.sum_le_sum fun q _ => by
            calc (S q).card ≤ (Finset.Icc 1 L).card := Finset.card_filter_le _ _
              _ = L := by rw [Nat.card_Icc]; omega
        _ = Rich.card * L := by rw [Finset.sum_const, smul_eq_mul]
    have h3 : ∑ q ∈ Pairs.filter (fun q => ¬ M < (S q).card), (S q).card ≤ (p - 1) * p * M := by
      calc ∑ q ∈ Pairs.filter (fun q => ¬ M < (S q).card), (S q).card
          ≤ ∑ _q ∈ Pairs.filter (fun q => ¬ M < (S q).card), M :=
            Finset.sum_le_sum fun q hq => not_lt.mp (Finset.mem_filter.mp hq).2
        _ = (Pairs.filter (fun q => ¬ M < (S q).card)).card * M := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Pairs.card * M := Nat.mul_le_mul_right M (Finset.card_filter_le _ _)
        _ = (p - 1) * p * M := by rw [hPairs_card]; ring
    rw [hsum] at h1
    have : Rich.card * L = L * Rich.card := Nat.mul_comm _ _
    omega
  let APs : Finset (ZMod p × ZMod p) :=
    univ.filter fun u : ZMod p × ZMod p =>
      u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A
  have hex_ap : ∀ q ∈ Rich,
      ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ S q := by
    intro q hq
    have hgt : M < (S q).card := (Finset.mem_filter.mp hq).2
    by_contra hno
    push Not at hno
    have hle := hM (S q) (Finset.filter_subset _ _) hno
    omega
  let witness : ZMod p × ZMod p → ℕ × ℕ := fun q =>
    if hq : q ∈ Rich then
      (Classical.choose (hex_ap q hq), Classical.choose (Classical.choose_spec (hex_ap q hq)))
    else (0, 1)
  have hwit_spec : ∀ q (hq : q ∈ Rich),
      0 < (witness q).2 ∧ ∀ i : Fin k, (witness q).1 + i.val * (witness q).2 ∈ S q := by
    intro q hq
    simp only [witness, dif_pos hq]
    exact Classical.choose_spec (Classical.choose_spec (hex_ap q hq))
  let f : ZMod p × ZMod p → ZMod p × ZMod p := fun q =>
    (q.1 + ((witness q).1 : ZMod p) * q.2, ((witness q).2 : ZMod p) * q.2)
  have hf_maps : ∀ q ∈ Rich, f q ∈ APs := by
    intro q hq
    obtain ⟨hd_pos, hmem⟩ := hwit_spec q hq
    have hq_pairs : q ∈ Pairs := (Finset.mem_filter.mp hq).1
    have hq2_ne : q.2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hq_pairs).2).1
    have ha_mem : (witness q).1 ∈ Finset.Icc 1 L := by
      simpa using (Finset.mem_filter.mp (hmem ⟨0, by omega⟩)).1
    have ha1_mem : (witness q).1 + (witness q).2 ∈ Finset.Icc 1 L := by
      simpa using (Finset.mem_filter.mp (hmem ⟨1, by omega⟩)).1
    have ha1 : 1 ≤ (witness q).1 := (Finset.mem_Icc.mp ha_mem).1
    have ha1_le : (witness q).1 + (witness q).2 ≤ L := (Finset.mem_Icc.mp ha1_mem).2
    have hd_lt_p : (witness q).2 < p := by omega
    have hd_ne : ((witness q).2 : ZMod p) ≠ 0 := by
      intro hz
      have hle := Nat.le_of_dvd hd_pos ((ZMod.natCast_eq_zero_iff _ _).mp hz)
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero hd_ne hq2_ne, ?_⟩
    intro i
    have hi_mem : q.1 + (((witness q).1 + i.val * (witness q).2 : ℕ) : ZMod p) * q.2 ∈ A :=
      (Finset.mem_filter.mp (hmem i)).2
    have heq : (f q).1 + (i.val : ZMod p) * (f q).2 =
        q.1 + (((witness q).1 + i.val * (witness q).2 : ℕ) : ZMod p) * q.2 := by
      dsimp only [f]; push_cast; ring
    rw [heq]
    exact hi_mem
  have hfiber : ∀ u ∈ APs, (Rich.filter (fun q => f q = u)).card ≤ L ^ 2 := by
    intro u _
    let g : ℕ × ℕ → ZMod p × ZMod p := fun ad =>
      (u.1 - (ad.1 : ZMod p) * ((ad.2 : ZMod p)⁻¹ * u.2), (ad.2 : ZMod p)⁻¹ * u.2)
    have hsub : Rich.filter (fun q => f q = u) ⊆ (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).image g := by
      intro q hq
      obtain ⟨hqR, hfq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hd_pos, hmem⟩ := hwit_spec q hqR
      have ha_mem : (witness q).1 ∈ Finset.Icc 1 L := by
        simpa using (Finset.mem_filter.mp (hmem ⟨0, by omega⟩)).1
      have ha1_mem : (witness q).1 + (witness q).2 ∈ Finset.Icc 1 L := by
        simpa using (Finset.mem_filter.mp (hmem ⟨1, by omega⟩)).1
      have ha1 : 1 ≤ (witness q).1 := (Finset.mem_Icc.mp ha_mem).1
      have ha1_le : (witness q).1 + (witness q).2 ≤ L := (Finset.mem_Icc.mp ha1_mem).2
      have hd_mem : (witness q).2 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨hd_pos, by omega⟩
      have hd_lt_p : (witness q).2 < p := by omega
      have hd_ne : ((witness q).2 : ZMod p) ≠ 0 := by
        intro hz
        have hle := Nat.le_of_dvd hd_pos ((ZMod.natCast_eq_zero_iff _ _).mp hz)
        omega
      refine Finset.mem_image.mpr ⟨witness q, Finset.mem_product.mpr ⟨ha_mem, hd_mem⟩, ?_⟩
      have hu1 : q.1 + ((witness q).1 : ZMod p) * q.2 = u.1 := congrArg Prod.fst hfq
      have hu2 : ((witness q).2 : ZMod p) * q.2 = u.2 := congrArg Prod.snd hfq
      have hq2_eq : ((witness q).2 : ZMod p)⁻¹ * u.2 = q.2 := by
        rw [← hu2, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
      have hq1_eq : u.1 - ((witness q).1 : ZMod p) * (((witness q).2 : ZMod p)⁻¹ * u.2) = q.1 := by
        rw [hq2_eq, ← hu1]; ring
      exact Prod.ext hq1_eq hq2_eq
    calc (Rich.filter (fun q => f q = u)).card
        ≤ ((Finset.Icc 1 L ×ˢ Finset.Icc 1 L).image g).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).card := Finset.card_image_le
      _ = L ^ 2 := by
          rw [Finset.card_product, Nat.card_Icc]
          have : L + 1 - 1 = L := by omega
          rw [this, sq]
  have hRich_le : Rich.card ≤ APs.card * L ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise hf_maps]
    calc ∑ u ∈ APs, (Rich.filter (fun q => f q = u)).card
        ≤ ∑ _u ∈ APs, L ^ 2 := Finset.sum_le_sum hfiber
      _ = APs.card * L ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
  have hmulL : L * Rich.card ≤ L ^ 3 * APs.card := by
    calc L * Rich.card ≤ L * (APs.card * L ^ 2) := Nat.mul_le_mul_left L hRich_le
      _ = L ^ 3 * APs.card := by ring
  exact hsplit.trans (Nat.add_le_add_left hmulL _)

lemma zmod_aps_le_two_edges {k N p : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hN : 1 ≤ N)
    (hlt : 2 * k * N < p) {D : Finset ℕ} (hDI : D ⊆ Finset.Icc 1 N) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    let A := D.image (Nat.cast : ℕ → ZMod p)
    (univ.filter fun u : ZMod p × ZMod p =>
      u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A).card ≤
    2 * ((D ×ˢ D).filter fun q =>
      q.1 < q.2 ∧ ∀ i < k, q.1 + i * (q.2 - q.1) ∈ D).card := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hNp : N < p := by nlinarith
  let A : Finset (ZMod p) := D.image (Nat.cast : ℕ → ZMod p)
  let APs : Finset (ZMod p × ZMod p) :=
    univ.filter fun u : ZMod p × ZMod p =>
      u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A
  let Edges : Finset (ℕ × ℕ) :=
    (D ×ˢ D).filter fun q => q.1 < q.2 ∧ ∀ i < k, q.1 + i * (q.2 - q.1) ∈ D
  let fwd : ℕ × ℕ → ZMod p × ZMod p := fun q => ((q.1 : ZMod p), ((q.2 - q.1 : ℕ) : ZMod p))
  let rev : ℕ × ℕ → ZMod p × ZMod p := fun q =>
    (((q.1 + (k - 1) * (q.2 - q.1) : ℕ) : ZMod p), -((q.2 - q.1 : ℕ) : ZMod p))
  have hsub : APs ⊆ Edges.image fwd ∪ Edges.image rev := by
    intro u hu
    obtain ⟨_, hu2, hall⟩ := Finset.mem_filter.mp hu
    have hex : ∀ j : Fin k, ∃ x ∈ D, (x : ZMod p) = u.1 + (j.val : ZMod p) * u.2 := fun j => by
      obtain ⟨x, hxD, hxeq⟩ := Finset.mem_image.mp (hall j)
      exact ⟨x, hxD, hxeq⟩
    choose x hxD hxeq using hex
    let j0 : Fin k := ⟨0, by omega⟩
    let j1 : Fin k := ⟨1, by omega⟩
    have hx0_le : x j0 ≤ N := (Finset.mem_Icc.mp (hDI (hxD j0))).2
    have hx1_le : x j1 ≤ N := (Finset.mem_Icc.mp (hDI (hxD j1))).2
    have h0eq : (x j0 : ZMod p) = u.1 := by simpa [j0] using hxeq j0
    have h1eq : (x j1 : ZMod p) = u.1 + u.2 := by simpa [j1] using hxeq j1
    have hne01 : x j0 ≠ x j1 := by
      intro h
      have hcast : (x j0 : ZMod p) = (x j1 : ZMod p) := congrArg Nat.cast h
      rw [h0eq, h1eq] at hcast
      exact hu2 (by linear_combination -hcast)
    rcases Nat.lt_or_gt_of_ne hne01 with hlt01 | hgt01
    · apply Finset.mem_union_left
      let step := x j1 - x j0
      have hstep_le : step ≤ N := by omega
      have hstep_cast : (step : ZMod p) = u.2 := by
        have hadd : x j0 + step = x j1 := by omega
        have hcast : (x j0 : ZMod p) + (step : ZMod p) = (x j1 : ZMod p) := by
          rw [← Nat.cast_add, hadd]
        rw [h0eq, h1eq] at hcast
        linear_combination hcast
      refine Finset.mem_image.mpr ⟨(x j0, x j1), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hxD j0, hxD j1⟩, hlt01, ?_⟩, ?_⟩
      · intro i hi
        let ji : Fin k := ⟨i, hi⟩
        have hsum_lt : x j0 + i * step < p := by
          have hm : i * step ≤ k * N := Nat.mul_le_mul hi.le hstep_le
          nlinarith
        have hxi_lt : x ji < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hDI (hxD ji))).2 hNp
        have hcast_eq : ((x j0 + i * step : ℕ) : ZMod p) = (x ji : ZMod p) := by
          push_cast; rw [h0eq, hstep_cast, hxeq ji]
        have hval := congrArg ZMod.val hcast_eq
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt,
          Nat.mod_eq_of_lt hxi_lt] at hval
        rw [hval]
        exact hxD ji
      · exact Prod.ext h0eq hstep_cast
    · apply Finset.mem_union_right
      let step := x j0 - x j1
      have hstep_le : step ≤ N := by omega
      have hstep_cast : (step : ZMod p) = -u.2 := by
        have hadd : x j1 + step = x j0 := by omega
        have hcast : (x j1 : ZMod p) + (step : ZMod p) = (x j0 : ZMod p) := by
          rw [← Nat.cast_add, hadd]
        rw [h0eq, h1eq] at hcast
        linear_combination hcast
      let jk : Fin k := ⟨k - 1, by omega⟩
      let jk1 : Fin k := ⟨k - 2, by omega⟩
      have hxk_le : x jk ≤ N := (Finset.mem_Icc.mp (hDI (hxD jk))).2
      have hstep_eq : x jk + step = x jk1 := by
        have hsum_lt : x jk + step < p := by nlinarith
        have hxk1_lt : x jk1 < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hDI (hxD jk1))).2 hNp
        have hcast_eq : ((x jk + step : ℕ) : ZMod p) = (x jk1 : ZMod p) := by
          push_cast; rw [hxeq jk, hxeq jk1, hstep_cast]
          have h1 : ((jk1.val : ℕ) : ZMod p) + 1 = ((jk.val : ℕ) : ZMod p) := by
            have hnat : jk1.val + 1 = jk.val := by dsimp [jk, jk1]; omega
            rw [← Nat.cast_one, ← Nat.cast_add, hnat]
          linear_combination -u.2 * h1
        have hval := congrArg ZMod.val hcast_eq
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt,
          Nat.mod_eq_of_lt hxk1_lt] at hval
        exact hval
      have hlt_rev : x jk < x jk1 := by omega
      have hdiff_rev : x jk1 - x jk = step := by omega
      refine Finset.mem_image.mpr ⟨(x jk, x jk1), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hxD jk, hxD jk1⟩, hlt_rev, ?_⟩, ?_⟩
      · intro i hi
        rw [hdiff_rev]
        let r : Fin k := ⟨k - 1 - i, by omega⟩
        have hsum_lt : x jk + i * step < p := by
          have hm : i * step ≤ k * N := Nat.mul_le_mul hi.le hstep_le
          nlinarith
        have hxr_lt : x r < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hDI (hxD r))).2 hNp
        have hcast_eq : ((x jk + i * step : ℕ) : ZMod p) = (x r : ZMod p) := by
          push_cast; rw [hxeq jk, hxeq r, hstep_cast]
          have hr_cast : ((r.val : ℕ) : ZMod p) + (i : ZMod p) = ((jk.val : ℕ) : ZMod p) := by
            have hnat : r.val + i = jk.val := by dsimp [r, jk]; omega
            rw [← Nat.cast_add, hnat]
          linear_combination -u.2 * hr_cast
        have hval := congrArg ZMod.val hcast_eq
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt,
          Nat.mod_eq_of_lt hxr_lt] at hval
        rw [hval]
        exact hxD r
      · dsimp only [rev]
        rw [hdiff_rev]
        refine Prod.ext ?_ (by rw [hstep_cast]; ring)
        push_cast
        rw [hxeq jk, hstep_cast]
        dsimp only [jk]
        ring
  calc APs.card
      ≤ (Edges.image fwd ∪ Edges.image rev).card := Finset.card_le_card hsub
    _ ≤ (Edges.image fwd).card + (Edges.image rev).card := Finset.card_union_le _ _
    _ ≤ Edges.card + Edges.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * Edges.card := by ring

theorem varnavides_interval_edges :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1_H2_R1.H1 := by
  intro k N L M hk hN hL2 hLle hM D hDI
  obtain ⟨p, hp, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * k * N) (Nat.mul_ne_zero (by omega) (by omega))
  have hNp : N < p := by nlinarith
  have hLp : L ≤ p := by omega
  letI : NeZero p := ⟨hp.ne_zero⟩
  let A : Finset (ZMod p) := D.image (Nat.cast : ℕ → ZMod p)
  have hAcard : A.card = D.card :=
    Finset.card_image_of_injOn ((nat_cast_injOn_Icc hNp).mono (Finset.coe_subset.mpr hDI))
  have hv := varnavides_zmod hp hk hL2 hLp hM A
  have hed := zmod_aps_le_two_edges hp hk hN hlt hDI
  rw [hAcard] at hv
  set E := ((D ×ˢ D).filter fun q => q.1 < q.2 ∧ ∀ i < k, q.1 + i * (q.2 - q.1) ∈ D).card
  have hcomb : (p - 1) * L * D.card ≤ (p - 1) * p * M + L ^ 3 * (2 * E) :=
    hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hed) _)
  have hp_le : p ≤ 4 * k * N := by linarith
  have h2kN_le : 2 * k * N ≤ p - 1 := by omega
  have hp1_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hmul : (p - 1) * (2 * k * N * L * D.card) ≤
      (p - 1) * (8 * k ^ 2 * N ^ 2 * M + 2 * L ^ 3 * E) := by
    calc (p - 1) * (2 * k * N * L * D.card)
        = (2 * k * N) * ((p - 1) * L * D.card) := by ring
      _ ≤ (2 * k * N) * ((p - 1) * p * M + L ^ 3 * (2 * E)) := Nat.mul_le_mul_left _ hcomb
      _ = (p - 1) * (2 * k * N * p * M) + (2 * k * N) * (2 * L ^ 3 * E) := by ring
      _ ≤ (p - 1) * (2 * k * N * (4 * k * N) * M) + (p - 1) * (2 * L ^ 3 * E) := by
          apply Nat.add_le_add
          · exact Nat.mul_le_mul_left (p - 1)
              (Nat.mul_le_mul_right M (Nat.mul_le_mul_left (2 * k * N) hp_le))
          · exact Nat.mul_le_mul_right (2 * L ^ 3 * E) h2kN_le
      _ = (p - 1) * (8 * k ^ 2 * N ^ 2 * M + 2 * L ^ 3 * E) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hp1_pos

end OMA.R_Erdos142_R5_H2_R1_H2_R1_H1Helper

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos142_R5_H2_R1_H2_R1_H1Helper.varnavides_interval_edges
