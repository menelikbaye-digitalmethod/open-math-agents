import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R2_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R31.H2.R1.H2.R2.H2.R1.H1
-- Credit: @zyuze7443-design

namespace OMA.P_Erdos142_R31_H1

open Erdos142 Finset

private lemma no_ap_of_val_le {N k : ℕ} [NeZero (2 * N)] (hN : 1 ≤ N) (hk : 5 ≤ k)
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 1 N) (hS_free : (S : Set ℕ).IsAPOfLengthFree k)
    (a d : ZMod (2 * N)) (hd0 : 0 < d.val) (hdN : d.val ≤ N)
    (hmem : ∀ n < k, ∃ x ∈ S, (x : ZMod (2 * N)) = a + n • d) : False := by
  have hval_mem : ∀ n < k, (a + n • d).val ∈ S := by
    intro n hn
    obtain ⟨x, hxS, hxEq⟩ := hmem n hn
    have hx_Icc : x ∈ Finset.Icc 1 N := hS_sub hxS
    rw [Finset.mem_Icc] at hx_Icc
    have hx_lt : x < 2 * N := by omega
    rw [← hxEq, ZMod.val_natCast_of_lt hx_lt]
    exact hxS
  have hval_bounds : ∀ n < k, 1 ≤ (a + n • d).val ∧ (a + n • d).val ≤ N := by
    intro n hn
    have hmemS : (a + n • d).val ∈ S := hval_mem n hn
    have hIcc : (a + n • d).val ∈ Finset.Icc 1 N := hS_sub hmemS
    exact Finset.mem_Icc.mp hIcc
  have hlin : ∀ n < k, (a + n • d).val = a.val + n * d.val := by
    intro n
    induction n with
    | zero =>
      intro _
      simp
    | succ n ih =>
      intro hns
      have ihn : (a + n • d).val = a.val + n * d.val := ih (by omega)
      have hb_n := hval_bounds n (by omega)
      have hb_s := hval_bounds (n + 1) hns
      have hrew : a + (n + 1) • d = (a + n • d) + d := by
        rw [add_nsmul, one_nsmul, add_assoc]
      rw [hrew, ZMod.val_add] at hb_s ⊢
      set s := (a + n • d).val + d.val
      have hs_le : s ≤ 2 * N := by omega
      have hs_ge : 2 ≤ s := by omega
      have hs_le_N : s ≤ N := by
        by_contra hgt
        push Not at hgt
        have hlt_2N : s < 2 * N := by
          by_contra hge
          have heq_2N : s = 2 * N := by omega
          rw [heq_2N, Nat.mod_self] at hb_s
          omega
        rw [Nat.mod_eq_of_lt hlt_2N] at hb_s
        omega
      have hs_lt_2N : s < 2 * N := by omega
      rw [Nat.mod_eq_of_lt hs_lt_2N]
      dsimp [s]
      rw [ihn]
      ring
  let u : Set ℕ := {a.val + n • d.val | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))}
  have hu_sub : u ⊆ (S : Set ℕ) := by
    rintro y ⟨n, hn, rfl⟩
    have hn' : n < k := by exact_mod_cast hn
    have hval := hval_mem n hn'
    rw [hlin n hn'] at hval
    simpa [smul_eq_mul] using hval
  have hu_card : ENat.card u = (k : ℕ∞) := by
    let f : Fin k → u := fun n =>
      ⟨a.val + n.1 * d.val, n.1, by exact_mod_cast n.2, by simp [smul_eq_mul]⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun i j hij => ?_, fun ⟨y, n, hn, hny⟩ => ?_⟩
      · have hij' : a.val + i.1 * d.val = a.val + j.1 * d.val := congrArg Subtype.val hij
        have hmul : i.1 * d.val = j.1 * d.val := add_left_cancel hij'
        exact Fin.ext (mul_right_cancel₀ (Nat.ne_of_gt hd0) hmul)
      · have hn' : n < k := by exact_mod_cast hn
        refine ⟨⟨n, hn'⟩, Subtype.ext ?_⟩
        simpa [f, smul_eq_mul] using hny
    calc
      ENat.card u = ENat.card (Fin k) := ENat.card_congr (Equiv.ofBijective f hf_bij).symm
      _ = (k : ℕ∞) := by simp
  have hu_AP : u.IsAPOfLength (k : ℕ∞) := ⟨a.val, d.val, hu_card, rfl⟩
  have hk_le : (k : ℕ∞) ≤ 1 := hS_free u hu_sub hu_AP
  have hk_nat : k ≤ 1 := by exact_mod_cast hk_le
  omega

end OMA.P_Erdos142_R31_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R2_H2_R1.H1 := by
  intro k i hk
  set N : ℕ := 2 ^ i
  have hN_pos : 1 ≤ N := Nat.one_le_two_pow
  have : NeZero (2 * N) := ⟨by omega⟩
  let C : Set ℕ :=
    {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hC_ne : C.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro t ht hAP
    have hte : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    rw [hte] at hAP
    exact False.elim (Set.not_isAPOfLength_empty (by exact_mod_cast (by omega : 0 < k)) hAP)
  have hC_bdd : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro m ⟨S, hS_sub, _, rfl⟩
    calc
      S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS_sub
      _ = N := by rw [Nat.card_Icc]; omega
  have hr_mem : Erdos142.r k N ∈ C := Nat.sSup_mem hC_ne hC_bdd
  obtain ⟨S, hS_sub, hS_free, hS_card⟩ := hr_mem
  let A : Finset (ZMod (2 * N)) := S.image (Nat.cast : ℕ → ZMod (2 * N))
  have hA_card : A.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxI := Finset.mem_Icc.mp (hS_sub hx)
    have hyI := Finset.mem_Icc.mp (hS_sub hy)
    have hmod : x % (2 * N) = y % (2 * N) := (ZMod.natCast_eq_natCast_iff' x y (2 * N)).mp hxy
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    exact hmod
  refine ⟨A, ?_, by rw [hA_card, hS_card]⟩
  intro t ht ⟨a, d, hcard, heq⟩
  exfalso
  by_cases hd : d = 0
  · have hsub : Subsingleton t := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      obtain ⟨nx, _, hnx⟩ := (congrArg (fun s : Set (ZMod (2 * N)) => x.1 ∈ s) heq).mp x.2
      obtain ⟨ny, _, hny⟩ := (congrArg (fun s : Set (ZMod (2 * N)) => y.1 ∈ s) heq).mp y.2
      rw [← hnx, ← hny, hd]
      simp
    have hle1 : ENat.card t ≤ 1 := @ENat.card_le_one t hsub
    rw [hcard] at hle1
    have hk_le : k ≤ 1 := by exact_mod_cast hle1
    omega
  · have hd0 : 0 < d.val := by
      apply Nat.pos_of_ne_zero
      intro hval0
      exact hd ((ZMod.val_eq_zero d).mp hval0)
    have hmem : ∀ n < k, ∃ x ∈ S, (x : ZMod (2 * N)) = a + n • d := by
      intro n hn
      have hnt : a + n • d ∈ t := by
        rw [heq]
        exact ⟨n, by exact_mod_cast hn, rfl⟩
      have hnA : a + n • d ∈ A := ht hnt
      simpa [A] using hnA
    by_cases hdN : d.val ≤ N
    · exact OMA.P_Erdos142_R31_H1.no_ap_of_val_le hN_pos hk hS_sub hS_free a d hd0 hdN hmem
    · have : NeZero d := ⟨hd⟩
      have hd_lt : d.val < 2 * N := ZMod.val_lt d
      have hd_neg_val : (-d).val = 2 * N - d.val := ZMod.val_neg_of_ne_zero d
      have hd'0 : 0 < (-d).val := by omega
      have hd'N : (-d).val ≤ N := by omega
      have hmem' : ∀ n < k, ∃ x ∈ S, (x : ZMod (2 * N)) = (a + (k - 1) • d) + n • (-d) := by
        intro n hn
        obtain ⟨x, hxS, hxEq⟩ := hmem (k - 1 - n) (by omega)
        refine ⟨x, hxS, ?_⟩
        rw [hxEq]
        have hsum : (k - 1 - n) + n = k - 1 := Nat.sub_add_cancel (by omega)
        apply eq_of_sub_eq_zero
        calc
          a + (k - 1 - n) • d - (a + (k - 1) • d + n • (-d))
              = (k - 1 - n) • d + n • d - (k - 1) • d := by
                rw [smul_neg]
                abel
          _ = ((k - 1 - n) + n) • d - (k - 1) • d := by rw [← add_nsmul]
          _ = 0 := by rw [hsum, sub_self]
      exact OMA.P_Erdos142_R31_H1.no_ap_of_val_le hN_pos hk hS_sub hS_free
        (a + (k - 1) • d) (-d) hd'0 hd'N hmem'
