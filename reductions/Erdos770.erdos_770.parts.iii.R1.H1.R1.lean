import OMAReductions.R_Erdos770_erdos_770_parts_iii_R1
import Mathlib

/-!
Reduced positive fractions with numerator and denominator at most 362
have distinct residues when the prime modulus is at least 2^17. If a
subgroup contains the first 362 units, it therefore contains at least
79951 elements. The remaining subgroups are split by their index.

The reduced-fraction argument develops the counting suggestion in
@kumagi's note #437119 into a uniform certificate for small subgroups.
-/

namespace OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R1

private abbrev ReducedBox (B : ℕ) :=
  {ab : Fin B × Fin B // (ab.1.val + 1).Coprime (ab.2.val + 1)}

private theorem card_bound_of_all_small {q B : ℕ} (hq : q.Prime)
    (hB : B < q) (hSq : B ^ 2 < q) (H : Subgroup (ZMod q)ˣ)
    (hsmall : ∀ a : (ZMod q)ˣ, (a : ZMod q).val ≤ B → a ∈ H) :
    Nat.card (ReducedBox B) ≤ Nat.card H := by
  let : Fact q.Prime := ⟨hq⟩
  let v : Fin B → (ZMod q)ˣ := fun a =>
    Units.mk0 (↑(a.val + 1) : ZMod q) (by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff (a.val + 1) q).mp hz
      exact (not_le_of_gt (by omega : a.val + 1 < q))
        (Nat.le_of_dvd (by omega) hd))
  have vm (a : Fin B) : v a ∈ H :=
    hsmall (v a) (by
      change ((↑(a.val + 1) : ZMod q)).val ≤ B
      rw [ZMod.val_natCast_of_lt (by omega : a.val + 1 < q)]
      omega)
  let f : ReducedBox B → H := fun ab =>
    ⟨v ab.val.1 * (v ab.val.2)⁻¹, H.mul_mem (vm _) (H.inv_mem (vm _))⟩
  refine Nat.card_le_card_of_injective f ?_
  intro ab cd h
  have hv : v ab.val.1 * v cd.val.2 = v cd.val.1 * v ab.val.2 := by
    have he := congrArg Subtype.val h
    change v ab.val.1 * (v ab.val.2)⁻¹ = v cd.val.1 * (v cd.val.2)⁻¹ at he
    calc
      _ = (v ab.val.1 * (v ab.val.2)⁻¹) * (v ab.val.2 * v cd.val.2) := by group
      _ = (v cd.val.1 * (v cd.val.2)⁻¹) * (v ab.val.2 * v cd.val.2) := by rw [he]
      _ = _ := by
        rw [mul_comm (v ab.val.2) (v cd.val.2)]
        group
  have hm := congrArg (fun x : (ZMod q)ˣ => (x : ZMod q)) hv
  change (↑(ab.val.1.val + 1) : ZMod q) * ↑(cd.val.2.val + 1) =
    ↑(cd.val.1.val + 1) * ↑(ab.val.2.val + 1) at hm
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff'] at hm
  have mul_lt (a b : Fin B) : (a.val + 1) * (b.val + 1) < q :=
    (Nat.mul_le_mul (Nat.succ_le_of_lt a.isLt) (Nat.succ_le_of_lt b.isLt)).trans_lt
      (by simpa [pow_two] using hSq)
  have hl : (ab.val.1.val + 1) * (cd.val.2.val + 1) < q :=
    mul_lt _ _
  have hr : (cd.val.1.val + 1) * (ab.val.2.val + 1) < q :=
    mul_lt _ _
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] at hm
  have had : ab.val.1.val + 1 ∣ cd.val.1.val + 1 :=
    ab.property.dvd_of_dvd_mul_right (hm ▸ dvd_mul_right _ _)
  have hda : cd.val.1.val + 1 ∣ ab.val.1.val + 1 :=
    cd.property.dvd_of_dvd_mul_right (hm.symm ▸ dvd_mul_right _ _)
  have ha := Nat.dvd_antisymm had hda
  rw [ha] at hm
  have hb := Nat.eq_of_mul_eq_mul_left (by omega : 0 < cd.val.1.val + 1) hm
  exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem reduced_box_362 : Nat.card (ReducedBox 362) = 79951 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-- The remaining index-two subgroups. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 159902 < q → ∀ H : Subgroup (ZMod q)ˣ, H.index = 2 →
    79951 ≤ Nat.card H →
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ 21 / 5 * Real.log q ^ 2

/-- The remaining subgroups of index at least three. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 159902 < q → ∀ H : Subgroup (ZMod q)ˣ, 3 ≤ H.index →
    79951 ≤ Nat.card H →
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ 21 / 5 * Real.log q ^ 2

private theorem log_bound_362 {q : ℕ} (hlo : 2 ^ 17 ≤ q) :
    (362 : ℝ) ≤ 21 / 5 * Real.log q ^ 2 := by
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 17)
    (by exact_mod_cast hlo : (2 : ℝ) ^ 17 ≤ q)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hmin : (10 : ℝ) ≤ Real.log q := by
    nlinarith [Real.log_two_gt_d9]
  nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 10) hmin]

theorem main : H1 → H2 → OMA.R_Erdos770_erdos_770_parts_iii_R1.H1 := by
  intro htwo hmore q hq hlo H hH
  let : Fact q.Prime := ⟨hq⟩
  by_cases hsmall : Nat.card H < 79951
  · have hex : ∃ a : (ZMod q)ˣ, a ∉ H ∧ (a : ZMod q).val ≤ 362 := by
      by_contra! h
      have hc := card_bound_of_all_small hq (B := 362) (by omega)
        (by norm_num; omega) H (fun a ha => by
          by_contra haH
          exact (not_lt_of_ge ha) (h a haH))
      rw [reduced_box_362] at hc
      omega
    obtain ⟨a, ha, hav⟩ := hex
    exact ⟨a, ha, (by exact_mod_cast hav : ((a : ZMod q).val : ℝ) ≤ 362).trans
      (log_bound_362 hlo)⟩
  · have hindex := H.one_lt_index_of_ne_top hH
    have horder : Nat.card (ZMod q)ˣ = q - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq]
    have hprod := H.index_mul_card
    rw [horder] at hprod
    have hmul : 2 * Nat.card H ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ (by omega)
    have hlarge : 159902 < q := by omega
    by_cases hi : H.index = 2
    · exact htwo q hq hlarge H hi (by omega)
    · exact hmore q hq hlarge H (by omega) (by omega)

end OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R1
