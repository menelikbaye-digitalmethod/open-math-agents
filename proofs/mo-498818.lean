import OMAStatements.S_mo_498818

/-!
Proof of OMA.S_mo_498818.main.

If `H` (normal) witnesses `d(a, b)` and `K` witnesses `d(b, c)`, then `H ⊔ K` is normal and
witnesses `d(a, c)` (`h k` conjugates `a` to `c`, resp. `a c⁻¹ = (a b⁻¹)(b c⁻¹)`). Since
`|H ⊔ K| = |H| [H ⊔ K : H] = |H| [K : H ∩ K]` divides `|H| |K|`, `ν_p |H ⊔ K| ≤ ν_p |H| + ν_p |K|`.
The infima in `ℕ∞` are attained (`csInf_mem`) unless a set is empty, when the bound is `⊤`.
-/

namespace OMA.P_mo_498818

lemma card_sup_dvd {G : Type} [Group G] [Finite G] (H K : Subgroup G) [H.Normal] :
    Nat.card (H ⊔ K : Subgroup G) ∣ Nat.card H * Nat.card K := by
  have h1 := Subgroup.card_mul_index (H.subgroupOf (H ⊔ K))
  have h2 : Nat.card (H.subgroupOf (H ⊔ K)) = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv
  rw [h2] at h1
  have h3 : (H.subgroupOf (H ⊔ K)).index = H.relIndex K := Subgroup.relIndex_sup_left K H
  rw [h3] at h1
  rw [← h1]
  exact Nat.mul_dvd_mul_left _ (Subgroup.relIndex_dvd_card H K)

lemma val_sup {G : Type} [Group G] [Finite G] (p : ℕ) (hp : p.Prime) (H K : Subgroup G) [H.Normal] :
    padicValNat p (Nat.card (H ⊔ K : Subgroup G)) ≤
      padicValNat p (Nat.card H) + padicValNat p (Nat.card K) := by
  have := Fact.mk hp
  have hH : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hK : Nat.card K ≠ 0 := Nat.card_pos.ne'
  rw [← padicValNat.mul hH hK]
  have hd := card_sup_dvd H K
  exact (padicValNat_dvd_iff_le (mul_ne_zero hH hK)).1
    (dvd_trans pow_padicValNat_dvd hd)

lemma tri {G : Type} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (P : G → G → Subgroup G → Prop)
    (hP : ∀ a b c (H K : Subgroup G), H.Normal → P a b H → P b c K → P a c (H ⊔ K))
    (a b c : G) :
    sInf {k | ∃ H : Subgroup G, H.Normal ∧ P a c H ∧ k = (padicValNat p (Nat.card H) : ℕ∞)} ≤
      sInf {k | ∃ H : Subgroup G, H.Normal ∧ P a b H ∧ k = (padicValNat p (Nat.card H) : ℕ∞)} +
      sInf {k | ∃ H : Subgroup G, H.Normal ∧ P b c H ∧ k = (padicValNat p (Nat.card H) : ℕ∞)} := by
  set S1 := {k | ∃ H : Subgroup G, H.Normal ∧ P a b H ∧ k = (padicValNat p (Nat.card H) : ℕ∞)}
  set S2 := {k | ∃ H : Subgroup G, H.Normal ∧ P b c H ∧ k = (padicValNat p (Nat.card H) : ℕ∞)}
  rcases S1.eq_empty_or_nonempty with h1 | h1
  · rw [h1, sInf_empty, top_add]; exact le_top
  rcases S2.eq_empty_or_nonempty with h2 | h2
  · rw [h2, sInf_empty, add_top]; exact le_top
  obtain ⟨H, hHn, hH, hk1⟩ := csInf_mem h1
  obtain ⟨K, hKn, hK, hk2⟩ := csInf_mem h2
  rw [hk1, hk2]
  have hmem : ((padicValNat p (Nat.card (H ⊔ K : Subgroup G)) : ℕ) : ℕ∞) ∈
      {k | ∃ H : Subgroup G, H.Normal ∧ P a c H ∧ k = (padicValNat p (Nat.card H) : ℕ∞)} := by
    have := hHn
    exact ⟨H ⊔ K, Subgroup.sup_normal H K, hP a b c H K hHn hH hK, rfl⟩
  refine (sInf_le hmem).trans ?_
  have := hHn
  have := val_sup p hp H K
  exact_mod_cast this

end OMA.P_mo_498818

open OMA.P_mo_498818 OMA.S_mo_498818 in
theorem OMA.solution : type_of% @OMA.S_mo_498818.main := by
  intro G _ _ p hp a b c
  constructor
  · exact tri p hp (fun a b H => ∃ h ∈ H, h⁻¹ * a * h = b)
      (fun a b c H K _ ⟨h, hh, e1⟩ ⟨k, hk, e2⟩ =>
        ⟨h * k, Subgroup.mul_mem_sup hh hk, by rw [← e2, ← e1]; group⟩) a b c
  · exact tri p hp (fun a b H => a * b⁻¹ ∈ H)
      (fun a b c H K _ h1 h2 => by
        have := Subgroup.mul_mem_sup h1 h2
        simpa [mul_assoc] using this) a b c
