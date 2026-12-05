import OMAStatements.S_mo_384379
import Mathlib

/-!
Proof of OMA.S_mo_384379.main (Brauer's Lemma, 1969):
For a group `G`, a finite normal subgroup `N ◁ G`, `g ∈ G`, and `n ∈ N`,
the map `T : N → N` given by `T a = g⁻¹ * a * (g * n)` is a bijection on the finite type `N`
satisfying `T^[k] a = g⁻¹ ^ k * a * (g * n) ^ k`.
Let `m > 0` be the minimum period of `T` on `N`, attained at some `a₀ ∈ N`, and let
`X = {a ∈ N | T^[m] a = a}`.
Every `a ∈ X` has minimal period `m`, so `X` is partitioned into `T`-orbits of size `m`,
giving `m ∣ X.card`. Meanwhile, `T^[m] a = a ↔ a⁻¹ * g^m * a = (g*n)^m`, so `a ↦ a * a₀⁻¹`
bijects `X` with `C_N(g^m) ≤ N`, giving `X.card ∣ Nat.card N` by Lagrange's theorem.
Hence `m ∣ Nat.card N`, so `T^[Nat.card N] a₀ = a₀`, witnessing `IsConj ((g * n) ^ Nat.card N) (g ^ Nat.card N)`.
-/

namespace OMA.P_mo_384379

open OMA.S_mo_384379

noncomputable section

private def stepFn {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (g : G) {n : G} (hn : n ∈ N) (a : N) : N :=
  ⟨g⁻¹ * a.1 * (g * n), by
    have hconj : g⁻¹ * a.1 * g ∈ N := Subgroup.Normal.conj_mem' ‹_› a.1 a.2 g
    have hmul : (g⁻¹ * a.1 * g) * n ∈ N := N.mul_mem hconj hn
    simpa [mul_assoc] using hmul⟩

private lemma stepFn_injective {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (g : G) {n : G} (hn : n ∈ N) : Function.Injective (stepFn N g hn) := by
  intro a b hab
  have hval : g⁻¹ * a.1 * (g * n) = g⁻¹ * b.1 * (g * n) := congrArg Subtype.val hab
  exact Subtype.ext (mul_left_cancel (mul_right_cancel hval))

private lemma stepFn_iterate_val {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (g : G) {n : G} (hn : n ∈ N) (a : N) :
    ∀ k : ℕ, ((stepFn N g hn)^[k] a).1 = (g ^ k)⁻¹ * a.1 * (g * n) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    change g⁻¹ * ((stepFn N g hn)^[k] a).1 * (g * n) = (g ^ (k + 1))⁻¹ * a.1 * (g * n) ^ (k + 1)
    rw [stepFn_iterate_val N g hn a k]
    have hinv : (g ^ (k + 1))⁻¹ = g⁻¹ * (g ^ k)⁻¹ := by
      rw [pow_succ, mul_inv_rev]
    rw [hinv, pow_succ]
    simp only [mul_assoc]

private lemma stepFn_iterate_eq_self_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (g : G) {n : G} (hn : n ∈ N) (k : ℕ) (a : N) :
    (stepFn N g hn)^[k] a = a ↔ a.1⁻¹ * g ^ k * a.1 = (g * n) ^ k := by
  rw [Subtype.ext_iff, stepFn_iterate_val N g hn a k]
  constructor
  · intro h
    calc a.1⁻¹ * g ^ k * a.1
        = a.1⁻¹ * g ^ k * ((g ^ k)⁻¹ * a.1 * (g * n) ^ k) := by rw [h]
      _ = (g * n) ^ k := by group
  · intro h
    calc (g ^ k)⁻¹ * a.1 * (g * n) ^ k
        = (g ^ k)⁻¹ * a.1 * (a.1⁻¹ * g ^ k * a.1) := by rw [h]
      _ = a.1 := by group

private lemma dvd_card_of_invariant_subset {α : Type*} [DecidableEq α]
    (f : α → α) (hf : Function.Injective f) (m : ℕ) (hm : 0 < m)
    (X Y : Finset α) (hYX : Y ⊆ X)
    (hX_per : ∀ a ∈ X, Function.minimalPeriod f a = m)
    (hYT : ∀ a ∈ Y, f a ∈ Y) :
    m ∣ Y.card := by
  have haux : ∀ k : ℕ, ∀ Z : Finset α, Z.card ≤ k →
      Z ⊆ X → (∀ a ∈ Z, f a ∈ Z) → m ∣ Z.card := by
    intro k
    induction k with
    | zero =>
      intro Z hk _ _
      have hZ0 : Z.card = 0 := Nat.eq_zero_of_le_zero hk
      rw [hZ0]
      exact dvd_zero m
    | succ k ih =>
      intro Z hk hZX hZT
      by_cases hZne : Z.Nonempty
      · obtain ⟨a, haZ⟩ := hZne
        have haX : a ∈ X := hZX haZ
        have hper : Function.minimalPeriod f a = m := hX_per a haX
        let orb : Finset α := (Finset.range m).image (fun j => f^[j] a)
        have hinj : Set.InjOn (fun j => f^[j] a) (Finset.range m : Set ℕ) := by
          intro i hi j hj hij
          simp only [Finset.coe_range, Set.mem_Iio] at hi hj
          exact Function.iterate_injOn_Iio_minimalPeriod (hper.symm ▸ hi) (hper.symm ▸ hj) hij
        have horb_card : orb.card = m := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
        have horb_sub : orb ⊆ Z := by
          intro b hb
          obtain ⟨j, hj', rfl⟩ := Finset.mem_image.1 hb
          clear hb hj'
          induction j with
          | zero => simpa using haZ
          | succ j ihj =>
            rw [Function.iterate_succ_apply']
            exact hZT _ ihj
        have hclosed_diff : ∀ b ∈ Z \ orb, f b ∈ Z \ orb := by
          intro b hb
          rw [Finset.mem_sdiff] at hb ⊢
          refine ⟨hZT b hb.1, fun hfb => hb.2 ?_⟩
          obtain ⟨j, hj, hfeq⟩ := Finset.mem_image.1 hfb
          rw [Finset.mem_range] at hj
          cases j with
          | zero =>
            have hper_pt : f^[m] a = a := by
              rw [← hper]
              exact Function.isPeriodicPt_minimalPeriod f a
            have hm1 : (m - 1).succ = m := Nat.succ_pred_eq_of_pos hm
            have hstep : f b = f (f^[m - 1] a) := by
              rw [← Function.iterate_succ_apply' f (m - 1) a, hm1, hper_pt]
              simpa using hfeq.symm
            have hba : b = f^[m - 1] a := hf hstep
            rw [hba]
            exact Finset.mem_image.2 ⟨m - 1, Finset.mem_range.2 (Nat.sub_lt hm zero_lt_one), rfl⟩
          | succ j =>
            have hstep : f b = f (f^[j] a) := by
              rw [← Function.iterate_succ_apply' f j a]
              exact hfeq.symm
            have hbj : b = f^[j] a := hf hstep
            rw [hbj]
            exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 (lt_of_le_of_lt (Nat.le_succ j) hj), rfl⟩
        have hsplit : (Z \ orb).card + orb.card = Z.card := Finset.card_sdiff_add_card_eq_card horb_sub
        have hlt : (Z \ orb).card ≤ k := by
          have : (Z \ orb).card + m ≤ k + 1 := by
            rw [← horb_card, hsplit]
            exact hk
          omega
        have hdvd : m ∣ (Z \ orb).card :=
          ih (Z \ orb) hlt (Finset.Subset.trans Finset.sdiff_subset hZX) hclosed_diff
        rw [← hsplit, horb_card]
        exact dvd_add hdvd (dvd_refl m)
      · rw [Finset.not_nonempty_iff_eq_empty] at hZne
        subst hZne
        simp
  exact haux Y.card Y le_rfl hYX hYT

theorem main_proof : ∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] [Finite N] (g : G),
    ∀ n ∈ N, IsConj ((g * n) ^ Nat.card N) (g ^ Nat.card N) := by
  classical
  intro G _ N _ _ g n hn
  let _ : Fintype N := Fintype.ofFinite N
  let T : N → N := stepFn N g hn
  have hT_inj : Function.Injective T := stepFn_injective N g hn
  have hper_pos : ∀ a : N, 0 < Function.minimalPeriod T a :=
    fun a => Function.minimalPeriod_pos_of_mem_periodicPts (hT_inj.mem_periodicPts a)
  let S : Finset ℕ := Finset.univ.image (fun a : N => Function.minimalPeriod T a)
  have hS_ne : S.Nonempty := ⟨Function.minimalPeriod T 1, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩
  set m : ℕ := S.min' hS_ne
  obtain ⟨a₀, _, ha₀_eq⟩ := Finset.mem_image.1 (S.min'_mem hS_ne)
  have ha₀ : Function.minimalPeriod T a₀ = m := ha₀_eq
  have hm_pos : 0 < m := by
    rw [← ha₀]
    exact hper_pos a₀
  have hm_le : ∀ a : N, m ≤ Function.minimalPeriod T a := fun a =>
    Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  let X : Finset N := Finset.univ.filter (fun a : N => T^[m] a = a)
  have ha₀X : a₀ ∈ X := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ a₀, ?_⟩
    rw [← ha₀]
    exact Function.isPeriodicPt_minimalPeriod T a₀
  have hX_per : ∀ a ∈ X, Function.minimalPeriod T a = m := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have hdvd : Function.minimalPeriod T a ∣ m :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.1 ha.2
    exact Nat.le_antisymm (Nat.le_of_dvd hm_pos hdvd) (hm_le a)
  have hX_closed : ∀ a ∈ X, T a ∈ X := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← Function.iterate_succ_apply T m a, Function.iterate_succ_apply' T m a, ha.2]
  have hm_dvd_X : m ∣ X.card :=
    dvd_card_of_invariant_subset T hT_inj m hm_pos X X Finset.Subset.rfl hX_per hX_closed
  let K : Subgroup N :=
    { carrier := {c : N | c.1 * g ^ m = g ^ m * c.1}
      mul_mem' := by
        intro a b ha hb
        change (a.1 * b.1) * g ^ m = g ^ m * (a.1 * b.1)
        calc a.1 * b.1 * g ^ m = a.1 * (b.1 * g ^ m) := mul_assoc _ _ _
          _ = a.1 * (g ^ m * b.1) := by rw [hb]
          _ = (a.1 * g ^ m) * b.1 := (mul_assoc _ _ _).symm
          _ = (g ^ m * a.1) * b.1 := by rw [ha]
          _ = g ^ m * (a.1 * b.1) := mul_assoc _ _ _
      one_mem' := by simp
      inv_mem' := by
        intro a ha
        change a.1⁻¹ * g ^ m = g ^ m * a.1⁻¹
        calc a.1⁻¹ * g ^ m = a.1⁻¹ * (g ^ m * a.1) * a.1⁻¹ := by group
          _ = a.1⁻¹ * (a.1 * g ^ m) * a.1⁻¹ := by rw [ha]
          _ = g ^ m * a.1⁻¹ := by group }
  have hmem_X_iff : ∀ a : N, a ∈ X ↔ a * a₀⁻¹ ∈ K := by
    intro a
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have ha₀_conj : a₀.1⁻¹ * g ^ m * a₀.1 = (g * n) ^ m := by
      rw [← stepFn_iterate_eq_self_iff]
      rw [Finset.mem_filter] at ha₀X
      exact ha₀X.2
    rw [stepFn_iterate_eq_self_iff]
    change a.1⁻¹ * g ^ m * a.1 = (g * n) ^ m ↔ a.1 * a₀.1⁻¹ * g ^ m = g ^ m * (a.1 * a₀.1⁻¹)
    rw [← ha₀_conj]
    constructor
    · intro h
      calc a.1 * a₀.1⁻¹ * g ^ m
          = a.1 * (a₀.1⁻¹ * g ^ m * a₀.1) * a₀.1⁻¹ := by group
        _ = a.1 * (a.1⁻¹ * g ^ m * a.1) * a₀.1⁻¹ := by rw [← h]
        _ = g ^ m * (a.1 * a₀.1⁻¹) := by group
    · intro h
      calc a.1⁻¹ * g ^ m * a.1
          = a.1⁻¹ * (g ^ m * (a.1 * a₀.1⁻¹)) * a₀.1 := by group
        _ = a.1⁻¹ * (a.1 * a₀.1⁻¹ * g ^ m) * a₀.1 := by rw [← h]
        _ = a₀.1⁻¹ * g ^ m * a₀.1 := by group
  let e : X ≃ K :=
    { toFun := fun a => ⟨a.1 * a₀⁻¹, (hmem_X_iff a.1).1 a.2⟩
      invFun := fun c => ⟨c.1 * a₀, (hmem_X_iff (c.1 * a₀)).2 (by simp [c.2])⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun c => Subtype.ext (by simp) }
  have hX_eq_K : X.card = Nat.card K := by
    have hcard := Fintype.card_congr e
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard
  have hK_dvd_N : Nat.card K ∣ Nat.card N := K.card_subgroup_dvd_card
  have hm_dvd_N : m ∣ Nat.card N := dvd_trans hm_dvd_X (hX_eq_K ▸ hK_dvd_N)
  have hper_N : T^[Nat.card N] a₀ = a₀ := by
    rw [← ha₀] at hm_dvd_N
    exact Function.isPeriodicPt_iff_minimalPeriod_dvd.2 hm_dvd_N
  rw [stepFn_iterate_eq_self_iff] at hper_N
  rw [isConj_iff]
  refine ⟨a₀.1, ?_⟩
  calc a₀.1 * (g * n) ^ Nat.card N * a₀.1⁻¹
      = a₀.1 * (a₀.1⁻¹ * g ^ Nat.card N * a₀.1) * a₀.1⁻¹ := by rw [hper_N]
    _ = g ^ Nat.card N := by group

end

end OMA.P_mo_384379

theorem OMA.solution : type_of% @OMA.S_mo_384379.main :=
  OMA.P_mo_384379.main_proof
