import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R2
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R4.H2.R2.H1`

Digit counting in base `p`. Put `n = M * (t + 1) - 1` and `q = p ^ r`.

* `2 * (n % p ^ j) < p ^ j` forces base-`p` digit `j - 1` of `n` to satisfy `2 * d < p`, so each of
  the digits `1, ..., r - 1` has at most `(p + 1) / 2` values, and the units digit `n % p ≤ k` has
  at most `k + 1`. Hence `n % q` lies in a set of at most `(k + 1) * ((p + 1) / 2) ^ (r - 1)`
  residues (`digitSet_card`, induction on `r` through `y = y % p ^ r + p ^ r * (y / p ^ r)`).
* `M` is a unit modulo `q`, so `n % q` determines `t % q`, and the `t < T` in one residue class
  are told apart by `t / q < T / q + 1` (`fiber_card`).
* `Finset.card_le_mul_card_image` multiplies the two counts.
-/

namespace DeskOneR39

open Finset
open scoped Classical

/-- The residues below `p ^ r` whose units digit is at most `k` and whose digits `1, ..., r - 1`
are below `p / 2`. -/
noncomputable def digitSet (k p r : ℕ) : Finset ℕ :=
  (range (p ^ r)).filter (fun x => x % p ≤ k ∧ ∀ j ∈ Icc 2 r, 2 * (x % p ^ j) < p ^ j)

theorem digitSet_card (k p : ℕ) (hp : 0 < p) :
    ∀ r : ℕ, 1 ≤ r → (digitSet k p r).card ≤ (k + 1) * ((p + 1) / 2) ^ (r - 1) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, mul_one]
    calc (digitSet k p 1).card ≤ (range (k + 1)).card := by
          apply card_le_card
          intro x hx
          simp only [digitSet, mem_filter, mem_range, pow_one] at hx
          rw [Nat.mod_eq_of_lt hx.1] at hx
          exact mem_range.mpr (by omega)
      _ = k + 1 := card_range _
  | succ r hr ih =>
    have hsub : digitSet k p (r + 1) ⊆
        (digitSet k p r ×ˢ range ((p + 1) / 2)).image (fun x => x.1 + p ^ r * x.2) := by
      intro y hy
      simp only [digitSet, mem_filter, mem_range] at hy
      obtain ⟨hylt, hy0, hyj⟩ := hy
      have hpr : 0 < p ^ r := pow_pos hp r
      refine mem_image.mpr ⟨(y % p ^ r, y / p ^ r), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · simp only [digitSet, mem_filter, mem_range]
        refine ⟨Nat.mod_lt _ hpr, ?_, ?_⟩
        · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
          exact hy0
        · intro j hj
          have hjr := (mem_Icc.mp hj).2
          rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hjr)]
          exact hyj j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by omega⟩)
      · have htop := hyj (r + 1) (mem_Icc.mpr ⟨by omega, le_refl _⟩)
        rw [Nat.mod_eq_of_lt hylt] at htop
        have hdm := Nat.div_add_mod y (p ^ r)
        have h1 : p ^ r * (y / p ^ r) ≤ y := Nat.mul_div_le y (p ^ r)
        have h2 : 2 * (p ^ r * (y / p ^ r)) < p ^ r * p := by
          rw [pow_succ] at htop
          omega
        have h3 : 2 * (y / p ^ r) < p := by
          have : p ^ r * (2 * (y / p ^ r)) < p ^ r * p := by
            calc p ^ r * (2 * (y / p ^ r)) = 2 * (p ^ r * (y / p ^ r)) := by ring
              _ < p ^ r * p := h2
          exact Nat.lt_of_mul_lt_mul_left this
        exact mem_range.mpr (by omega)
      · simp only
        have := Nat.mod_add_div y (p ^ r)
        omega
    calc (digitSet k p (r + 1)).card
        ≤ ((digitSet k p r ×ˢ range ((p + 1) / 2)).image (fun x => x.1 + p ^ r * x.2)).card :=
          card_le_card hsub
      _ ≤ (digitSet k p r ×ˢ range ((p + 1) / 2)).card := card_image_le
      _ = (digitSet k p r).card * ((p + 1) / 2) := by rw [card_product, card_range]
      _ ≤ (k + 1) * ((p + 1) / 2) ^ (r - 1) * ((p + 1) / 2) := Nat.mul_le_mul_right _ ih
      _ = (k + 1) * ((p + 1) / 2) ^ (r + 1 - 1) := by
          obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
          simp only [Nat.add_sub_cancel, pow_succ]
          ring

theorem fiber_card (M T q : ℕ) (hM : 0 < M) (hcop : Nat.Coprime q M)
    (F : Finset ℕ) (hF : F ⊆ range T) (a : ℕ)
    (ha : ∀ t ∈ F, (M * (t + 1) - 1) % q = a) : F.card ≤ T / q + 1 := by
  have hinj : Set.InjOn (fun t => t / q) (F : Set ℕ) := by
    intro t ht t' ht' heq
    simp only at heq
    have e1 := ha t ht
    have e2 := ha t' ht'
    have hmod : M * (t + 1) - 1 ≡ M * (t' + 1) - 1 [MOD q] := by
      unfold Nat.ModEq
      rw [e1, e2]
    have hpos : 1 ≤ M * (t + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hpos' : 1 ≤ M * (t' + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hmod2 : M * (t + 1) ≡ M * (t' + 1) [MOD q] := by
      have := Nat.ModEq.add_right 1 hmod
      rwa [Nat.sub_add_cancel hpos, Nat.sub_add_cancel hpos'] at this
    have hmod3 : t + 1 ≡ t' + 1 [MOD q] := Nat.ModEq.cancel_left_of_coprime hcop hmod2
    have hmod4 : t ≡ t' [MOD q] := Nat.ModEq.add_right_cancel' 1 hmod3
    unfold Nat.ModEq at hmod4
    have h1 := Nat.div_add_mod t q
    have h2 := Nat.div_add_mod t' q
    rw [← h1, ← h2, heq, hmod4]
  calc F.card = (F.image (fun t => t / q)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range (T / q + 1)).card := by
        apply card_le_card
        intro x hx
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
        have htT := mem_range.mp (hF ht)
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right htT.le))
    _ = T / q + 1 := card_range _

end DeskOneR39

open Finset DeskOneR39 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R2.H1 := by
  intro k M T p r hM hp hp2 hcop hr E hE hcond
  have hp0 : 0 < p := hp.pos
  have hq : 0 < p ^ r := pow_pos hp0 r
  have hcopq : Nat.Coprime (p ^ r) M := Nat.Coprime.pow_left r hcop
  set f : ℕ → ℕ := fun t => (M * (t + 1) - 1) % p ^ r with hf
  have himg : E.image f ⊆ digitSet k p r := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨h0, hj⟩ := hcond t ht
    simp only [digitSet, mem_filter, mem_range, hf]
    refine ⟨Nat.mod_lt _ hq, ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
      exact h0
    · intro j hj'
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (mem_Icc.mp hj').2)]
      exact hj j hj'
  have hfib : ∀ a ∈ E.image f, (E.filter (fun x => f x = a)).card ≤ T / p ^ r + 1 := by
    intro a _
    apply fiber_card M T (p ^ r) hM hcopq _ ((filter_subset _ _).trans hE) a
    intro t ht
    exact (mem_filter.mp ht).2
  calc E.card ≤ (T / p ^ r + 1) * (E.image f).card := card_le_mul_card_image E _ hfib
    _ ≤ (T / p ^ r + 1) * (digitSet k p r).card := Nat.mul_le_mul_left _ (card_le_card himg)
    _ ≤ (T / p ^ r + 1) * ((k + 1) * ((p + 1) / 2) ^ (r - 1)) :=
        Nat.mul_le_mul_left _ (digitSet_card k p hp0 r (by omega))
    _ = (T / p ^ r + 1) * (k + 1) * ((p + 1) / 2) ^ (r - 1) := by ring
