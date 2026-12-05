import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1
import Mathlib

namespace OMA.BohrShift
open Finset

theorem hd_comp {p : ℕ} [Fact p.Prime] (u v : ZMod p → ℕ) (e : ZMod p → ZMod p)
    (he : Function.Injective e) :
    hammingDist (fun x => u (e x)) (fun x => v (e x)) ≤ hammingDist u v := by
  unfold hammingDist
  exact Finset.card_le_card_of_injOn e (fun x hx => by simpa using hx) he.injOn

theorem hd_step {p : ℕ} [Fact p.Prime] (f : ZMod p → ℕ) (a k : ℕ) :
    hammingDist (fun x => f (x + (a : ZMod p))) (fun x => f (x + ((a + k : ℕ) : ZMod p))) ≤
      k * hammingDist f (fun x => f (x + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (hammingDist_triangle _ (fun x => f (x + ((a + k : ℕ) : ZMod p))) _).trans ?_
    have h := hd_comp f (fun x => f (x + 1)) (fun x => x + ((a + k : ℕ) : ZMod p))
      (add_left_injective _)
    have e : (fun x : ZMod p => f (x + ((a + (k + 1) : ℕ) : ZMod p))) =
        fun x => f (x + ((a + k : ℕ) : ZMod p) + 1) := by
      funext x
      congr 1
      push_cast
      ring
    rw [e]
    linarith

theorem hd_shift {p : ℕ} [Fact p.Prime] (f : ZMod p → ℕ) (a b : ℕ) :
    hammingDist (fun x => f (x + (a : ZMod p))) (fun x => f (x + (b : ZMod p))) ≤
      (a - b + (b - a)) * hammingDist f (fun x => f (x + 1)) := by
  rcases le_total a b with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have := hd_step f a k
    have e : a - (a + k) + (a + k - a) = k := by omega
    rw [e]
    exact this
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have := hd_step f b k
    have e : b + k - b + (b - (b + k)) = k := by omega
    rw [e, hammingDist_comm]
    exact this

end OMA.BohrShift

open Finset OMA.BohrShift in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1.H2 := by
  classical
  intro p m q _ hq A hdens hfree ξ f F herr
  have hp : 0 < p := (Fact.out : p.Prime).pos
  by_contra hlt
  push_neg at hlt
  set V := ∑ i, hammingDist (f i) (fun x => f i (x + 1)) with hV
  set Q := 12 * q * (V + 1) with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ]; nlinarith
  have hQm : Q ^ m < p := lt_of_le_of_lt (Nat.pow_le_pow_right hQ1 (Nat.le_succ m)) hlt
  -- pigeonhole
  have hcard : (Fintype.piFinset (fun _ : Fin m => range Q)).card <
      (univ : Finset (ZMod p)).card := by
    simpa [ZMod.card] using hQm
  obtain ⟨d₁, -, d₂, -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun d i => (ξ i * d).val * Q / p) (by
      intro d _
      simp only [Finset.mem_coe, Fintype.mem_piFinset, mem_range]
      intro i
      exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) hQ1))
  set d := d₁ - d₂ with hd
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
  let T : Fin m → ℕ := fun i => (ξ i * d₁).val - (ξ i * d₂).val + ((ξ i * d₂).val - (ξ i * d₁).val)
  have hT : ∀ i, Q * T i < p := by
    intro i
    have h : (ξ i * d₁).val * Q / p = (ξ i * d₂).val * Q / p := congr_fun heq i
    have h1 := Nat.mul_div_le ((ξ i * d₁).val * Q) p
    have h2 := Nat.lt_mul_div_succ ((ξ i * d₁).val * Q) hp
    have h3 := Nat.mul_div_le ((ξ i * d₂).val * Q) p
    have h4 := Nat.lt_mul_div_succ ((ξ i * d₂).val * Q) hp
    rw [h] at h1 h2
    rw [mul_add, mul_one] at h2 h4
    have e : Q * T i = (ξ i * d₁).val * Q - (ξ i * d₂).val * Q +
        ((ξ i * d₂).val * Q - (ξ i * d₁).val * Q) := by
      simp only [T]
      rw [mul_comm, add_mul, Nat.sub_mul, Nat.sub_mul]
    rw [e]
    omega
  set G : ZMod p → ℕ := fun x => F (fun i => f i (ξ i * x)) with hG
  set C := hammingDist G (fun x => G (x + d)) with hC
  -- each coordinate
  have hcoord : ∀ i, hammingDist (fun x => f i (ξ i * x)) (fun x => f i (ξ i * (x + d))) ≤
      T i * hammingDist (f i) (fun x => f i (x + 1)) := by
    intro i
    by_cases h0 : ξ i = 0
    · simp [h0]
    · have hinj : Function.Injective (fun x : ZMod p => ξ i * (x - d₂)) := by
        intro x y hxy
        have := mul_left_cancel₀ h0 hxy
        exact sub_left_injective this
      have h := hd_comp (fun y => f i (y + ((ξ i * d₂).val : ZMod p)))
        (fun y => f i (y + ((ξ i * d₁).val : ZMod p))) _ hinj
      have e1 : (fun x : ZMod p => f i (ξ i * x)) =
          fun x => f i (ξ i * (x - d₂) + ((ξ i * d₂).val : ZMod p)) := by
        funext x
        congr 1
        rw [ZMod.natCast_zmod_val]
        ring
      have e2 : (fun x : ZMod p => f i (ξ i * (x + d))) =
          fun x => f i (ξ i * (x - d₂) + ((ξ i * d₁).val : ZMod p)) := by
        funext x
        congr 1
        rw [ZMod.natCast_zmod_val, hd]
        ring
      rw [e1, e2]
      refine h.trans ?_
      have := hd_shift (f i) (ξ i * d₂).val (ξ i * d₁).val
      simp only [T]
      rw [add_comm]
      exact this
  have hCle : C ≤ ∑ i, T i * hammingDist (f i) (fun x => f i (x + 1)) := by
    have hsub : (univ.filter (fun x => G x ≠ G (x + d))) ⊆
        (univ : Finset (Fin m)).biUnion
          (fun i => univ.filter (fun x => f i (ξ i * x) ≠ f i (ξ i * (x + d)))) := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hx ⊢
      by_contra hcon
      push_neg at hcon
      apply hx
      simp only [hG]
      congr 1
      funext i
      exact hcon i
    calc C = (univ.filter (fun x => G x ≠ G (x + d))).card := rfl
      _ ≤ _ := card_le_card hsub
      _ ≤ ∑ i, (univ.filter (fun x => f i (ξ i * x) ≠ f i (ξ i * (x + d)))).card :=
        card_biUnion_le
      _ ≤ _ := sum_le_sum (fun i _ => hcoord i)
  have hQC : Q * C ≤ p * V := by
    calc Q * C ≤ Q * ∑ i, T i * hammingDist (f i) (fun x => f i (x + 1)) :=
        Nat.mul_le_mul_left _ hCle
      _ = ∑ i, (Q * T i) * hammingDist (f i) (fun x => f i (x + 1)) := by
        rw [mul_sum]
        exact sum_congr rfl (fun i _ => by ring)
      _ ≤ ∑ i, p * hammingDist (f i) (fun x => f i (x + 1)) :=
        sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (hT i).le)
      _ = p * V := by rw [hV, mul_sum]
  have hC12 : 12 * q * C < p := by
    have h1 : 12 * q * C * (V + 1) < p * (V + 1) := by
      have : 12 * q * C * (V + 1) = Q * C := by rw [hQ]; ring
      rw [this]
      nlinarith
    exact Nat.lt_of_mul_lt_mul_right h1
  -- shifts by d, 2d, 3d
  set I : ZMod p → ℕ := fun x => if x ∈ A then 1 else 0 with hI
  set E := hammingDist I G with hE
  have hG2 : hammingDist G (fun x => G (x + d + d)) ≤ 2 * C := by
    refine (hammingDist_triangle _ (fun x => G (x + d)) _).trans ?_
    have := hd_comp G (fun x => G (x + d)) (fun x => x + d) (add_left_injective _)
    linarith
  have hG3 : hammingDist G (fun x => G (x + d + d + d)) ≤ 3 * C := by
    refine (hammingDist_triangle _ (fun x => G (x + d + d)) _).trans ?_
    have := hd_comp G (fun x => G (x + d)) (fun x => x + d + d) (fun x y h => by simpa using h)
    linarith
  have hI : ∀ e : ZMod p, hammingDist I (fun x => I (x + e)) ≤
      2 * E + hammingDist G (fun x => G (x + e)) := by
    intro e
    have h1 := hammingDist_triangle I G (fun x => I (x + e))
    have h2 := hammingDist_triangle G (fun x => G (x + e)) (fun x => I (x + e))
    have h3 := hd_comp G I (fun x => x + e) (add_left_injective _)
    rw [hammingDist_comm G I] at h3
    linarith
  have hA : A ⊆ (univ.filter (fun x => I x ≠ I (x + d))) ∪
      ((univ.filter (fun x => I x ≠ I (x + d + d))) ∪
        (univ.filter (fun x => I x ≠ I (x + d + d + d)))) := by
    intro x hx
    by_contra hcon
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not, I, if_pos hx] at hcon
    obtain ⟨c1, c2, c3⟩ := hcon
    have m1 : x + d ∈ A := by by_contra h; simp [h] at c1
    have m2 : x + d + d ∈ A := by by_contra h; simp [h] at c2
    have m3 : x + d + d + d ∈ A := by by_contra h; simp [h] at c3
    apply hfree
    refine ⟨x, d, hd0, ?_⟩
    intro i hi
    interval_cases i
    · simpa using hx
    · simpa using m1
    · have : x + ((2 : ℕ) : ZMod p) * d = x + d + d := by push_cast; ring
      rw [this]; exact m2
    · have : x + ((3 : ℕ) : ZMod p) * d = x + d + d + d := by push_cast; ring
      rw [this]; exact m3
  have hAc : A.card ≤ 6 * E + 6 * C := by
    have h1 := card_le_card hA
    have h2 := card_union_le (univ.filter (fun x => I x ≠ I (x + d)))
      ((univ.filter (fun x => I x ≠ I (x + d + d))) ∪
        (univ.filter (fun x => I x ≠ I (x + d + d + d))))
    have h3 := card_union_le (univ.filter (fun x => I x ≠ I (x + d + d)))
      (univ.filter (fun x => I x ≠ I (x + d + d + d)))
    have k1 : (univ.filter (fun x => I x ≠ I (x + d))).card ≤ 2 * E + C := hI d
    have k2 : (univ.filter (fun x => I x ≠ I (x + d + d))).card ≤ 2 * E + 2 * C := by
      have := hI (d + d)
      simp only [← add_assoc] at this
      exact this.trans (by linarith)
    have k3 : (univ.filter (fun x => I x ≠ I (x + d + d + d))).card ≤ 2 * E + 3 * C := by
      have := hI (d + d + d)
      simp only [← add_assoc] at this
      exact this.trans (by linarith)
    omega
  have hfin := Nat.mul_le_mul_left (12 * q) hAc
  have herr' : 12 * q * E ≤ p := herr
  nlinarith
