import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring


open scoped BigOperators
open Finset

namespace JaegerDilation

/-- A coordinatewise dilation can separate two prescribed collections when
the product of their cardinalities is smaller than the nonzero-vector space.
Taking `T` to be the coordinate change between two bases gives Lemma 4 of
Nagy and Pach, https://arxiv.org/abs/2107.03956. -/
theorem exists_dilation_avoiding {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    (U V : ι → Finset F) (T : (ι → F) → (ι → F)) (hV : ∀ i, 0 ∉ V i)
    (hsize : (∏ i, (U i).card) * (∏ i, (V i).card) <
      (Fintype.card F - 1) ^ Fintype.card ι) :
    ∃ scale : ι → F, (∀ i, scale i ≠ 0) ∧ ∀ x y : ι → F,
      (∀ i, x i ∈ U i) → (∀ i, y i ∈ V i) → T x ≠ fun i => scale i * y i := by
  classical
  let D := (∀ i, ↥(U i)) × (∀ i, ↥(V i))
  let W := ι → {z : F // z ≠ 0}
  let forget (w : W) : ι → F := fun i => w i
  let ratio (a : D) : ι → F := fun i => T (fun j => a.1 j) i / a.2 i
  let bad : Finset (ι → F) := (univ : Finset D).image ratio
  let eligible : Finset (ι → F) := (univ : Finset W).image forget
  have hbad : bad.card ≤ (∏ i, (U i).card) * (∏ i, (V i).card) := by
    calc
      _ ≤ (univ : Finset D).card := card_image_le
      _ = _ := by simp [D, Fintype.card_prod, Fintype.card_pi]
  have hc : Fintype.card {z : F // z ≠ 0} = Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hinj : Function.Injective forget := by
    intro w z h
    funext i
    exact Subtype.ext (congrFun h i)
  have heligible : eligible.card = (Fintype.card F - 1) ^ Fintype.card ι := by
    change ((univ : Finset W).image forget).card = _
    rw [card_image_of_injective _ hinj, card_univ]
    dsimp [W]
    rw [Fintype.card_fun, hc]
  have hlt : bad.card < eligible.card := by
    apply hbad.trans_lt
    rwa [heligible]
  have hx : ∃ w ∈ eligible, w ∉ bad := by
    by_contra! h
    exact (not_le_of_gt hlt) (card_le_card h)
  obtain ⟨w, hw, hnot⟩ := hx
  obtain ⟨scale, _, rfl⟩ := mem_image.mp hw
  refine ⟨forget scale, fun i => (scale i).2, ?_⟩
  intro x y hxU hyV heq
  apply hnot
  refine mem_image.mpr ⟨⟨fun i => ⟨x i, hxU i⟩, fun i => ⟨y i, hyV i⟩⟩, mem_univ _, ?_⟩
  funext i
  change T x i / y i = (scale i : F)
  have hy0 : y i ≠ 0 := fun hy => hV i (hy ▸ hyV i)
  exact (div_eq_iff hy0).mpr (congrFun heq i)

end JaegerDilation




open Finset

namespace JaegerMidpoints

private theorem square_bound (k : ℕ) (hk : 9 ≤ k) : (2 * k + 1) ^ 2 + 1 < 2 ^ k := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = 9 + r := ⟨k - 9, by omega⟩
  clear hk
  induction r with
  | zero => decide
  | succ r ih =>
    have hnext : (2 * (9 + (r + 1)) + 1 : ℕ) ^ 2 + 1 ≤ 2 * ((2 * (9 + r) + 1) ^ 2 + 1) := by
      calc
        _ ≤ (2 * (9 + (r + 1)) + 1) ^ 2 + 1 + (4 * r ^ 2 + 68 * r + 282) := Nat.le_add_right _ _
        _ = _ := by ring
    have hpow : (2 : ℕ) ^ (9 + (r + 1)) = 2 * 2 ^ (9 + r) := by
      rw [← Nat.add_assoc, pow_succ']
    rw [hpow]
    exact hnext.trans_lt (Nat.mul_lt_mul_of_pos_left ih (by decide))

/-- A nonempty set in which each point is the midpoint of two distinct
members, built by successively halving `(p-1)/2` and reflecting the chain. -/
theorem mirrored_chain (p : ℕ) (hp : 5 ≤ p) (hodd : p % 2 = 1) :
    ∃ S : Finset (ZMod p), S.Nonempty ∧ S.card ≤ 2 * (Nat.log 2 ((p - 1) / 2) + 1) + 1 ∧
      ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ 2 * x = y + z := by
  classical
  let a := (p - 1) / 2
  let k := Nat.log 2 a
  let f (i : ℕ) : ZMod p := ((a / 2 ^ i : ℕ) : ZMod p)
  let P := (range (k + 1)).image f
  let N := P.image fun x : ZMod p => -x
  let S := insert 0 (P ∪ N)
  have ha : 0 < a := by dsimp [a]; omega
  have hap : 2 * a + 1 = p := by dsimp [a]; omega
  have hpow : 2 ^ k ≤ a := Nat.pow_log_le_self 2 ha.ne'
  have hpow' : a < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  have hpos (i : ℕ) (hi : i ≤ k) : 0 < a / 2 ^ i :=
    Nat.div_pos ((Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans hpow) (by positivity)
  have hf (i : ℕ) (hi : i ≤ k) : f i ∈ P := mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
  have hfS (i : ℕ) (hi : i ≤ k) : f i ∈ S := mem_insert_of_mem (mem_union_left _ (hf i hi))
  have hkone : a / 2 ^ k = 1 := by
    apply le_antisymm _ (hpos k le_rfl)
    have hl : a / (2 ^ k) < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa only [pow_succ'] using hpow')
    omega
  have hf1 : (1 : ZMod p) ∈ P := by simpa only [f, hkone, Nat.cast_one] using hf k le_rfl
  have h1 : (1 : ZMod p) ∈ S := mem_insert_of_mem (mem_union_left _ hf1)
  have hn1 : (-1 : ZMod p) ∈ S := mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨1, hf1, rfl⟩))
  have h0 : (0 : ZMod p) ∈ S := mem_insert_self _ _
  have hnonzero (t : ℕ) (ht : 0 < t) (hlt : t < p) : (t : ZMod p) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hlt) (Nat.le_of_dvd ht ((ZMod.natCast_eq_zero_iff t p).mp hz))
  have hneg (x : ZMod p) (hx : x ∈ S) : -x ∈ S := by
    rcases mem_insert.mp hx with rfl | hx
    · simpa using h0
    rcases mem_union.mp hx with hx | hx
    · exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨x, hx, rfl⟩))
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      simpa only [neg_neg] using (show y ∈ S from mem_insert_of_mem (mem_union_left _ hy))
  have hP (x : ZMod p) (hx : x ∈ P) : ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ 2 * x = y + z := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hik : i ≤ k := by have := mem_range.mp hi; omega
    cases i with
    | zero =>
      refine ⟨-1, hn1, 0, h0, ?_, ?_⟩
      · simpa using hnonzero 1 (by decide) (by omega)
      · have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hap
        push_cast at hcast
        rw [ZMod.natCast_self] at hcast
        simpa only [f, pow_zero, Nat.div_one, add_zero] using eq_neg_of_add_eq_zero_left hcast
    | succ i =>
      let t := a / 2 ^ i
      have htpos : 0 < t := hpos i (by omega)
      have hta : t ≤ a := Nat.div_le_self _ _
      have htlt : t < p := by omega
      have hsplit : a / 2 ^ (i + 1) = t / 2 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
      by_cases he : t % 2 = 0
      · refine ⟨f i, hfS i (by omega), 0, h0, hnonzero t htpos htlt, ?_⟩
        have hn : 2 * (t / 2) = t := by omega
        have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hn
        push_cast at hcast
        simpa only [f, hsplit, add_zero] using hcast
      · refine ⟨f i, hfS i (by omega), -1, hn1, ?_, ?_⟩
        · intro hh
          change (t : ZMod p) = -1 at hh
          apply hnonzero (t + 1) (by omega) (by omega)
          simp [hh]
        · have hn : 2 * (t / 2) + 1 = t := by omega
          have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hn
          push_cast at hcast
          change 2 * ((a / 2 ^ (i + 1) : ℕ) : ZMod p) = (t : ZMod p) + (-1)
          rw [hsplit]
          linear_combination hcast
  have hPc : P.card ≤ k + 1 := card_image_le.trans_eq (card_range (k + 1))
  have hNc : N.card ≤ P.card := card_image_le
  have hSc : S.card ≤ 2 * (k + 1) + 1 := by
    have hU : (P ∪ N).card ≤ P.card + N.card := card_union_le _ _
    have hi : S.card ≤ (P ∪ N).card + 1 := card_insert_le _ _
    omega
  refine ⟨S, ⟨0, h0⟩, hSc, ?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · refine ⟨1, h1, -1, hn1, ?_, by simp⟩
    intro he
    apply hnonzero 2 (by decide) (by omega)
    change (2 : ZMod p) = 0
    linear_combination he
  rcases mem_union.mp hx with hx | hx
  · exact hP x hx
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy, z, hz, hne, hmid⟩ := hP u hu
    refine ⟨-y, hneg y hy, -z, hneg z hz, ?_, ?_⟩
    · intro h
      exact hne (by simpa only [neg_neg] using congrArg Neg.neg h)
    · calc
        2 * -u = -(2 * u) := by ring
        _ = -(y + z) := congrArg Neg.neg hmid
        _ = -y + -z := by ring

/-- The halving construction gives the cardinality needed in the Nagy–Pach
counting argument for every odd order at least 512. -/
theorem small_midpoint_set_of_large_order (p : ℕ) (hp : 512 ≤ p) (hodd : p % 2 = 1) :
    ∃ S : Finset (ZMod p), S.Nonempty ∧ S.card ^ 2 < p - 1 ∧
      ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ 2 * x = y + z := by
  obtain ⟨S, hne, hSc, hmid⟩ := mirrored_chain p (by omega) hodd
  let k := Nat.log 2 p
  have hk : 9 ≤ k := Nat.le_log_of_pow_le (by decide) hp
  have hkpow : 2 ^ k ≤ p := Nat.pow_log_le_self 2 (by omega)
  have hsub : Nat.log 2 ((p - 1) / 2) + 1 ≤ k := by
    calc
      _ ≤ Nat.log 2 (p / 2) + 1 :=
        Nat.add_le_add_right (Nat.log_mono_right (show (p - 1) / 2 ≤ p / 2 by omega)) 1
      _ = k := by rw [Nat.log_div_base]; omega
  have hbound : S.card ≤ 2 * k + 1 := by omega
  have hsq : S.card ^ 2 ≤ (2 * k + 1) ^ 2 := Nat.pow_le_pow_left hbound 2
  exact ⟨S, hne, by have := square_bound k hk; omega, hmid⟩

end JaegerMidpoints


namespace JaegerMidpoints

/-- Witness candidates for the bounded range. The explicit cases were found
by a search starting with the midpoint triple `{-1,0,1}`. The kernel checks
each full certificate independently. -/
private def candidates : ℕ → List ℕ
  | 67 => [0, 1, 5, 10, 36, 51, 64, 66]
  | 71 => [0, 1, 5, 27, 38, 54, 68, 70]
  | 73 => [0, 1, 5, 31, 52, 62, 70, 72]
  | 83 => [0, 1, 2, 17, 40, 70, 77, 81, 82]
  | 89 => [0, 1, 3, 13, 25, 50, 82, 87, 88]
  | 97 => [0, 1, 3, 13, 28, 55, 90, 95, 96]
  | 101 => [0, 1, 4, 39, 70, 86, 93, 99, 100]
  | 103 => [0, 1, 2, 8, 16, 56, 79, 99, 101, 102]
  | 107 => [0, 1, 2, 6, 26, 53, 93, 103, 105, 106]
  | 109 => [0, 1, 2, 8, 47, 78, 93, 105, 107, 108]
  | 113 => [0, 1, 2, 8, 48, 81, 97, 109, 111, 112]
  | 127 => [0, 1, 2, 4, 16, 64, 95, 119, 123, 125, 126]
  | 131 => [0, 1, 2, 4, 17, 38, 75, 122, 127, 129, 130]
  | 137 => [0, 1, 2, 4, 17, 69, 102, 128, 133, 135, 136]
  | 139 => [0, 1, 2, 4, 17, 69, 104, 130, 135, 137, 138]
  | 149 => [0, 1, 2, 4, 8, 36, 73, 129, 141, 145, 147, 148]
  | 151 => [0, 1, 2, 4, 8, 40, 72, 95, 143, 147, 149, 150]
  | 157 => [0, 1, 2, 4, 7, 37, 74, 134, 149, 153, 155, 156]
  | 163 => [0, 1, 2, 4, 9, 67, 114, 138, 155, 159, 161, 162]
  | 167 => [0, 1, 2, 4, 8, 40, 79, 143, 159, 163, 165, 166]
  | 173 => [0, 1, 2, 4, 8, 17, 83, 124, 157, 165, 169, 171, 172]
  | 179 => [0, 1, 2, 4, 8, 49, 114, 146, 163, 171, 175, 177, 178]
  | 181 => [0, 1, 2, 4, 8, 17, 83, 132, 165, 173, 177, 179, 180]
  | 191 => [0, 1, 2, 4, 8, 32, 64, 127, 175, 183, 187, 189, 190]
  | 193 => [0, 1, 2, 4, 8, 32, 64, 129, 177, 185, 189, 191, 192]
  | 197 => [0, 1, 2, 4, 8, 46, 91, 167, 181, 189, 193, 195, 196]
  | 257 => [0, 1, 2, 4, 8, 16, 32, 128, 193, 225, 241, 249, 253, 255, 256]
  | p =>
    let a := (p + 1) / 4
    let halves := ((List.range 9).map fun j => a / 2 ^ j).filter (fun x => x > 0)
    0 :: ((p - 1) / 2) :: (halves ++ halves.map (p - ·))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem bounded_certificate :
    ∀ p : Fin 512, 61 < p.val → p.val ≠ 79 → p.val.Prime →
      let S := (candidates p.val).toFinset
      S.Nonempty ∧ S.card ^ 2 < p.val - 1 ∧
        (∀ x : ↥S, x.val < p.val) ∧
        ∀ x : ↥S, ∃ y z : ↥S, y ≠ z ∧
          (2 * x.val) % p.val = (y.val + z.val) % p.val := by
  decide +kernel

theorem small_midpoint_set_of_small_order {p : ℕ} (hp : p.Prime)
    (hlo : 61 < p) (hhi : p < 512) (h79 : p ≠ 79) :
    ∃ S : Finset (ZMod p), S.Nonempty ∧ S.card ^ 2 < p - 1 ∧
      ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ 2 * x = y + z := by
  classical
  let C := (candidates p).toFinset
  let S := C.image (fun x : ℕ => (x : ZMod p))
  obtain ⟨hne, hcard, hrange, hmid⟩ := bounded_certificate ⟨p, hhi⟩ hlo h79 hp
  have hSc : S.card ≤ C.card := card_image_le
  refine ⟨S, hne.image _, (Nat.pow_le_pow_left hSc 2).trans_lt hcard, ?_⟩
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, c, hbc, heq⟩ := hmid ⟨a, ha⟩
  refine ⟨b.val, mem_image.mpr ⟨b.val, b.2, rfl⟩,
    c.val, mem_image.mpr ⟨c.val, c.2, rfl⟩, ?_, ?_⟩
  · intro hcast
    have hm := (ZMod.natCast_eq_natCast_iff b.val c.val p).mp hcast
    change b.val % p = c.val % p at hm
    rw [Nat.mod_eq_of_lt (hrange b), Nat.mod_eq_of_lt (hrange c)] at hm
    exact hbc (Subtype.ext hm)
  · have hcast := (ZMod.natCast_eq_natCast_iff (2 * a) (b.val + c.val) p).mpr heq
    push_cast at hcast
    exact hcast

end JaegerMidpoints



namespace JaegerMidpoints

/-- A small midpoint set inside the nonzero elements for the entire
prime-order range of the Nagy–Pach theorem. -/
theorem small_nonzero_midpoint_set {p : ℕ} (hp : p.Prime) (hlo : 61 < p) (h79 : p ≠ 79) :
    ∃ S : Finset (ZMod p), S.Nonempty ∧ 0 ∉ S ∧ S.card ^ 2 < p - 1 ∧
      ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ 2 * x = y + z := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  have he : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hS : ∃ S : Finset (ZMod p), S.Nonempty ∧ S.card ^ 2 < p - 1 ∧
      ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ 2 * x = y + z := by
    by_cases large : 512 ≤ p
    · exact small_midpoint_set_of_large_order p large he
    · exact small_midpoint_set_of_small_order hp hlo (by omega) h79
  obtain ⟨S, hne, hcard, hmid⟩ := hS
  have hlt : S.card < p := by
    have hle : S.card ≤ S.card ^ 2 := by
      rw [pow_two]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left S.card (Finset.card_pos.mpr hne)
    omega
  have hmissing : ∃ t : ZMod p, t ∉ S := by
    by_contra! h
    have hfull : S = univ := by ext x; simp [h x]
    rw [hfull, card_univ, ZMod.card] at hlt
    exact (lt_irrefl _) hlt
  obtain ⟨t, ht⟩ := hmissing
  let U := S.image fun x => x - t
  have hUc : U.card ≤ S.card := card_image_le
  refine ⟨U, hne.image _, ?_, (Nat.pow_le_pow_left hUc 2).trans_lt hcard, ?_⟩
  · intro h0
    obtain ⟨x, hx, heq⟩ := mem_image.mp h0
    exact ht ((sub_eq_zero.mp heq) ▸ hx)
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, c, hc, hne, hsum⟩ := hmid a ha
    refine ⟨b - t, mem_image.mpr ⟨b, hb, rfl⟩,
      c - t, mem_image.mpr ⟨c, hc, rfl⟩, ?_, ?_⟩
    · intro h
      exact hne (by linear_combination h)
    · linear_combination hsum

end JaegerMidpoints




open scoped BigOperators
open Finset

namespace JaegerGroupRing

private noncomputable def character {p : ℕ} [NeZero p] {n : ℕ}
    (u : Fin n → ZMod p) : AddChar (Fin n → ZMod p) ℂ where
  toFun v := ZMod.stdAddChar (dotProduct u v)
  map_zero_eq_one' := by simp [dotProduct]
  map_add_eq_mul' v w := by simp [dotProduct, mul_add, sum_add_distrib, AddChar.map_add_eq_mul]

private noncomputable def evaluate {p : ℕ} [NeZero p] {n : ℕ}
    (u : Fin n → ZMod p) : AddMonoidAlgebra ℤ (Fin n → ZMod p) →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom ℂ) (character u).toMonoidHom
    (fun _ _ => Commute.all _ _)

private theorem eval_single {p : ℕ} [NeZero p] {n : ℕ}
    (u v : Fin n → ZMod p) (z : ℤ) :
    evaluate u (AddMonoidAlgebra.single v z) = (z : ℂ) * character u v := by
  simp [evaluate, AddMonoidAlgebra.liftNCRingHom_single]

private theorem eval_eq_sum {p : ℕ} [NeZero p] {n : ℕ}
    (u : Fin n → ZMod p) (c : AddMonoidAlgebra ℤ (Fin n → ZMod p)) :
    evaluate u c = ∑ v, (c.coeff v : ℂ) * character u v := by
  classical
  have hdec : (∑ v, AddMonoidAlgebra.single v (c.coeff v)) = c := by
    ext w
    simp [AddMonoidAlgebra.coeff_single]
  calc
    _ = evaluate u (∑ v, AddMonoidAlgebra.single v (c.coeff v)) := by rw [hdec]
    _ = _ := by rw [map_sum]; simp only [eval_single]

private theorem character_symm {p : ℕ} [NeZero p] {n : ℕ}
    (u v : Fin n → ZMod p) : character u v = character v u := by
  change ZMod.stdAddChar (dotProduct u v) = ZMod.stdAddChar (dotProduct v u)
  rw [dotProduct_comm]

private theorem char_sum {p : ℕ} [NeZero p] {n : ℕ}
    (v : Fin n → ZMod p) :
    (∑ u, character u v) = if v = 0 then (Fintype.card (Fin n → ZMod p) : ℂ) else 0 := by
  classical
  by_cases hv : v = 0
  · simp [hv]
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hv'
      exact hv (funext hv')
    have hne : character v ≠ 1 := by
      intro h
      have hout := congrArg (fun e : AddChar (Fin n → ZMod p) ℂ => e (Pi.single i 1)) h
      have hv1 : dotProduct v (Pi.single i 1) = v i := by
        classical
        unfold dotProduct
        rw [← sum_erase_add _ _ (mem_univ i), Pi.single_eq_same, mul_one]
        have hz : (∑ j ∈ univ.erase i, v j * (Pi.single i (1 : ZMod p) : Fin n → ZMod p) j) = 0 := by
          apply sum_eq_zero
          intro j hj
          have hji := (mem_erase.mp hj).1
          simp [Pi.single_apply, hji, Ne.symm hji]
        rw [hz, zero_add]
      change ZMod.stdAddChar (dotProduct v (Pi.single i 1)) = 1 at hout
      have hvi : ZMod.stdAddChar (v i) = 1 := hv1 ▸ hout
      exact hi (ZMod.injective_stdAddChar (by simpa only [AddChar.map_zero_eq_one] using hvi))
    rw [if_neg hv]
    calc
      _ = ∑ u, character v u := sum_congr rfl (fun u _ => character_symm u v)
      _ = 0 := AddChar.sum_eq_zero_of_ne_one hne

private theorem eq_zero_of_all_evaluations_zero {p : ℕ} [NeZero p] {n : ℕ}
    (c : AddMonoidAlgebra ℤ (Fin n → ZMod p)) (h : ∀ u, evaluate u c = 0) : c = 0 := by
  classical
  ext t
  have hcount : (Fintype.card (Fin n → ZMod p) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Fin n → ZMod p) ≠ 0)
  have ht : (c.coeff t : ℂ) * (Fintype.card (Fin n → ZMod p) : ℂ) = 0 := calc
    _ = ∑ v, (c.coeff v : ℂ) * (∑ u, character u (v - t)) := by
      simp [char_sum, sub_eq_zero, mul_ite]
    _ = ∑ u, evaluate u c * character u (-t) := by
      simp only [eval_eq_sum, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, mul_assoc]
    _ = 0 := by simp [h]
  have hz := (mul_eq_zero.mp ht).resolve_right hcount
  have hz' : c.coeff t = 0 := by exact_mod_cast hz
  simpa using hz'

/-- If the hyperplanes perpendicular to the vectors cover the whole space,
the product of their group-ring differences vanishes over the integers. -/
theorem product_eq_zero_of_cover {p : ℕ} [NeZero p] {n : ℕ}
    {ι : Type*} [Fintype ι] (v : ι → Fin n → ZMod p)
    (cover : ∀ u : Fin n → ZMod p, ∃ i, dotProduct u (v i) = 0) :
    (∏ i, (1 - AddMonoidAlgebra.single (v i) 1 : AddMonoidAlgebra ℤ (Fin n → ZMod p))) = 0 := by
  classical
  apply eq_zero_of_all_evaluations_zero
  intro u
  obtain ⟨i, hi⟩ := cover u
  rw [map_prod]
  apply prod_eq_zero (mem_univ i)
  rw [map_sub, map_one, eval_single, Int.cast_one, one_mul]
  change 1 - ZMod.stdAddChar (dotProduct u (v i)) = 0
  rw [hi, AddChar.map_zero_eq_one, sub_self]

/-- The corresponding group-ring product also vanishes in characteristic p. -/
theorem mod_product_eq_zero_of_cover {p : ℕ} [NeZero p] {n : ℕ}
    {ι : Type*} [Fintype ι] (v : ι → Fin n → ZMod p)
    (cover : ∀ u : Fin n → ZMod p, ∃ i, dotProduct u (v i) = 0) :
    (∏ i, (1 - AddMonoidAlgebra.single (v i) 1 : AddMonoidAlgebra (ZMod p) (Fin n → ZMod p))) = 0 := by
  let f := AddMonoidAlgebra.mapRingHom (Fin n → ZMod p) (Int.castRingHom (ZMod p))
  have h := congrArg f (product_eq_zero_of_cover v cover)
  simpa [f, map_prod, map_sub] using h

end JaegerGroupRing




open scoped BigOperators
open Finset

namespace JaegerGroupSupport

variable {R G : Type*} [CommRing R] [AddCommGroup G] [Fintype G]

/-- Right multiplication by a basis term translates coefficients. -/
theorem coeff_mul_single_one (f : AddMonoidAlgebra R G) (b w : G) :
    (f * AddMonoidAlgebra.single b 1).coeff w = f.coeff (w - b) := by
  classical
  have hdec : (∑ v, AddMonoidAlgebra.single v (f.coeff v)) = f := by
    ext v
    simp [AddMonoidAlgebra.coeff_single]
  calc
    _ = ((∑ v, AddMonoidAlgebra.single v (f.coeff v)) *
        AddMonoidAlgebra.single b 1).coeff w :=
      congrArg (fun c : AddMonoidAlgebra R G => (c * AddMonoidAlgebra.single b 1).coeff w)
        hdec.symm
    _ = _ := by
      rw [sum_mul]
      simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, ← eq_sub_iff_add_eq]

private theorem one_eq_single_zero :
    (1 : AddMonoidAlgebra R G) = AddMonoidAlgebra.single 0 1 :=
  (map_one (AddMonoidAlgebra.singleZeroRingHom : R →+* AddMonoidAlgebra R G)).symm

/-- A nonzero coefficient is the sum of a subset of the indices of the factors. -/
theorem exists_subset_sum_of_coeff_ne_zero {ι : Type*} (v : ι → G) (s : Finset ι)
    (w : G) (hw : (∏ i ∈ s, (1 - AddMonoidAlgebra.single (v i) 1 :
      AddMonoidAlgebra R G)).coeff w ≠ 0) :
    ∃ t ⊆ s, w = ∑ i ∈ t, v i := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    refine ⟨∅, Subset.rfl, ?_⟩
    by_contra h
    have hw0 : w ≠ 0 := by simpa using h
    apply hw
    rw [prod_empty, one_eq_single_zero, AddMonoidAlgebra.coeff_single]
    simp [hw0, Ne.symm hw0]
  | @insert i s hi ih =>
    let f : AddMonoidAlgebra R G := ∏ j ∈ s, (1 - AddMonoidAlgebra.single (v j) 1)
    rw [prod_insert hi] at hw
    change ((1 - AddMonoidAlgebra.single (v i) 1) * f).coeff w ≠ 0 at hw
    rw [sub_mul, one_mul, mul_comm (AddMonoidAlgebra.single (v i) 1) f,
      AddMonoidAlgebra.coeff_sub] at hw
    change f.coeff w - (f * AddMonoidAlgebra.single (v i) 1).coeff w ≠ 0 at hw
    rw [coeff_mul_single_one] at hw
    by_cases hn : f.coeff w = 0
    · have hn' : f.coeff (w - v i) ≠ 0 := by
        intro h
        exact hw (by rw [hn, h, sub_self])
      obtain ⟨t, ht, hsum⟩ := ih (w - v i) hn'
      refine ⟨insert i t, insert_subset_insert i ht, ?_⟩
      rw [sum_insert (fun hit => hi (ht hit)), ← hsum]
      abel
    · obtain ⟨t, ht, hsum⟩ := ih w hn
      exact ⟨t, ht.trans (subset_insert i s), hsum⟩

/-- A vanishing product with a binomial factor makes its other factor invariant
under translation by the binomial's exponent. -/
theorem coeff_eq_coeff_sub_of_mul_sub_eq_zero (f : AddMonoidAlgebra R G) (b : G)
    (h : f * (1 - AddMonoidAlgebra.single b 1) = 0) (w : G) :
    f.coeff w = f.coeff (w - b) := by
  have hw := congrArg (fun c : AddMonoidAlgebra R G => c.coeff w) h
  change (f * (1 - AddMonoidAlgebra.single b 1)).coeff w = 0 at hw
  rw [mul_sub, mul_one, AddMonoidAlgebra.coeff_sub] at hw
  change f.coeff w - (f * AddMonoidAlgebra.single b 1).coeff w = 0 at hw
  rwa [coeff_mul_single_one, sub_eq_zero] at hw

theorem eq_zero_of_mul_sub_eq_zero_of_support (f : AddMonoidAlgebra R G) (b : G)
    (h : f * (1 - AddMonoidAlgebra.single b 1) = 0)
    (hs : ∀ w, f.coeff w ≠ 0 → f.coeff (w - b) = 0) :
    f = 0 := by
  ext w
  by_contra hw
  have hfw : f.coeff w ≠ 0 := by simpa using hw
  exact hfw ((coeff_eq_coeff_sub_of_mul_sub_eq_zero f b h w).trans (hs w hfw))

/-- Replacing an exponent by a natural multiple yields a divisible binomial. -/
theorem binomial_dvd_nsmul (v : G) (m : ℕ) :
    (1 - AddMonoidAlgebra.single v 1 : AddMonoidAlgebra R G) ∣
      1 - AddMonoidAlgebra.single (m • v) 1 := by
  have pow_single (k : ℕ) :
      (AddMonoidAlgebra.single v 1 : AddMonoidAlgebra R G) ^ k =
        AddMonoidAlgebra.single (k • v) 1 := by
    induction k with
    | zero => simpa using (one_eq_single_zero : (1 : AddMonoidAlgebra R G) = _)
    | succ k ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul,
        add_comm]
  simpa only [one_pow, pow_single] using
    (sub_dvd_pow_sub_pow (1 : AddMonoidAlgebra R G) (AddMonoidAlgebra.single v 1) m)

end JaegerGroupSupport




open scoped BigOperators
open Finset
open JaegerGroupSupport

namespace JaegerRowElimination

variable {p : ℕ} [Fact p.Prime] {n : ℕ}


private noncomputable def difference (v : (Fin n → ZMod p)) : (AddMonoidAlgebra (ZMod p) (Fin n → ZMod p)) :=
  1 - AddMonoidAlgebra.single v 1

private theorem difference_smul_dvd (v : (Fin n → ZMod p)) (c : ZMod p) :
    difference v ∣ difference (c • v) := by
  have hm : c.val • v = c • v := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hd := binomial_dvd_nsmul (R := ZMod p) v c.val
  simpa only [difference, hm] using hd

private theorem dvd_difference_smul {v : (Fin n → ZMod p)} {c : ZMod p} (hc : c ≠ 0) :
    difference (c • v) ∣ difference v := by
  have hd := difference_smul_dvd (c • v) c⁻¹
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hd

private noncomputable def column (e a : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p))
    (c : Fin n ⊕ Fin n) : (Fin n → ZMod p) :=
  Sum.elim (fun i => e (Pi.single i 1)) (fun i => a (Pi.single i 1)) c

private noncomputable def scaled (e a : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p))
    (stepsE stepsA : (Fin n → ZMod p)) (c : Fin n ⊕ Fin n) : (Fin n → ZMod p) :=
  Sum.elim (fun i => e (Pi.single i (stepsE i))) (fun i => a (Pi.single i (stepsA i))) c

private noncomputable def scalarAt (stepsE stepsA : (Fin n → ZMod p)) : Fin n ⊕ Fin n → ZMod p :=
  Sum.elim stepsE stepsA

private theorem scaled_eq_smul (e a : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p)) (stepsE stepsA : (Fin n → ZMod p)) (c : Fin n ⊕ Fin n) :
    scaled e a stepsE stepsA c = scalarAt stepsE stepsA c • column e a c := by
  classical
  have hs (i : Fin n) (r : ZMod p) :
      (Pi.single i r : (Fin n → ZMod p)) = r • (Pi.single i 1 : (Fin n → ZMod p)) := by
    funext j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Pi.single_apply, hij, Ne.symm hij]
  cases c with
  | inl i =>
    change e (Pi.single i (stepsE i)) = stepsE i • e (Pi.single i 1)
    rw [← e.map_smul, ← hs i (stepsE i)]
  | inr i =>
    change a (Pi.single i (stepsA i)) = stepsA i • a (Pi.single i 1)
    rw [← a.map_smul, ← hs i (stepsA i)]

private noncomputable def bitE (stepsE : (Fin n → ZMod p)) (t : Finset (Fin n ⊕ Fin n)) : (Fin n → ZMod p) :=
  fun i => if Sum.inl i ∈ t then stepsE i else 0

private noncomputable def bitA (stepsA : (Fin n → ZMod p)) (t : Finset (Fin n ⊕ Fin n)) : (Fin n → ZMod p) :=
  fun i => if Sum.inr i ∈ t then stepsA i else 0

private theorem sum_single_bitE (stepsE : (Fin n → ZMod p)) (t : Finset (Fin n ⊕ Fin n)) :
    (∑ i : Fin n, if Sum.inl i ∈ t then Pi.single i (stepsE i) else (0 : (Fin n → ZMod p))) =
      bitE stepsE t := by
  classical
  funext j
  simp only [Finset.sum_apply, bitE]
  rw [← sum_erase_add _ _ (mem_univ j)]
  have hz : (∑ i ∈ univ.erase j,
      ((if Sum.inl i ∈ t then Pi.single i (stepsE i) else (0 : (Fin n → ZMod p))) j)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hij := (mem_erase.mp hi).1
    split <;> simp [Pi.single_apply, hij, Ne.symm hij]
  rw [hz, zero_add]
  split <;> simp

private theorem sum_single_bitA (stepsA : (Fin n → ZMod p)) (t : Finset (Fin n ⊕ Fin n)) :
    (∑ i : Fin n, if Sum.inr i ∈ t then Pi.single i (stepsA i) else (0 : (Fin n → ZMod p))) =
      bitA stepsA t := by
  classical
  funext j
  simp only [Finset.sum_apply, bitA]
  rw [← sum_erase_add _ _ (mem_univ j)]
  have hz : (∑ i ∈ univ.erase j,
      ((if Sum.inr i ∈ t then Pi.single i (stepsA i) else (0 : (Fin n → ZMod p))) j)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hij := (mem_erase.mp hi).1
    split <;> simp [Pi.single_apply, hij, Ne.symm hij]
  rw [hz, zero_add]
  split <;> simp

private theorem sum_scaled (e a : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p)) (stepsE stepsA : (Fin n → ZMod p))
    (t : Finset (Fin n ⊕ Fin n)) :
    (∑ c ∈ t, scaled e a stepsE stepsA c) = e (bitE stepsE t) + a (bitA stepsA t) := by
  classical
  have hfilter : univ.filter (fun c => c ∈ t) = t := by ext c; simp
  calc
    _ = ∑ c, if c ∈ t then scaled e a stepsE stepsA c else 0 := by rw [← sum_filter, hfilter]
    _ = e (bitE stepsE t) + a (bitA stepsA t) := by
      rw [Fintype.sum_sum_type, ← sum_single_bitE, ← sum_single_bitA, map_sum, map_sum]
      congr 1 <;> apply sum_congr rfl <;> intro i _ <;> split <;> simp [scaled, *]

private theorem mem_of_add_bit_sub_bit {B : Finset (ZMod p)} {x d : ZMod p}
    (hx : x ∈ B) (hp : x + d ∈ B) (hm : x - d ∈ B) (α β : Prop)
    [Decidable α] [Decidable β] :
    x + ((if α then d else 0) - (if β then d else 0)) ∈ B := by
  by_cases ha : α <;> by_cases hb : β
  · simpa [ha, hb] using hx
  · simpa [ha, hb] using hp
  · simpa [ha, hb, sub_eq_add_neg] using hm
  · simpa [ha, hb] using hx

private noncomputable def goodPositions (a : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p))
    (B : Fin n → Finset (ZMod p)) (u : (Fin n → ZMod p)) : Finset (Fin n) :=
  univ.filter (fun i => a.symm u i ∈ B i)

/-- Two disjoint boxes with midpoint sets allow one factor indexed by the
second basis to be deleted from a vanishing product. -/
theorem exists_erased_product_eq_zero
    (e a : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p)) (A B : Fin n → Finset (ZMod p))
    (hA : ∀ i, (A i).Nonempty) (hB : ∀ i, (B i).Nonempty)
    (mA : ∀ i x, x ∈ A i → ∃ d ≠ 0, x + d ∈ A i ∧ x - d ∈ A i)
    (mB : ∀ i x, x ∈ B i → ∃ d ≠ 0, x + d ∈ B i ∧ x - d ∈ B i)
    (disjoint : ∀ u : (Fin n → ZMod p), (∀ i, e.symm u i ∈ A i) → ∃ j, a.symm u j ∉ B j)
    (hzero : (∏ c, difference (column e a c)) = 0) :
    ∃ j, (∏ c ∈ univ.erase (Sum.inr j), difference (column e a c)) = 0 := by
  classical
  let box : Finset (Fin n → ZMod p) := univ.filter (fun u => ∀ i, e.symm u i ∈ A i)
  have box_nonempty : box.Nonempty := by
    choose x hx using hA
    exact ⟨e x, by simp [box, hx]⟩
  obtain ⟨u, hu, hmax⟩ := exists_max_image box (fun u => (goodPositions a B u).card) box_nonempty
  have huA : ∀ i, e.symm u i ∈ A i := by simpa [box] using hu
  obtain ⟨j, hj⟩ := disjoint u huA
  refine ⟨j, ?_⟩
  choose stepsE hStepE hStepEp hStepEm using fun i => mA i _ (huA i)
  have hStepAchoose (i : Fin n) :
      ∃ d : ZMod p, d ≠ 0 ∧
        (a.symm u i ∈ B i → a.symm u i + d ∈ B i ∧ a.symm u i - d ∈ B i) ∧
        (i = j → a.symm u i + d ∈ B i) := by
    by_cases hi : a.symm u i ∈ B i
    · obtain ⟨d, hd, hp, hm⟩ := mB i _ hi
      exact ⟨d, hd, fun _ => ⟨hp, hm⟩, fun e => (hj (e ▸ hi)).elim⟩
    · obtain ⟨b, hb⟩ := hB i
      refine ⟨b - a.symm u i, sub_ne_zero.mpr (fun h => hi (h ▸ hb)),
        fun h => (hi h).elim, fun _ => ?_⟩
      simpa only [add_sub_cancel] using hb
  choose stepsA hStepA hStepAmid hStepAj using hStepAchoose
  have hscaled (c : Fin n ⊕ Fin n) :
      difference (column e a c) ∣ difference (scaled e a stepsE stepsA c) := by
    rw [scaled_eq_smul]
    exact difference_smul_dvd _ _
  have hunscaled (c : Fin n ⊕ Fin n) :
      difference (scaled e a stepsE stepsA c) ∣ difference (column e a c) := by
    rw [scaled_eq_smul]
    exact dvd_difference_smul (by cases c with
      | inl i => exact hStepE i
      | inr i => exact hStepA i)
  have hfull : (∏ c, difference (scaled e a stepsE stepsA c)) = 0 := by
    have hd := Finset.prod_dvd_prod_of_dvd (s := (univ : Finset (Fin n ⊕ Fin n)))
      (fun c => difference (column e a c)) (fun c => difference (scaled e a stepsE stepsA c))
      (fun c _ => hscaled c)
    rw [hzero, zero_dvd_iff] at hd
    exact hd
  let S : Finset (Fin n ⊕ Fin n) := univ.erase (Sum.inr j)
  let q : (AddMonoidAlgebra (ZMod p) (Fin n → ZMod p)) := ∏ c ∈ S, difference (scaled e a stepsE stepsA c)
  let b : (Fin n → ZMod p) := a (Pi.single j (stepsA j))
  have hqb : q * difference b = 0 := by
    rw [← prod_erase_mul _ _ (mem_univ (Sum.inr j))] at hfull
    exact hfull
  have hq : q = 0 := by
    apply eq_zero_of_mul_sub_eq_zero_of_support q b hqb
    intro w hw
    by_contra hw'
    have hsupport (x : (Fin n → ZMod p)) (hx : q.coeff x ≠ 0) :
        ∃ t ⊆ S, x = e (bitE stepsE t) + a (bitA stepsA t) := by
      obtain ⟨t, ht, hsum⟩ := exists_subset_sum_of_coeff_ne_zero
        (scaled e a stepsE stepsA) S x hx
      exact ⟨t, ht, hsum.trans (sum_scaled e a stepsE stepsA t)⟩
    obtain ⟨t, ht, hwt⟩ := hsupport w hw
    obtain ⟨t', ht', hwt'⟩ := hsupport (w - b) hw'
    let u' : (Fin n → ZMod p) := u + (e (bitE stepsE t) - e (bitE stepsE t'))
    have hu'e : e.symm u' = e.symm u + (bitE stepsE t - bitE stepsE t') := by simp [u']
    have hu'a : a.symm u' = a.symm u + (bitA stepsA t' - bitA stepsA t + Pi.single j (stepsA j)) := by
      have hr : e (bitE stepsE t) - e (bitE stepsE t') =
          a (bitA stepsA t') - a (bitA stepsA t) + b := by
        have heq := congrArg (fun x : (Fin n → ZMod p) => x + b) hwt'
        rw [sub_add_cancel, hwt] at heq
        calc
          _ = (e (bitE stepsE t) + a (bitA stepsA t)) - e (bitE stepsE t') -
              a (bitA stepsA t) := by abel
          _ = _ := by rw [heq]; abel
      simp [u', hr, b]
    have hu'A : ∀ i, e.symm u' i ∈ A i := by
      intro i
      rw [hu'e]
      exact mem_of_add_bit_sub_bit (huA i) (hStepEp i) (hStepEm i) _ _
    have hkeep : goodPositions a B u ⊆ goodPositions a B u' := by
      intro i hi
      simp only [goodPositions, mem_filter, mem_univ, true_and] at hi ⊢
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [hu'a]
      have hstep := mem_of_add_bit_sub_bit hi ((hStepAmid i hi).1) ((hStepAmid i hi).2)
        (Sum.inr i ∈ t') (Sum.inr i ∈ t)
      simpa [bitA, Pi.single_apply, hij, Ne.symm hij] using hstep
    have hnew : j ∈ goodPositions a B u' := by
      simp only [goodPositions, mem_filter, mem_univ, true_and]
      have hm1 : Sum.inr j ∉ t := fun h => (mem_erase.mp (ht h)).1 rfl
      have hm2 : Sum.inr j ∉ t' := fun h => (mem_erase.mp (ht' h)).1 rfl
      simpa [hu'a, bitA, hm1, hm2] using hStepAj j rfl
    have hstrict : goodPositions a B u ⊂ goodPositions a B u' := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hkeep, ?_⟩
      intro h
      rw [← h] at hnew
      exact hj ((mem_filter.mp hnew).2)
    have hmax' := hmax u' (by simp [box, hu'A])
    exact (not_lt_of_ge hmax') (card_lt_card hstrict)
  have hd := Finset.prod_dvd_prod_of_dvd (s := S)
    (fun c => difference (scaled e a stepsE stepsA c)) (fun c => difference (column e a c))
    (fun c _ => hunscaled c)
  change q ∣ (∏ c ∈ S, difference (column e a c)) at hd
  rwa [hq, zero_dvd_iff] at hd

end JaegerRowElimination




open scoped BigOperators
open Finset
open JaegerGroupSupport

namespace JaegerGroupProjection

variable {p : ℕ} [Fact p.Prime] {n : ℕ}


/-- Dropping one standard coordinate. -/
def removeCoordinate (i : Fin (n + 1)) : (Fin (n + 1) → ZMod p) →+ (Fin n → ZMod p) where
  toFun x j := x (i.succAbove j)
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem removeCoordinate_insertNth (i : Fin (n + 1)) (t : ZMod p) (x : (Fin n → ZMod p)) :
    removeCoordinate i (i.insertNth t x) = x := by
  funext j
  simp [removeCoordinate]

private def insertEquiv (i : Fin (n + 1)) : ZMod p × (Fin n → ZMod p) ≃ (Fin (n + 1) → ZMod p) where
  toFun x := i.insertNth x.1 x.2
  invFun x := (x i, removeCoordinate i x)
  left_inv x := by ext <;> simp [removeCoordinate]
  right_inv x := by
    change i.insertNth (x i) (i.removeNth x) = x
    rw [Fin.insertNth_removeNth, Function.update_eq_self]

private theorem coeff_eq_insert_zero (f : (AddMonoidAlgebra (ZMod p) (Fin (n + 1) → ZMod p))) (i : Fin (n + 1))
    (h : f * (1 - AddMonoidAlgebra.single (Pi.single i 1 : (Fin (n + 1) → ZMod p)) 1) = 0)
    (t : ZMod p) (x : (Fin n → ZMod p)) : f.coeff (i.insertNth t x) = f.coeff (i.insertNth 0 x) := by
  classical
  let b : (Fin (n + 1) → ZMod p) := Pi.single i 1
  have hmove (v : (Fin (n + 1) → ZMod p)) : f.coeff v = f.coeff (v - b) :=
    coeff_eq_coeff_sub_of_mul_sub_eq_zero f b h v
  have hpow (k : ℕ) (v : (Fin (n + 1) → ZMod p)) : f.coeff v = f.coeff (v - k • b) := by
    induction k generalizing v with
    | zero => simp
    | succ k ih =>
      calc
        _ = f.coeff (v - b) := hmove v
        _ = f.coeff (v - b - k • b) := ih (v - b)
        _ = _ := by rw [succ_nsmul]; abel
  have hnum : t.val • b = t • b := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have he : i.insertNth t x - t • b = i.insertNth 0 x := by
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j
    · simp [b]
    · simp [b, Pi.single_apply, Fin.succAbove_ne]
  simpa only [hnum, he] using hpow t.val (i.insertNth t x)

/-- If multiplication by a standard-coordinate binomial kills an element,
its projection to the remaining coordinates is zero in characteristic p. -/
theorem map_removeCoordinate_eq_zero (f : (AddMonoidAlgebra (ZMod p) (Fin (n + 1) → ZMod p))) (i : Fin (n + 1))
    (h : f * (1 - AddMonoidAlgebra.single (Pi.single i 1 : (Fin (n + 1) → ZMod p)) 1) = 0) :
    AddMonoidAlgebra.mapDomainRingHom (ZMod p) (removeCoordinate (p := p) i) f = 0 := by
  classical
  let project := AddMonoidAlgebra.mapDomainRingHom (ZMod p) (removeCoordinate (p := p) i)
  have hdec : (∑ w, AddMonoidAlgebra.single w (f.coeff w)) = f := by
    ext w
    simp [AddMonoidAlgebra.coeff_single]
  have hsum :
      (∑ w, project (AddMonoidAlgebra.single w (f.coeff w))) =
        ∑ z : ZMod p × (Fin n → ZMod p), project (AddMonoidAlgebra.single
          (i.insertNth z.1 z.2) (f.coeff (i.insertNth z.1 z.2))) := by
    exact ((insertEquiv i).sum_comp (fun w => project (AddMonoidAlgebra.single w (f.coeff w)))).symm
  change project f = 0
  rw [← hdec, map_sum, hsum, Fintype.sum_prod_type]
  simp only [coeff_eq_insert_zero f i h]
  have hterm (t : ZMod p) (x : (Fin n → ZMod p)) :
      project (AddMonoidAlgebra.single (i.insertNth t x) (f.coeff (i.insertNth 0 x))) =
        AddMonoidAlgebra.single x (f.coeff (i.insertNth 0 x)) := by
    simp [project, removeCoordinate_insertNth]
  simp only [hterm, sum_const, card_univ, ZMod.card]
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

end JaegerGroupProjection




open scoped BigOperators
open Finset
open JaegerDilation JaegerMidpoints JaegerGroupRing JaegerGroupProjection
open JaegerRowElimination

namespace JaegerLargePrime

variable {p : ℕ} [Fact p.Prime]

private noncomputable def rowBasis {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p))
    (hA : IsUnit A.det) : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p) :=
  A.transpose.toLinearEquiv' (Matrix.invertibleOfIsUnitDet _ (by simpa using hA))

private theorem rowBasis_single {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p))
    (hA : IsUnit A.det) (i : Fin n) :
    rowBasis A hA (Pi.single i 1) = A i := by
  change (A.transpose.toLinearEquiv' _ : Module.End (ZMod p) (Fin n → ZMod p))
    (Pi.single i 1) = A i
  rw [Matrix.toLinearEquiv'_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  rfl

private noncomputable def vectors {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    Fin n ⊕ Fin n → Fin n → ZMod p :=
  Sum.elim (fun i => Pi.single i 1) (fun i => A i)

private theorem column_eq_vectors {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p))
    (hA : IsUnit A.det) (c : Fin n ⊕ Fin n) :
    column (LinearEquiv.refl (ZMod p) (Fin n → ZMod p)) (rowBasis A hA) c = vectors A c := by
  cases c with
  | inl i => rfl
  | inr i => exact rowBasis_single A hA i

private theorem midpoint_as_steps (S : Finset (ZMod p))
    (hmid : ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ 2 * x = y + z) :
    ∀ x ∈ S, ∃ d ≠ 0, x + d ∈ S ∧ x - d ∈ S := by
  intro x hx
  obtain ⟨y, hy, z, hz, hne, he⟩ := hmid x hx
  refine ⟨y - x, sub_ne_zero.mpr ?_, ?_, ?_⟩
  · intro h
    exact hne (by linear_combination he + 2 * h)
  · simpa only [add_sub_cancel] using hy
  · rwa [show x - (y - x) = z by linear_combination he]

private theorem exists_erased_zero {n : ℕ} (hn : 0 < n) (hp : 61 < p) (h79 : p ≠ 79)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (hA : IsUnit A.det)
    (hzero : (∏ c, difference (vectors A c)) = 0) :
    ∃ j, (∏ c ∈ univ.erase (Sum.inr j), difference (vectors A c)) = 0 := by
  classical
  let a := rowBasis A hA
  let e := LinearEquiv.refl (ZMod p) (Fin n → ZMod p)
  obtain ⟨S, hS, h0, hcard, hmid⟩ := small_nonzero_midpoint_set (Fact.out : p.Prime) hp h79
  have hsize : ((∏ _ : Fin n, S.card) * (∏ _ : Fin n, S.card)) <
      (Fintype.card (ZMod p) - 1) ^ Fintype.card (Fin n) := by
    simp only [prod_const, card_univ, Fintype.card_fin, ZMod.card, ← mul_pow]
    exact Nat.pow_lt_pow_left (by simpa only [pow_two] using hcard) (by omega)
  obtain ⟨scale, hscale, hsep⟩ :=
    exists_dilation_avoiding (fun _ => S) (fun _ => S) a.symm (fun _ => h0) hsize
  let B : Fin n → Finset (ZMod p) := fun i => S.image (fun s => scale i * s)
  have hB (i : Fin n) : (B i).Nonempty := hS.image _
  have hBmid (i : Fin n) (x : ZMod p) (hx : x ∈ B i) :
      ∃ d ≠ 0, x + d ∈ B i ∧ x - d ∈ B i := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨d, hd, hplus, hminus⟩ := midpoint_as_steps S hmid y hy
    refine ⟨scale i * d, mul_ne_zero (hscale i) hd, ?_, ?_⟩
    · exact mem_image.mpr ⟨y + d, hplus, by rw [mul_add]⟩
    · exact mem_image.mpr ⟨y - d, hminus, by rw [mul_sub]⟩
  have hdisj (u : Fin n → ZMod p) (hu : ∀ i, e.symm u i ∈ S) :
      ∃ i, a.symm u i ∉ B i := by
    by_contra! hall
    have hex (i : Fin n) : ∃ s ∈ S, scale i * s = a.symm u i := mem_image.mp (hall i)
    choose x hx heq using hex
    exact hsep u x hu hx (funext fun i => (heq i).symm)
  have hz : (∏ c, difference (column e a c)) = 0 := by
    simpa only [e, a, column_eq_vectors] using hzero
  obtain ⟨j, hj⟩ := exists_erased_product_eq_zero e a (fun _ => S) B (fun _ => hS) hB
    (fun _ => midpoint_as_steps S hmid) hBmid hdisj hz
  exact ⟨j, by simpa only [e, a, column_eq_vectors] using hj⟩

private def keptIndices {n : ℕ} (i j : Fin (n + 1)) :
    (Fin n ⊕ Fin n) ↪ (Fin (n + 1) ⊕ Fin (n + 1)) where
  toFun := Sum.map i.succAbove j.succAbove
  inj' := Sum.map_injective.mpr ⟨Fin.succAbove_right_injective, Fin.succAbove_right_injective⟩

private theorem map_keptIndices {n : ℕ} (i j : Fin (n + 1)) :
    (univ.map (keptIndices i j)) = (univ.erase (Sum.inr j)).erase (Sum.inl i) := by
  classical
  ext c
  cases c with
  | inl a =>
    refine Fin.succAboveCases i ?_ (fun k => ?_) a
    · simp [keptIndices, Fin.succAbove_ne]
    · exact iff_of_true (mem_map.mpr ⟨Sum.inl k, mem_univ _, rfl⟩)
        (by simp [Fin.succAbove_ne])
  | inr a =>
    refine Fin.succAboveCases j ?_ (fun k => ?_) a
    · simp [keptIndices, Fin.succAbove_ne]
    · exact iff_of_true (mem_map.mpr ⟨Sum.inr k, mem_univ _, rfl⟩)
        (by simp [Fin.succAbove_ne])

private theorem removeCoordinate_single {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    removeCoordinate i (Pi.single (i.succAbove k) (1 : ZMod p)) = Pi.single k 1 := by
  classical
  funext a
  by_cases ha : a = k
  · subst a
    simp [removeCoordinate]
  · have hne : i.succAbove a ≠ i.succAbove k :=
      fun h => ha (Fin.succAbove_right_injective h)
    simp [removeCoordinate, Pi.single_apply, ha, Ne.symm ha, hne, Ne.symm hne]

private theorem erase_project {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) (i j : Fin (n + 1))
    (h : (∏ c ∈ univ.erase (Sum.inr j), difference (vectors A c)) = 0) :
    (∏ c, difference (vectors (A.submatrix j.succAbove i.succAbove) c)) = 0 := by
  classical
  let S : Finset (Fin (n + 1) ⊕ Fin (n + 1)) := univ.erase (Sum.inr j)
  let f := AddMonoidAlgebra.mapDomainRingHom (ZMod p) (removeCoordinate (p := p) i)
  have hi : Sum.inl i ∈ S := by simp [S]
  have hz : (∏ c ∈ S.erase (Sum.inl i), difference (vectors A c)) *
      (1 - AddMonoidAlgebra.single (Pi.single i 1 : Fin (n + 1) → ZMod p) 1) = 0 := by
    change _ * difference (vectors A (Sum.inl i)) = 0
    rwa [prod_erase_mul _ _ hi]
  have hp := map_removeCoordinate_eq_zero _ i hz
  change f (∏ c ∈ S.erase (Sum.inl i), difference (vectors A c)) = 0 at hp
  rw [map_prod, show S.erase (Sum.inl i) = univ.map (keptIndices i j) by
    exact (map_keptIndices i j).symm, prod_map] at hp
  have hf (v : Fin (n + 1) → ZMod p) : f (difference v) = difference (removeCoordinate i v) := by
    simp only [difference, map_sub, map_one]
    simp [f]
  simp only [hf] at hp
  have hvec (c : Fin n ⊕ Fin n) :
      removeCoordinate i (vectors A (keptIndices i j c)) =
        vectors (A.submatrix j.succAbove i.succAbove) c := by
    cases c with
    | inl k => exact removeCoordinate_single i k
    | inr k => rfl
  simpa only [hvec] using hp

/-- The group-algebra product of the coordinate and row binomials is nonzero. -/
private theorem group_product_ne_zero (hp : 61 < p) (h79 : p ≠ 79) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (hA : IsUnit A.det) :
    (∏ c, difference (vectors A c)) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro hzero
    obtain ⟨j, hj⟩ := exists_erased_zero (Nat.succ_pos _) hp h79 A hA hzero
    have hex : ∃ i : Fin (n + 1), (A.submatrix j.succAbove i.succAbove).det ≠ 0 := by
      by_contra! h
      have hz : A.det = 0 := by rw [Matrix.det_succ_row A j]; simp [h]
      exact hA.ne_zero hz
    obtain ⟨i, hi⟩ := hex
    exact ih _ (isUnit_iff_ne_zero.mpr hi) (erase_project A i j hj)

/-- Alon–Jaeger–Tarsi over the large prime fields of Nagy and Pach. -/
theorem exists_nowhere_zero (hp : 61 < p) (h79 : p ≠ 79) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (hA : IsUnit A.det) :
    ∃ x : Fin n → ZMod p, (∀ i, x i ≠ 0) ∧ (∀ i, A.mulVec x i ≠ 0) := by
  classical
  by_contra! h
  have hcover (x : Fin n → ZMod p) : ∃ c, dotProduct x (vectors A c) = 0 := by
    by_cases hx : ∀ i, x i ≠ 0
    · obtain ⟨i, hi⟩ := h x hx
      exact ⟨Sum.inr i, by simpa [vectors, Matrix.mulVec, dotProduct_comm] using hi⟩
    · obtain ⟨i, hi⟩ := not_forall.mp hx
      refine ⟨Sum.inl i, ?_⟩
      change dotProduct x (Pi.single i 1) = 0
      rw [dotProduct_comm, single_dotProduct, one_mul, not_not.mp hi]
  exact group_product_ne_zero hp h79 n A hA (mod_product_eq_zero_of_cover (vectors A) hcover)

end JaegerLargePrime


theorem OMA.solution : OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1.H1 := by
  intro p hprime hlo h79 n A hA
  obtain ⟨x, hx, hAx⟩ := JaegerLargePrime.exists_nowhere_zero hlo h79 A hA
  exact ⟨x, A.mulVec x, hx, hAx, rfl⟩
