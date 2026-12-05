import OMAReductions.R_Erdos1074_erdos_1074_parts_i_R1
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Split the EHS density by short Wilson tails -/

namespace OMA.R_Erdos1074_erdos_1074_parts_i_R1_H2_R1

open Finset Nat
open scoped BigOperators Nat

private theorem tail_factorial_mod {p m : ℕ} (hm : m < p) :
    ((p-1) ! : ZMod p) =
      (m ! : ZMod p) * ((-1 : ZMod p)^(p-1-m)) * ((p-1-m) ! : ZMod p) := by
  let d := p-1-m
  have hsplit : m+d = p-1 := by dsimp [d]; omega
  let F := fun i : ℕ => -(↑(i+1) : ZMod p)
  have htail : ((m+1).ascFactorial d : ZMod p) = ∏ i ∈ range d, F i := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod, ← Finset.prod_range_reflect F]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp [F]
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add]
    have he : (m + 1 + i) + (d - 1 - i + 1) = p := by omega
    rw [he, ZMod.natCast_self]
  have hprod : (∏ i ∈ range d, F i) = (-1 : ZMod p)^d * (d ! : ZMod p) := by
    have hconst : (∏ _i ∈ range d, (-1 : ZMod p)) = (-1 : ZMod p)^d := by simp
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, ← hconst, ← Finset.prod_mul_distrib]
    simp [F]
  calc
    ((p-1) ! : ZMod p) = (m ! : ZMod p) * ((m+1).ascFactorial d : ZMod p) := by
      rw [← Nat.cast_mul, Nat.factorial_mul_ascFactorial, hsplit]
    _ = _ := by rw [htail, hprod, mul_assoc]

private theorem factorial_divisor_wilson_tail {p m : ℕ} (hp : p.Prime) (hm : m < p) :
    p ∣ m ! + 1 ↔ ((p-1-m) ! : ZMod p) = (-1 : ZMod p)^(p-1-m) := by
  let : Fact p.Prime := ⟨hp⟩
  let d := p-1-m
  have h := tail_factorial_mod hm
  change ((p-1) ! : ZMod p) = (m ! : ZMod p) * (-1)^d * (d ! : ZMod p) at h
  rw [ZMod.wilsons_lemma] at h
  have hun : ((-1 : ZMod p)^d) * (-1)^d = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro hz
    have hh : (m ! : ZMod p) = -1 := eq_neg_of_add_eq_zero_left hz
    rw [hh, mul_assoc, neg_one_mul] at h
    have he : (-1 : ZMod p)^d * (d ! : ZMod p) = 1 := by linear_combination h
    calc
      (d ! : ZMod p) = (-1 : ZMod p)^d * ((-1 : ZMod p)^d * (d ! : ZMod p)) := by
        rw [← mul_assoc, hun, one_mul]
      _ = (-1 : ZMod p)^d := by rw [he, mul_one]
  · intro he
    rw [he, mul_assoc, hun, mul_one] at h
    rw [← h, neg_add_cancel]


/-- A prime dividing a factorial plus one exceeds the factorial argument. -/
private theorem prime_gt_of_factorial_add_one {p m : ℕ} (hp : p.Prime) (hd : p ∣ m !+1) :
    m < p := by
  by_contra! h
  have hf : p ∣ m ! := Nat.dvd_factorial hp.pos h
  have hone : p ∣ 1 := by simpa using Nat.dvd_sub hd hf
  exact hp.ne_one (Nat.dvd_one.mp hone)


open Filter
open scoped Topology Classical

/-- A witness up to twice the factorial argument tested against its Wilson tail. -/
private def near (m : ℕ) : Prop := 1 ≤ m ∧ ∃ p : ℕ,
  p.Prime ∧ m < p ∧ p ≤ 2*m ∧ ¬p ≡ 1 [MOD m] ∧
  ((p-1-m) ! : ZMod p) = (-1 : ZMod p)^(p-1-m)

/-- A larger witness with no witness in the near interval. -/
private def farOnly (m : ℕ) : Prop := ¬near m ∧ 1 ≤ m ∧ ∃ p : ℕ,
  p.Prime ∧ 2*m < p ∧ ¬p ≡ 1 [MOD m] ∧ p ∣ m !+1

private theorem split_membership (m : ℕ) :
    m ∈ Erdos1074.EHSNumbers ↔ near m ∨ farOnly m := by
  constructor
  · rintro ⟨hm,p,hp,hmod,hd⟩
    by_cases hnear : near m
    · exact Or.inl hnear
    have hmp := prime_gt_of_factorial_add_one hp hd
    by_cases hpos : p ≤ 2*m
    · exact (hnear ⟨hm,p,hp,hmp,hpos,hmod,(factorial_divisor_wilson_tail hp hmp).mp hd⟩).elim
    · exact Or.inr ⟨hnear,hm,p,hp,by omega,hmod,hd⟩
  · rintro (⟨hm,p,hp,hmp,_,hmod,ht⟩ | ⟨_,hm,p,hp,_,hmod,hd⟩)
    · exact ⟨hm,p,hp,hmod,(factorial_divisor_wilson_tail hp hmp).mpr ht⟩
    · exact ⟨hm,p,hp,hmod,hd⟩

private theorem split_count (N : ℕ) :
    ((range N).filter (· ∈ Erdos1074.EHSNumbers)).card =
      ((range N).filter near).card + ((range N).filter farOnly).card := by
  have heq : (range N).filter (· ∈ Erdos1074.EHSNumbers) =
      (range N).filter (fun m => near m ∨ farOnly m) := by
    ext m
    simp only [mem_filter, split_membership]
  rw [heq, filter_or, card_union_of_disjoint]
  exact disjoint_filter.mpr (fun _ _ hNear hFar => hFar.1 hNear)

private noncomputable def ratio (P : ℕ → Prop) (k : ℕ) : ℝ :=
  (((range (k^2)).filter P).card : ℝ) / ((k^2 : ℕ) : ℝ)

/-- Limit for numbers with a witness in the short Wilson-tail interval. -/
def H1 : Prop := ∃ c : ℝ, Tendsto (ratio near) atTop (𝓝 c)

/-- Limit for numbers with a more distant witness and none in the short interval. -/
def H2 : Prop := ∃ c : ℝ, Tendsto (ratio farOnly) atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_Erdos1074_erdos_1074_parts_i_R1.H2 := by
  rintro ⟨c,hc⟩ ⟨d,hd⟩
  refine ⟨c+d, ?_⟩
  convert hc.add hd using 1
  ext k
  simp only [ratio, split_count, Nat.cast_add, add_div]

end OMA.R_Erdos1074_erdos_1074_parts_i_R1_H2_R1
