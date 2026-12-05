import OMAStatements.S_arxiv_2607_20765
import Mathlib

open OMA.S_arxiv_2607_20765

def OMA.csum (a : ZMod 333 → ℤ) (k : ZMod 3) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j => reduce j = k), a j

lemma OMA.shift (a : ZMod 333 → ℤ) (j : ZMod 333) (t : ZMod 3) :
    ∑ s ∈ Finset.univ.filter (fun s => reduce s = t), a (j + s) = OMA.csum a (reduce j + t) := by
  unfold OMA.csum
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Equiv.sum_comp (Equiv.addLeft j) (fun x => if reduce x = reduce j + t then a x else 0)]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Equiv.coe_addLeft, map_add, add_right_inj]

lemma OMA.compress (a : ZMod 333 → ℤ) (t : ZMod 3) :
    ∑ s ∈ Finset.univ.filter (fun s => reduce s = t), autocorrelation a s
      = ∑ k : ZMod 3, OMA.csum a k * OMA.csum a (k + t) := by
  unfold autocorrelation
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, OMA.shift]
  rw [← Finset.sum_fiberwise Finset.univ (fun j => reduce j) (fun i => a i * OMA.csum a (reduce i + t))]
  apply Finset.sum_congr rfl
  intro k _
  unfold OMA.csum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

lemma OMA.sum3 (f : ZMod 3 → ℤ) : ∑ k : ZMod 3, f k = f 0 + f 1 + f 2 := by
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma OMA.mult (a : ZMod 333 → ℤ) (u : (ZMod 333)ˣ) (hu : reduce (u : ZMod 333) = 2)
    (h : ∀ j, a ((u : ZMod 333) * j) = a j) : OMA.csum a 2 = OMA.csum a 1 := by
  unfold OMA.csum
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Equiv.sum_comp (Units.mulLeft u) (fun x => if reduce x = 2 then a x else 0)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Units.mulLeft_apply, map_mul, hu, h]
  have : ∀ z : ZMod 3, (2 * z = 2 ↔ z = 1) := by decide
  simp only [this]

lemma OMA.card0 : ((Finset.univ.filter (fun s : ZMod 333 => reduce s = 0)).erase 0).card = 110 := by
  decide

lemma OMA.card1 : (Finset.univ.filter (fun s : ZMod 333 => reduce s = 1)).card = 111 := by
  decide

lemma OMA.sq16 : ∀ p q : ZMod 16, p ^ 2 + q ^ 2 ≠ 12 := by decide

lemma OMA.auto0 (a : ZMod 333 → ℤ) (h : ∀ j, a j = 1 ∨ a j = -1) : autocorrelation a 0 = 333 := by
  unfold autocorrelation
  have : ∀ j, a j * a (j + 0) = 1 := by
    intro j; rw [add_zero]; rcases h j with h | h <;> rw [h] <;> norm_num
  simp only [this, Finset.sum_const, Finset.card_univ, ZMod.card]
  norm_num

lemma OMA.key (a b : ZMod 333 → ℤ) (u : (ZMod 333)ˣ)
    (hpm : ∀ j, (a j = 1 ∨ a j = -1) ∧ (b j = 1 ∨ b j = -1))
    (hpaf : ∀ s : ZMod 333, s ≠ 0 → autocorrelation a s + autocorrelation b s = -2)
    (hfix : ∀ j, a ((u : ZMod 333) * j) = a j ∧ b ((u : ZMod 333) * j) = b j)
    (hu : reduce (u : ZMod 333) = 2) : False := by
  have ma := OMA.mult a u hu (fun j => (hfix j).1)
  have mb := OMA.mult b u hu (fun j => (hfix j).2)
  have a0 := OMA.auto0 a (fun j => (hpm j).1)
  have b0 := OMA.auto0 b (fun j => (hpm j).2)
  have ca0 := OMA.compress a 0
  have cb0 := OMA.compress b 0
  have ca1 := OMA.compress a 1
  have cb1 := OMA.compress b 1
  rw [OMA.sum3] at ca0 cb0 ca1 cb1
  simp only [add_zero, show (1 : ZMod 3) + 1 = 2 from rfl, show (2 : ZMod 3) + 1 = 0 from rfl,
    zero_add] at ca0 cb0 ca1 cb1
  have s0 : ∑ s ∈ Finset.univ.filter (fun s : ZMod 333 => reduce s = 0),
      (autocorrelation a s + autocorrelation b s) = 446 := by
    rw [← Finset.add_sum_erase _ _ (by simp : (0 : ZMod 333) ∈ Finset.univ.filter (fun s : ZMod 333 => reduce s = 0))]
    rw [Finset.sum_congr rfl (fun s hs => hpaf s (Finset.ne_of_mem_erase hs))]
    rw [Finset.sum_const, OMA.card0, a0, b0]
    norm_num
  have s1 : ∑ s ∈ Finset.univ.filter (fun s : ZMod 333 => reduce s = 1),
      (autocorrelation a s + autocorrelation b s) = -222 := by
    rw [Finset.sum_congr rfl (fun s hs => hpaf s (by
      rintro rfl; simp at hs))]
    rw [Finset.sum_const, OMA.card1]
    norm_num
  rw [Finset.sum_add_distrib, ca0, cb0] at s0
  rw [Finset.sum_add_distrib, ca1, cb1] at s1
  rw [ma] at s0 s1
  rw [mb] at s0 s1
  have e : (OMA.csum a 0 - OMA.csum a 1) ^ 2 + (OMA.csum b 0 - OMA.csum b 1) ^ 2 = 668 := by
    linear_combination s0 - s1
  have e16 := congrArg (fun z : ℤ => (z : ZMod 16)) e
  simp only [Int.cast_add, Int.cast_pow] at e16
  exact OMA.sq16 _ _ (by rw [e16]; decide)

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_20765.main := by
  intro a b u hpm hpaf hfix
  have hu : IsUnit (reduce (u : ZMod 333)) := u.isUnit.map reduce
  have h3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases h3 (reduce (u : ZMod 333)) with h | h | h
  · rw [h] at hu
    exact absurd hu not_isUnit_zero
  · exact h
  · exact (OMA.key a b u hpm hpaf hfix h).elim
