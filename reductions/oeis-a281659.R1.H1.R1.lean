import OMAReductions.R_oeis_a281659_R1
import Mathlib.Data.Nat.Squarefree

/-! Both quadratic constraints respect multiplication by a square. Odd
squarefree cores of even inputs need only be represented after multiplication
by four, which also handles the exceptional cores 71 and 85. -/

namespace OMA.R_oeis_a281659_R1_H1_R1

open OMA.S_oeis_a281659

def H1 : Prop := ∀ core : ℕ, 340 < core → Even core → Squarefree core →
  (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) →
  ∃ x y z w : ℕ, P core x y z w

def H2 : Prop := ∀ core : ℕ, 85 < core → Odd core → Squarefree core →
  (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) →
  ∃ x y z w : ℕ, P (4 * core) x y z w

theorem scaled {input first second third fourth : ℕ} (represented : P input first second third fourth)
    (factor : ℕ) : P (input * factor ^ 2) (first * factor) (second * factor) (third * factor) (fourth * factor) := by
  obtain ⟨⟨root, norm⟩, ordinary⟩ := represented
  constructor
  · refine ⟨root * factor, ?_⟩
    linear_combination (factor ^ 2) * norm
  · linear_combination (factor ^ 2) * ordinary

theorem squarefree_core (input : ℕ) (positive : 0 < input) :
    ∃ core factor : ℕ, Squarefree core ∧ input = core * factor ^ 2 := by
  induction input using Nat.strong_induction_on with
  | h input ih =>
    by_cases free : Squarefree input
    · exact ⟨input, 1, free, by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at free
    push_neg at free
    obtain ⟨prime, primeProof, smaller, value⟩ := free
    have smallerPositive : 0 < smaller := Nat.pos_of_ne_zero fun zero => by
      rw [value, zero, Nat.mul_zero] at positive; omega
    have primeLarge := primeProof.two_le
    have decreases : smaller < input := by
      rw [value]
      calc smaller = 1 * smaller := by simp
        _ < prime * prime * smaller := Nat.mul_lt_mul_of_pos_right (by nlinarith) smallerPositive
    obtain ⟨core, factor, sqfree, equal⟩ := ih smaller decreases smallerPositive
    exact ⟨core, prime * factor, sqfree, by rw [value, equal]; ring⟩

theorem quartic_family (first second : ℕ) :
    ∃ x y z w : ℕ, P (16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) x y z w := by
  let difference := 4 * (first : ℤ) ^ 2 - (second : ℤ) ^ 2
  have squares : (difference.natAbs : ℤ) ^ 2 = difference ^ 2 := Int.natAbs_pow_two difference
  refine ⟨difference.natAbs, 3 * first * second, 0, 0, ?_⟩
  constructor
  · refine ⟨3 * (4 * first ^ 2 + second ^ 2), ?_⟩
    have casted : 9 * (difference.natAbs : ℤ) ^ 2 + 16 * (3 * (first : ℤ) * second) ^ 2 =
        (3 * (4 * (first : ℤ) ^ 2 + (second : ℤ) ^ 2)) * (3 * (4 * (first : ℤ) ^ 2 + (second : ℤ) ^ 2)) := by
      rw [squares]; dsimp [difference]; ring
    simp only [zero_pow (by decide : 2 ≠ 0), Nat.mul_zero, Nat.add_zero]
    exact_mod_cast casted
  · have casted : (difference.natAbs : ℤ) ^ 2 + (3 * (first : ℤ) * second) ^ 2 =
        16 * (first : ℤ) ^ 4 + (first : ℤ) ^ 2 * (second : ℤ) ^ 2 + (second : ℤ) ^ 4 := by
      rw [squares]; dsimp [difference]; ring
    simp only [zero_pow (by decide : 2 ≠ 0), Nat.add_zero]
    exact_mod_cast casted

set_option maxRecDepth 4000 in
theorem bounded_even (input : ℕ) (even : Even input) (bound : input ≤ 340) :
    ∃ x y z w : ℕ, P input x y z w := by
  let table : Array ℕ := #[0, 5242913, 6291458, 11536417, 10485826, 15731713, 14682178, 13632579, 12582916, 15728739, 19958819, 19926083, 23072834, 19924099, 27332674, 23101602, 20971652, 22023173, 18874374, 32608323, 31463426, 26218533, 23070790, 32512035, 29364356, 26214565, 24151079, 24118343, 27265158, 45256833, 48433282, 32508131, 25165832, 30412839, 41951296, 30443655, 31457478, 30408871, 43156519, 35688614, 39917638, 33591336, 33558600, 30410793, 39852166, 36704423, 51487777, 45161605, 46145668, 36700391, 31457290, 42998855, 39848198, 40894757, 44046534, 36702377, 54665348, 45094149, 35651722, 43058439, 46203204, 42994951, 39913610, 45090117, 41943304, 39880874, 38833195, 38800459, 44046346, 38798475, 52435266, 43061291, 37748748, 51384675, 60956930, 57682085, 65216646, 50430248, 52498758, 55581025, 62926852, 47186217, 58728768, 53483815, 52437066, 85297347, 55612773, 55576993, 46141580, 58818976, 59876457, 57678181, 65024070, 61874529, 56691078, 51513389, 58728712, 66136355, 44040206, 57674149, 52429130, 49320077, 60827722, 51386413, 48302158, 57680043, 67121224, 76810597, 48236686, 66101635, 60950858, 51382509, 54530316, 72364321, 61908139, 59835785, 90513666, 59772297, 60823882, 59775275, 96866564, 57672043, 69218314, 76560549, 65016262, 78658565, 56692942, 80821379, 50331664, 77641894, 80788643, 60858414, 60825678, 55578799, 76592359, 66103309, 83902592, 55574767, 67113416, 69243366, 60887310, 63970573, 66229359, 68200589, 62914956, 75538912, 70298669, 63968589, 60817742, 55609425, 73410890, 80851271, 86313038, 66069519, 85999750, 61999153, 71377228, 70264077, 89179173, 89146437, 79835276, 68166799, 56623122, 61872177, 67182672, 81832418, 73406922, 76617223, 67117200, 68157869, 68322481]
  let first := fun code : ℕ => code % 32
  let second := fun code : ℕ => code / 32 % 32
  let third := fun code : ℕ => code / 1024 % 32
  let fourth := fun code : ℕ => code / 32768 % 32
  let root := fun code : ℕ => code / 1048576
  have checks : ∀ index : Fin 171, let code := table.getD index.val 0
      (9 * first code ^ 2 + 16 * second code ^ 2 + 24 * third code ^ 2 + 48 * fourth code ^ 2 = root code * root code) ∧
      (first code ^ 2 + second code ^ 2 + third code ^ 2 + fourth code ^ 2 = 2 * index.val) := by decide
  obtain ⟨half, value⟩ := even
  let index : Fin 171 := ⟨half, by omega⟩
  let code := table.getD half 0
  obtain ⟨norm, ordinary⟩ := checks index
  refine ⟨first code, second code, third code, fourth code, ⟨root code, norm⟩, ?_⟩
  change first code ^ 2 + second code ^ 2 + third code ^ 2 + fourth code ^ 2 = 2 * half at ordinary
  omega

theorem main : H1 → H2 → OMA.R_oeis_a281659_R1.H1 := by
  intro evenCore oddCore input even notSquare
  have positive : 0 < input := Nat.pos_of_ne_zero fun zero => notSquare ⟨0, by simp [zero]⟩
  obtain ⟨core, factor, free, equal⟩ := squarefree_core input positive
  by_cases quartic : ∃ first second : ℕ, core = 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4
  · obtain ⟨first, second, value⟩ := quartic
    obtain ⟨x, y, z, w, present⟩ := quartic_family first second
    rw [← value] at present
    exact ⟨_, _, _, _, equal ▸ scaled present factor⟩
  · have excluded := fun first second value => quartic ⟨first, second, value⟩
    rcases Nat.even_or_odd core with parity | parity
    · have coreWitness : ∃ x y z w : ℕ, P core x y z w := by
        by_cases small : core ≤ 340
        · exact bounded_even core parity small
        · exact evenCore core (by omega) parity free excluded
      obtain ⟨x, y, z, w, present⟩ := coreWitness
      exact ⟨_, _, _, _, equal ▸ scaled present factor⟩
    · have factorEven : Even factor := by
        rcases Nat.even_or_odd factor with good | bad
        · exact good
        · have contradiction := parity.mul (bad.pow (n := 2))
          rw [← equal] at contradiction
          obtain ⟨half, oddEq⟩ := contradiction
          obtain ⟨other, evenEq⟩ := even
          omega
      obtain ⟨half, value⟩ := factorEven
      have coreWitness : ∃ x y z w : ℕ, P (4 * core) x y z w := by
        by_cases small : core ≤ 85
        · exact bounded_even _ ⟨2 * core, by ring⟩ (by omega)
        · exact oddCore core (by omega) parity free excluded
      obtain ⟨x, y, z, w, present⟩ := coreWitness
      have finalEq : input = 4 * core * half ^ 2 := by rw [equal, value]; ring
      exact ⟨_, _, _, _, finalEq ▸ scaled present half⟩

end OMA.R_oeis_a281659_R1_H1_R1
