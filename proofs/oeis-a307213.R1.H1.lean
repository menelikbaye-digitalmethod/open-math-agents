import OMAReductions.R_oeis_a307213_R1
import Mathlib

/-!
# Proof of `oeis-a307213.R1.H1`

A table gives a prime in each of the first 301 sets; it is checked by the kernel with a structural
trial-division test proved equivalent to `Nat.Prime`, using `start j = 1 + j (j + 5) / 2`.
-/

namespace A307

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩


def W : List ℕ := [2, 5, 11, 13, 19, 29, 37, 43, 53, 67, 79, 89, 103, 127, 137, 151, 173, 191, 211, 229, 251, 277, 307, 331, 349, 379, 409, 433, 463, 499, 541, 563, 593, 631, 673, 701, 739, 787, 821, 859, 907, 947, 991, 1033, 1087, 1129, 1181, 1223, 1277, 1327, 1381, 1429, 1483, 1543, 1597, 1657, 1709, 1777, 1831, 1889, 1951, 2017, 2081, 2143, 2213, 2281, 2347, 2417, 2503, 2557, 2633, 2699, 2777, 2851, 2927, 3001, 3079, 3163, 3251, 3319, 3407, 3491, 3571, 3659, 3739, 3833, 3917, 4003, 4093, 4201, 4283, 4373, 4463, 4561, 4657, 4751, 4861, 4951, 5051, 5153, 5261, 5381, 5471, 5563, 5669, 5779, 5897, 6007, 6113, 6217, 6329, 6449, 6553, 6673, 6791, 6907, 7019, 7151, 7283, 7393, 7507, 7639, 7753, 7873, 8009, 8147, 8263, 8387, 8513, 8647, 8779, 8923, 9043, 9181, 9319, 9461, 9601, 9733, 9871, 10009, 10151, 10301, 10453, 10589, 10729, 10883, 11027, 11173, 11329, 11483, 11633, 11779, 11933, 12097, 12251, 12401, 12569, 12721, 12889, 13043, 13217, 13367, 13537, 13693, 13859, 14029, 14197, 14369, 14533, 14713, 14879, 15053, 15227, 15401, 15581, 15761, 15937, 16111, 16301, 16477, 16651, 16843, 17021, 17203, 17389, 17579, 17783, 17957, 18143, 18341, 18539, 18719, 18913, 19121, 19309, 19501, 19699, 19913, 20101, 20323, 20507, 20707, 20921, 21121, 21319, 21529, 21737, 21943, 22153, 22367, 22613, 22807, 23003, 23227, 23447, 23663, 23869, 24091, 24317, 24533, 24763, 24977, 25219, 25423, 25657, 25889, 26107, 26339, 26573, 26801, 27031, 27259, 27509, 27733, 27967, 28201, 28439, 28687, 28921, 29167, 29401, 29663, 29917, 30133, 30389, 30631, 30881, 31123, 31379, 31627, 31883, 32141, 32401, 32647, 32909, 33151, 33409, 33679, 33931, 34211, 34457, 34721, 34981, 35251, 35509, 35797, 36061, 36313, 36583, 36857, 37139, 37409, 37691, 37951, 38231, 38501, 38783, 39079, 39341, 39619, 39901, 40189, 40471, 40759, 41039, 41333, 41617, 41903, 42193, 42487, 42787, 43093, 43391, 43661, 43961, 44257, 44549, 44851, 45161, 45481, 45751]

def ok (j : ℕ) : Bool :=
  ptest (W.getD j 0) && decide (1 + j * (j + 5) / 2 ≤ W.getD j 0) &&
    decide (W.getD j 0 < 1 + j * (j + 5) / 2 + (j + 3))

lemma all_ok : (List.range 301).all ok = true := by decide +kernel

lemma two_sum (j : ℕ) : 2 * ∑ i ∈ Finset.range j, (i + 3) = j * (j + 5) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

end A307

theorem OMA.solution : OMA.R_oeis_a307213_R1.H1 := by
  intro j hj
  have h := List.all_eq_true.mp A307.all_ok j (List.mem_range.mpr (by omega))
  simp only [A307.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp, h1⟩, h2⟩ := h
  have hs : OMA.S_oeis_a307213.start j = 1 + j * (j + 5) / 2 := by
    have := A307.two_sum j
    unfold OMA.S_oeis_a307213.start
    omega
  refine ⟨_, (A307.ptest_iff _).mp hp, ?_, ?_⟩ <;> rw [hs] <;> assumption
