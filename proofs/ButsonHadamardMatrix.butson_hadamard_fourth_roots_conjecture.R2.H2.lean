import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2
import Mathlib

/-!
# Explicit normalized quaternary Legendre pairs

The digit sequences are from Lebedev (arXiv:2609.04589, Section 2) and Verma
(arXiv:2609.25573, Section 2, length 64). The normalization and periodic
autocorrelations are checked over the Gaussian integers.
-/

namespace ButsonLegendreCertificates

open scoped BigOperators

private def fourthRoot : ℕ → GaussianInt
  | 0 => 1
  | 1 => ⟨0, 1⟩
  | 2 => -1
  | _ => ⟨0, -1⟩

private theorem fourthRoot_pow_four (c : ℕ) : fourthRoot c ^ 4 = 1 := by
  unfold fourthRoot
  split <;> decide

/-- Read the digits of a length-`n` decimal word from left to right, allowing leading zeroes. -/
private def word {n : ℕ} (digits : ℕ) (j : Fin n) : GaussianInt :=
  fourthRoot (digits / 10 ^ (n - 1 - j.val) % 10)

private def correlation {n : ℕ} (a b : Fin n → GaussianInt) (s : Fin n) : GaussianInt :=
  (List.ofFn (fun j : Fin n => a j * star (a (j + s)) + b j * star (b (j + s)))).sum

private def checkCorrelations {n : ℕ} [NeZero n] (a b : Fin n → GaussianInt) : Bool :=
  (List.finRange n).all fun s =>
    if s = 0 ∨ n / 2 < s.val then true else decide (correlation a b s = -2)

/-- Reversing the shift conjugates the correlation. -/
private theorem correlation_neg {n : ℕ} [NeZero n] (a b : Fin n → GaussianInt) (s : Fin n) :
    correlation a b (-s) = star (correlation a b s) := by
  simp only [correlation, List.sum_ofFn, star_sum, star_add, star_mul, star_star]
  refine Fintype.sum_equiv (Equiv.addRight (-s)) _ _ (fun j => ?_)
  simp only [Equiv.coe_addRight, neg_add_cancel_right]

private theorem correlation_of_check {n : ℕ} [NeZero n] {a b : Fin n → GaussianInt}
    (h : checkCorrelations a b = true) (s : Fin n) (hs : s ≠ 0) :
    correlation a b s = -2 := by
  have checked (t : Fin n) (ht : t ≠ 0) (hle : t.val ≤ n / 2) : correlation a b t = -2 := by
    have hguard : ¬ (t = 0 ∨ n / 2 < t.val) := not_or_intro ht (Nat.not_lt_of_ge hle)
    simpa only [if_neg hguard, decide_eq_true_eq] using
      (List.all_eq_true.mp h) t (List.mem_finRange t)
  by_cases hle : s.val ≤ n / 2
  · exact checked s hs hle
  · have hneg : (-s).val ≤ n / 2 := by
      rw [Fin.val_neg, if_neg hs]
      omega
    have hc := checked (-s) (neg_ne_zero.mpr hs) hneg
    rw [← neg_neg s, correlation_neg, hc, star_neg, star_ofNat]

private def HasNormalizedPair (n : ℕ) : Prop :=
  ∃ a b : Fin n → ℂ,
    (∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) ∧
    (∑ j, a j) = 0 ∧
    (∑ j, b j) = 1 + Complex.I ∧
    ∀ i k : Fin n, i ≠ k →
      (∑ j : Fin n, (a (j + i) * star (a (j + k)) + b (j + i) * star (b (j + k)))) = -2

private theorem of_certificate (n : ℕ) [NeZero n] (a b : ℕ)
    (ha : (List.ofFn (word (n := n) a)).sum = 0)
    (hb : (List.ofFn (word (n := n) b)).sum = ⟨1, 1⟩)
    (hc : checkCorrelations (word (n := n) a) (word b) = true) : HasNormalizedPair n := by
  let A (j : Fin n) := GaussianInt.toComplex (word a j)
  let B (j : Fin n) := GaussianInt.toComplex (word b j)
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · intro j
    constructor <;> simp only [A, B, word, ← map_pow, fourthRoot_pow_four, map_one]
  · simpa only [A, List.sum_ofFn, map_sum, map_zero] using congrArg GaussianInt.toComplex ha
  · have hOneI : GaussianInt.toComplex ⟨1, 1⟩ = 1 + Complex.I := by
      simp only [GaussianInt.toComplex_def', Int.cast_one, one_mul]
    simpa only [B, List.sum_ofFn, map_sum, hOneI] using congrArg GaussianInt.toComplex hb
  · intro i k hik
    have hs : k - i ≠ 0 := sub_ne_zero.mpr hik.symm
    have hCorr := correlation_of_check hc (k - i) hs
    have shift (j : Fin n) : j + i + (k - i) = j + k := by
      rw [add_assoc, add_comm i, sub_add_cancel]
    calc
      _ = ∑ j : Fin n, (A j * star (A (j + (k - i))) + B j * star (B (j + (k - i)))) := by
        refine Fintype.sum_equiv (Equiv.addRight i) _ _ (fun j => ?_)
        simp only [Equiv.coe_addRight, shift]
      _ = -2 := by
        simpa only [A, B, correlation, List.sum_ofFn, map_sum, map_mul, map_add, map_neg,
          map_ofNat, GaussianInt.toComplex_star, Complex.star_def] using
          congrArg GaussianInt.toComplex hCorr

private theorem pair42 : HasNormalizedPair 42 :=
  of_certificate 42
    020030120323111031322222313011132302103002
    023332012101130311032123011303110121023332
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem pair46 : HasNormalizedPair 46 :=
  of_certificate 46
    3202200013023311120321313123021113320310002202
    0222111332130001013023313320310100031233111222
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem pair52 : HasNormalizedPair 52 :=
  of_certificate 52
    0012122022312330100232030101030232001033213220221210
    3201003311331202313322101101101223313202133113300102
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem pair58 : HasNormalizedPair 58 :=
  of_certificate 58
    3322100120221122023313002030010030200313320221122021001223
    0212103032123022301010332013111310233010103220321230301212
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem pair64 : HasNormalizedPair 64 :=
  of_certificate 64
    0202222002022222022000200020222020220002020020000022002200022022
    0233222110130032103003121320211030112023121300301230031011222332
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem pair66 : HasNormalizedPair 66 :=
  of_certificate 66
    221301003122100223313333103011122022111030133331332200122130010312
    103032001103133112002121323220202020202232312120021133130110023030
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem pair72 : HasNormalizedPair 72 :=
  of_certificate 72
    230131222303001231220111031310032023232023001313011102213210030322213103
    100301210313002333220201230111231022222013211103210202233320031301210300
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem pair80 : HasNormalizedPair 80 :=
  of_certificate 80
    23101131011131033220220023320333130012122212100313330233200220223301311101311013
    10322130133001010333211311123031202202312132022021303211131123330101003310312230
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ButsonLegendreCertificates

open ButsonLegendreCertificates in
theorem OMA.solution : OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2.H2 := by
  intro l hl
  change HasNormalizedPair l
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair42
  · exact pair46
  · exact pair52
  · exact pair58
  · exact pair64
  · exact pair66
  · exact pair72
  · exact pair80
