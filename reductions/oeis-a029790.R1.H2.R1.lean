import OMAReductions.R_oeis_a029790_R1

/-! An alphabet is encoded by the sum of 2^d over its distinct digits d.
Finite trees of decimal prefixes and suffixes exclude 325 of the 462
four- or five-digit alphabets at every input length. The certificate adapts
the two- and three-digit prefix/suffix analysis of Cameron-Lyons (PR #114608)
and the decimal suffix lemmas of physbuzz (PR #7092). -/
namespace OMA.R_oeis_a029790_R1_H2_R1
open OMA.S_oeis_a029790

/-- Only the listed 81 four-digit and 56 five-digit alphabets can remain. -/
def H1 : Prop := ∀ n : ℕ, qualifies n →
    4 ≤ (Nat.digits 10 n).toFinset.card → (Nat.digits 10 n).toFinset.card ≤ 5 →
    (((List.range 10).filter fun d => (Nat.digits 10 n).contains d).map (fun d => 2^d)).sum ∈
    ([
    15, 27, 39, 43, 45, 46, 58, 59, 71, 77, 78, 79, 106, 108, 110,
    135, 141, 142, 143, 163, 165, 166, 167, 172, 174, 178, 195, 197, 198, 199,
    204, 205, 206, 209, 210, 225, 226, 227, 228, 230, 240, 242, 267, 271, 282,
    291, 297, 298, 299, 300, 302, 312, 314, 323, 329, 330, 331, 353, 354, 360,
    361, 362, 364, 387, 390, 401, 402, 403, 404, 406, 417, 418, 419, 420, 422,
    432, 433, 434, 436, 449, 450, 451, 464, 465, 466, 480, 482, 496, 519, 525,
    526, 527, 549, 550, 551, 556, 557, 558, 581, 582, 588, 589, 590, 612, 614,
    620, 646, 652, 654, 676, 677, 678, 684, 708, 709, 710, 716, 740, 771, 777,
    801, 802, 803, 809, 833, 834, 835, 840, 842, 864, 865, 866, 897, 898, 899,
    928, 992] : List ℕ)

/-- Rule out the remaining alphabets, irrespective of the length of the input. -/
def H2 : Prop := ∀ n : ℕ,
    (((List.range 10).filter fun d => (Nat.digits 10 n).contains d).map (fun d => 2^d)).sum ∈
    ([
    15, 27, 39, 43, 45, 46, 58, 59, 71, 77, 78, 79, 106, 108, 110,
    135, 141, 142, 143, 163, 165, 166, 167, 172, 174, 178, 195, 197, 198, 199,
    204, 205, 206, 209, 210, 225, 226, 227, 228, 230, 240, 242, 267, 271, 282,
    291, 297, 298, 299, 300, 302, 312, 314, 323, 329, 330, 331, 353, 354, 360,
    361, 362, 364, 387, 390, 401, 402, 403, 404, 406, 417, 418, 419, 420, 422,
    432, 433, 434, 436, 449, 450, 451, 464, 465, 466, 480, 482, 496, 519, 525,
    526, 527, 549, 550, 551, 556, 557, 558, 581, 582, 588, 589, 590, 612, 614,
    620, 646, 652, 654, 676, 677, 678, 684, 708, 709, 710, 716, 740, 771, 777,
    801, 802, 803, 809, 833, 834, 835, 840, 842, 864, 865, 866, 897, 898, 899,
    928, 992] : List ℕ) → ¬qualifies n

theorem main : H1 → H2 → OMA.R_oeis_a029790_R1.H2 := by
  intro classify exclude n hq lo hi
  exact (exclude n (classify n hq lo hi) hq).elim

end OMA.R_oeis_a029790_R1_H2_R1
