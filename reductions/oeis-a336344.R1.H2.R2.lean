import OMAReductions.R_oeis_a336344_R1

/-! An even-case reduction for Benoit Cloitre's A336344. The first merged
reduction is due to chuyeow. The even subcases from muhuuh's reduction and
the odd-numerator submission by vidvudsc retain their respective credit.
The pairs below are (modulus, remainder). Their classes lie among the even
progressions left open by muhuuh. -/
namespace OMA.R_oeis_a336344_R1_H2_R2
open OMA.S_oeis_a336344

/-- The remaining numerators miss every local prime test and every listed affine class. -/
def H1 : Prop := ∀ n : ℕ, 71 ≤ n → n % 4 = 2 →
    (∀ w ∈ ([(256, 34), (256, 114), (256, 130), (256, 146), (256, 210), (256, 226), (2048, 10), (2048, 26), (2048, 274), (2048, 322), (2048, 354), (2048, 610), (2048, 650), (2048, 674), (2048, 762), (2048, 770), (2048, 890), (2048, 962), (2048, 1090), (2048, 1122), (2048, 1186), (2048, 1194), (2048, 1218), (2048, 1322), (2048, 1514), (2048, 1538), (2048, 1730), (2048, 1802), (2048, 38), (2048, 166), (2048, 358), (2048, 390), (2048, 486), (2048, 614), (2048, 1542), (2048, 1830), (2048, 1958), (256, 30), (256, 62), (256, 190), (2048, 158), (2048, 478), (2048, 510), (2048, 1022), (2048, 1374), (2048, 1438), (2048, 1534), (2048, 1694), (2048, 1918)] : List (ℕ × ℕ)), n % w.1 ≠ w.2) →
    (∀ p : ℕ, p.Prime → p ≤ 4093 → p ≤ n → Nat.gcd (n%p) p ≠ 1 ∨
      cfLen (p^2) ((n^2)%(p^2)) + 1 ≠ 2 * (cfLen p (n%p) + 1)) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

/-- The affine classes have witnesses throughout, including each finite initial segment. -/
def H2 : Prop := ∀ n : ℕ, 71 ≤ n →
    (∃ w ∈ ([(256, 34), (256, 114), (256, 130), (256, 146), (256, 210), (256, 226), (2048, 10), (2048, 26), (2048, 274), (2048, 322), (2048, 354), (2048, 610), (2048, 650), (2048, 674), (2048, 762), (2048, 770), (2048, 890), (2048, 962), (2048, 1090), (2048, 1122), (2048, 1186), (2048, 1194), (2048, 1218), (2048, 1322), (2048, 1514), (2048, 1538), (2048, 1730), (2048, 1802), (2048, 38), (2048, 166), (2048, 358), (2048, 390), (2048, 486), (2048, 614), (2048, 1542), (2048, 1830), (2048, 1958), (256, 30), (256, 62), (256, 190), (2048, 158), (2048, 478), (2048, 510), (2048, 1022), (2048, 1374), (2048, 1438), (2048, 1534), (2048, 1694), (2048, 1918)] : List (ℕ × ℕ)), n % w.1 = w.2) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

lemma euclid_step (a b : ℕ) (hb : 0 < b) : cfLen a b = cfLen b (a % b) + 1 := by
  cases b with | zero => omega | succ b => rw [cfLen]

theorem main : H1 → H2 → OMA.R_oeis_a336344_R1.H2 := by
  classical
  intro residual affine n hn he
  by_cases found : ∃ w ∈ ([(256, 34), (256, 114), (256, 130), (256, 146), (256, 210), (256, 226), (2048, 10), (2048, 26), (2048, 274), (2048, 322), (2048, 354), (2048, 610), (2048, 650), (2048, 674), (2048, 762), (2048, 770), (2048, 890), (2048, 962), (2048, 1090), (2048, 1122), (2048, 1186), (2048, 1194), (2048, 1218), (2048, 1322), (2048, 1514), (2048, 1538), (2048, 1730), (2048, 1802), (2048, 38), (2048, 166), (2048, 358), (2048, 390), (2048, 486), (2048, 614), (2048, 1542), (2048, 1830), (2048, 1958), (256, 30), (256, 62), (256, 190), (2048, 158), (2048, 478), (2048, 510), (2048, 1022), (2048, 1374), (2048, 1438), (2048, 1534), (2048, 1694), (2048, 1918)] : List (ℕ × ℕ)), n % w.1 = w.2
  · exact affine n hn found
  push_neg at found
  by_cases allMiss : ∀ p : ℕ, p.Prime → p ≤ 4093 → p ≤ n → Nat.gcd (n%p) p ≠ 1 ∨
      cfLen (p^2) ((n^2)%(p^2)) + 1 ≠ 2 * (cfLen p (n%p) + 1)
  · exact residual n hn he found allMiss
  push_neg at allMiss
  obtain ⟨p,hp,_,hle,hg,hl⟩ := allMiss
  refine ⟨p,hp.pos,hle,?_,?_⟩
  · calc Nat.gcd n p = Nat.gcd p n := Nat.gcd_comm .. 
         _ = Nat.gcd (n%p) p := Nat.gcd_rec ..
         _ = 1 := hg
  · rw [euclid_step (n^2) (p^2) (pow_pos hp.pos _), euclid_step n p hp.pos]
    exact hl

end OMA.R_oeis_a336344_R1_H2_R2
