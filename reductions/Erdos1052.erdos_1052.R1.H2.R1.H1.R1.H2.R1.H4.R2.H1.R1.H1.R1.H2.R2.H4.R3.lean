import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2
import Mathlib

/-!
The exponent is 8 mod 16, so it is 8 or 24 mod 32.
Each residue gets its own bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R3

private theorem mod32_of_mod16 {a : ℕ} (h : a % 16 = 8) : a % 32 = 8 ∨ a % 32 = 24 := by
  have hlt : a % 32 < 32 := Nat.mod_lt a (by decide)
  have hd : 16 ∣ 32 := by decide
  have hmod : (a % 32) % 16 = 8 := by
    rw [Nat.mod_mod_of_dvd a hd, h]
  omega

private theorem le_sum (a b : ℕ) : a ≤ a + b ∧ b ≤ a + b := by
  omega

def H1 : Prop :=
  ∀ (j e : ℕ) (V : Finset ℕ) (w : ℕ×ℕ), ∃ A : ℕ, ∀ (a : ℕ) (U : Finset ℕ),
    let d := (257^j).log2
    let R := U∪V
    a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e →
    320≤j → Disjoint U V → 607∉R → 991∉R →
    1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    j=1+∑r∈U,(r+1).factorization 257 → w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)} : Finset (ℕ×ℕ)) →
    (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r) →
    (257^e+1)*2^(26-w.1)*(∏r∈V,(r+1))=2^(d+1)*257^(e-j)*(33572107/w.2)*(∏r∈V,r) →
    a%32=8 → a≤A

def H2 : Prop :=
  ∀ (j e : ℕ) (V : Finset ℕ) (w : ℕ×ℕ), ∃ A : ℕ, ∀ (a : ℕ) (U : Finset ℕ),
    let d := (257^j).log2
    let R := U∪V
    a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e →
    320≤j → Disjoint U V → 607∉R → 991∉R →
    1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    j=1+∑r∈U,(r+1).factorization 257 → w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)} : Finset (ℕ×ℕ)) →
    (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r) →
    (257^e+1)*2^(26-w.1)*(∏r∈V,(r+1))=2^(d+1)*257^(e-j)*(33572107/w.2)*(∏r∈V,r) →
    a%32=24 → a≤A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2.H4 := by
  intro h8 h24
  intro j e V w
  obtain ⟨A8, k8⟩ := h8 j e V w
  obtain ⟨A24, k24⟩ := h24 j e V w
  refine ⟨A8 + A24, ?_⟩
  intro a U d R h16 hd h488 he h1024 hje hj hdisj h607 h991 h1783 h4111 hor hprimes hsum hw
    heq1 heq2
  have hs := le_sum A8 A24
  rcases mod32_of_mod16 h16 with h | h
  · exact (k8 a U h16 hd h488 he h1024 hje hj hdisj h607 h991 h1783 h4111 hor hprimes hsum hw
      heq1 heq2 h).trans hs.1
  · exact (k24 a U h16 hd h488 he h1024 hje hj hdisj h607 h991 h1783 h4111 hor hprimes hsum hw
      heq1 heq2 h).trans hs.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R3
