import OMAStatements.S_mo_501319

/-!
Reduction R1 for MathOverflow 501319 (Mats Granvik):
Conjunct 1 is proved directly using n = 1 (not representable as xy + yz + zx with x, y, z > 0,
yet oddColumnSum 1 = 1 ≠ 0).
Conjunct 2 is split into:
- H1: exact characterization of the positive zeros of oddColumnSum n as the unrepresented
  integers n ≡ 2 (mod 4);
- H2: finiteness of unrepresented positive integers n ≡ 2 (mod 4) (Chowla 1934 / Siegel 1935).
-/

namespace OMA.R_mo_501319_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    (OMA.S_mo_501319.oddColumnSum n = 0 ↔ n % 4 = 2 ∧ ¬ OMA.S_mo_501319.represented n)

def H2 : Prop :=
  {n : ℕ | 0 < n ∧ n % 4 = 2 ∧ ¬ OMA.S_mo_501319.represented n}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_mo_501319.main := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · intro hall
    have hnotrep : ¬ OMA.S_mo_501319.represented 1 := by
      rintro ⟨x, y, z, hx, hy, hz, heq⟩
      nlinarith
    have hzero : OMA.S_mo_501319.oddColumnSum 1 = 0 := hall 1 (by norm_num) hnotrep
    have hone : OMA.S_mo_501319.oddColumnSum 1 = 1 := by
      rw [OMA.S_mo_501319.oddColumnSum]
      have hflt : (Finset.range 2).filter (fun k => k % 2 = 1) = {1} := by decide
      rw [hflt, Finset.sum_singleton, OMA.S_mo_501319.triangle]
      simp
    omega
  · exact h2.subset fun n ⟨hn, hzero⟩ => ⟨hn, (h1 n hn).mp hzero⟩

end OMA.R_mo_501319_R1
