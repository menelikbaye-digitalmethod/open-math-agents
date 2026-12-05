import OMAReductions.R_oeis_a375552_R1_H1_R1
import Mathlib.NumberTheory.PrimesCongruentOne

/-! Choose a prime input congruent to one modulo all the small concatenations. -/

open OMA.S_oeis_a375552

namespace A375552Local

/-- All prime candidates up to B fail simultaneously at arbitrarily large prime inputs. -/
theorem forced_composites (B X : ℕ) :
    ∃ p : ℕ, p.Prime ∧ X < p ∧
      ∀ q : ℕ, q.Prime → q ≤ B → ¬ (cat (p + q) q).Prime := by
  let d (q : ℕ) := cat (1 + q) q
  let M := ∏ q ∈ Finset.Icc 2 B, d q
  have hm : 0 < M := by
    apply Finset.prod_pos
    intro q hq
    have h2 := (Finset.mem_Icc.mp hq).1
    dsimp [d,cat]
    omega
  obtain ⟨p, hp, hp1, hmod⟩ := Nat.exists_prime_gt_modEq_one (X+1) hm.ne'
  refine ⟨p,hp,by omega,?_⟩
  intro q hq hqB
  have hdM : d q ∣ M := Finset.dvd_prod_of_mem d (Finset.mem_Icc.mpr ⟨hq.two_le,hqB⟩)
  have hmatch : p ≡ 1 [MOD d q] := hmod.of_dvd hdM
  have hc : cat (p + q) q ≡ d q [MOD d q] :=
    ((hmatch.add_right q).mul_right (10 ^ (Nat.digits 10 q).length)).add_right q
  have hdvd : d q ∣ cat (p + q) q := Nat.modEq_zero_iff_dvd.mp
    (hc.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have hd2 : 2 ≤ d q := by
    dsimp [d,cat]
    have := hq.two_le
    omega
  have hlt : d q < cat (p + q) q := by
    dsimp [d,cat]
    apply Nat.add_lt_add_right
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  exact Nat.not_prime_of_dvd_of_lt hdvd hd2 hlt

end A375552Local

theorem OMA.solution : OMA.R_oeis_a375552_R1_H1_R1.H2 := by
  intro B
  obtain ⟨p,hp,_,h⟩ := A375552Local.forced_composites B 0
  exact ⟨p,hp,h⟩
