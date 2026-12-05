import OMAStatements.S_oeis_a392684
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Sun's conjecture on sums with prescribed least common multiple

Source: https://oeis.org/A392684 (Zhi-Wei Sun, January 19, 2026).
Credit: @holoiii. The upstream statement was formalized by @JeremyDevs.

For three summands, fourteen affine families cover every total from 15 on, and
nine small witnesses complete the case. For four summands, fifty-four families
cover all 2160 residue classes from 14 on. For five and six summands, the
multiplier families cover all totals from 30 and 62 by translating blocks
of five and six consecutive integers. The respective periods are 1728
and 30240. In each case the proof verifies every residue class.
For each count from five to sixty-four there is an explicit witness at the conjectured
lower endpoint. For every count, a witness generates an infinite arithmetic
progression of further totals by shifting the entire consecutive block.
-/

namespace OMA.A392684

private theorem next_coprime (n : ℕ) : n.Coprime (n+1) := by simp

private theorem coprime_four {n : ℕ} (hn : n%2=1) : n.Coprime 4 := by
  have ho : Odd n := ⟨n/2, by omega⟩
  exact Nat.coprime_mul_iff_right.mpr ⟨ho.coprime_two_right, ho.coprime_two_right⟩

/-- Consecutive endpoints can share only 2. Doubling the endpoint divisible by 4
recovers the power of 2 lost in the least common multiple. -/
private theorem product_dvd {t L : ℕ} (ha : t∣L) (hb : t+1∣L) (hc : t+2∣L)
    (h₀ : t%4=0 → 2*t∣L) (h₂ : t%4=2 → 2*(t+2)∣L) : t*(t+1)*(t+2)∣L := by
  have hend : t*(t+2)∣L := by
    by_cases hodd : t%2=1
    · have ho : Odd t := ⟨t/2, by omega⟩
      have hcop : t.Coprime (t+2) := Nat.coprime_self_add_right.mpr ho.coprime_two_right
      exact hcop.mul_dvd_of_dvd_of_dvd ha hc
    let u := t/2
    have ht : t=2*u := by dsimp [u]; omega
    have hv : t+2=2*(u+1) := by omega
    by_cases h4 : t%4=0
    · have hd : 4*u∣L := by simpa only [ht, ←mul_assoc, Nat.reduceMul] using h₀ h4
      have h1 : u+1∣L := (dvd_mul_left (u+1) 2).trans (hv ▸ hc)
      have cp : (4*u).Coprime (u+1) := Nat.coprime_mul_iff_left.mpr
        ⟨(coprime_four (n:=u+1) (by omega)).symm, next_coprime u⟩
      have h := cp.mul_dvd_of_dvd_of_dvd hd h1
      convert h using 1
      rw [ht]
      ring
    · have hd : 4*(u+1)∣L := by simpa only [hv, ←mul_assoc, Nat.reduceMul] using h₂ (by omega)
      have h1 : u∣L := (dvd_mul_left u 2).trans (ht ▸ ha)
      have cp : u.Coprime (4*(u+1)) := Nat.coprime_mul_iff_right.mpr
        ⟨coprime_four (by omega), next_coprime u⟩
      have h := cp.mul_dvd_of_dvd_of_dvd h1 hd
      convert h using 1
      rw [ht]
      ring
  have cp : (t*(t+2)).Coprime (t+1) :=
    Nat.coprime_mul_iff_left.mpr ⟨next_coprime t, (next_coprime (t+1)).symm⟩
  simpa only [mul_right_comm] using cp.mul_dvd_of_dvd_of_dvd hend hb

/-- The affine family with multipliers `a`, `b`, `c` and parameter `t`. -/
theorem triple_family {a b c t : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (ht : 0<t)
    (hA : a ∣ (t+1)*(t+2)) (hB : b ∣ t*(t+2)) (hC : c ∣ t*(t+1))
    (he : t%4=0 → 2∣a) (he' : t%4=2 → 2∣c) :
    (∃ y : Fin 3 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (a*t+b*(t+1)+c*(t+2)) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 3, (s+j)) := by
  let x : Fin 3 → ℕ := ![a*t, b*(t+1), c*(t+2)]
  let L := Finset.univ.lcm x
  refine ⟨x, ?_, ?_, t, ht, ?_⟩
  · intro i
    fin_cases i
    · exact Nat.mul_pos ha ht
    · exact Nat.mul_pos hb (by omega)
    · exact Nat.mul_pos hc (by omega)
  · simp [x, Fin.sum_univ_succ, Nat.add_assoc]
  have h0 : a*t∣L := Finset.dvd_lcm (Finset.mem_univ (0:Fin 3)) (f:=x)
  have h1 : b*(t+1)∣L := Finset.dvd_lcm (Finset.mem_univ (1:Fin 3)) (f:=x)
  have h2 : c*(t+2)∣L := Finset.dvd_lcm (Finset.mem_univ (2:Fin 3)) (f:=x)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, add_zero, one_mul]
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j _
    fin_cases j
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left t hA
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left (t+1) hB
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left (t+2) hC
  · exact product_dvd ((dvd_mul_left t a).trans h0) ((dvd_mul_left (t+1) b).trans h1)
      ((dvd_mul_left (t+2) c).trans h2) (fun h => (Nat.mul_dvd_mul_right (he h) t).trans h0)
      (fun h => (Nat.mul_dvd_mul_right (he' h) (t+2)).trans h2)

end OMA.A392684

namespace OMA.A392684

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4000000 in
/-- Every integer `n ≥ 6` splits into three positive integers whose least common multiple
is a product of three consecutive positive integers. -/
theorem representation_three {n : ℕ} (hn : 6 ≤ n) : (∃ y : Fin 3 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = n ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 3, (s+j)) := by
  let Multipliers : Type := ℕ × ℕ × ℕ

  -- A nine-bit word selects the three multipliers for a residue class.
  let packets : List ℕ := [
    0x25e24928ac9225924a4522497094b228924a64931144a24a25228a,
    0x64a25144e25a25228a24e25924a45224924a4b228a44e24a25144a,
    0x4b228924a64a25144a24a25228ac9224924a45130964a24a28a44a,
    0x45224924e4b228a44a24e25144a25a24928ac9225924e45224964a,
    0xc9624924a45224964a24a28a50964a25144a25931228a24a25924a,
    0x25a24928ac9225924a45624964a4b228924a64a25144e24a25228a,
    0x64e25144a25a25228a24a25930945224924a4b228a44a24a25144a,
    0x4b228924e64a25144a24e25228ac9224924a45224964e24a28a44a,
    0x45624924a4b228a44a24a25150925a24928ac9131924a45224964a,
    0xc9224924e45224964a24a28a44a64a25144a25a25228a24a25924a,
    0x25e24928ac9225924a4522497094b228924a64931144a24a25228a,
    0x64a25144e25a25228a24e25924a45224924a4b228a44e24a25144a,
    0x4b228924a64a25144a24a25228ac9224924a45130964a24a28a44a,
    0x45224924e4b228a44a24e25144a25a24928ac9225924e45224964a,
    0xc9624924a45224964a24a28a50964a25144a25931228a24a25924a,
    0x25a24928ac9225924a45624964a4b228924a64a25144e24a25228a,
    0x64e25144a25a25228a24a25930945224924a4b228a44a24a25144a,
    0x4b228924e64a25144a24e25228ac9224924a45224964e24a28a44a,
    0x45624924a4b228a44a24a25150925a24928ac9131924a45224964a,
    0xc9224924e45224964a24a28a44a64a25144a25a25228a24a25924a]
  let family (i : Fin 480) : Multipliers :=
    let f := (packets[i.val/24]?.getD 0) >>> (9*(i.val%24))
    (f%8, (f/8)%8, (f/64)%8)
  let slope (f : Multipliers) := f.1 + f.2.1 + f.2.2
  let period (f : Multipliers) := 480 / slope f
  let start (f : Multipliers) (n : ℕ) := (n - f.2.1 - 2*f.2.2) / slope f

  let Fits (f : Multipliers) (n : ℕ) : Prop :=
    let (a,b,c) := f
    let t := start f n
    let p := period f
    0<a ∧ 0<b ∧ 0<c ∧ 0<t ∧ p*(a+b+c)=480 ∧ a∣p ∧ b∣p ∧ c∣p ∧ 4∣p ∧
      a*t+b*(t+1)+c*(t+2)=n ∧ a∣(t+1)*(t+2) ∧ b∣t*(t+2) ∧ c∣t*(t+1) ∧
      (t%4=0 → 2∣a) ∧ (t%4=2 → 2∣c)

  let inst (f : Multipliers) (n : ℕ) : Decidable (Fits f n) := by
    obtain ⟨a,b,c⟩ := f
    unfold Fits
    infer_instance
  have residue_check : ∀ i : Fin 480, Fits (family i) (15+i.val) := by decide

  have family_progression {f : Multipliers} {n : ℕ} (hf : Fits f n) (k : ℕ) :
      (∃ y : Fin 3 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (n + 480*k) ∧
          ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 3, (s+j)) := by
    obtain ⟨a,b,c⟩ := f
    let t := start (a,b,c) n
    let p := period (a,b,c)
    obtain ⟨ha,hb,hc,ht,hp,hpa,hpb,hpc,hp₄,hs,hA,hB,hC,he,he'⟩ := hf
    change p*(a+b+c) = 480 at hp
    change a*t+b*(t+1)+c*(t+2) = n at hs
    let z := t + p*k
    have hmod : z ≡ t [MOD p] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
    have ma := hmod.of_dvd hpa
    have mb := hmod.of_dvd hpb
    have mc := hmod.of_dvd hpc
    have m4 : z%4 = t%4 := hmod.of_dvd hp₄
    have da : a∣(z+1)*(z+2) := Nat.modEq_zero_iff_dvd.mp (((ma.add_right 1).mul (ma.add_right 2)).trans hA.modEq_zero_nat)
    have db : b∣z*(z+2) := Nat.modEq_zero_iff_dvd.mp ((mb.mul (mb.add_right 2)).trans hB.modEq_zero_nat)
    have dc : c∣z*(z+1) := Nat.modEq_zero_iff_dvd.mp ((mc.mul (mc.add_right 1)).trans hC.modEq_zero_nat)
    have h := triple_family ha hb hc (t:=z) (by dsimp [z]; omega) da db dc
      (fun h => he (m4 ▸ h)) (fun h => he' (m4 ▸ h))
    convert h using 1
    rw [←hs, ←hp]
    dsimp [z]
    ring

  by_cases hsmall : n < 15
  · interval_cases n
    · exact ⟨![1,2,3], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![2,2,3], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![1,1,6], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![1,2,6], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![1,3,6], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![2,3,6], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![1,3,8], by decide, by decide, 2, by decide, by decide⟩
    · exact ⟨![1,6,6], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![2,6,6], by decide, by decide, 1, by decide, by decide⟩
  · let i : Fin 480 := ⟨(n-15)%480, Nat.mod_lt _ (by decide)⟩
    have h := residue_check i
    have eq : n = (15+i.val)+480*((n-15)/480) := by dsimp [i]; omega
    rw [eq]
    exact family_progression (f:=family i) h _

end OMA.A392684

namespace OMA.A392684

private theorem val_bound {p x a L : ℕ} (hx : 0<x) (ha : 0<a) (hL : 0<L) (hz : a*x∣L) :
    x.factorization p ≤ L.factorization p ∧
    (p.Prime → p∣a → x.factorization p+1 ≤ L.factorization p) := by
  have h := (Nat.factorization_le_iff_dvd (Nat.mul_pos ha hx).ne' hL.ne').mpr hz p
  simp only [Nat.factorization_mul ha.ne' hx.ne', Finsupp.add_apply] at h
  refine ⟨by omega, fun hprime hd => ?_⟩
  have := hprime.factorization_pos_of_dvd ha.ne' hd
  omega

private theorem val_small {p x : ℕ} (hp : p.Prime) (hx : 0<x) :
    (¬p∣x → x.factorization p=0) ∧ (¬p^2∣x → x.factorization p≤1) := by
  refine ⟨Nat.factorization_eq_zero_of_not_dvd, fun h => ?_⟩
  rw [hp.pow_dvd_iff_le_factorization hx.ne'] at h
  omega

private theorem no_overlap {p x h : ℕ} (hp : h<p) (hh : 0<h)
    (hx : x.factorization p≠0) : (x+h).factorization p=0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have hdiv := (Nat.dvd_add_iff_right (Nat.dvd_of_factorization_pos hx)).mpr hd
  exact (Nat.not_le.mpr hp) (Nat.le_of_dvd hh hdiv)

private theorem four_product_dvd {a b c d t L : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (ht : 0<t) (hL : 0<L)
    (h0 : a*t∣L) (h1 : b*(t+1)∣L) (h2 : c*(t+2)∣L) (h3 : d*(t+3)∣L)
    (e0 : t%4=0 → 2∣a) (e1 : t%4=3 → 2∣b) (e2 : t%4=2 → 2∣c) (e3 : t%4=1 → 2∣d)
    (v0 : t%9=0 → 3∣a) (v1 : t%9=3 → 3∣a ∨ 3∣d) (v2 : t%9=6 → 3∣d) :
    t*(t+1)*(t+2)*(t+3)∣L := by
  apply (Nat.factorization_le_iff_dvd (by positivity) hL.ne').mp
  intro p
  by_cases prime : p.Prime
  · rw [Nat.factorization_mul (a:=t*(t+1)*(t+2)) (by positivity) (by positivity),
      Nat.factorization_mul (a:=t*(t+1)) (by positivity) (by positivity),
      Nat.factorization_mul ht.ne' (by positivity)]
    simp only [Finsupp.add_apply]
    have ⟨A,A'⟩ := val_bound (p:=p) ht ha hL h0
    have ⟨B,B'⟩ := val_bound (p:=p) (by omega) hb hL h1
    have ⟨C,C'⟩ := val_bound (p:=p) (by omega) hc hL h2
    have ⟨D,D'⟩ := val_bound (p:=p) (by omega) hd hL h3
    have A₂ := val_small prime ht
    have B₂ := val_small prime (show 0<t+1 by omega)
    have C₂ := val_small prime (show 0<t+2 by omega)
    have D₂ := val_small prime (show 0<t+3 by omega)
    by_cases p2 : p=2
    · subst p
      rcases (show t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 by omega) with h|h|h|h
      · have htop := A' prime (e0 h)
        have hz1 := B₂.1 (by omega)
        have hz3 := D₂.1 (by omega)
        have hone := C₂.2 (by norm_num; omega)
        clear * - htop hone hz1 hz3
        omega
      · have htop := D' prime (e3 h)
        have hz0 := A₂.1 (by omega)
        have hz2 := C₂.1 (by omega)
        have hone := B₂.2 (by norm_num; omega)
        clear * - htop hone hz0 hz2
        omega
      · have htop := C' prime (e2 h)
        have hz1 := B₂.1 (by omega)
        have hz3 := D₂.1 (by omega)
        have hone := A₂.2 (by norm_num; omega)
        clear * - htop hone hz1 hz3
        omega
      · have htop := B' prime (e1 h)
        have hz0 := A₂.1 (by omega)
        have hz2 := C₂.1 (by omega)
        have hone := D₂.2 (by norm_num; omega)
        clear * - htop hone hz0 hz2
        omega
    by_cases p3 : p=3
    · subst p
      rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h
      · have hz1 := B₂.1 (by omega)
        have hz2 := C₂.1 (by omega)
        rcases (show t%9=0 ∨ t%9=3 ∨ t%9=6 by omega) with h9|h9|h9
        · have htop := A' prime (v0 h9)
          have hone := D₂.2 (by norm_num; omega)
          clear * - htop hone hz1 hz2
          omega
        · rcases v1 h9 with h3|h3
          · have htop := A' prime h3
            have hone := D₂.2 (by norm_num; omega)
            clear * - htop hone hz1 hz2
            omega
          · have htop := D' prime h3
            have hone := A₂.2 (by norm_num; omega)
            clear * - htop hone hz1 hz2
            omega
        · have htop := D' prime (v2 h9)
          have hone := A₂.2 (by norm_num; omega)
          clear * - htop hone hz1 hz2
          omega
      · have hz0 := A₂.1 (by omega)
        have hz1 := B₂.1 (by omega)
        have hz3 := D₂.1 (by omega)
        clear * - C hz0 hz1 hz3
        omega
      · have hz0 := A₂.1 (by omega)
        have hz2 := C₂.1 (by omega)
        have hz3 := D₂.1 (by omega)
        clear * - B hz0 hz2 hz3
        omega
    have hp : 3<p := by have := prime.two_le; omega
    have h01 := no_overlap (x:=t) (show 1<p by omega) (by decide)
    have h02 := no_overlap (x:=t) (show 2<p by omega) (by decide)
    have h03 := no_overlap (x:=t) (show 3<p by omega) (by decide)
    have h12 := no_overlap (x:=t+1) (show 1<p by omega) (by decide)
    have h13 := no_overlap (x:=t+1) (show 2<p by omega) (by decide)
    have h23 := no_overlap (x:=t+2) (show 1<p by omega) (by decide)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h12 h13 h23
    clear * - A B C D h01 h02 h03 h12 h13 h23
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

/-- Four successive block factors share only the primes 2 and 3. The supplied
multipliers restore those shared powers in the least common multiple. -/
theorem four_family {a b c d t : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (ht : 0<t)
    (hA : a∣(t+1)*(t+2)*(t+3)) (hB : b∣t*(t+2)*(t+3))
    (hC : c∣t*(t+1)*(t+3)) (hD : d∣t*(t+1)*(t+2))
    (e0 : t%4=0 → 2∣a) (e1 : t%4=3 → 2∣b) (e2 : t%4=2 → 2∣c) (e3 : t%4=1 → 2∣d)
    (v0 : t%9=0 → 3∣a) (v1 : t%9=3 → 3∣a ∨ 3∣d) (v2 : t%9=6 → 3∣d) :
    (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (a*t+b*(t+1)+c*(t+2)+d*(t+3)) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) := by
  let x : Fin 4 → ℕ := ![a*t,b*(t+1),c*(t+2),d*(t+3)]
  let L := Finset.univ.lcm x
  refine ⟨x, ?_, ?_, t, ht, ?_⟩
  · intro i
    fin_cases i <;> simp [x,ha,hb,hc,hd,ht]
  · simp [x, Fin.sum_univ_succ, Nat.add_assoc]
  have h0 : a*t∣L := Finset.dvd_lcm (Finset.mem_univ (0:Fin 4)) (f:=x)
  have h1 : b*(t+1)∣L := Finset.dvd_lcm (Finset.mem_univ (1:Fin 4)) (f:=x)
  have h2 : c*(t+2)∣L := Finset.dvd_lcm (Finset.mem_univ (2:Fin 4)) (f:=x)
  have h3 : d*(t+3)∣L := Finset.dvd_lcm (Finset.mem_univ (3:Fin 4)) (f:=x)
  have hL : 0<L := by
    by_contra! hz
    have h := (Finset.lcm_eq_zero_iff.mp (by simpa [L] using Nat.eq_zero_of_le_zero hz : Finset.univ.lcm x = 0))
    obtain ⟨i, _, hi⟩ := h
    fin_cases i <;> simp [x,ha.ne',hb.ne',hc.ne',hd.ne',ht.ne'] at hi
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, add_zero, one_mul]
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j _
    fin_cases j
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left t hA
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left (t+1) hB
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left (t+2) hC
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left (t+3) hD
  · exact four_product_dvd ha hb hc hd ht hL h0 h1 h2 h3 e0 e1 e2 e3 v0 v1 v2

end OMA.A392684

namespace OMA.A392684

/-- A finite simultaneous check of the four multiplier conditions on a block
of 24 consecutive sums also certifies all translates by 2160. Each 20-bit
word stores four coefficients of five bits each. -/
private theorem four_batch (N w : ℕ) (checked : ∀ i : Fin 24,
      let f := w >>> (20*i.val)
      let a := f%32
      let b := (f/32)%32
      let c := (f/1024)%32
      let d := (f/32768)%32
      let t := (N+i.val-b-2*c-3*d)/(a+b+c+d)
      let p := 2160/(a+b+c+d)
      0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
      0<t ∧ p*(a+b+c+d)=2160 ∧ a∣p ∧ b∣p ∧
      c∣p ∧ d∣p ∧ 4∣p ∧ 9∣p ∧
      a*t+b*(t+1)+c*(t+2)+d*(t+3)=N+i.val ∧ a∣(t+1)*(t+2)*(t+3) ∧ b∣t*(t+2)*(t+3) ∧ c∣t*(t+1)*(t+3) ∧
      d∣t*(t+1)*(t+2) ∧ (t%4=0 → 2∣a) ∧ (t%4=3 → 2∣b) ∧ (t%4=2 → 2∣c) ∧
      (t%4=1 → 2∣d) ∧ (t%9=0 → 3∣a) ∧ (t%9=3 → 3∣a ∨ 3∣d) ∧ (t%9=6 → 3∣d)) (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (N+i.val+2160*q) ∧
          ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) := by
  let f := w >>> (20*i.val)
  let a := f%32
  let b := (f/32)%32
  let c := (f/1024)%32
  let d := (f/32768)%32
  let t := (N+i.val-b-2*c-3*d)/(a+b+c+d)
  let p := 2160/(a+b+c+d)
  have key : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
      0<t ∧ p*(a+b+c+d)=2160 ∧ a∣p ∧ b∣p ∧
      c∣p ∧ d∣p ∧ 4∣p ∧ 9∣p ∧
      a*t+b*(t+1)+c*(t+2)+d*(t+3)=N+i.val ∧ a∣(t+1)*(t+2)*(t+3) ∧ b∣t*(t+2)*(t+3) ∧ c∣t*(t+1)*(t+3) ∧
      d∣t*(t+1)*(t+2) ∧ (t%4=0 → 2∣a) ∧ (t%4=3 → 2∣b) ∧ (t%4=2 → 2∣c) ∧
      (t%4=1 → 2∣d) ∧ (t%9=0 → 3∣a) ∧ (t%9=3 → 3∣a ∨ 3∣d) ∧ (t%9=6 → 3∣d) := checked i
  obtain ⟨ha,hb,hc,hd,ht,hP,hpa,hpb,hpc,hpd,hp₄,hp₉,hs,hA,hB,hC,hD,e0,e1,e2,e3,v0,v1,v2⟩ := key
  let z := t+p*q
  have hmod : z ≡ t [MOD p] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have ma := hmod.of_dvd hpa
  have mb := hmod.of_dvd hpb
  have mc := hmod.of_dvd hpc
  have md := hmod.of_dvd hpd
  have m4 : z%4=t%4 := hmod.of_dvd hp₄
  have m9 : z%9=t%9 := hmod.of_dvd hp₉
  have da := Nat.modEq_zero_iff_dvd.mp ((((ma.add_right 1).mul (ma.add_right 2)).mul (ma.add_right 3)).trans hA.modEq_zero_nat)
  have db := Nat.modEq_zero_iff_dvd.mp (((mb.mul (mb.add_right 2)).mul (mb.add_right 3)).trans hB.modEq_zero_nat)
  have dc := Nat.modEq_zero_iff_dvd.mp (((mc.mul (mc.add_right 1)).mul (mc.add_right 3)).trans hC.modEq_zero_nat)
  have dd := Nat.modEq_zero_iff_dvd.mp (((md.mul (md.add_right 1)).mul (md.add_right 2)).trans hD.modEq_zero_nat)
  have hz := four_family ha hb hc hd (t:=z) (by dsimp [z]; omega) da db dc dd
    (fun h => e0 (m4 ▸ h)) (fun h => e1 (m4 ▸ h)) (fun h => e2 (m4 ▸ h)) (fun h => e3 (m4 ▸ h))
    (fun h => v0 (m9 ▸ h)) (fun h => v1 (m9 ▸ h)) (fun h => v2 (m9 ▸ h))
  convert hz using 1
  rw [←hs,←hP]
  dsimp only [z]
  ring

private theorem batch0 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (14+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 14 0x3044630842188433044310422088220844211028104c6108c21106111042110231088210821104830884108822104260882110821104411042210421 (by decide) i q

private theorem batch1 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (38+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 38 0x304223084210426304431042208822084421088230826104410884131086084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch2 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (62+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 62 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108212104208841088223044611042110231088210c2418826 (by decide) i q

private theorem batch3 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (86+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 86 0x188c43084218886304431042208822084420844130422108c21042630826304463084210821108820884108822105041102810821104411042218826 (by decide) i q

private theorem batch4 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (110+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 110 0x3104310846210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch5 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (134+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 134 0x3044630842188433044330821118423042220844104c6104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch6 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (158+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 158 0x304223084210426304431042208822084421088230826108c2084c2104c3104263084210821198220884108822310430844110821104411042218826 (by decide) i q

private theorem batch7 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (182+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 182 0x1884330842308263044310422088220844208821188861044108841104c6084423084230422310861182111842304461104210821104411042218826 (by decide) i q

private theorem batch8 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (206+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 206 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822318223108610426108c20844618826 (by decide) i q

private theorem batch9 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (230+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 230 0x310433084230c44304431042208822084421104218843108c23082108441318221084610821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch10 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (254+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 254 0x304463084218843304431042208822084423108622022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch11 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (278+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 278 0x304223084210426304432046211042184821088230826104410884131086084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch12 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (302+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 302 0x188433084230826304431042208822084420882118886108c218843104c3310433084210821198220884108822304461104210821104411042218826 (by decide) i q

private theorem batch13 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (326+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 326 0x2086610846188863044310422088220844208441304221044108841308260844230842184821088208c8211842318222084410821104411042218826 (by decide) i q

private theorem batch14 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (350+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 350 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

private theorem batch15 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (374+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 374 0x3044630842188433044310422088220844211028104c6108c21106111042110233084210821304460884108822104260882110821104411042218826 (by decide) i q

private theorem batch16 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (398+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 398 0x304223084210426304431042208822084421088230826104410884124846084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch17 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (422+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 422 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108213108608841088223044611042110231088210c2418826 (by decide) i q

private theorem batch18 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (446+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 446 0x208663084218886304431042208822084420844130422108c21042630826304461104210821108820884108822105043108610821104411042218826 (by decide) i q

private theorem batch19 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (470+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 470 0x3104330842210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch20 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (494+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 494 0x304463084218843304433082111842304223108622022104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch21 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (518+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 518 0x304223084210426304431042208822084421088230826108c2084c231086104263084210821318220884108822310430844110821104411042218826 (by decide) i q

private theorem batch22 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (542+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 542 0x1884310846308263044310422088220844208821188861044108841104c6084423084230422198221182111842304461104210821104411042218826 (by decide) i q

private theorem batch23 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (566+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 566 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822105041102810426108c20844618826 (by decide) i q

private theorem batch24 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (590+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 590 0x310433084230c44304431042208822084421104218843108c23082108441318223084210821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch25 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (614+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 614 0x304463084218843304431042208822084421102822022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch26 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (638+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 638 0x304223084210426304432046211042184821088230826104410884110884084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch27 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (662+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 662 0x188433084230826304431042208822084420882118886108c218843104c3310431084610821310860884108822304461104210821104411042218826 (by decide) i q

private theorem batch28 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (686+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 686 0x2086630842188863044310422088220844208441304221044108841308260844230842184821088208c8211842318223108610821104411042218826 (by decide) i q

private theorem batch29 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (710+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 710 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

private theorem batch30 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (734+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 734 0x3044630842188433044310422088220844231086104c6108c21106111042110233084210821304460884108822104260882110821104411042218826 (by decide) i q

private theorem batch31 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (758+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 758 0x304221084610426304431042208822084421088230826104410884131086084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch32 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (782+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 782 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108212104208841088223044611042110231088210c2418826 (by decide) i q

private theorem batch33 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (806+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 806 0x208663084218886304431042208822084420844130422108c21042630826304463084210821108820884108822105041102810821104411042218826 (by decide) i q

private theorem batch34 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (830+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 830 0x3104330842210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch35 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (854+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 854 0x3044630842188433044330821118423042220844104c6104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch36 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (878+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 878 0x304223084210426304431042208822084421088230826108c2084c2104c3104261084610821318220884108822310430844110821104411042218826 (by decide) i q

private theorem batch37 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (902+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 902 0x1884330842308263044310422088220844208821188861044108841104c3084423084230422310861182111842304461104210821104411042218826 (by decide) i q

private theorem batch38 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (926+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 926 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822318223108610426108c20844618826 (by decide) i q

private theorem batch39 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (950+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 950 0x310433084221843304431042208822084421104218843108c23082108441318223084210821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch40 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (974+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 974 0x304461084618843304431042208822084423108622022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch41 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (998+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 998 0x304223084210426304432046211042184821088230826104410884131086084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch42 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1022+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1022 0x188433084230826304431042208822084420882118886108c218843104c3310433084210821198220884108822304461104210821104411042218826 (by decide) i q

private theorem batch43 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1046+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1046 0x2086630842188863044310422088220844208441304221044108841308260844230842184821088208c8211842318222084410821104411042218826 (by decide) i q

private theorem batch44 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1070+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1070 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

private theorem batch45 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1094+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1094 0x3044630842188433044310422088220844211028104c6108c21106111042110231088210821304460884108822104260882110821104411042218826 (by decide) i q

private theorem batch46 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1118+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1118 0x3042230842104263044310422088220844210882308261044108841104c3084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch47 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1142+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1142 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108213108608841088223044611042110231088210c2418826 (by decide) i q

private theorem batch48 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1166+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1166 0x188c43084218886304431042208822084420844130422108c21042630826304463084210821108820884108822105043108610821104411042218826 (by decide) i q

private theorem batch49 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1190+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1190 0x3104310846210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch50 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1214+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1214 0x3044630842188433044330821118423042231086104c6104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch51 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1238+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1238 0x304223084210426304431042208822084421088230826108c2084c231086104263084210821198220884108822310430844110821104411042218826 (by decide) i q

private theorem batch52 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1262+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1262 0x1884330842308263044310422088220844208821188861044108841104c6084423084230422198221182111842304461104210821104411042218826 (by decide) i q

private theorem batch53 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1286+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1286 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822318221102810426108c20844618826 (by decide) i q

private theorem batch54 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1310+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1310 0x310433084230c44304431042208822084421104218843108c23082108441318221084610821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch55 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1334+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1334 0x304463084218843304431042208822084421102822022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch56 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1358+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1358 0x304223084210426304432046211042184821088230826104410884110884084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch57 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1382+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1382 0x188433084230826304431042208822084420882118886108c218843104c3310433084210821310860884108822304461104210821104411042218826 (by decide) i q

private theorem batch58 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1406+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1406 0x2086610846188863044310422088220844208441304221044108841308260844230842184821088208c8211842318223108610821104411042218826 (by decide) i q

private theorem batch59 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1430+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1430 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

private theorem batch60 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1454+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1454 0x3044630842188433044310422088220844231086104c6108c21106111042110233084210821304460884108822104260882110821104411042218826 (by decide) i q

private theorem batch61 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1478+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1478 0x304223084210426304431042208822084421088230826104410884131086084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch62 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1502+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1502 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108212104208841088223044611042110231088210c2418826 (by decide) i q

private theorem batch63 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1526+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1526 0x208663084218886304431042208822084420844130422108c21042630826304461104210821108820884108822105041102810821104411042218826 (by decide) i q

private theorem batch64 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1550+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1550 0x3104330842210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch65 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1574+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1574 0x304463084218843304433082111842304222084422022104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch66 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1598+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1598 0x304223084210426304431042208822084421088230826108c2084c2104c3104263084210821318220884108822310430844110821104411042218826 (by decide) i q

private theorem batch67 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1622+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1622 0x1884310846308263044310422088220844208821188861044108841104c6084423084230422310861182111842304461104210821104411042218826 (by decide) i q

private theorem batch68 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1646+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1646 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822105043108610426108c20844618826 (by decide) i q

private theorem batch69 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1670+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1670 0x310433084230c44304431042208822084421104218843108c23082108441318223084210821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch70 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1694+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1694 0x304463084218843304431042208822084423108622022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch71 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1718+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1718 0x304223084210426304432046211042184821088230826104410884131086084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch72 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1742+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1742 0x188433084230826304431042208822084420882118886108c218843104c331043108461082130a440884108822304461104210821104411042218826 (by decide) i q

private theorem batch73 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1766+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1766 0x2086630842188863044310422088220844208441304221044108841308260844230842184821088208c8211842318222084410821104411042218826 (by decide) i q

private theorem batch74 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1790+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1790 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

private theorem batch75 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1814+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1814 0x3044630842188433044310422088220844211028104c6108c21106111042110233084210821304460884108822104260882110821104411042218826 (by decide) i q

private theorem batch76 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1838+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1838 0x3042210846104263044310422088220844210882308261044108841104c3084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch77 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1862+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1862 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108213108608841088223044611042110231088210c2418826 (by decide) i q

private theorem batch78 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1886+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1886 0x208663084218886304431042208822084420844130422108c21042630826304463084210821108820884108822105043108610821104411042218826 (by decide) i q

private theorem batch79 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1910+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1910 0x3104330842210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch80 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1934+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1934 0x3044630842188433044330821118423042231086104c6104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch81 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1958+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1958 0x304223084210426304431042208822084421088230826108c2084c231086104261084610821318220884108822310430844110821104411042218826 (by decide) i q

private theorem batch82 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1982+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1982 0x1884330842308263044310422088220844208821188861044108841104c3084423084230422198221182111842304461104210821104411042218826 (by decide) i q

private theorem batch83 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2006+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2006 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822318221102810426108c20844618826 (by decide) i q

private theorem batch84 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2030+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2030 0x310433084221843304431042208822084421104218843108c23082108441318223084210821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch85 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2054+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2054 0x304461084618843304431042208822084421102822022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch86 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2078+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2078 0x304223084210426304432046211042184821088230826104410884110884084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch87 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2102+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2102 0x188433084230826304431042208822084420882118886108c218843104c3310433084210821310860884108822304461104210821104411042218826 (by decide) i q

private theorem batch88 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2126+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2126 0x2086630842188863044310422088220844208441304221044108841308260844230842184821088208c8211842318223108610821104411042218826 (by decide) i q

private theorem batch89 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2150+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2150 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

/-- Every integer `n ≥ 14` is the sum of four positive integers whose least
common multiple is a product of four consecutive positive integers. -/
theorem representation_four {n : ℕ} (hn : 14≤n) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = n ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) := by
  let r := (n-14)%2160
  let q := (n-14)/2160
  let box : Fin 90 := ⟨r/24,by dsimp [r]; omega⟩
  let j : Fin 24 := ⟨r%24,Nat.mod_lt _ (by decide)⟩
  have pack (box : Fin 90) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (14+24*box.val+j.val+2160*q) ∧
      ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) := by
    fin_cases box
    · exact batch0 j q
    · exact batch1 j q
    · exact batch2 j q
    · exact batch3 j q
    · exact batch4 j q
    · exact batch5 j q
    · exact batch6 j q
    · exact batch7 j q
    · exact batch8 j q
    · exact batch9 j q
    · exact batch10 j q
    · exact batch11 j q
    · exact batch12 j q
    · exact batch13 j q
    · exact batch14 j q
    · exact batch15 j q
    · exact batch16 j q
    · exact batch17 j q
    · exact batch18 j q
    · exact batch19 j q
    · exact batch20 j q
    · exact batch21 j q
    · exact batch22 j q
    · exact batch23 j q
    · exact batch24 j q
    · exact batch25 j q
    · exact batch26 j q
    · exact batch27 j q
    · exact batch28 j q
    · exact batch29 j q
    · exact batch30 j q
    · exact batch31 j q
    · exact batch32 j q
    · exact batch33 j q
    · exact batch34 j q
    · exact batch35 j q
    · exact batch36 j q
    · exact batch37 j q
    · exact batch38 j q
    · exact batch39 j q
    · exact batch40 j q
    · exact batch41 j q
    · exact batch42 j q
    · exact batch43 j q
    · exact batch44 j q
    · exact batch45 j q
    · exact batch46 j q
    · exact batch47 j q
    · exact batch48 j q
    · exact batch49 j q
    · exact batch50 j q
    · exact batch51 j q
    · exact batch52 j q
    · exact batch53 j q
    · exact batch54 j q
    · exact batch55 j q
    · exact batch56 j q
    · exact batch57 j q
    · exact batch58 j q
    · exact batch59 j q
    · exact batch60 j q
    · exact batch61 j q
    · exact batch62 j q
    · exact batch63 j q
    · exact batch64 j q
    · exact batch65 j q
    · exact batch66 j q
    · exact batch67 j q
    · exact batch68 j q
    · exact batch69 j q
    · exact batch70 j q
    · exact batch71 j q
    · exact batch72 j q
    · exact batch73 j q
    · exact batch74 j q
    · exact batch75 j q
    · exact batch76 j q
    · exact batch77 j q
    · exact batch78 j q
    · exact batch79 j q
    · exact batch80 j q
    · exact batch81 j q
    · exact batch82 j q
    · exact batch83 j q
    · exact batch84 j q
    · exact batch85 j q
    · exact batch86 j q
    · exact batch87 j q
    · exact batch88 j q
    · exact batch89 j q
  have eq : n = 14+24*box.val+j.val+2160*q := by dsimp [box,j,q,r]; omega
  exact eq ▸ pack box

end OMA.A392684

namespace OMA.A392684

private lemma prod_dvd_common {ι : Type} [DecidableEq ι] (g : ι → ℕ) (s : Finset ι)
    (cp : ∀ i j, i ≠ j → (g i).Coprime (g j)) {L : ℕ} (divs : ∀ i ∈ s, g i ∣ L) :
    (∏ i ∈ s, g i) ∣ L := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hcp : (g i).Coprime (∏ j ∈ s, g j) :=
      Nat.coprime_prod_right_iff.mpr (fun j hj => cp i j (by rintro rfl; exact hi hj))
    exact hcp.mul_dvd_of_dvd_of_dvd (divs i (Finset.mem_insert_self ..))
      (ih (fun j hj => divs j (Finset.mem_insert_of_mem hj)))

/-- A common block shift preserves all least-common-multiple constraints. -/
theorem lift_representation {k n t : ℕ} {x : Fin k → ℕ} (hx : ∀ i, 0 < x i)
    (hs : ∑ i, x i = n) (ht : 0<t)
    (hl : Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t+j)) (q : ℕ) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (n+(∑ i, x i * (k.factorial*(∏ j ∈ Finset.range k, (t+j))*((∏ j ∈ Finset.range k, (t+j))/(t+i.val))))*q) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) := by
  let P := ∏ j ∈ Finset.range k, (t+j)
  let M := k.factorial * P * P
  let h (i : Fin k) := t+i.val
  let c (i : Fin k) := k.factorial*P*(P/(t+i.val))
  let g (i : Fin k) := 1 + c i*q
  have hd (i : Fin k) : h i ∣ P :=
    Finset.dvd_prod_of_mem (fun j => t+j) (Finset.mem_range.mpr i.isLt)
  have hc (i : Fin k) : h i * c i = M := by
    change h i * (k.factorial*P*(P/h i)) = k.factorial*P*P
    rw [show h i * (k.factorial*P*(P/h i)) = (k.factorial*P)*((P/h i)*h i) by ring,
      Nat.div_mul_cancel (hd i)]
  have shifted (i : Fin k) : h i*g i = t+M*q+i.val := by
    dsimp [g]
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,hc]
    dsimp [h]
    omega
  have cpP (i : Fin k) : P.Coprime (g i) := by
    change P.Coprime (1 + k.factorial*P*(P/h i)*q)
    rw [show k.factorial*P*(P/h i)*q = (k.factorial*(P/h i)*q)*P by ring]
    simp [Nat.coprime_add_mul_right_right]
  have cpB (i : Fin k) : k.factorial.Coprime (g i) := by
    change k.factorial.Coprime (1 + k.factorial*P*(P/h i)*q)
    rw [show k.factorial*P*(P/h i)*q = (P*(P/h i)*q)*k.factorial by ring]
    simp [Nat.coprime_add_mul_right_right]
  have cp_lt (i j : Fin k) (hij : i.val < j.val) : (g i).Coprime (g j) := by
    let a := (g i).gcd (g j)
    have ai : a ∣ g i := Nat.gcd_dvd_left ..
    have aj : a ∣ g j := Nat.gcd_dvd_right ..
    have ui : a ∣ t+M*q+i.val := shifted i ▸ ai.trans (dvd_mul_left ..)
    have uj : a ∣ t+M*q+j.val := shifted j ▸ aj.trans (dvd_mul_left ..)
    have sub := Nat.dvd_sub uj ui
    have ab : a ∣ k.factorial :=
      (show a ∣ j.val-i.val by simpa only [Nat.add_sub_add_left] using sub).trans
        (Nat.dvd_factorial (by omega) (by omega))
    have one := Nat.dvd_gcd ab ai
    rw [show k.factorial.gcd (g i) = 1 from cpB i] at one
    exact Nat.eq_one_of_dvd_one one
  have cp (i j : Fin k) (ne : i ≠ j) : (g i).Coprime (g j) := by
    rcases lt_or_gt_of_ne ne with hij|hij
    · exact cp_lt i j hij
    · exact (cp_lt j i hij).symm
  let y i := x i*g i
  let L := Finset.univ.lcm y
  have hxP (i : Fin k) : x i ∣ P := by
    change x i ∣ ∏ j ∈ Finset.range k, (t+j)
    rw [←hl]
    exact Finset.dvd_lcm (Finset.mem_univ i)
  have yL (i : Fin k) : y i ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
  have xL : P ∣ L := by
    change (∏ j ∈ Finset.range k, (t+j)) ∣ L
    rw [←hl]
    exact Finset.lcm_dvd (fun i _ => (dvd_mul_right (x i) (g i)).trans (yL i))
  have gL : (∏ i, g i) ∣ L :=
    prod_dvd_common g _ cp (fun i _ => (dvd_mul_left (g i) (x i)).trans (yL i))
  have final : L = P*(∏ i, g i) := by
    apply Nat.dvd_antisymm
    · exact Finset.lcm_dvd (fun i hi => Nat.mul_dvd_mul (hxP i) (Finset.dvd_prod_of_mem g hi))
    · exact (Nat.coprime_prod_right_iff.mpr (fun i _ => cpP i)).mul_dvd_of_dvd_of_dvd xL gL
  refine ⟨y, fun i => Nat.mul_pos (hx i) (by dsimp [g]; omega), ?_, t+M*q, by omega, ?_⟩
  · simp only [y,g,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Finset.sum_add_distrib,
      ←Finset.sum_mul,hs,c,P]
  · change L = _
    rw [final, ←Fin.prod_univ_eq_prod_range (fun j => t+M*q+j) k]
    change (∏ j ∈ Finset.range k,(t+j)) * _ = _
    rw [←Fin.prod_univ_eq_prod_range (fun j => t+j) k,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => shifted i)

end OMA.A392684

namespace OMA.A392684

/-- For positive witnesses the common difference is strictly positive. -/
theorem stride_positive {k t : ℕ} (hk : 0<k) (ht : 0<t)
    {x : Fin k → ℕ} (hx : ∀ i, 0<x i) :
    0 < ∑ i, x i * (k.factorial*(∏ j ∈ Finset.range k, (t+j))*
      ((∏ j ∈ Finset.range k, (t+j))/(t+i.val))) := by
  let P := ∏ j ∈ Finset.range k, (t+j)
  have hp : 0<P := Finset.prod_pos (fun j _ => by omega)
  let i : Fin k := ⟨0,hk⟩
  have hd : t+i.val ∣ P := Finset.dvd_prod_of_mem (fun j => t+j) (Finset.mem_range.mpr i.isLt)
  have hd' : 0<P/(t+i.val) := Nat.div_pos (Nat.le_of_dvd hp hd) (by omega)
  exact lt_of_lt_of_le (Nat.mul_pos (hx i) (Nat.mul_pos (Nat.mul_pos k.factorial_pos hp) hd'))
    (Finset.single_le_sum (f:=fun i : Fin k => x i*(k.factorial*P*(P/(t+i.val))))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

end OMA.A392684

namespace OMA.A392684

/-- Check a batch of four endpoint witnesses with block starting at one.
Unlisted entries of each tuple are one. -/
private theorem boundary_batch {k a : ℕ} (lo : a≤k) (hi : k<a+4)
    (seeds : List (List ℕ))
    (check : let x (j : Fin 4) (i : Fin (a+j.val)) :=
       ((seeds[j.val]?.getD [])[i.val]?).getD 1
     ∀ j : Fin 4, (∀ i, 0 < x j i) ∧ ∑ i, x j i = 2^(a+j.val)-2 ∧
       Finset.univ.lcm (x j) = ∏ t ∈ Finset.range (a+j.val), (1+t)) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) := by
  let j : Fin 4 := ⟨k-a, by omega⟩
  let x (i : Fin (a+j.val)) := ((seeds[j.val]?.getD [])[i.val]?).getD 1
  have h := check j
  have rep : (∃ y : Fin (a+j.val) → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^(a+j.val)-2) ∧
      ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range (a+j.val), (s+j)) :=
    ⟨x, h.1, h.2.1, 1, by decide, h.2.2⟩
  exact (congrArg (fun b : ℕ => ∃ y : Fin b → ℕ, (∀ i, 0<y i) ∧
    ∑ i, y i = 2^b-2 ∧ ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range b, (s+j))
    (show a+j.val=k by dsimp [j]; omega)).mp rep

set_option maxRecDepth 10000 in
private theorem boundary_5 {k : ℕ} (lo : 5≤k) (hi : k≤8) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [8, 3, 5, 12, 2],
    [16, 9, 5, 30],
    [16, 9, 5, 7, 84, 4],
    [128, 9, 5, 7, 96, 7]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_9 {k : ℕ} (lo : 9≤k) (hi : k≤12) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [128, 81, 5, 7, 280, 6],
    [256, 81, 25, 7, 648],
    [256, 81, 25, 7, 11, 1650, 12],
    [1024, 243, 25, 7, 11, 2772, 7]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_13 {k : ℕ} (lo : 13≤k) (hi : k≤16) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [1024, 243, 25, 7, 11, 13, 6825, 36, 2],
    [2048, 243, 25, 49, 11, 13, 13860, 126, 2],
    [2048, 729, 125, 49, 11, 13, 27648, 2048, 81, 9],
    [32768, 729, 125, 49, 11, 13, 31104, 648, 72, 9]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_17 {k : ℕ} (lo : 17≤k) (hi : k≤20) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [32768, 729, 125, 49, 11, 13, 17, 93312, 3888, 144, 8],
    [65536, 6561, 125, 49, 11, 13, 17, 186624, 3072, 108, 18, 2],
    [65536, 6561, 125, 49, 11, 13, 17, 19, 442368, 9216, 324, 36, 4, 2],
    [262144, 6561, 625, 49, 11, 13, 17, 19, 746496, 31104, 1458, 64, 6]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_21 {k : ℕ} (lo : 21≤k) (hi : k≤24) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [262144, 19683, 625, 343, 11, 13, 17, 19, 1769472, 41472, 3072, 256, 12, 4],
    [524288, 19683, 625, 343, 121, 13, 17, 19, 3538944, 104976, 5184, 72, 8],
    [524288, 19683, 625, 343, 121, 13, 17, 19, 23, 7077888, 746496, 18432, 648],
    [4194304, 59049, 625, 343, 121, 13, 17, 19, 23, 11943936, 559872, 18432, 432, 18]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_25 {k : ℕ} (lo : 25≤k) (hi : k≤28) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [4194304, 59049, 15625, 343, 121, 13, 17, 19, 23, 28311552, 944784, 27648, 864, 54, 4],
    [8388608, 59049, 15625, 343, 121, 169, 17, 19, 23, 56623104, 1990656, 31104, 9, 3],
    [8388608, 1594323, 15625, 343, 121, 169, 17, 19, 23, 120932352, 3188646, 93312, 4096, 54, 6],
    [33554432, 1594323, 15625, 2401, 121, 169, 17, 19, 23, 226492416, 6718464, 55296, 2048, 81, 6]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_29 {k : ℕ} (lo : 29≤k) (hi : k≤32) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [33554432, 1594323, 15625, 2401, 121, 169, 17, 19, 23, 29, 483729408, 17915904, 55296, 3072, 54, 4],
    [67108864, 4782969, 78125, 2401, 121, 169, 17, 19, 23, 29, 967458816, 34012224, 294912, 3072, 36, 9, 3],
    [67108864, 4782969, 78125, 2401, 121, 169, 17, 19, 23, 29, 31, 2038431744, 35831808, 1179648, 65536, 2048, 72, 9],
    [2147483648, 4782969, 78125, 2401, 121, 169, 17, 19, 23, 29, 31, 2038431744, 102036672, 2125764, 24576, 864, 96, 12]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_33 {k : ℕ} (lo : 33≤k) (hi : k≤36) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [2147483648, 14348907, 78125, 2401, 1331, 169, 17, 19, 23, 29, 31, 6115295232, 306110016, 6377292, 236196, 1024, 108, 6, 2],
    [4294967296, 14348907, 78125, 2401, 1331, 169, 289, 19, 23, 29, 31, 12230590464, 612220032, 26873856, 746496, 39366, 324, 8],
    [4294967296, 14348907, 390625, 16807, 1331, 169, 289, 19, 23, 29, 31, 29386561536, 644972544, 17915904, 559872, 2916, 48, 3],
    [17179869184, 129140163, 390625, 16807, 1331, 169, 289, 19, 23, 29, 31, 48922361856, 2448880128, 38263752, 531441, 20736, 128, 4, 2]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_37 {k : ℕ} (lo : 37≤k) (hi : k≤40) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [17179869184, 129140163, 390625, 16807, 1331, 169, 289, 19, 23, 29, 31, 37, 117546246144, 2579890176, 3359232, 36864, 2304, 24],
    [34359738368, 129140163, 390625, 16807, 1331, 169, 289, 361, 23, 29, 31, 37, 235092492288, 5159780352, 136048896, 294912, 2187, 54],
    [34359738368, 387420489, 390625, 16807, 1331, 2197, 289, 361, 23, 29, 31, 37, 495338913792, 19591041024, 76527504, 1679616, 78732, 2592, 18, 2],
    [274877906944, 387420489, 1953125, 16807, 1331, 2197, 289, 361, 23, 29, 31, 37, 793437161472, 29386561536, 1377495072, 43046721, 59049, 2187, 48, 6]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_41 {k : ℕ} (lo : 41≤k) (hi : k≤44) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [274877906944, 387420489, 1953125, 16807, 1331, 2197, 289, 361, 23, 29, 31, 37, 41, 1880739938304, 41278242816, 1719926784, 17006112, 786432, 52488, 864, 24, 3],
    [549755813888, 1162261467, 1953125, 117649, 1331, 2197, 289, 361, 23, 29, 31, 37, 41, 3761479876608, 82556485632, 3057647616, 31850496, 497664, 2592, 4],
    [549755813888, 1162261467, 1953125, 117649, 1331, 2197, 289, 361, 23, 29, 31, 37, 41, 43, 7925422620672, 313456656384, 6198727824, 90699264, 3981312, 177147, 8748, 288, 36],
    [2199023255552, 1162261467, 1953125, 117649, 14641, 2197, 289, 361, 23, 29, 31, 37, 41, 43, 15045919506432, 330225942528, 15479341056, 362797056, 10616832, 221184, 13122, 648, 48, 3]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_45 {k : ℕ} (lo : 45≤k) (hi : k≤48) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [2199023255552, 10460353203, 9765625, 117649, 14641, 2197, 289, 361, 23, 29, 31, 37, 41, 43, 31701690482688, 1253826625536, 19327352832, 34012224, 104976, 768, 54, 8],
    [4398046511104, 10460353203, 9765625, 117649, 14641, 2197, 289, 361, 529, 29, 31, 37, 41, 43, 63403380965376, 2507653251072, 48922361856, 268435456, 2359296, 36864, 1728, 192, 18, 3],
    [4398046511104, 10460353203, 9765625, 117649, 14641, 2197, 289, 361, 529, 29, 31, 37, 41, 43, 47, 135413275557888, 892616806656, 22039921152, 1033121304, 5971968, 209952, 512, 36, 9],
    [70368744177664, 31381059609, 9765625, 117649, 14641, 2197, 289, 361, 529, 29, 31, 37, 41, 43, 47, 203119913336832, 7925422620672, 29386561536, 114791256, 4251528, 9216, 768, 27, 3]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_49 {k : ℕ} (lo : 49≤k) (hi : k≤52) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [70368744177664, 31381059609, 9765625, 5764801, 14641, 2197, 289, 361, 529, 29, 31, 37, 41, 43, 47, 481469424205824, 10711401679872, 352638738432, 16307453952, 40310784, 236196, 9216, 1024, 36, 6],
    [140737488355328, 31381059609, 244140625, 5764801, 14641, 2197, 289, 361, 529, 29, 31, 37, 41, 43, 47, 962938848411648, 21422803359744, 743008370688, 26121388032, 5971968, 1728, 162, 16, 2],
    [140737488355328, 94143178827, 244140625, 5764801, 14641, 2197, 4913, 361, 529, 29, 31, 37, 41, 43, 47, 2056589122535424, 53496602689536, 880602513408, 1549681956, 53747712, 1048576, 6144, 12],
    [562949953421312, 94143178827, 244140625, 5764801, 14641, 28561, 4913, 361, 529, 29, 31, 37, 41, 43, 47, 3851755393646592, 85691213438976, 3012581722464, 94143178827, 1934917632, 13436928, 472392, 1728, 128, 2]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_53 {k : ℕ} (lo : 53≤k) (hi : k≤56) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [562949953421312, 94143178827, 244140625, 5764801, 14641, 28561, 4913, 361, 529, 29, 31, 37, 41, 43, 47, 53, 8226356490141696, 213986410758144, 3761479876608, 49589822592, 918330048, 19131876, 124416, 729, 2],
    [1125899906842624, 2541865828329, 244140625, 5764801, 14641, 28561, 4913, 361, 529, 29, 31, 37, 41, 43, 47, 53, 16452712980283392, 427972821516288, 5083731656658, 185752092672, 1162261467, 38263752, 746496, 34992, 512, 54, 6, 2],
    [1125899906842624, 2541865828329, 1220703125, 5764801, 161051, 28561, 4913, 361, 529, 29, 31, 37, 41, 43, 47, 53, 34665798542819328, 228509902503936, 6025163444928, 19591041024, 816293376, 3359232, 165888, 1536, 108, 6],
    [9007199254740992, 2541865828329, 1220703125, 40353607, 161051, 28561, 4913, 361, 529, 29, 31, 37, 41, 43, 47, 53, 61628086298345472, 1371059415023616, 48201307559424, 502096953744, 2448880128, 86093442, 3188646, 59049, 2592, 36, 6, 2]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_57 {k : ℕ} (lo : 57≤k) (hi : k≤60) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [9007199254740992, 7625597484987, 1220703125, 40353607, 161051, 28561, 4913, 6859, 529, 29, 31, 37, 41, 43, 47, 53, 131621703842267136, 3470494144278528, 8033551259904, 125524238436, 4897760256, 2519424, 46656, 576, 16, 2],
    [18014398509481984, 7625597484987, 1220703125, 40353607, 161051, 28561, 4913, 6859, 529, 841, 31, 37, 41, 43, 47, 53, 263243407684534272, 6940988288557056, 23776267862016, 176319369216, 2176782336, 45349632, 995328, 34992, 144, 9],
    [18014398509481984, 7625597484987, 1220703125, 40353607, 161051, 28561, 4913, 6859, 529, 841, 31, 37, 41, 43, 47, 53, 59, 554652776685109248, 3656158440062976, 128536820158464, 1253826625536, 1162261467, 944784, 32768, 1296, 144, 3],
    [72057594037927936, 22876792454961, 6103515625, 40353607, 161051, 28561, 4913, 6859, 529, 841, 31, 37, 41, 43, 47, 53, 59, 1052973630738137088, 27763953154228224, 101559956668416, 1880739938304, 2902376448, 136048896, 4782969, 209952, 1296, 144, 9, 3]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_61 {k : ℕ} (lo : 61≤k) (hi : k≤64) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [72057594037927936, 22876792454961, 6103515625, 40353607, 161051, 28561, 4913, 6859, 529, 841, 31, 37, 41, 43, 47, 53, 59, 61, 2218611106740436992, 14624633760251904, 514147280633856, 12524124635136, 117546246144, 2754990144, 31850496, 186624, 6912, 432, 18, 6],
    [144115188075855872, 22876792454961, 6103515625, 40353607, 161051, 28561, 4913, 6859, 529, 841, 961, 37, 41, 43, 47, 53, 59, 61, 4437222213480873984, 29249267520503808, 1068725302198272, 7625597484987, 111577100832, 3869835264, 63700992, 3188646, 110592, 6144, 216, 12],
    [144115188075855872, 205891132094649, 6103515625, 282475249, 161051, 28561, 4913, 6859, 529, 841, 961, 37, 41, 43, 47, 53, 59, 61, 8995520821969944576, 83291859462684672, 237494511599616, 753145430616, 22039921152, 129140163, 1889568, 19683, 256, 18],
    [9223372036854775808, 205891132094649, 6103515625, 282475249, 161051, 28561, 4913, 6859, 529, 841, 961, 37, 41, 43, 47, 53, 59, 61, 8995520821969944576, 222111625233825792, 5484237660094464, 48201307559424, 1236950581248, 15479341056, 725594112, 9437184, 104976, 3072, 288]] (by decide)

/-- At the lower endpoint for five to sixty-four summands, the consecutive product
can always be taken to be the factorial. Trailing ones are implicit in each table. -/
theorem boundary_to_64 {k : ℕ} (lo : 5 ≤ k) (hi : k ≤ 64) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) := by
  by_cases h5 : k≤8
  · exact boundary_5 (by omega) h5
  by_cases h9 : k≤12
  · exact boundary_9 (by omega) h9
  by_cases h13 : k≤16
  · exact boundary_13 (by omega) h13
  by_cases h17 : k≤20
  · exact boundary_17 (by omega) h17
  by_cases h21 : k≤24
  · exact boundary_21 (by omega) h21
  by_cases h25 : k≤28
  · exact boundary_25 (by omega) h25
  by_cases h29 : k≤32
  · exact boundary_29 (by omega) h29
  by_cases h33 : k≤36
  · exact boundary_33 (by omega) h33
  by_cases h37 : k≤40
  · exact boundary_37 (by omega) h37
  by_cases h41 : k≤44
  · exact boundary_41 (by omega) h41
  by_cases h45 : k≤48
  · exact boundary_45 (by omega) h45
  by_cases h49 : k≤52
  · exact boundary_49 (by omega) h49
  by_cases h53 : k≤56
  · exact boundary_53 (by omega) h53
  by_cases h57 : k≤60
  · exact boundary_57 (by omega) h57
  exact boundary_61 (by omega) hi

end OMA.A392684

namespace OMA.A392684

/-- A common missing prime must divide two numbers in the consecutive block,
so it suffices to check the cofactors for primes below the block length. -/
theorem consecutive_cofactors {k t : ℕ} (hk : 0<k) (ht : 0<t) (a : Fin k → ℕ)
    (ha : ∀ i, 0<a i)
    (hd : ∀ i, a i ∣ ∏ j ∈ Finset.univ.erase i, (t+j.val))
    (hp : ∀ p : ℕ, p.Prime → p<k → ∃ i, ¬p*a i ∣ ∏ j ∈ Finset.univ.erase i, (t+j.val)) :
    (∃ y : Fin k → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (∑ i, a i*(t+i.val)) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) := by
  classical
  let z (i : Fin k) := t+i.val
  let C (i : Fin k) := ∏ j ∈ Finset.univ.erase i,z j
  let P := ∏ j,z j
  let x (i : Fin k) := a i*z i
  let L := Finset.univ.lcm x
  have prod_eq (i : Fin k) : z i*C i=P := Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i)
  have divisor (i : Fin k) : x i∣P := by
    rw [←prod_eq i]
    simpa only [x,Nat.mul_comm (a i) (z i)] using Nat.mul_dvd_mul_left (z i) (hd i)
  have hl : L∣P := Finset.lcm_dvd fun i _ => divisor i
  obtain ⟨u,hu⟩ := hl
  have unit : u=1 := by
    by_contra bad
    obtain ⟨p,pp,pu⟩ := Nat.exists_prime_and_dvd bad
    have common (i : Fin k) : p*a i∣C i := by
      have h : (x i)*p ∣ P := hu ▸ Nat.mul_dvd_mul (Finset.dvd_lcm (f:=x) (Finset.mem_univ i)) pu
      apply Nat.dvd_of_mul_dvd_mul_left (by dsimp [z]; omega : 0<z i)
      rw [prod_eq i]
      simpa only [x,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
    have locate (s : Finset (Fin k)) (h : p∣∏ i∈s,z i) : ∃ i∈s,p∣z i := by
      induction s using Finset.induction_on with
      | empty => simp [pp.not_dvd_one] at h
      | insert i s hi ih =>
        rw [Finset.prod_insert hi] at h
        rcases pp.dvd_mul.mp h with yes|no
        · exact ⟨i,Finset.mem_insert_self ..,yes⟩
        · obtain ⟨j,hj,dj⟩ := ih no
          exact ⟨j,Finset.mem_insert_of_mem hj,dj⟩
    have pick (i : Fin k) : ∃ j : Fin k, j≠i ∧ p∣z j := by
      obtain ⟨j,hj,hp'⟩ := locate _ ((dvd_mul_right p (a i)).trans (common i))
      exact ⟨j,(Finset.mem_erase.mp hj).1,hp'⟩
    obtain ⟨i,_,hi⟩ := pick ⟨0,hk⟩
    obtain ⟨j,hne,hj⟩ := pick i
    have bound (i j : Fin k) (lt : i.val<j.val) (di : p∣z i) (dj : p∣z j) : p<k := by
      have hh := Nat.dvd_sub dj di
      change p∣(t+j.val)-(t+i.val) at hh
      have := Nat.le_of_dvd (by omega) hh
      omega
    have small : p<k := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact bound j i h hj hi
      · exact bound i j h hi hj
    obtain ⟨i,contra⟩ := hp p pp small
    exact contra (common i)
  refine ⟨x,fun i => Nat.mul_pos (ha i) (by dsimp [z]; omega),rfl,t,ht,?_⟩
  calc
    L = P := by simpa [unit] using hu.symm
    _ = ∏ j ∈ Finset.range k, (t+j) := Fin.prod_univ_eq_prod_range (fun j => t+j) k


/-- Each tested cofactor divisibility is preserved along every translation of
the consecutive block by the indicated period. -/
theorem cofactor_progression {k t d : ℕ} (hk : 0<k) (ht : 0<t) (a : Fin k → ℕ)
    (ha : ∀ i, 0<a i ∧ a i∣d ∧ a i∣∏ j∈Finset.univ.erase i,(t+j.val))
    (hp : ∀ p : ℕ, p.Prime → p<k → ∃ i, p*a i∣d ∧ ¬p*a i∣∏ j∈Finset.univ.erase i,(t+j.val))
    (q : ℕ) :
    (∃ y : Fin k → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = ((∑ i, a i*(t+i.val))+(d*(∑ i,a i))*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) := by
  let z := t+d*q
  have hz : z ≡ t [MOD d] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have congr (m : ℕ) (hm : m∣d) (s : Finset (Fin k)) :
      (∏ j∈s,(z+j.val)) ≡ ∏ j∈s,(t+j.val) [MOD m] := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      simpa only [Finset.prod_insert hi] using ((hz.of_dvd hm).add_right i.val).mul ih
  have result := consecutive_cofactors (t:=z) hk (by dsimp [z]; omega) a (fun i => (ha i).1)
    (fun i => Nat.modEq_zero_iff_dvd.mp ((congr _ (ha i).2.1 _).trans (ha i).2.2.modEq_zero_nat))
    (fun p pp pk => by
      obtain ⟨i,hd,hc⟩ := hp p pp pk
      exact ⟨i,fun hb => hc (Nat.modEq_zero_iff_dvd.mp ((congr _ hd _).symm.trans hb.modEq_zero_nat))⟩)
  have sum_eq : (∑ i,a i*(t+i.val))+(d*(∑ i,a i))*q=∑ i,a i*(z+i.val) := by
    rw [Nat.mul_comm d,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [z]
    ring
  simpa only [sum_eq] using result

/-- Twenty bits encode the five positive multipliers selected at each sum. -/
theorem five_batch (N w : ℕ) (h : ∀ i : Fin 24,
      let f := w >>> (20*i.val)
      let a := fun j : Fin 5 => (f >>> (4*j.val))%16
      let A := ∑ j,a j
      let b := ∑ j,a j*j.val
      let t := (N+i.val-b)/A
      let d := 1728/A
      let C := fun j : Fin 5 => ∏ h∈Finset.univ.erase j,(t+h.val)
      0<t ∧ d*A=1728 ∧ (∑ j,a j*(t+j.val))=N+i.val ∧
      (∀ j, 0<a j ∧ 6*a j∣d ∧ a j∣C j) ∧ (∃ j, ¬2*a j∣C j) ∧ (∃ j, ¬3*a j∣C j)) (i : Fin 24) (q : ℕ) :
    (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (N+i.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) := by
  let f := w >>> (20*i.val)
  let a := fun j : Fin 5 => (f >>> (4*j.val))%16
  let A := ∑ j,a j
  let b := ∑ j,a j*j.val
  let t := (N+i.val-b)/A
  let d := 1728/A
  let C := fun j : Fin 5 => ∏ h∈Finset.univ.erase j,(t+h.val)
  have hh : 0<t ∧ d*A=1728 ∧ (∑ j,a j*(t+j.val))=N+i.val ∧
      (∀ j, 0<a j ∧ 6*a j∣d ∧ a j∣C j) ∧ (∃ j, ¬2*a j∣C j) ∧ (∃ j, ¬3*a j∣C j) := h i
  obtain ⟨ht,hA,hs,hm,h2,h3⟩ := hh
  have ans := cofactor_progression (k:=5) (t:=t) (d:=d) (by decide) ht a
    (fun j => ⟨(hm j).1, (dvd_mul_left (a j) 6).trans (hm j).2.1, (hm j).2.2⟩)
    (fun p pp pk => by
      have hpr : p=2 ∨ p=3 :=
        (show ∀ x : Fin 5, x.val.Prime → x.val=2 ∨ x.val=3 by decide) ⟨p,pk⟩ pp
      rcases hpr with rfl|rfl
      · obtain ⟨j,hn⟩ := h2
        exact ⟨j,(Nat.mul_dvd_mul_right (by decide : 2∣6) (a j)).trans (hm j).2.1,hn⟩
      · obtain ⟨j,hn⟩ := h3
        exact ⟨j,(Nat.mul_dvd_mul_right (by decide : 3∣6) (a j)).trans (hm j).2.1,hn⟩) q
  change (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = ((∑ j,a j*(t+j.val))+d*A*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) at ans
  simpa only [hs,hA] using ans

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv0 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (30+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c3242132412261612243116261622111616212432322634241126121131213242116131161222243132223321331216612432124231144212162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv1 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (54+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112312166333212646623421661213312332223134223612c13161124231641c33411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv2 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (78+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x1142466426234211212611226464641342266121361116246612111164c1c24333242132412c21631211332223222212616122122162611222216162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv3 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (102+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326121c24333242123421161223312332223134223612c13161124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv4 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (126+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c324212342126161224311626113422161621243212423c342311433222216c12322122c21631222232223321331216622233124231233366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv5 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (150+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x122346642631121221211312112221211221212211222624661112312166333213242133222661213312332223311613612c13161321c61213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv6 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (174+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x111213242132412121663142246464222216212122122114211222226121c24333242116131c21632243132223321332216112432124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv7 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (198+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326161333211626123421161623312332263134223612c13161664623342c33411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv8 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (222+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x22221362232212226161122221626122413161622142312423c342311433c14616c12316131c21632243182422321331216612432664621233366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv9 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (246+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312112221211221212211222624661112326121244113242123421661213312332223134223612c13161124231213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv10 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (270+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x244113242123421121662243146464134226612112432124231144226121c24332646616131c21631611332223321332616122233124233342c16162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv11 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (294+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326161c24333242133222161623312332223222213612c22122664621222233411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv12 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (318+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c362231116326161224311626162211161621243232263c342326121131213242116131c21632243132223321331216612432124231144212162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv13 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (342+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112312166222212646622122661211222232223143133612c21423124231641c62161 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv14 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (366+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x114246642623421121261122611411134226612121423124231211111433c24333242116131c21632243132223321332616112432162613342c16162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv15 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (390+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x321116642622211221212211246464222211212222122362231222226121c24333242123421161223312332223134223612c13161124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv16 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (414+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c324212342126161224311626113422161621243212423c342326121131216c12316131161221611322428114841216613242664621314366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv17 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (438+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x222213226322122221211222246464211221212211222624661112312166341312646624231661214841182422311612216113161321c61213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv18 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (462+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x111213242132412121662243111411622116212112432624664241126121c24333242116131c21632243132223321332216112432124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv19 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (486+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326161c24331626123421161623312332223134223612c13161124233342c33411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv20 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (510+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c362232342126161112261626113422161623611132263c342316126c14613242132412c21633134132223222211216622122664621222266121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv21 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (534+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112326121244113242123421661213312332223134223612c13161124231213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv22 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (558+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x244113242123421121662243146464134226612112432124231144211433222212646622122c21631222232223321332616122233124233342c16162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv23 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (582+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221121222112131121221211362466c342326161c24333242133222161623312332223311613612c13161664623342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv24 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (606+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c3242132412261613142216261222211616222122322631222226121131213242116131c21632243132223321331216612432124231144212162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv25 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (630+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112312166333212646623421661213312322428134223612c13161321c61641c33411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv26 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (654+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x222211241122122121261222246464224136612121423124231211111433c24332646616131c21632243136223321332616112432162611233316162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv27 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (678+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x321116642622211221212211212221121311212212113624664322126121c24333242123421161223312332223134223612c13161124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv28 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (702+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c324212342126161224311626113422161621243212423c342326121131216c12316131c21631611332223321331216622233124231233366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv29 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (726+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112312166333213242133222661213312332223222213612c22122321c61222233411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv30 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (750+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x111216642611163121662243146464622116212112432624664241126121c24333242116131c21632243132223321332216112432124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv31 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (774+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326161222211626122122161621222232223311213612c21423124233342c1c461 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv32 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (798+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x11424362232342126161112261626113422161622142312423c342311433c14613242116131c21632243132223321331216612432664621233366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv33 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (822+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464222211212222122114211222226121244113242123421661213312332223134223612c13161124231213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv34 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (846+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x244113242123421121662243146464134226612112432124231144226121114242646616131161221611336223114842616166633162613342c16162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv35 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (870+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x22221124112212222121122224646412131121221211362466c342326161c2433162614c431161624841132263311612216113161664624241112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv36 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (894+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c3242132412261612243116261622111616212432322634241126121131213242116131c21632243132223321331216612432124231144212162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv37 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (918+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112312166333212646623421661213312332223134223612c13161124231641c33411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv38 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (942+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x1142466426234211212611226464641342266121361116246612111164c1c24333242132412c21631211332223222212616122122162611222216162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv39 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (966+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326121c24333242123421161223312332223134223612c13161124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv40 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (990+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c324212342126161224311626113422161621243212423c342311433222216c12322122c21631222232223321331216622233124231233366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv41 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1014+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x122346642631121221211312112221211221212211222624661112312166333213242133222661213312332223311613612c13161321c61213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv42 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1038+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x111213242132412121663142246464222216212122122114211222226121c24333242116131c21632243132223321332216112432124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv43 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1062+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326161333211626123421161623312332263134223612c13161664623342c33411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv44 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1086+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x22221362232212226161122221626122413161622142312423c342311433c14616c12316131c21632243182422321331216612432664621233366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv45 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1110+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312112221211221212211222624661112326121244113242123421661213312332223134223612c13161124231213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv46 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1134+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x244113242123421121662243146464134226612112432124231144226121c24332646616131c21631611332223321332616122233124233342c16162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv47 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1158+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326161c24333242133222161623312332223222213612c22122664621222233411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv48 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1182+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c362231116326161224311626162211161621243232263c342326121131213242116131c21632243132223321331216612432124231144212162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv49 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1206+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112312166222212646622122661211222232223143133612c21423124231641c62161 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv50 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1230+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x114246642623421121261122611411134226612121423124231211111433c24333242116131c21632243132223321332616112432162613342c16162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv51 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1254+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x321116642622211221212211246464222211212222122362231222226121c24333242123421161223312332223134223612c13161124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv52 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1278+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c324212342126161224311626113422161621243212423c342326121131216c12316131161221611322428114841216613242664621314366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv53 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1302+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x222213226322122221211222246464211221212211222624661112312166341312646624231661214841182422311612216113161321c61213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv54 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1326+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x111213242132412121662243111411622116212112432624664241126121c24333242116131c21632243132223321332216112432124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv55 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1350+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326161c24331626123421161623312332223134223612c13161124233342c33411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv56 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1374+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c362232342126161112261626113422161623611132263c342316126c14613242132412c21633134132223222211216622122664621222266121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv57 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1398+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112326121244113242123421661213312332223134223612c13161124231213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv58 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1422+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x244113242123421121662243146464134226612112432124231144211433222212646622122c21631222232223321332616122233124233342c16162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv59 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1446+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221121222112131121221211362466c342326161c24333242133222161623312332223311613612c13161664623342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv60 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1470+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c3242132412261613142216261222211616222122322631222226121131213242116131c21632243132223321331216612432124231144212162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv61 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1494+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112312166333212646623421661213312322428134223612c13161321c61641c33411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv62 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1518+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x222211241122122121261222246464224136612121423124231211111433c24332646616131c21632243136223321332616112432162611233316162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv63 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1542+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x321116642622211221212211212221121311212212113624664322126121c24333242123421161223312332223134223612c13161124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv64 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1566+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c324212342126161224311626113422161621243212423c342326121131216c12316131c21631611332223321331216622233124231233366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv65 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1590+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464211221212211222624661112312166333213242133222661213312332223222213612c22122321c61222233411 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv66 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1614+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x111216642611163121662243146464622116212112432624664241126121c24333242116131c21632243132223321332216112432124233342c12162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv67 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1638+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x32111664262221122121221124646412131121221211362466c342326161222211626122122161621222232223311213612c21423124233342c1c461 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv68 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1662+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x11424362232342126161112261626113422161622142312423c342311433c14613242116131c21632243132223321331216612432664621233366121 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv69 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1686+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x3243c6642631121221211312146464222211212222122114211222226121244113242123421661213312332223134223612c13161124231213112162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv70 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1710+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x244113242123421121662243146464134226612112432124231144226121114242646616131161221611336223114842616166633162613342c16162 (by decide +kernel) j q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fv71 (j : Fin 24) (q : ℕ) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (1734+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) :=
  five_batch _ 0x22221124112212222121122224646412131121221211362466c342326161c2433162614c431161624841132263311612216113161664624241112162 (by decide +kernel) j q
/-- Every integer at least thirty is a sum of five positive integers with a
least common multiple equal to a product of five consecutive positive integers. -/
theorem representation_five {n : ℕ} (hn : 30≤n) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = n ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) := by
  let r := (n-30)%1728
  let q := (n-30)/1728
  let box : Fin 72 := ⟨r/24,by dsimp [r]; omega⟩
  let j : Fin 24 := ⟨r%24,Nat.mod_lt _ (by decide)⟩
  have go (b : Fin 72) : (∃ y : Fin 5 → ℕ, (∀ i, 0<y i) ∧ ∑ i,y i = (30+24*b.val+j.val+1728*q) ∧
    ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 5, (s+j)) := by
    fin_cases b
    · exact fv0 j q
    · exact fv1 j q
    · exact fv2 j q
    · exact fv3 j q
    · exact fv4 j q
    · exact fv5 j q
    · exact fv6 j q
    · exact fv7 j q
    · exact fv8 j q
    · exact fv9 j q
    · exact fv10 j q
    · exact fv11 j q
    · exact fv12 j q
    · exact fv13 j q
    · exact fv14 j q
    · exact fv15 j q
    · exact fv16 j q
    · exact fv17 j q
    · exact fv18 j q
    · exact fv19 j q
    · exact fv20 j q
    · exact fv21 j q
    · exact fv22 j q
    · exact fv23 j q
    · exact fv24 j q
    · exact fv25 j q
    · exact fv26 j q
    · exact fv27 j q
    · exact fv28 j q
    · exact fv29 j q
    · exact fv30 j q
    · exact fv31 j q
    · exact fv32 j q
    · exact fv33 j q
    · exact fv34 j q
    · exact fv35 j q
    · exact fv36 j q
    · exact fv37 j q
    · exact fv38 j q
    · exact fv39 j q
    · exact fv40 j q
    · exact fv41 j q
    · exact fv42 j q
    · exact fv43 j q
    · exact fv44 j q
    · exact fv45 j q
    · exact fv46 j q
    · exact fv47 j q
    · exact fv48 j q
    · exact fv49 j q
    · exact fv50 j q
    · exact fv51 j q
    · exact fv52 j q
    · exact fv53 j q
    · exact fv54 j q
    · exact fv55 j q
    · exact fv56 j q
    · exact fv57 j q
    · exact fv58 j q
    · exact fv59 j q
    · exact fv60 j q
    · exact fv61 j q
    · exact fv62 j q
    · exact fv63 j q
    · exact fv64 j q
    · exact fv65 j q
    · exact fv66 j q
    · exact fv67 j q
    · exact fv68 j q
    · exact fv69 j q
    · exact fv70 j q
    · exact fv71 j q
  have he : n=30+24*box.val+j.val+1728*q := by dsimp [box,j,q,r]; omega
  exact he ▸ go box
end OMA.A392684

namespace OMA.A392684

/-- Divisibility of the complete product avoids dividing or recomputing
cofactors while checking a finite six-summand witness. -/
theorem six_at {t d N : ℕ} (a : Fin 6 → ℕ) (ht : 0<t)
    (hA : d*(a 0+a 1+a 2+a 3+a 4+a 5)=30240)
    (hs : t*(a 0+a 1+a 2+a 3+a 4+a 5)+(a 1+2*a 2+3*a 3+4*a 4+5*a 5)=N)
    (hm : ∀ i, 0<a i ∧ 30*a i∣d ∧ a i*(t+i.val)∣t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5))
    (h2 : ∃ i, ¬2*(a i*(t+i.val))∣t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5))
    (h3 : ∃ i, ¬3*(a i*(t+i.val))∣t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5))
    (h5 : ∃ i, ¬5*(a i*(t+i.val))∣t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5)) (q : ℕ) :
    ∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=N+30240*q ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j) := by
  let z := fun i : Fin 6 => t+i.val
  let C := fun i : Fin 6 => ∏ j∈Finset.univ.erase i,z j
  let P := t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5)
  have hp : (∏ j,z j)=P := by simp [z,P,Fin.prod_univ_succ,Nat.mul_assoc]
  have eqc (i : Fin 6) : z i*C i=P := (Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i)).trans hp
  have dvd (i : Fin 6) (s : ℕ) : s∣C i ↔ z i*s∣P := by
    rw [←eqc i]
    exact ⟨Nat.mul_dvd_mul_left _,Nat.dvd_of_mul_dvd_mul_left (by dsimp [z]; omega)⟩
  have okp (p : ℕ) (pp : p.Prime) (hp6 : p<6) :
      ∃ i, p*a i∣d ∧ ¬p*a i∣C i := by
    have primeRange : p=2 ∨ p=3 ∨ p=5 :=
      (show ∀ j : Fin 6, j.val.Prime → j.val=2 ∨ j.val=3 ∨ j.val=5 by decide) ⟨p,hp6⟩ pp
    have l : ∃ i, ¬p*(a i*z i)∣P := by rcases primeRange with rfl|rfl|rfl <;> assumption
    obtain ⟨i,hn⟩ := l
    refine ⟨i,(Nat.mul_dvd_mul_right ?_ (a i)).trans (hm i).2.1,fun hc => hn ?_⟩
    · rcases primeRange with rfl|rfl|rfl <;> decide
    · simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using (dvd i _).mp hc
  have rep := cofactor_progression (k:=6) (t:=t) (d:=d) (by decide) ht a
    (fun i => ⟨(hm i).1,(dvd_mul_left (a i) 30).trans (hm i).2.1,(dvd i _).mpr
      (by simpa only [z,Nat.mul_comm] using (hm i).2.2)⟩)
    okp q
  have et : (∑ i,a i*(t+i.val))=N := by
    rw [←hs]; simp [Fin.sum_univ_succ]; ring
  have ed : d*(∑ i,a i)=30240 := by simpa [Fin.sum_univ_succ,Nat.add_assoc] using hA
  simpa only [et,ed] using rep

/-- A 10-bit index selects six 5-bit multipliers. Each verified starting sum
certifies all of its translates by 30,240. -/
theorem six_packet (len N dict word : ℕ) (h : 
    let valid := fun (j : ℕ) =>
      let f := dict >>> (30*((word >>> (10*j))%1024))
      let a := fun i : Fin 6 => (f >>> (5*i.val))%32
      let A := a 0+a 1+a 2+a 3+a 4+a 5
      let b := a 1+2*a 2+3*a 3+4*a 4+5*a 5
      let t := (N+j-b)/A
      let d := 30240/A
      let x := fun i : Fin 6 => a i*(t+i.val)
      let P := t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5)
      decide (0<t ∧ d*A=30240 ∧ t*A+b=N+j ∧
      (∀ i,0<a i ∧ 30*a i∣d ∧ x i∣P) ∧
      (∃ i,¬2*x i∣P) ∧ (∃ i,¬3*x i∣P) ∧ (∃ i,¬5*x i∣P))
    (List.range len).all valid=true) (i : Fin len) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(N+i.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let j := i.val
  let f := dict >>> (30*((word >>> (10*j))%1024))
  let a := fun i : Fin 6 => (f >>> (5*i.val))%32
  let A := a 0+a 1+a 2+a 3+a 4+a 5
  let b := a 1+2*a 2+3*a 3+4*a 4+5*a 5
  let t := (N+j-b)/A
  let d := 30240/A
  let x := fun i : Fin 6 => a i*(t+i.val)
  let P := t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5)
  have hh : 0<t ∧ d*A=30240 ∧ t*A+b=N+j ∧
      (∀ i,0<a i ∧ 30*a i∣d ∧ x i∣P) ∧
      (∃ i,¬2*x i∣P) ∧ (∃ i,¬3*x i∣P) ∧ (∃ i,¬5*x i∣P) := of_decide_eq_true (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
  obtain ⟨ht,hd,hs,hm,h2,h3,h5⟩ := hh
  exact six_at a ht hd hs hm h2 h3 h5 q

/-- The packed dictionary contains the six multipliers for each of the 655 affine families. -/
private theorem six_dictionary : ∃ d : ℕ, d=0x384106210cc6c042260b0118c78404821e101160c1405021e081261031070640441c20c1104d831021c09820870640821084830c821205890848922421604890858421821219840858248d8620443608c408c2160d22085863082262442090866044160d2108d82484426092160c4430486130611058918423624411b0c41048660c413308310523130210b02c084890b0214902c085842182160524086411902114882084722042108481130220902c088810b06110c88098411a0c110468210211a06109848084860a0c208c2810cc10a06420428310210a0210910608c2241841185060902141822110c608c6421901084860a0231190108c464046111821220260a0620990118826184244106118904184814102320cc440c21211030886410c2440c21220834044320c23410431082c08c43220232048808c244102310d0408c2260823084816084311102084c340841218c20988230901108c20844c1886122062084826046409101088c3404c1205011984140503088c1110c42042820c810a0c1204c8084813048618443410612188318502304610a066104c6208416048110424130211102c084820b0211988608503118213050408504190210b0440842360c213188308482604211842409021090830846410c610904308c8120483090213042408441090230848208c2120c2208c8108861204220848218461204410888308462204211082cc05814310108598187026044108f0c0870c08c21c20c208421605240848960441618c133024204c60b04110892085221b0213184c0858160421188241a06211048184c20a02110d060846241821190c608c6241101084c40858111022410630844c10c42220434042610c86208434088210d03204430884c08c610b0232204308c610990218844408210b082320230898120422084c440446110c10988330503104c108c8820461220810908818486190611a0441842260c410a0860844460421220c1084c82042108c2409023090432042408c21204c1108641042420c2119081084210904308481188230904110464084231102118482084cc6204220c5840438120c10870c18461208cc10c8161821608c609982304219106161844185810b021618840852260c2108c413202310c88088641a022185060a02409903088260846441061209031048818d060882308c64408216048241823088613090108c8630483190c118904184c62046112066084c809021120c3084c810c210848119023204241848109023204621902408422090611048118423208211848423041605236108408d861102308c920844108cc8188c10a0461842810c2141862110c44042420c6811023184c43050119081085822050111861320231044123021418240848820c2110d8208421090641842418824090610844408c4120c2110981c042862181c3021184d8218210888660c8260cc1084921848c218210b1240846318468104c30a02620428308610a04108d0608c244102120d04404860850230c214188108421204830882408c211106108864084c343181c04c81058463021111861844220c48184840a023308280a04130c230b0234044608c4830423408c108c281186120cc4184c80886108d81184832202122064084231104220424184422086120c8108421090620e02c18441c304108c8233186090623182c088432198108983484cc1106108424320211b02308866404230b06122081184212106109081184432084110b0c08461c30211842431901088c30a02420d0118c634108108c262186130cc408421204260899808b0231861c046c08443204cc085831242c205213044c30484604c1098cc105861904149181084c30844820c430a061204c6084c430c2810c8308c8810c882042312083184630b021198c408422110620886410826090214050c6042266041c0582104612092908886498c4610211842422021118680a04608c61218c10884c1850209861318441046160841160c6184842306148d241058920421098430a0c2185014302c404426602110483330222186c08c243182320d0219086184612048108483104c43070109081618224b06110d2c084680844609064404c810461184441846643181c082c1046166021190620a021604636042408863604210e02c10821610292102c30521230213048608d01210231842c1848818c410884410c2409023108831042220ccc184631a02420c28304c4184282106118c8110478111010c8640842321826184860990308c634186108861104c81848810cc620423404233090618821090640870630c41c0583085291102320c8c20461210210b10c40441660416318408466088280984140d0321021460c1104861b041118cc084c208503184834084160b0118486130430b0221982430428204c10844418c23090621046418422618c1304c408c28308230848310ccc1b1011048660d83310411846421901184c218c240882320c2210c811846220841198410a0416082340c213086608901188241842460cc2085810b0481906110584084c3090c141062185011984160d0c30481230c10a08408c632204118583085033082110483184236070108581604661b0611a0631842220d8618422320410906332484204cc2102108462320432046811823405033044141843084231902230c8c10523604416186408828088c31a08208c410b06218484404420b06108c6c084c66082118c82084436188120ccc104cc1904140484185832108108464188381b0210886440c22090630b18c20521610210842c18c236042318c862050219061184831050863021c0d8108441184c8084661210208c2608483090221906120464084231904130c6c1842c23181084846182808cc20858448443190210908c30503110611a083104221902318481188232102118c810883860c211844440c63310816058460428631010858c08421211030846c1844120d860848408c431910118c634042220c230848318861190411898c6042160c23c058118426211810848331864190c1085831850320c414086408d033318108486198611910208c4408c2320c4160ccc40506630611318c1842318d031208308c4320d01098c41846c2108110c2408c2220c611048c30c412046310c8330c786042160d8c104466106140c4408cc6190210848218c23204431848110c62090231888108c622046118864084631102110c83084832306240c64104666102210d8c605826306108c631a02818c6340c6308d0318c611888c304666310110c830a0630910240464188262306210c8c30443610c11188c184612086808c831202820c4318864404682086130d8c40468630c140d8c304c36104118484198232106608c8430c63210c119884184c3210611988408cc321023 := ⟨_,rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row0 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(62+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0x1a83f040811ec5b08c261c4270f82f0a4340784e1bc4d2dc6b344d01243d26857074f12a86d1b82c028910e00b0583000867000030e801044cf088552281401076064131840d0780814c400f007164b30b92c0ec57584091dc803e012028552a00b2e80c0614715863418e0264cc2f88d070ee12c1f11088068a706ca21bcd236869094621244c1b0680a0351a83f1782c084941e07267c4325c15384a62e4b8294371608d07046238c8110210680d06c2d14c020f00000cb30047938c9e074092a8041b88f13c910e050058762a40537017018080d80f1ec2008cbd0b88b0f8b026c344304e044120886b2a014124a00641318583121752642c08433034500b4c900815000030e8011e43716024094460104c110c00a08407816030020140000c06004270ec0e0a4090a8040c8510282b0e0850c4c336c4201c170e4b80400f03913070470b81f574676bcfe261b8044120892d3b4143f0a0064130a0351203f1785139c331e02617d3f25c5d26c340e5400c84d0382b0709c2386420c210688406ca210c860550905cb21d4a503d08074ac1146d1291413da6034503e62d101db50e350e9c71e48137c5b2b8261c4271e82f0a4ad328891bcb40f0a105c7c1243d03d08074091dc080d8c413c200340b05830060427805926164199293d824094ce2081f0642f0a093078080300259c0000d540052c404571d073114043e012028550e00b0c40c0600501c170185a0400f038330704712c641e8b51c0a706c2d10c5225869094621244c1b068230bb1a8c7178810285b08c721f40c00815158030a8e0290372f8bf0704601064574883a4845091114c8601407428061d41038d3b07409360951b91464024470622c45c2a442230351a83f2f0811ec3308c260b8270f85d0a4344304e044120886b194142e8a006413074f11206d1b82c13c330e050058c9008b5000030e80129052160bf1944601105391373a40d214163c04021c0016439004a527c0e1d0ac11489128b4248d71f87c0c50b36c0501d66018080d85410420428470b88b110670687f06ca2044120895b4e014208d51b01345863120080d88137c2008c260b4430f85d000340a8010c84d0382b070fa4913906488068601c87d030020140700c061d43d150be2d90311404305183c91232c0b0c5510600501cbb018900411e104941e047589bf1e82f1c2580799649e090f10905ce25c43d03c57074091dc6d3202c0290f1800b0b51f008420000355c012903716024094ce0101f20cc00a0d614016030020140000c06004274049e0a4730a8040c8512dc2b3a0854883025c8701ca60e4b80409f038330709c238c8110210686006c2d1bc52054ab194b2124d53913a0a0353983f17851028941e0262bd3f5405d26c344a8890c84d7282b1f99d374766a9371c0d606c0810cea0f0004e039004eb1b00e1d009260c7128123c82432c620c43036c0501c350183f1e4541045b2b8261c4271e82f0a59b078ef1bcd20f0a134519124100ec57074091dc951b82c028910e00b3343006015384a60e85a198371616c6904612c1f20c2f1c00d078f914c400f1a9494b341c270ec570a4090a84e0c8510282b1f80b17c0c06042158f4418080d8cc350203649c0b81f28c210687f06c2d0441205469094142084c0641318493120080d82c08420180720b40c00815000034300104437088550701401064064130686306c16030020140000c060041003c0e07473114041285213c24034620585c1006801c17
  apply six_packet 1008 (62+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row1 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(1070+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0xe83f2f00f104941e0475896e1e82f1c0fe078ef3cd8f0f0a13fd5e41c3d0ec57074091dc6d1b82c028914d40b3351f00842000032e40119929160bf228460101f625373a40d214083c04021c0016439004a527c0e1d0ac11480128123c8552a1230c40c25c0501c63018e0264541048d070474bc6411088068a706ca2440d2368690946234c4c1b0680a0351a83f178510285b08c262bc5c0f85d26c340a8890c84d6482b1f8d03747628da2068601c808030020542000cb20b8d53186731409114044ac123c85532da50c4302a40501c630185a0411e1043308c471c4e50f82f1c0340784e1bc4d0f06b05ce25c43d03c57074091dc6d3202c0290f0340b0b43000842000030e8011e437160bf481da0101f20c2f379c01401657236015a99040641c270ed6d0a4090a84e0c8512dc2b3a00b3753406042568930e4b81989f0388d0709c0b81f110210686006c2d04412054ab228143f076064130a0351203f1782c39c331e0bd17c0c00887000030e401044cf038550701401064064131840d06c1610c4021c0005c390041003c0e074ac3606d128522582432c0b0c45c0600501c350183f1e4541045b2b8261c4271e82f0a4fe078891bcb40f0a11f87c1243d0ec572d8091dc080d82c028200e00b3343006015384a60e85a19837160240944612c1f0642f0a00d0780814c020f00000cb3004270ec570a4090a8040c8120282b0e00b0c40c0600515817018901980f468336e8fa12c1f7ecb55dca73f51730452258690946234c4c39068230bb1a91d1782c0845b08c720b40c00815000030a801290371608d0704601064110880688406c16030020140000c060041003c0e07473114041288f13c9103485058c31010201c170e85a0400f1043308c260b8270f82f0a4340784e044120886b194141243d0641318409120c7265480283332c0b33430060421591b3f45a19852259301950412c1f3902f1c1c007a143c1d00f1812750e8583d0ec571d00911587129a8029eb80c0ba21c406042158f4419c15e8cc4693342a0112c1fa2a8b6d4fe7d26299a7a24869094622084c268680a0351a8080d82c0842008c260b4430f815000340a8010c8370382b0704649139064883780d140f914c4001407164061d43d1513b075036c46d1b918654916f00b98151060f75f8bb1a9402f11e1ec9408cbd1c4e50f8b026c343284e1bc4d2486b05c7c1241003db607493360080d8c464020180721f43000815314030e85a0443708824094140104c064130a0630785f14c8601407274061d4270ec0e0a4090a84e0c8510282b0e00b0c43006102370173885a1980f1048d3644712c1f110210686006c2d7622a368ab90a436b97b268c2738f1679a03e02c0290f4d42617c0c0085d000032e4010c84d1602b1f8460107628c210680d06c0810c400540016439004101b00e1d07f114951281213c24034500c45c1000501c35018080d85410420434470b88b7bdf04a0ad0788004412088a105c142401003c1307409120951b91402891661450b4433a8420011b2e4011989f3d824094ce12c1f2a4f70a1415fc7d030020140700c061d427150be0a5030a8040c8512482b1f87c0c47625c0501dd101808040ec03820070470b86428c210687f06ca20441205469094142084c0641318493120080d8811ec2008cee2bc5c0f8b05852e0a880044cf08855194142e8a006413184636505f0300221c0000cee0043d4049e2d8732a8043045213c240340b0585c0606801c35
  apply six_packet 1008 (1070+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row2 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(2078+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0x1a83f2f0811ec5b08c261c4270f85d0a4345384e1bc4d2dc6b345191257b268c2a328d99e6a7d8ec7d66832d499a430318673147f2605a044cf088553b4143f0a006413184840791114c860f0332750e1d4a50ec571d009114c7129a8029eba100b5e03006287158f44185a5e8cc469334360112c1f1e97937a85534ef1bcd259600345191257b268c24c96353d313d42c0845b08c260b4430f815000340a8010c8370382b0704623876110210680d06c08030020140000c06004791506707473114041b81213c550e050058302a40501c17018080400f104201e0470b88b1e82f1c0ad07880044120890905c142e81003c13074091206d26514028331800b1f5bd00815158033f4e02903725824094460101f110f70a0845085f14c8601407274061d4274040e0a4730a84e0c8512dc2b0e0d00c4c325d0237017388b85800f1048d070470b8c8110210686006c2d04412088ab228143f076064130a0351203f1785139c331e0262bc8b5405d26c34430800444d0882b19414238a006413068d606c2d10cea0540027439004a51b00e1d0ac115171285213c24034500c45c1000501c350183f1e4541045b2b8261c4274005d0a4ad0788949cb40f0a105c7c2401003c57074092a8080d88f02820034850584310042000590e8011989f3d92d229b412c1f0642f1c09307808570ec01407164060b8270ed3b0a4090a84e0c8120282b2a00b17d3406147158630e575198cc038330709c12c1f28c21068a706ca210c52054690946234c4c39068230bb1a8c71782c0850f182170b51f009d40000355c0129037160bf481da0121520cc04a0ad14016030020140000c06004eb03c9e074092a8043d4c413c2403462058301004201c351a83f040811ec5b08c260b8270f82f0a4340784e044120886b2a0141243d06413184f1120c72642c028330e00b05830008b5000030e80129052160bf194460110520c2f1c00d0781614c400f000164390043d0ec0e1d0091dc89128b4028d71f80b0c40c0600501ca6018080d85410420070470b81f318673147f260fb04412088690941434c4c268130a0351203f1782c0845b08c262bc430f81526c340a8b80c8371602b07046238c8110210680d06c2d14c023680000cb30047938c9e074732a8041b88f13c910e050058c95c00537017018907b40f5b58d08dc81c4e50f8b026c343284e3cc4d2486b1f87c1241038d0845893360080d8c413c20034503e48b10067314590e8fb0445408824094142c44c064130a0630785f030020f00000c39004eb0ec0e4d8091140412984028d70e0850c4c336c8701c170e45a0400f038330704712c1f1e888068601c87d1bc52054ab194b2124d5268c20a0353983f17851028941e02617d3f25c5d158340e4890c84d0382b0719d3746420cc01c0845080814c860f02005ce20b96003c67074092606d4ac1224824228622085c5d04223035548080d88137c202b8260b8274005d0a4ad32880044120890905c141259103c1307563121313d42c08553034720583010015000592e4012943716024094462c44c1102f0a00d0787d030020140000c0600427150570a4730a8040c8510282b0e00b0c4760600501c17018080400f10420428470b88b318673147f06c2d044120892d3b414208a00641318493120080d88137c2008c721f40c00815384030a88004437088550701401064064130686306c5f14c8601407274061d4101b00e07473114951285213c240e00b0c45c0606823017
  apply six_packet 1008 (2078+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row3 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(3086+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0x57d260408137c5b08c261c4270f82f0a4340784e1bc4d2dc6b344d01243d38c570762b2a86d1b88f028910e00b05830060673147f0e85a044cf088552281412c7606413184d607808794ea0f00079839004eb0ec0e1d0091dc8012812028552a00b0c40c0600501c630185a264541048d0704712c1f11088068a706ca21bcd236869094621244c1b0680a0351a83f1782c0285b08c262bc430f81526c340a8890c8371602b070463747620d6f1c00d1400814c400f020494b30b87931867074092606d1b812248552287c208762a4425f8631a8080d8ec1ec2008cbd0b88b0f8b026c343284e044120886b19414124100641318515120952642c08433034500b4c900815000030e8011e43716024094460104c110c00a08407816030020140000c06004270ec0e0a4090a8040c8510282b0e0850c4c336c4201c17389260400f1056c65c470b81f28c67068601c87d04412054ab3b4143f0a006413185ec1226c614ec608333a02617c8b25c5d26c340e4800444d0382b0701423864064130688406ca210c860543305cb21d43d03cb5074ac1146d1285213c240340b2c45c06068158350e83f1e5cc736816b6526c28e1e82f378ad328ef49d700f0a105d5e2403d03cc2074091de186cc2c085534280b0b44306015000a62e4011983716024094462081f110f70a00d14008030020140000c06004271509e0a4730a8040c8122dc2b0e1230c40c25c0501c170185a0400f0383307047490641e8b51c0a706c2d10c5225869094621244c1b068230bb1a8c7178810285b08d3e2bc5c0f8b01599a0a99c5ea656488d64cd069d0b111820696b06c5f441860f1212743941cd51b00e4d809114fb1288f13c240e0620c4302a442230170e83f2f00f1043308c261c4270f82f0a4340784e3cc4d0f06b1955e41c3d0ec57074091dc6d1b82c028910e00b058c900842000030e801199a3160bf480460101f6262e3a40d2141677c4063007164b37ca477cd3b6d5154a8893e0b42494a1f87c5180c25dd3484a65cc080d9582f820071490b864110670687f06ca20441208869094142084c1b0130a035120080d8511ec201e0bd0b4433a8870018a0e40162c9f03913070fa4913906488068601c87d030020140700c061d43d150be2d90311404305183c91232c0b0c5510600501cbb018900411e1049408c471c4e50f82f1c0340784e1bc4d0f06b1f87c3743d0ec572d8091dc080d82c028200340b0b43000842000030e8010443708824094140101f064130a06314016030020140000c06004270ec9e0a4090a8040c8512dc2b3a00b488300608701ca60e4b80409f03833070fa4901f57488378a73f51730452259301950452d05269cb0a0353983f1782c028941e02617c0c0085d000030e4010c84d0382b070460106420cc03a40d06c0810c4021c0005c390041003c0e0747f2606d12812248552287c0c43036c0501c59018080d854104202b8260b8271e82f0a52e0788004412088a134414124100ec1307409120951b88f028910e00b334300604250d1b0e85a199183d824094ce12c1f1102f0a0d607a103c0020f00000d540043d0ec571d0091dc043e156029d70e00b0c40c0600515817018901980f351333649c12c1f28c21068fe06c2d10cea05469094622084c1b068230931a8080d82c0842008c720b40c00815000030a8010443708855070140106406413184631401614c860140705c061d41003cb507503360951b85225824470622c45c2a46823035
  apply six_packet 1008 (3086+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row4 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(4094+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0xe83f2f00f1045b08c261c4270f82f0a4340784e5f04d0f06b3fcd041c3d0ec572d8091dd3c4f42c0290f0e00b0588b00842000030e801044cf08855228140101f064131840d214083c04021c0016439004a527c0e1d0ac11480128123c8552a1230c40c25c0501c63018e026454105fc070474bc645748897ca7536616f9189fc690946234c4c59c680a0351a83f178510285b08c260b4430f85d000340a8010c84d0382b070d03747628c88068601c808030020140700c060b879150673147f114044ac12248552287c0c4305d00501c6301808040ec1042008c470b88b0f82f1c0340784e044120886b05c142e83d03c13074091206d26514028330340b3e43006042159bb0e85a1e45225824094ce12c1f2a42f0a0d65fc5f030020f00000d0e0043d0ec9e2d8091dc0473dd68c0d73a00b488c30604201ca60e4b80409f0388d0709c2381f110210686006c2d44129054ab228b26b8762693a0a0353983f1782c39c941e02617c0c0085d000030e4010444d0382b0701401064064131840d2141614c405100705cb31d41003cb5075153606d30452258244700b2c45c06068158355483f2f08137c5b2b8261c4274005d0a4fe4a8891bcb42494a1f87c12410268c207493360080d82c084200e0725e03062015384a60e85a2943716024094462c44c0642f0a00d078f914c020f00000cb3004270ec570a4090a8040c8510282b0e00b0c5340600515817018901980f351333649c12c1f28c210695906c2d10cea0555b4e0b2125661b13a4c98353e4e3202c0845b08c720b40c00815000030a801290371608d0704601064110880688406c16030020140000c060041003c0e07409114041288f13c24034620585c1004201c170e83f0400f104331e0470b92c1e82f1c176078ef04412088a1194142e83d06413184091213c26548028336e80b3357d060421591b3f56419852259301950412c1f20cc03a4845091114c86511812750e1d4a5555d21d0ac11489128b42494a1f87c5190b7e6719b6045cc080da087d420429490b88b318673147f260fb0441208869094142084c724130a035120080d8511ec2008c262bc5c0f85d26c340a9400c84d3502b3649c238c8064210686006c2d030020540000cb20043d4049e1d073114043048f13d120e00b058c90600501c17018900400f1049408c471c4e50f82f1c0340784e1bc4d0f06b05c7c1241003c57074091dc080d8c4028201800b1f43000815158030e85a04437088553b4140101f06413184630791114c8601407494061d4270ec570a4090a84e0c8510282b3a00b67d34061a1568a6650b819969350330709c12c1f110210686006c2d30452258ab1950452d05268c20a0353983f1782c39c941e0bd17c0c00887000032e401291a3160bf364460116a28c210680d06c1610c400540016439004101b00e1d0ac11495128c413c24034500c45c1000501c35018080d854104202b8260b8274005d0a52e0788004412088a1344149c9910ec134c809121313d48f029a6034850584310042000590e8011989f3d824094ce12c1f2a42f0a1410787d030020140700c061d4270ecbe0a4090a8040c8510282b1f80b0c4760600501cf401808040cc03820070470b81f318673147f260fb04412088690941434c4c06413184bb1211d1782c0843308cee0b45c008b0000030a80129037160bf1957d011c620cc04a0ad14016030020140000c06004eb03c9e074732a8043d4c413cd703485058c3101ac01c59
  apply six_packet 1008 (4094+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row5 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(5102+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0xe83f0400f1045b08c261c4270f82f0a4340784e1bc4d0f06b345191243d0ecc22d8091dd3c4f4ec0294c32c0b33430060421587f2605a044cf088552281412c1f06413184840780814c860f0207a5de0b92c0ec57584091dc809b812028552a00b2ea73061471586341a78264cc469336e8ee12c1f9f9797f4a7a0a861bcd259469094621244c268680a0351a83f1782c084941e0720b44325c15000a60e401294370388d07046238c8110210680d06c2d030020140000c06004791509e07473114041b88f13c910e050058302a40501c17018080400f1042008c470b88b0f82f1c0340784e044120886b2a0141243d0641318409120c7264c4028331800b1f43000815158030e85a1e43725824094460101f1102f0a0840785f14c8601407274061d4270ec0e0a4090a84e0c8510282b0e00b0c4c30604237017388b81980f1056c070470b81f924679c0fe261b8044120892d3b4143f0a0064130a0351203f1782c39c331e02617c0c0085d000032e4010c84d1602b194460116a28c210680d06c1610c400540016439004101b00e1d0ac11495128c413cd7034500c4c91000501c59019261e4541045b2b8261c4274005d0a4ad0788949cb40f0a105c7c2401003c57074092a8080d88f02820034850588b1004250c590e85a199293d824094ce12c1f0642f0a09307808030020f02000d960b92c0ecbe4d8091140461412028552a00b0c4300600501c630185a040cc038330704712c1f1e821068a706ca210c52054690946234c4c39068230bb1a8c71782c0285b08d3e0b45c008b0000030a80129037160bf480d00110b20cc04a0ad1401649d700150905c062424f03d6d074096c8fb6ce0e98c24470622c45c2a442230351a83f2f0811ec3308c260b8270f85d0a4344304e044120886b19414124a006413074f11206d1b82c13c330e05005830008b5000030e80129052160bf194460110520c2f1c00d0781614c400f000164390043d0ec0e1d0091dc89128b4028d71f80b0c50b0600501cf4018080d85410420428470b81f110670687f06ca2044120895b4e014208d51b01345863120080d82c0842008c262bc430f81526c340a8b80c8371602b07046238c8064210680d06c2d14c023680000cb30043d38c9e074732a8041b88f13c910e00b058c90600515817018902f00f1ec941e0bd94dbf6016f4a0ad32a563cd8f65df15c95f7c81038e5a97915360953202c0850f180720b51f008150000355c012903716024094460104c110c00a08414016030020140000c06004274040e0a4730a8040c8512dc2b0e0850c4c336c8701c170e45a0400f0383307047491391e888068601c87d1bc52054ab194b2124d53913a0a0353983f17851028941e0262bd3f5405d158344a8890c84d3502b1f89c2387628c210695906c0810d8805420274b20b8a5318671d009114c71281213c24034502c43010042230350e83f1e48137c5b2b8261c4271e82f0a4ad328ef1bcd20f0a105d191243d03d08074091dd313d42c085530340b0583006015000592e4011983716229690465881f20c2f3780d078f914c4001407164061d427150570a5030a84e0c8510282b1f80b17c0c06087484f40e4080d8ec03820070fa0b864318673147f06c2d0441208869094142084c0641318493120080d9561ec20180721f40c00815384034308004437088550701401064064130686306c5f14c8601407274061d4101b00e07473114951285213c240e00b0c45c0606823017
  apply six_packet 1008 (5102+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row6 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(6110+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0x1a83f0411e1ec941e0bd589bf6002f379c10798e3cd8f95ca15c95e5c43d26857074f16c46d1b82c028914d40b8651f009d3000032e40129129160bf228460107620cc03a40d2140814c4021c0016439004eb27c0e1d0ac6e480128123c8552a1230c40c25c0501c630185a264541048d070474bc6411088068a706ca21bcd236869094621244c1b0680a0351a83f178510285b08c262bc5c0f85d26c340a8890c84d3502b1f89c23876110210686006c083c0020f00000d54005c2318671d009260044ac1213c550e050058c92a40537017018902f00f1ec3308cbd1c4e50f8b026c343284e3cc4d2dc6b1955f1241038d084c915360953202c0850f034500b4c900815000030e8011e437160bf480460116e20cc03a4840781614c8601407494061d4270ec570a4090a84e0c8510282b5a14548934784425698a0e4b81989f03913070fa0b81f28c67068601c87d04412054ab3b4143f0a0064130a0351203f1785139c331e0bd17c8b25da1485760e480044cf038550701423864064130688406ca210c860543305cb21d43d03cb5074ac1146d1285213c240340b2c45c06068158350e83f1e48137c5b2b8261c4271e82f0a4fe4a8891bcb40f0a11f87c1243d0ecc22d8091dc080d82c084200340b058300601500059260011983716024094462081f0642f0a00d07808030020140000c0600427150570a4730a8040c8120282b0e00b0c40c0600501c170185a0400f038330704712c641e8b51c0a73f51730452258690946234c4c39068230bb1a91d178810285b08c721f40c00815158030a8e0290372f88d0704601064110880688406c5f14c8601407274061d4101b00e07473114951288f13c910e1450c43036d02370170e85a5800f1043308c260b8270f82f0a4340784e044120886b194142e83d06413074091206d1b88f028330e00b058c9060421591b0e96419852259301950412c1f39137a00d6791223c0ea21c0027439004a527c0e1d0ac11587129563c8d7505230c40c25c0501ca6018e0538541048d070473fc64110880696b06ca24418624869094622084c1b0680a0351a8080d8511ec2008c260b4430f85d000340a8010c84d0382b070fa49139064886bdea78975571e301407164061d43d1513b2d903941ee30518656546f00b33551060f7158bb1a9402f11e1ec9408cbd1c4e50f8b026c344a84e1bc4d2486b05c7c3756003d08074935cc080d82c08420034500b43000867000030e8010443708824094140104c064130a06314016030020140000c06004270ec9e0a4090a8040c8512dc2b5a00b5e030061ac01e4557d26041693508d3649c2381f110210686006c2d1bcd2054ab344b2124d52693a4c8f1678c73e02c0290f3a02617c0c0085d000030e4010c84d0382b070460106420cc01c00d06c0810c400f00005c390041003c0e074092606d1281224824228620c43036c0501c35018080d85410420434470b88b1e82f3792e0788004412088a15c814240100ec1307409120951b82c028914d40b3344306015384a62e51719837160240944612c1f110f70a00d140f914c025100000cb3004275549e0a4730a8040c8512482b0e07c0c40c25c0537017018080d80f350203649c0b88b28c210687f06c2d0441205469094142084c0641318493120080d8811ec2008cee2bc5c0f8b05852e0a880044cf08855194142e8a0064130686306c5f0300221c0000c39004d51b00e4d873114041285213c24034620585c1006801c17
  apply six_packet 1008 (6110+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row7 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(7118+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0x1a83f2f0811ec5b08c261c4270f85d0a4345384e3cc4d2dc6b3fcd05c476268c2074f12a86d1b82c13c910e0500588b00867000030e801044cf088553b414010a0064131840d214163c04021c0016439004a527c0e1d0ac11587129a83c8d77a1230c5ab36c0501e4001926928541048d4344769d6a1121a0696b06ca2440d23695b345e78fcd51b17d4c9c653d313d4810285b08c260b4430f85d000340a8010c84d0382b070d03747628c88068601c808030020140700c060b8791506731409114044ac12248552287c0c4302a40501c6301808040ec104201e0470b88b1e82f1c17607880044120890905c142e83d03c13074091206d2642c028331800b0b51f00842000033f4012903716024094ce0101f20cc00a0d614016030020140000c06004274049e0a4730a8040c8512dc2b3a085374c325c8701c930e4b80409f0388d0709c0b8c8110210686006c2d04412054ab228143f076064130a0351203f1785139c331e0262bc8b5405d26c34430800444d0882b194142e8a006413184d606c2d10cea21c004e0390043d1b00e1d0ac8e117128522582432c0b0c45c0600501c350183f1e4541045b2b8261c4271e82f0a4fe078891bcb40f0a11f87c124100ec57074091dc080d82c028200e00b3343006015384a60e85a198371612d2284612c1f0642f1c00d0780814c400f020494b30b8270ec570a4090a84e0c8120282b2a00b17c0c060871586341975198cc350333649c12c1f28c21068a706c2d10c5205469094621244c1b068230bb1a91d1782c0850f180720b40c008150000355c01290371608d0704601064110880688406c16030020140000c060041003c0e07409114041288f13c24034620585c1004201c170e83f0400f1045b08c260b8270f82f0a4340784e044120886b2a0141243d0641318409120c7265480283332c0b33430060421591b3f45a19852259301950412c1f20c2f1c0840791114c860f1812750e1d43d0ec571d00911489128b40294a1f80b5190b06042158f4418080d8cc468207e1490b81f318673147f260fb04412088690941434c4c268130a0351203f1782c0845b08c260b4430f815000340a8010c8370382b07046238c8110210680d06c2d030020140000c06004791509e07473114041b88f13c910e050058c95c00501c17018900400f1058d08c471c4e50f82f1c0340784e1bc4d0f06b05c7c1241003c57074091dc080d8c40282032c0b5e03006042158590e85a04454088240941412c1f064130a0630785f661660f033274395f0eb0ec0e3fc09115d912984029120e00b0c43006102370173885a1980f104330704712c1f110210686006c2d30452258ab1950452d05268c20a0353983f1782c028941e02617c0c0085d000032e4010c84d1602b1f846010766256f3a40d214083cc4063007164b30b810318673147f260954ac1224824228622085c5d06823035548080d88137c202b8260b8274005d0a4ad32880044120890905c142401003c1307463120951b88f13c91034850584310102000590e8013fc9f66424094ce2c44c2a42f0a1410787d030020140700c061d4270ecbe0a4090a8040c8510282b1f80b0c4760600501cf401808040cc10420364470b81f28c210687f06ca2044120552d3b414208a00641318493120080d82c0842008cee0b45c008b0000030a801044370885519414010a0064131846314016030020140000c060043d03c9e074732a8043045213c240340b0585c0606801c35
  apply six_packet 1008 (7118+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row8 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(8126+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0xe9260400f1045b08c261c4270f82f0a4340784e1bc4d0f06b345191243d0edb62d8091dd3c4f4ec0294c32c0b33430060421587f2605a044cf088552281412c1f06413185c0078083c1d00f0202750e0b8a50ec571d0091148012812028552a00b2e83006147158634185a264cc46933434ee12c1f1e979378a7534ef1bcd2a0c69094621244c268680a0351a83f1782c0845b08c260b4430f815000340a8010c8370382b070463747620c884580d1400814c4001407164060b879150670747f2606d1b812248552287c208762a4f75f8631a8080d8ec1ec2008cbd0b88b0f8b026c343284e044120886b05c141241003c13075151206d264c464033180721f43000815384030e85a1e43725824094460104c1102f0a0840785f14c8601407274061d4270ec0e0a4090a84e0c8510282b0e00b0c4c306042370173897d1980f1048d364470b81f110210686006c2d04412088ab228143f07606413184f1121a03e02c898334d42617c0c0085d000032e4010444d0882b19414010a0064130680d06c1610c400540016439004101b00e1d0ac114951285213c24034500c45c1000501c350183f1e4541058d6b4476c16e7bdf04a0ad0798e49d700f0a105d5e2401003c5707409360951b91402891429450b4433a8420011b2e4011989f3d824094ce12c1f2a4f70a0935fc08030020140700c060b827150be0a5030a8040c8122dc2b2a1a50c43025c0501c630185a041580383307047238641e821068a706ca210c52054690946234c4c39068230bb1a8c7178810285b08d3e2bc5c0f8b01599a0a99c5e9dc649ce64cd09e50b881a27f4d65cc5f030020f00000d0e004eb4049e8b0092a8043d4c413c2403462058301004201c351a83f040811ec3308c261c4270f82f0a4340784e1bc4d2dc6b195191243d38c57074f12a86d1b82c028910e00b0583000902000030e801291a3160bf480460121e20c2f1c00d0781614c400f007164b31d43d0ec572d8091dc893e0b40294a1f80b5180c06042158a6418080d8cc2f820071490b81f110670687f06ca20441208869094142084c1b0130a035120080d82c084201e07267c4325c15384a62e4b8294371608d07046238c8064210680d06c2d14c023680000cb30043d38c9e074732a8041b88f13c910e00b058c90600515817018902f00f1ec9408cbd1c4e50f8b026c344a84e6dc4d2486b1f87c125c57e508458935cc080d82c08420034500b48b00815000030e8010443708824094140104c064130a06307816030020140000c06004270ec0e0a4090a8040c8510282b0e0850c4c336c8701c170e45a0400f038330704712c1f1e8881c0a73f4ef30452259301950452d05268c20a0353983f17851028941e02617d3f25c5d158340e4890c84d0382b0709c2386420c210688406c0810c860542005cb20b8a503c670747f1146d1281213c550345020830101db50c630e8080d88137c202b8260b8271e82f0a4ad3288004412088a105c141243d03c1307409121313d4c413da60340b05830060427805991964199693d824094ce2c41f1102f0a0d60787d0300286c0000d540043d404571d073114043e156029120e00b0c40c0600501c17018900400f039130704712c646a9376d4fe06c2d10cea24869094622084c1b068230931a8080d8811ec2008c721f40c00815384030a8800443708855070140106406413184635091114c8601407494061d41038cb507503360951b852258244700b2c45c0606823035
  apply six_packet 1008 (8126+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row9 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(9134+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0x1a83f040811ec5b08c261c4270f82f0a4340784e1bc4d2dc6b344d01243d268572d8f12a93c7d82c0290f0e00b0583000867000030e801044cf088552281401076064131840d0780814c400f00016439004eb0ec0e1d0091dc8012812028552a00b0c40c0600501c630185a26454105330704712c1f1e888378a7534ef6f918594690946234c4c268680a0351a83f1782c0285b08c262bc430f81526c340a8890c8371602b0704623876110210680d06c0814c023680000cb3004793186707473260041b81213c550e050058763fc0537017018080d80f5b42008dc80b88b0f8b026c343284e044120886b1941412410064131851512095264c413c33034503e4c9100b550c590ea0d1e45225824094ce2c44c110f70a0d60785f030020f00000c39004eb0ec0e4d8091140412984028d70e0850c4c336c4201c170e4b80400f039130704712c1f28c88068601c87d44186054ab4e0b28c8d5268c20a0353983f1785139c941e02617c8b25c5d26c340e4800444d0382b070142e86406413184843fd1114c865103305ce21d43d03cb5076596c86d30452258244700b2c45c06068158355483f2f08137c5b2b8261c4274005d0a4ad328891bcb42490905c7c1257b03cc2074932a8080d82c0842003472058301001500059260012943716024094462c44c0642f0a00d0787d030020140000c0600427150570a4730a8040c8510282b0e00b0c4300600501c170185a0400f106374344712dfe1e9371c15906c2d10cd23695b4e1e71258b1b13a4ca4c53cc73e0810285b08c721f40c00815158030a8e0290372f88d0704601064110880688406c5f14c8601407274061d4101b00e07409114951288f13c240e0620c4302a442230170e83f2f00f104331e0470b92c1e82f1c176078ef04412088a1194142e83d06413074091206d1b82c028334d40b3351f00842000032e40119852160bf194460101f391373a40d214163c04021c0016439004a527c0e1d0ac11489128b4248d71f87c0c40c25c0501ca6018080d85410420070470b864110670687f06ca20441208869094142084c1b0130a035120080d8511ec2008c262bc5c0f85d26c340a9400c84d7282b9d99d7dd91065a2068601c87d03002054ab00cb23803d404be2d9ec11404305183c91232c0b0c5510600501cbb018900411e1049408c471c4e50f82f1c0340784e1bc4d0f06b05c7c3743d03c57074091dc080d82c028200340b0b43000842000030e80104437088553b4140101f0641318463140165716601433538065f0270ed6d0a4090a84e0c8512dc2b3a00b4893406087568a60e4b81989f038330709c2381f110210686006c2d1bc52054ab194b2124d52693a0a0353983f1782c39c941e0bd17c0c00887000030e40129158038bf070460106420cc01c00d06c1610c400f00005c390041003c0e074093606d128c424824228620c43036c0501c35018080d854104202b8260b8271e82f0a52e0788004412088a1344141243d0ec132d809121313d42c029530e00b3343006015384a60e85a19837160240944612c1f1102f0a00d078f914c020f00000cb3004270ec570a4090a8040c8510282b0e00b0c40c0600515817018080d80f468207e0fa0b81f318673147f260fb04412088690941434c4c06413184bb1211d1782c0843308c720b40c00815000030a801290371608d0704601064110880688406c16030020140000c060041003c0e07473114041288f13c9103485058c31010201c17
  apply six_packet 1008 (9134+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row10 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(10142+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0xe83f2f00f1045b08c261c4270f82f0a4340784e3cc4d0f06b5c8d041c3d0ec57074091dc6d1b82c028910e00b0588b00842000030e801044cf08855228140101f064131840d2140877c4063007164b30b92c7cd3b585156e4803e0129bc552a1fa2e80c25d4748463650e0265582f88d070ee4bc6411088068a706ca2440d2368690946234c4c1b0680a0351a83f178511ec941e0bd0b4433a8870018a0e40162c9f03913070fa4913928c88068601c87d030020140700c061d479150be4d8091140475529249122287c0c4302a40501cbb01808040ec1042008c470b88b0f82f1c0340784e044120886b2a0142e83d0641318409120c72642c028330340b0b43000842000030e8011e43716024094ce0101f20c2f0a0d614016030020140000c06004270ec9e0a4090a8040c8512dc2b3a00b374c30604201c930e4b80409f03913070fa0b81f574676be4d261b8044120892d3b4143f0a0064130a0351203f1782c39c331e02617c0c0085d000030e4010c84d0382b070460106420cc03a40d06c1610c4021c0005c390041003c0e074ac3606d128c43c8d732d230c4c936c0501c59019261e4541045b2b8261c4271e82f0a59b078891bcb40f0a11f87c124100ec57074091dc080d88f028200e00b334300604250d1b0e85a199293d824094ce12c1f0642f0a093078083c0020f00000d540052c0ec571d0091dc043e012028550e00b0c40c0600515817018901980f350333649c12c1f28c21068a706c2d10c5205469094621244c1b068230bb1a91d1782c0845b08c720b40c00815000030a80129037160bf070460106420c883a4841401614c860140705c061d41003d3b07409360951b91464024470622c45c2a442230351a83f2f0811ec3308c260b8270f85d0a4344304e044120886b19414124a00641318563120c7265489d43332e0c59c307ecb55ddbb3f45a9f052259301950452d0520c2f1c0840791114c860f1812750e1d43d0ec571d00911489128b40294a1f80b5190b06042158f4418080d8cc46820429490b81f318673147f260fb0441208a6b64c142097b2681345893120080d82c0842008c260b4430f815000340a8010c8370382b07046238c8064210680d06c2d030020140000c060043d1509e07473114041b88f13c910e00b058c90600501c17018900400f104941e04758a551e82f1c0ad079963cd8f0f10905ce25c41003c57074091dc6d4f5140294c1800b1f5bd008151580355ce02903766424094460101f110f70a0845085f14c8601407274061d4274040e0a4730a84e0c8512dc2b0e1450c43025d02370173885a5800f1043307047238c8110210686006c2d30452258ab1950452d05391cb0a0353983f17851028941e0262bd3f5405d158344a8890c84d3502b1f89c2387628c21068d606c0810cea0540027439004a51b00e1d07f115871281213c24034500c45c1000501c350183f1e4541045b2b8261c4274005d0a4ad0798e49cd20f0a105d5e2401003c57074092a8951b88f02891034850584310042000590e8011989f3d96c8e63a12c1f8f82f1c1ea07a3d571e301407164061d4270ed3b0a4090a84e0c8510282b1f80b17c7606042158f40e4080d8cc038200709c0b81f28c210687f06ca20441205469094142084c0641318493120080d82c08420180ee0b48b009d40000343001044370885519414010a0064131846314016030020140000c060043d03c9e074732a8043045213c240340b0585c0606801c35
  apply six_packet 1008 (10142+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row11 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(11150+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0xe83f0400f104941e0475896e1e82f1c0fe078ef5f2050f0a13fe0a41c3d0ecc22d8091dd3c4f5ff0294c80c0b335bd060421591b7d164199293da1c229b412c1f20cc03a4845080814c86510202750e0b8a5555d21d0ac11480128123c8552a1fa2e8309d1479dc636505a2667b9f5fc434ee4bdfe1e979378a7534ef1bcd259469094621244c59c680a0351a83f178511ec5b08c262bc5c0f85d26c340a8890c84d3502b1f89c23876110210686006c08030020540000cb2004d5318671d073114044ac1213c550e050058302a40501c170185a0400f1043308c471c4e50f82f1c0340784e1bc4d0f06b05ce21241003c57074091dc6d4f4c40294c1800b1f43000815158030e85a1e437890bf690460101f6242f378840791114c8601407494061d4270ec570a4090a84e0c8510282b3a00b37534060425689389cb8199693508d0709c0b81f110210686006c2d04412088ab228143f076064130a0351203f1782c39c331e0bd17c0c00887000032e401044cf0885519414010a0064130680d06c1610c400540016439004101b00e1d0ac114951285213c24034500c45c1000501c350183f1e4541045b2b8261c4274005d0a59b078896dcb40f0a11f87c51a0b0ec57458092a8080d88f02820034850584310042000590e8011989f3d824094ce12c1f0642f0a09307808030020140700c060b8270ecbe0a4090a8040c8120282b2a00b0c4300600501c630185a040cc038330704712c1f1e8b51c0a73f51730452258690946234c4c39068230bb1a91d1782c0285b08d3e0b45c008b0000030a80129037160bf480d00110b20cc04a0ad14016030020140000c06004eb03c9e074732a8043d4c413cd70348505830101ac01c5957d260408137c3308c260b8270f82f0a4340784e044120886b194141243d06413075631206d1b88f028330e00b05830060b55ddbb0e85a7b452259301950412d053902f1c0d607922794ea0f000798390043d0ec0e1d0091de3b12956028d75040b0c40c0600501ca6018e0538541048d0704712c1f11088068fe06ca24418624869094622084c1b0680a0351a8080d82c0842008c262bc430f81526c340a8b80c8371602b070467dd910656f3780d140f914c40511a9494b341c3d38e02075ad6c46d1b918654916f00b33551060f7158bb1a9402f11e1ec9408cbd1c4e50f8b026c343284e3cc4d2486b1f87c1241038d0845893360080d82c08420034500b48b00815000030e8010443708824094140104c064130a06307816030020140000c06004270ec0e0a4090a8040c8510282b0e0850c4c336d0201c173885a0400f1056c4344712c1f1ea22068601c87d1bcd2054ab344b2124d5268c24c963678c7615dd02a643a02617d3f25c5d158340e4890c84d0382b0709c2386420c210688406c0810c860542005cb20b8a503c67074091146d1281213c24034502083010042230350e8080d9cc73420434ee0b88b1e82f378ad3288004412088a105c142403d03c1307409121c26cc2c085534d40b0b44306015000a62e4011983716024094462c41f110f70a00d1407d030020140000c06004271509e0a4730a8040c8512482b0e07c0c40c25c0501c17018080400f03820070470b864318673147f06c2d0441208869094142084c0641318493120080d8811ec2008cee2bc5c0f8b05852e0a880044cf08855194142e8a0064130686306c5f44148368332743941c3d1b00e2d873115171285213c240e00b0c45c0606823017
  apply six_packet 1008 (11150+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row12 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(12158+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0x1a83f2f0811ec5b08c261c4270f85d0a4348184e1bc4d2dc6b344d012476269b6074f12a86d1b82c13c910e0500583000867000030e801044cf088553b414010a0064131840d0781614c400f00016439004eb0ec0e1d0091dcc712a3c028d77a00b0c4300600501cf40185a5e8541048d4344712c1f111790696b06ca21bcd23695b34519124d51b0c24c96353d313d42c0285b08c262bc430f81526c340a8890c8371602b0704623876110210680d06c0814c020f00000cb3004793186707409260041b81213c550e050058762a40537017018080d80f1ec201e0bd0b88b6016f4a0ad3288004412089f1194142e8100641318515120952642c08433180720b51f00815000033f4012903716024094460104c110c00a08414016030020140000c06004274040e0a4730a8040c8512dc2b0e0850c4c336c8701c170e4b80400f03913070470b93928c67068601c87d04412054ab3b4143f0a0064130a0351203f1785139c331e0262bc8b5405d26c34430800444d0882b19414238a0064130695906ca210d4805433274b24bc3d554b51d0ac115171285213c240340b2c45c06068158350e83f1e48137c5b2b8261c4271e82f0a4ad328891bcb40f0a105c7c1243d03cc2074091dc080d82c084200340b05830060150005926001198371612d228462081f0642f4580d0780814c4001407164060b827150570a5030a84e0c8120282b2a00b17c0c06087484630e5752655803833070fa12c646a8b55dca706c2d10c5225869094621244c1b068230bb1a8c7179561ee11180721f40c008153840355ce0290372f88d0704601064110880688406c5f14c8601407274061d4101b00e07409114951288f13c240e0620c4302a442230170e83f2f00f1045b08c260b8270f82f0a4340784e044120886b2a0142e83d06413184091213c2642c028330e00b058c900842000030e80119852160bf194460101f391373a40d214163c04021c0016439004a527c0e1d0ac11489128b4248d71f87c0c40c25c0501ca6018080d85410420070470b864318673147f260fb04412088690941434c4c724130a0351203f178511ec5b08c260b4430f85d000340a8010c84d0382b070fa4913928c88068601c87d030020140700c061d479150be4d90311404756333c91232da50c5ab8d00501e44018900422f105c308c471c4e50f82f1c0340784e1bc4d0f06b05c7c3743d03c57074091dc080d914028200340b3e430060421587f0e85a044cf088240941412c1f064130a0635fc5f030020f00000cee004eb0ec9e3fc091dc0473dd6654d73a00b488300608701ca60e4b80409f038330709c2381f110210686006c2d1bc52054ab194b2124d52693a0a0353983f1782c028941e02617c0c0085d000030e4010c84d0382b070460106420cc01c00d2140814c400f00705cb30b81003c67074092606d4ac1224824228622085c5d04223035548080d88137c202b8260b8274005d0a52e6e4800441208a00344141241038c1307463120951b82c084910e0725e03062015384a60e85a2943716024094462c44c1102f0a00d078f914c020f00000cb3004270ec570a4090a8040c8510282b0e00b0c4760600515817018080d80f350203649c0b81f28c210687f06c2d044120552d3b414208a00641318493120080d82c0842008c720b40c00815000030a80104437088550701401064064130686306c16030020140000c060041003c0e07473114041285213c24034620585c1006801c17
  apply six_packet 1008 (12158+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row13 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(13166+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0xe9c75800f1045b08c261c4270f82f0a4340784e3cc4d0f06b3fcd041c3d0ec57074091dc6d1b88f028910e00b0588b060421587f0e8fb044cf088552281412c1f06413184d6790083c0ea21c0027439004a527c0e1d0ac11480128123c8552a1230c40c25c0501c63018e0264541048d070474bc6411088068a706ca2440d2368690946234c4c1b0680a0351a83f178510285b08c260b4430f85d000340a8010c84d0382b070d037476574881c09378808570ec01407164060b8791506731409261ee4ac12248552287c208762a4425f8631a8080d8ec1ec2008cbd0b88b0f8b026c344304e044120886b05c142e8a003c13075831206d2642c08433034500b430008b5000030e8011e43716024094ce0104c20c2f0a0d614016030020140000c06004270ec9e0a4090a8040c8512dc2b5a00b374c30604201c9357d26041693508d3649c0b81f110210686006c2d04412054ab228143f07606413184f1121a03e02c608333a02617c0c0085d000030e4010444d0382b0701401064064131840d06c1610c4021c0005c390041003c0e074ac3606d128522582432c0b0c45c0600501c350183f1e4541058d944476c16e1e82f378fe078ef9725b0f0a15ca5d240100ec57074091dc951b82c028914280b3344306015384a62e56419837160240944612c1f110f70a00d1400814c025100000cb3004275549e0a4730a8040c8122dc2b0e1230c40c25c0537017018902640f350333649c2396a28c21068a706c2d10c5205469094621244c1b068230bb1a91d178811ec5b08d3e2bc5c0f8b083d9a0a99c87ddc6488d64cd069d6a11182068d606c5f030020f00000c39004d51b00e4d809114041288f13c24034620585c1004201c170e83f0400f1043308c261c4270f82f0a4340784e1bc4d0f06b195191243d0ee022d8091dcc74f5ff0294c32c0b33430060421591b65c5a19a073d9c54821d12c1f20c2f1c0840791114c860f2317a5de1d43d0ec572d8091dc896dcb40294a1f80b5190b06042158f4418080d8cc46820429490b81f318673147f260fb0441208869094142084c268130a035120080d82c084201e0720b44325c15000a60e401294370388d07046238c8064210680d06c2d030020140000c060043d1509e07473114041b88f13c910e00b058c90600501c17018900400f1049408c471c4e50f82f1c0340784e1bc4d0f06b1f87c1243d0ec572d8091dc080d8c4028201800b1f43000815158030e85a0443708824094140101f064130a0630785f14c8601407274061d4270ec0e0a4090a84e0c8510282b0e00b0c43006102370173885a1980f104330704712c1f1e8b51c0a73f4ef30452259301950452d05268c20a0353983f1782c028941e02617c0c0085d000032e4010c84d1602b1f8460107628c210680d06c0810c400540016439004101b00e1d07f114951281213c55034500c4c91000501c59018080d854104202b8260b8274005d0a4ad0788004412088a105c142401003c1307409120951b88f0289103485058c31004250c590e85a199183d824094ce12c1f2a42f0a1410787d030020f12100e253803d0ecbe2d80911404615dd029123a00b0c5ab0600501cf401890040cc039130704712c1f28c210695906ca210d8805469094622084c5d068230931a8080d82c0842008d3e0b45c008b0000030a80104437088552a014010a006413184631401649d480143305c062403d03cb5075036c91730452258244700b2c45c0606823035
  apply six_packet 1008 (13166+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem six_row14 (j : Fin 1008) (u : Fin 2) (q : ℕ) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(14174+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let word : ℕ := 0xe83f0400f1045b08c261c4270f82f0a4340784e1bc4d0f06b345191243d0ecc22d8091dd3c4f4ec0294c32c0b33430060421587f2605a044cf088552281412c1f06413184840780814c860f0202750e0b8a50ec571d0091148012812028552a00b2e83006147158634185a264cc46933434ee12c1f1ea89378a7534ef6f9c3594690946234c4c268680a0351a83f1782c0845b08c260b4430f815000340a8010c8370382b0704623876110210680d06c08030020140000c06004791506707473114041b81213c550e050058303fc0501c17018080400f1042008c470b88b0f82f1c0340784e044120886b05c141241003c13074091206d264c40283332c0b4bc3006042158590e85a1e45225824094ce12c1f1102f0a16b0785f84e230f1212743941c3d0ec0e2d809115d912984029120e00b0c4c30604237017388b81980f1048d0704712c1f110210686006c2d76129368ab229b46b876268c20a0353983f1782c39c941e02617c0c0085d000032e4010444d0882b2a014010a0064131840d214163cc4063007164b34bc1038cb55dd15360953045225824470622c45c39068230355483f2f08137c5b2b8261c4274005d0a4ad3288949cb42490905c7c2401003d08074932a8080d88f13c20034850584310067000590e80162c9f66424094ce2c44c0642f0a1410787d030020140700c061d4270ecbe0a4090a8040c8510282b5a00b0c4300600501cf40185a040cc105333644712c1f1e8210695906ca210cd2055c44e0b2661669224b5398353cc73202c0285b08d3e0b45c008b0000030a80129037160bf480d00110b20cc04a0ad14016030020140000c06004eb03c9e074092a8043d4c413c2403462058301004201c351a83f0411e1ec331e0bd0b92c6002f379760798e04412088a1194142e83d06413074f11206d1b82c028334d40b59d1f008b5000032e40129052160bf194460110520cc03a40d2141614c4021c0016439004eb27c0e1d0ac4a889128b4248d71f87c0c40c25c0501ca6018080d85410420070470b864110670687f06ca20441208869094142084c1b0130a035120080d8511ec2008c262bc5c0f85d26c340a9400c84d3502b3649c238c8064210686006c2d3c0023680000d540043d5549e1d0732a8043048f13dd70e00b058c90600515817018902f00f1ec9408cbd1c4e50f8b026c343284e3cc4d2486b1f87c1241038d0845893360080d82c08420034500b48b00815000030e80104437088553b414010a006413184630781614c8601407494061d4270ec570a4090a84e0c8510282b5a14548934784875698a0e4b81989f03833070fa12c1f28c88068601c87d1bc52054ab194b2124d5268c20a0353983f1785139c941e0bd17e1225da1485d10e6218a158039130709c2386420c210688406ca210c860550905cb21d4a503d08074091146d1291413c24034502083010042230350e8080d88137c202b8260b8271e82f0a52e5348004412088a1344141243d0ec132d809121313d42c085530340b0583006015000592e4011983716024094462c41f1102f0a00d0787d030020140000c0600427150570a4730a8040c8510282b0e00b0c40c0600501c17018080400f03820070470b864318673147f260fb04412088690941434c4c06413184bb1211d178811ec3308c721f40c00815384030a8e0290372f88d0704601064110880688406c5f14c8601407274061d4101b00e07473114951288f13c910e1450c4c336d0237017
  apply six_packet 1008 (14174+15120*u.val) (Classical.choose six_dictionary) word _ j q
  fin_cases u <;> rw [Classical.choose_spec six_dictionary] <;> dsimp only [word] <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
/-- Every integer at least 62 is a sum of six positive numbers whose lcm is a product of six consecutive positive integers. -/
theorem representation_six {n : ℕ} (hn : 62≤n) :
    (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=n ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
  let r := (n-62)%30240
  let q := (n-62)/30240
  let u : Fin 2 := ⟨r/15120,by dsimp [r]; omega⟩
  let box : Fin 15 := ⟨r%15120/1008,by omega⟩
  let j : Fin 1008 := ⟨r%1008,Nat.mod_lt _ (by decide)⟩
  have go (b : Fin 15) : (∃ y : Fin 6 → ℕ, (∀ i,0<y i) ∧ ∑ i,y i=(62+1008*b.val+15120*u.val+j.val+30240*q) ∧
      ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y=∏ j ∈ Finset.range 6,(s+j)) := by
    fin_cases b
    · exact six_row0 j u q
    · exact six_row1 j u q
    · exact six_row2 j u q
    · exact six_row3 j u q
    · exact six_row4 j u q
    · exact six_row5 j u q
    · exact six_row6 j u q
    · exact six_row7 j u q
    · exact six_row8 j u q
    · exact six_row9 j u q
    · exact six_row10 j u q
    · exact six_row11 j u q
    · exact six_row12 j u q
    · exact six_row13 j u q
    · exact six_row14 j u q
  have he : n=62+1008*box.val+15120*u.val+j.val+30240*q := by dsimp [box,u,j,q,r]; omega
  exact he ▸ go box
end OMA.A392684

namespace OMA.R_oeis_a392684_R1

/-- The first admissible total, above the verified finite range of summand counts. -/
def H1 : Prop := ∀ k : ℕ, 65 ≤ k →
  ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = 2^k-2 ∧
    ∃ t : ℕ, 0 < t ∧ Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t+j)

/-- An interior total requires a fresh witness only if every arithmetic progression
generated by a smaller admissible witness misses it. -/
def H2 : Prop := ∀ k : ℕ, 7 ≤ k → ∀ n : ℕ, 2^k-2 < n →
  (¬ ∃ (t q : ℕ) (x : Fin k → ℕ), 0<t ∧ 0<q ∧ (∀ i, 0<x i) ∧
    2^k-2 ≤ ∑ i, x i ∧ (∑ i, x i) < n ∧
    Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t+j) ∧
    (let P := ∏ j ∈ Finset.range k, (t+j)
     n = (∑ i, x i) + (∑ i, x i * (k.factorial*P*(P/(t+i.val))))*q)) →
  ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
    ∃ t : ℕ, 0 < t ∧ Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t+j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392684.main := by
  intro h₁ h₂ k hk n hn
  by_cases h3 : k=3
  · subst k
    exact A392684.representation_three (by simpa using hn)
  by_cases h4 : k=4
  · subst k
    exact A392684.representation_four (by simpa using hn)
  by_cases h5 : k=5
  · subst k
    exact A392684.representation_five (by simpa using hn)
  by_cases h6 : k=6
  · subst k
    exact A392684.representation_six (by simpa using hn)
  by_cases hboundary : n=2^k-2
  · subst n
    by_cases hsmall : k≤64
    · exact A392684.boundary_to_64 (by omega) hsmall
    · exact h₁ k (by omega)
  classical
  by_contra miss
  apply miss (h₂ k (by omega) n (by omega) ?_)
  rintro ⟨t, q, x, ht, _, hx, _, _, hl, eq⟩
  apply miss
  rw [eq]
  exact A392684.lift_representation hx rfl ht hl q

/-- Every full solution implies both residual statements. -/
theorem necessary (h : type_of% @OMA.S_oeis_a392684.main) : H1 ∧ H2 := by
  exact ⟨fun k hk => h k (by omega) _ le_rfl,
    fun k hk n hn _ => h k (by omega) n hn.le⟩

end OMA.R_oeis_a392684_R1
