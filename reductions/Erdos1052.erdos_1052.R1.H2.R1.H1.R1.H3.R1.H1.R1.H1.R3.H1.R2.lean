import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3

/-!
The valuation contributed to an odd prime r by a component 1+p^a is exactly
v_r(a) + v_r(p^(r-1)-1) whenever r divides that component. Summing this
identity over the actual suppliers gives v_r(n) exactly. For a repeated r,
there are either two distinct suppliers or a single supplier for which the
exponent is divisible by r or the base satisfies a Wieferich congruence.
The three bounds below count these arithmetic obstructions separately.
Pixelstorm44 also gives the Fermat valuation for restricted suppliers in
reduction PR 43138. The argument here includes the binary component and
uses the identity to bound the full repeated support.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R2
open Finset

-- A prime receiving contributions from two distinct components.
def H1 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    (S.filter (fun r => 2 ≤ (n.primeFactors.filter (fun p => r ∣ 1+p^n.factorization p)).card)).card ≤ B

-- A prime dividing a contributing exponent.
def H2 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    (S.filter (fun r => ∃ p ∈ n.primeFactors.filter (fun p => r ∣ 1+p^n.factorization p),
      r ∣ n.factorization p)).card ≤ B

-- A prime with a contributing base satisfying the Wieferich congruence.
def H3 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    (S.filter (fun r => ∃ p ∈ n.primeFactors.filter (fun p => r ∣ 1+p^n.factorization p),
      ¬r ∣ n.factorization p ∧ r^2 ∣ p^(r-1)-1)).card ≤ B



theorem shift_valuation {r p a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hp : 1 < p)
    (ha : a ≠ 0) (hd : r ∣ 1+p^a) :
    (1+p^a).factorization r = a.factorization r + (p^(r-1)-1).factorization r := by
  let : Fact r.Prime := ⟨hr⟩
  have oddr := hr.odd_of_ne_two hr2
  have rpos := hr.two_le
  let t := (r-1)/2
  have ht : 2*t = r-1 := by dsimp [t]; have := Nat.odd_iff.mp oddr; omega
  have ht0 : 0 < t := by omega
  have htr : t < r := by dsimp [t]; omega
  have htval : t.factorization r=0 := Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt ht0 htr)
  let u := p^a
  have hu : 1 < u := one_lt_pow₀ hp ha
  have hrU : ¬r ∣ u := fun h => hr.not_dvd_one ((Nat.dvd_add_iff_left h).mpr hd)
  have hrP : ¬r ∣ p := fun h => hrU (dvd_pow h ha)
  have hU2 : 1 < u^2 := one_lt_pow₀ hu (by decide)
  have hr1 : 0 < r-1 := by omega
  have hV : 1 < p^(r-1) := one_lt_pow₀ hp hr1.ne'
  have hVd : r ∣ p^(r-1)-1 := by
    have hcast : (p : ZMod r) ≠ 0 := mt (ZMod.natCast_eq_zero_iff p r).mp hrP
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [Nat.cast_sub hV.le,ZMod.pow_card_sub_one_eq_one hcast]
    ring
  have huplus : r ∣ u+1 := by simpa [u,Nat.add_comm] using hd
  have hminus : ¬r ∣ u-1 := by
    intro hh
    have h2 : r ∣ 2 := by
      have ht' : (u-1)+2=u+1 := by omega
      exact (Nat.dvd_add_iff_right hh).mpr (ht' ▸ huplus)
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
  have split : u^2-1 = (u-1)*(u+1) := by
    have e : u = u-1+1 := by omega
    calc u^2-1 = (u-1+1)^2-1 := by rw [← e]
         _ = (u-1)*(u+1) := by nth_rw 3 [e]; ring_nf; omega
  have hUd : r ∣ u^2-1 := split ▸ huplus.mul_left _
  have hfac : (u^2-1).factorization r=(u+1).factorization r := by
    rw [split,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hminus,zero_add]
  have liftA := padicValNat.pow_sub_pow oddr (y := 1) hU2 hUd (fun h => hrU (hr.dvd_of_dvd_pow h)) ht0.ne'
  have liftB := padicValNat.pow_sub_pow oddr (y := 1) hV hVd (fun h => hrP (hr.dvd_of_dvd_pow h)) ha
  simp only [one_pow] at liftA liftB
  simp only [← Nat.factorization_def _ hr] at liftA liftB
  have same : (u^2)^t=(p^(r-1))^a := by
    dsimp [u]
    rw [← pow_mul,ht, ← pow_mul,← pow_mul,Nat.mul_comm a]
  rw [same,htval,hfac,add_zero] at liftA
  rw [liftB] at liftA
  simpa only [u,Nat.add_comm] using liftA.symm

theorem source_balance {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime) (hr2 : r≠2) :
    n.factorization r = ∑ p ∈ n.primeFactors.filter (fun p => r ∣ 1+p^n.factorization p),
      ((n.factorization p).factorization r + (p^(r-1)-1).factorization r) := by
  have h := congrArg (fun m : ℕ => m.factorization r)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization r = (2*n).factorization r at h
  rw [Nat.factorization_prod_apply (fun (p : ℕ) (_ : p ∈ n.primeFactors) => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun d => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d)),zero_add] at h
  rw [← h,Finset.sum_filter]
  apply sum_congr rfl
  intro p hp
  split_ifs with hdiv
  · have pr := Nat.prime_of_mem_primeFactors hp
    exact shift_valuation hr hr2 pr.one_lt (pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)).ne' hdiv
  · exact Nat.factorization_eq_zero_of_not_dvd hdiv

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3.H1 := by
  classical
  intro colBound expBound fermatBound q
  obtain ⟨C,hC⟩ := colBound q
  obtain ⟨E,hE⟩ := expBound q
  obtain ⟨F,hF⟩ := fermatBound q
  refine ⟨C+E+F,?_⟩
  intro n hn S hS h3 hq hq3 table
  let src (r : ℕ) := n.primeFactors.filter (fun p => r ∣ 1+p^n.factorization p)
  let M := S.filter (fun r => 2 ≤ (src r).card)
  let A := S.filter (fun r => ∃ p ∈ src r, r ∣ n.factorization p)
  let W := S.filter (fun r => ∃ p ∈ src r, ¬r ∣ n.factorization p ∧ r^2 ∣ p^(r-1)-1)
  have cover : S ⊆ (M ∪ A) ∪ W := by
    intro r hr
    obtain ⟨pr,hr2,hsq⟩ := (hS _).mp hr
    have hbig := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp hsq
    have val := source_balance hn pr hr2
    change n.factorization r = ∑ p ∈ src r,
      ((n.factorization p).factorization r + (p^(r-1)-1).factorization r) at val
    by_cases hm : 2 ≤ (src r).card
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr,hm⟩))
    have has : (src r).Nonempty := by
      by_contra! no
      rw [no,Finset.sum_empty] at val
      omega
    have one : (src r).card=1 := by have := card_pos.mpr has; omega
    obtain ⟨p,hp⟩ := card_eq_one.mp one
    have hps : p ∈ src r := hp ▸ mem_singleton_self p
    by_cases hae : r ∣ n.factorization p
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr,p,hps,hae⟩))
    rw [hp,sum_singleton,Nat.factorization_eq_zero_of_not_dvd hae,zero_add] at val
    have pprime := Nat.prime_of_mem_primeFactors (mem_filter.mp hps).1
    have r1 : 0 < r-1 := by have := pr.two_le; omega
    have hpos := one_lt_pow₀ pprime.one_lt r1.ne'
    have hf : r^2 ∣ p^(r-1)-1 := (pr.pow_dvd_iff_le_factorization (by omega)).mpr (val ▸ hbig)
    exact mem_union_right _ (mem_filter.mpr ⟨hr,p,hps,hae,hf⟩)
  have hc : M.card ≤ C := hC n hn S hS h3 hq hq3 table
  have he : A.card ≤ E := hE n hn S hS h3 hq hq3 table
  have hf : W.card ≤ F := hF n hn S hS h3 hq hq3 table
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hc he)) hf))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R2
