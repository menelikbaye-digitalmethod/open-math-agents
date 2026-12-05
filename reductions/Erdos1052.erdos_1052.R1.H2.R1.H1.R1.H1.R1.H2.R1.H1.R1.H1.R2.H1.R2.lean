import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2
import Mathlib

/-!
# Four ternary valuations for the whole one-mod-three part

Take d to be the product, with multiplicity, of every prime congruent to one
modulo three in the odd binary exponent. A closed set of simple primes supplies
an integer balance for 2^d+1. Its total power of three is 4, 6, 7 or 8.
The new exclusion is valuation two. The seed consumes one three, and a
unique remaining charge gives a successor forest with incompatible abundancy.
The four uniform bounds below are open.

Credit: @strantalis. The isolation argument and five-value spectrum are due
to @IBaklanov in sibling reduction #45425. The forced-prime stripping and path
bounds build on @AlfredMelson and @ChristFollower873461. The parent reduction
is due to @Pixelstorm44.
-/
-- uses note #247749
-- uses note #247879

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2

set_option maxHeartbeats 800000 in
/-- The width of this interval leaves five possible pairs of terminal exponents. -/
private theorem prime_seed_spectrum {p u v : ℕ} (big : 7 ≤ p) (loV : 2 ≤ v) (hiV : v ≤ 8)
    (lower : 2^p+1 ≤ 2^u*3^v)
    (upper : 4096*(2^u*3^v) ≤ 6561*(2^p+1)) :
    (v=2 ∧ p-u=3) ∨ (v=4 ∧ p-u=6) ∨ (v=6 ∧ p-u=9) ∨
      (v=7 ∧ p-u=11) ∨ (v=8 ∧ p-u=12) := by
  have bp : 128 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0<2) big
  have clean : 8*(2^u*3^v) ≤ 13*2^p := by omega
  have nine : 9 ≤ 3^v := Nat.pow_le_pow_right (by decide : 0<3) loV
  have up : u ≤ p := by
    by_contra! h
    have mul := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) h.le) nine
    omega
  have split : 2^p = 2^u * 2^(p-u) := by rw [← pow_add, Nat.add_sub_of_le up]
  have low : 2^(p-u) < 3^v := by
    have strict : 2^u*2^(p-u) < 2^u*3^v := by rw [← split]; omega
    exact Nat.lt_of_mul_lt_mul_left strict
  have high : 8*3^v ≤ 13*2^(p-u) := by
    have scaled : 2^u*(8*3^v) ≤ 2^u*(13*2^(p-u)) := calc
      _ = 8*(2^u*3^v) := by ac_rfl
      _ ≤ 13*2^p := clean
      _ = _ := by rw [split]; ac_rfl
    exact Nat.le_of_mul_le_mul_left scaled (by positivity)
  have vbound : 3^v ≤ 6561 := Nat.pow_le_pow_right (by decide : 0<3) hiV
  have jbound : p-u < 13 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (show 2^(p-u) < 2^13 by omega)
  generalize p-u = j at low high jbound ⊢
  interval_cases v <;> interval_cases j <;> norm_num at *

/-- Any factor of a source has its own set of simple primes and its own divisor of the terminal product. -/
private theorem isolate (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime ∧ 3 < p) {y z c : ℕ}
    (balance : y*z*(∏ p ∈ P, (p+1)) = c*(∏ p ∈ P, p)) :
    ∃ T ⊆ P, ∃ m, m ∣ c ∧ y*(∏ p ∈ T, (p+1)) = m*(∏ p ∈ T, p) := by
  classical
  induction P using Finset.strongInductionOn generalizing y z with
  | _ P ih =>
    by_cases ne : P.Nonempty
    · let q := P.max' ne
      let E := P.erase q
      have qm : q ∈ P := P.max'_mem ne
      have qr := (pr q qm).1
      have prior (p : ℕ) (hp : p ∈ E) := pr p (Finset.mem_of_mem_erase hp)
      have no : ¬ q ∣ ∏ p ∈ P, (p+1) := by
        intro h
        obtain ⟨p, pm, hd⟩ := (qr.prime.dvd_finsetProd_iff _).mp h
        have lt := Nat.le_of_dvd (Nat.succ_pos p) hd
        have maxp : p ≤ q := P.le_max' p pm
        have po := Nat.odd_iff.mp ((pr p pm).1.odd_of_ne_two (by have := (pr p pm).2; omega))
        have qo := Nat.odd_iff.mp (qr.odd_of_ne_two (by have := (pr q qm).2; omega))
        have eq : q=p := by omega
        rw [← eq] at hd
        exact qr.not_dvd_one (by simpa using Nat.dvd_sub hd (dvd_refl q))
      have right : q ∣ c*(∏ p ∈ P, p) :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) qm) c
      have hit := (qr.dvd_mul.mp (balance.symm ▸ right)).resolve_right no
      have eq : y*z*((∏ p ∈ E, (p+1))*(q+1)) = c*((∏ p ∈ E, p)*q) := by
        simpa only [E, Finset.prod_erase_mul _ _ qm] using balance
      rcases qr.dvd_mul.mp hit with yd | zd
      · obtain ⟨x,rfl⟩ := yd
        have b : (x*(q+1))*z*(∏ p ∈ E, (p+1)) = c*(∏ p ∈ E, p) := by
          apply Nat.eq_of_mul_eq_mul_right qr.pos
          calc
            _ = q*x*z*((∏ p ∈ E, (p+1))*(q+1)) := by ac_rfl
            _ = _ := eq
            _ = _ := by ac_rfl
        obtain ⟨T,sub,m,mc,small⟩ := ih E (Finset.erase_ssubset qm) prior b
        have fresh : q ∉ T := fun h => (Finset.ne_of_mem_erase (sub h)) rfl
        refine ⟨insert q T, Finset.insert_subset qm (sub.trans (Finset.erase_subset q P)), m, mc, ?_⟩
        rw [Finset.prod_insert fresh, Finset.prod_insert fresh]
        calc
          _ = q*(x*(q+1)*(∏ p ∈ T, (p+1))) := by ac_rfl
          _ = _ := by rw [small]; ac_rfl
      · obtain ⟨x,rfl⟩ := zd
        have b : y*(x*(q+1))*(∏ p ∈ E, (p+1)) = c*(∏ p ∈ E, p) := by
          apply Nat.eq_of_mul_eq_mul_right qr.pos
          calc
            _ = y*(q*x)*((∏ p ∈ E, (p+1))*(q+1)) := by ac_rfl
            _ = _ := eq
            _ = _ := by ac_rfl
        obtain ⟨T,sub,m,mc,small⟩ := ih E (Finset.erase_ssubset qm) prior b
        exact ⟨T,sub.trans (Finset.erase_subset q P),m,mc,small⟩
    · have emp := Finset.not_nonempty_iff_eq_empty.mp ne
      have eq : y*z=c := by simpa [emp] using balance
      exact ⟨∅,Finset.empty_subset _,y,eq ▸ dvd_mul_right y z,by simp⟩

/-- The gain from a subset of simple primes lies between one and the gain from all of them. -/
private theorem subset_gain {Q T : Finset ℕ} (sub : T ⊆ Q) (pos : ∀ p ∈ Q, 0 < p) {y m b c : ℕ}
    (part : y*(∏ p ∈ T, (p+1)) = m*(∏ p ∈ T, p))
    (whole : b*(∏ p ∈ Q, (p+1)) = c*(∏ p ∈ Q, p)) : y ≤ m ∧ m*b ≤ c*y := by
  classical
  let D := fun S : Finset ℕ => ∏ p ∈ S, p
  let N := fun S : Finset ℕ => ∏ p ∈ S, (p+1)
  have gain (S : Finset ℕ) : D S ≤ N S := Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  have dn : D (Q \ T) * D T = D Q := Finset.prod_sdiff sub
  have nn : N (Q \ T) * N T = N Q := Finset.prod_sdiff sub
  change y*N T = m*D T at part
  change b*N Q = c*D Q at whole
  refine ⟨Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left y (gain T)).trans part.le)
    (Finset.prod_pos (fun p hp => pos p (sub hp))), ?_⟩
  have scaled : (m*b)*D Q ≤ (c*y)*D Q := calc
    _ = b*(m*D T)*D (Q \ T) := by rw [← dn]; ac_rfl
    _ = b*(y*N T)*D (Q \ T) := by rw [← part]
    _ ≤ b*(y*N T)*N (Q \ T) := Nat.mul_le_mul_left _ (gain _)
    _ = y*(b*N Q) := by rw [← nn]; ac_rfl
    _ = _ := by rw [whole]; ac_rfl
  exact Nat.le_of_mul_le_mul_right scaled (Finset.prod_pos pos)

private theorem smooth_divisor {a m : ℕ} (dvd : m ∣ 2^a*3^8) :
    ∃ u v : ℕ, u ≤ a ∧ v ≤ 8 ∧ m=2^u*3^v := by
  obtain ⟨b,d,bd,dd,eq⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  obtain ⟨u,hu,eu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp bd
  obtain ⟨v,hv,ev⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dd
  exact ⟨u,v,hu,hv,by simpa [eu,ev] using eq⟩

-- The two lemmas that remove the six forced primes are from merged PR #35627.

open scoped BigOperators

/-- Prime divisors of the kernel and their successors force six fixed primes. -/
private theorem forced_fixed {P : Finset ℕ}
    (step : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) →
      ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (seed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) →
      c ∣ 1+3^11 → c ∈ P) :
    ({7,17,67,83,331,661} : Finset ℕ) ⊆ P := by
  have h67 := seed 67 (by norm_num) (by decide) (by decide) (by decide)
  have h661 := seed 661 (by norm_num) (by decide) (by decide) (by decide)
  have h331 := step 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h83 := step 83 (by norm_num) (by decide) (by decide) 331 h331 (by decide)
  have h7 := step 7 (by norm_num) (by decide) (by decide) 83 h83 (by decide)
  have h17 := step 17 (by norm_num) (by decide) (by decide) 67 h67 (by decide)
  simp [Finset.insert_subset_iff, h7, h17, h67, h83, h331, h661]

/-- Strip the arithmetic contribution of the six forced primes from the balance. -/
private theorem strip_eleven {a : ℕ} {P : Finset ℕ}
    (hF : ({7,17,67,83,331,661} : Finset ℕ) ⊆ P)
    (hbal : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^11*(∏ p ∈ P,p)) :
    (2^a+1)*8192*(∏ p ∈ P \ {7,17,67,83,331,661}, (p+1)) =
      2^(a+1)*6561*(∏ p ∈ P \ {7,17,67,83,331,661},p) := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) hF,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hF] at hbal
  have hnum : (∏ p ∈ ({7,17,67,83,331,661} : Finset ℕ), (p+1)) = 180778493952 := by decide
  have hden : (∏ p ∈ ({7,17,67,83,331,661} : Finset ℕ), p) = 144786913369 := by decide
  rw [hnum,hden] at hbal
  nlinarith only [hbal]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

/-- Cancel the six primes forced by the power of three. -/
private theorem normalized {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (e : n.factorization 3=11)
    (large : 12 ≤ padicValNat 2 n) :
    ∃ Q : Finset ℕ, (∀ r ∈ Q, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) ∧
      (2^padicValNat 2 n+1)*(∏ r ∈ Q, (r+1)) = 2^(padicValNat 2 n-12)*3^8*(∏ r ∈ Q, r) := by
  let a := padicValNat 2 n
  have nz := good.2.ne'
  have ones : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr r2 r3
    have rp := Nat.prime_of_mem_primeFactors hr
    have pos := rp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun high => r3 ((only r).mp
      ⟨rp,r2,(rp.pow_dvd_iff_le_factorization nz).mpr high⟩)
    omega
  have three : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),nz⟩
  obtain ⟨prime,E⟩ := kernel_balance_one good three (by decide) ones
  rw [e, Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have no3 : 3 ∉ P := by simp [P]
  obtain ⟨next,_,_,_,_,_,seed,_⟩ := facts prime (prime_dvd_prime_pow (e:=11) (by decide : Nat.Prime 3)) E
  have forced := forced_fixed next seed
  have stripped := strip_eleven forced E
  let Q := P \ {7,17,67,83,331,661}
  change (2^a+1)*8192*(∏ r ∈ Q, (r+1)) = 2^(a+1)*6561*(∏ r ∈ Q, r) at stripped
  refine ⟨Q, ?_, ?_⟩
  · intro r hr
    obtain ⟨hp,notF⟩ := Finset.mem_sdiff.mp hr
    have h := prime r hp
    have nr : r ≠ 3 := fun eq => no3 (eq ▸ hp)
    exact ⟨h.1,by have := h.1.two_le; have := h.2; omega,notF⟩
  · change (2^a+1)*(∏ r ∈ Q, (r+1)) = 2^(a-12)*3^8*(∏ r ∈ Q, r)
    have pw : 2^(a+1) = 8192*2^(a-12) := by
      rw [show a+1 = 13+(a-12) by dsimp [a]; omega, pow_add]
      rfl
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 8192 by decide)
    calc
      _ = (2^a+1)*8192*(∏ r ∈ Q, (r+1)) := by ac_rfl
      _ = _ := stripped
      _ = _ := by rw [pw]; norm_num1; ring


open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_child path_bound tail_bound mersenne_small two_pow_of_no_odd_prime two_mul_le B_step B_anti one_add_le_B exists_quot_mod)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private theorem profile_cost {p u v : ℕ} (large : 13≤p) (odd : Odd p) (pm : p%3=1)
    (T : Finset ℕ) (pr : ∀q∈T,q.Prime ∧ 3<q) (seven : 7∉T)
    (bal : (2^p+1)*(∏q∈T,(q+1))=2^u*3^v*(∏q∈T,q))
    (cap : 4096*(2^u*3^v)≤6561*(2^p+1)) : 3≤v := by
  -- Bound the product of successor weights along each descending prime path.
  let W (q : ℕ) : ℚ := 1+1/(q:ℚ)
  let B (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)
  let wt (s : ℕ) (has127 : Bool) (q : ℕ) : ℚ :=
    if q=11 ∧ s=11 then W 11 * (if has127 then B 109 else W 43 * B 343)
    else if q=23 ∧ s=23 then W 23*B 229
    else if q=31 then W 31*(W 61*B 487)
    else if q=43 ∧ s=11 then W 43*B 343
    else if q=61 then W 61*B 487
    else if q=127 then W 127*B 507
    else B q
  have weight_upper (s : ℕ) (b : Bool) (q : ℕ) : wt s b q ≤ B q := by
    by_cases h11 : q=11 ∧ s=11
    · obtain ⟨rfl,rfl⟩ := h11
      cases b <;> norm_num [wt,W,B]
    by_cases h23 : q=23 ∧ s=23
    · obtain ⟨rfl,rfl⟩ := h23
      cases b <;> norm_num [wt,W,B]
    by_cases h31 : q=31
    · subst q
      cases b <;> norm_num [wt,W,B]
    by_cases h43 : q=43 ∧ s=11
    · obtain ⟨rfl,rfl⟩ := h43
      cases b <;> norm_num [wt,W,B]
    by_cases h61 : q=61
    · subst q
      cases b <;> norm_num [wt,W,B]
    by_cases h127 : q=127
    · subst q
      cases b <;> norm_num [wt,W,B]
    simp only [wt,if_neg h11,if_neg h23,if_neg h31,if_neg h43,if_neg h61,if_neg h127]
    exact le_rfl
  have weight_lower (s : ℕ) (b : Bool) {q : ℕ} (hq : 2≤q) : W q ≤ wt s b q := by
    by_cases h11 : q=11 ∧ s=11
    · obtain ⟨rfl,rfl⟩ := h11
      cases b <;> norm_num [wt,W,B]
    by_cases h23 : q=23 ∧ s=23
    · obtain ⟨rfl,rfl⟩ := h23
      cases b <;> norm_num [wt,W,B]
    by_cases h31 : q=31
    · subst q
      cases b <;> norm_num [wt,W,B]
    by_cases h43 : q=43 ∧ s=11
    · obtain ⟨rfl,rfl⟩ := h43
      cases b <;> norm_num [wt,W,B]
    by_cases h61 : q=61
    · subst q
      cases b <;> norm_num [wt,W,B]
    by_cases h127 : q=127
    · subst q
      cases b <;> norm_num [wt,W,B]
    simp only [wt,if_neg h11,if_neg h23,if_neg h31,if_neg h43,if_neg h61,if_neg h127]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B hq
  have low11 : ∀ p∈range 109,p.Prime → 11∣p+1 → p=43 := by
    intro p lo prime dvd
    have lt := mem_range.mp lo
    obtain ⟨k,eq⟩ := dvd
    have hk : k≤9 := by omega
    interval_cases k <;> simp at eq <;> first | omega | (subst p; norm_num at *)
  have low23 : ∀ p∈range 229,p.Prime → 23∣p+1 → p%3≠2 → False := by
    intro p lo prime dvd mod3
    have lt := mem_range.mp lo
    obtain ⟨k,eq⟩ := dvd
    have hk : k≤9 := by omega
    interval_cases k <;> simp at eq <;> first | omega | (subst p; norm_num at *)
  have low31 : ∀ p∈range 123,p.Prime → 31∣p+1 → p=61 := by
    intro p lo prime dvd
    have lt := mem_range.mp lo
    obtain ⟨k,eq⟩ := dvd
    have hk : k≤3 := by omega
    interval_cases k <;> simp at eq <;> first | omega | (subst p; norm_num at *)
  have low43 : ∀ p∈range 343,p.Prime → 43∣p+1 → p%3≠2 → False := by
    intro p lo prime dvd mod3
    have lt := mem_range.mp lo
    obtain ⟨k,eq⟩ := dvd
    have hk : k≤7 := by omega
    interval_cases k <;> simp at eq <;> first | omega | (subst p; norm_num at *)
  have low61 : ∀ p∈range 487,p.Prime → 61∣p+1 → False := by
    intro p lo prime dvd
    have lt := mem_range.mp lo
    obtain ⟨k,eq⟩ := dvd
    have hk : k≤7 := by omega
    interval_cases k <;> simp at eq <;> first | omega | (subst p; norm_num at *)
  have low127 : ∀ p∈range 507,p.Prime → 127∣p+1 → False := by
    intro p lo prime dvd
    have lt := mem_range.mp lo
    obtain ⟨k,eq⟩ := dvd
    have hk : k≤3 := by omega
    interval_cases k <;> simp at eq <;> first | omega | (subst p; norm_num at *)
  have weight_step {s p q : ℕ} (b : Bool) (pp : p.Prime) (qp : q.Prime)
      (hp : 3<p) (hq : 3<q) (edge : q∣p+1) (decr : q<p)
      (mod3 : p≠s → p%3≠2) (no43 : b=true → s=11 → p≠43) :
      W q*wt s b p ≤ wt s b q := by
    have ub (M : ℕ) (hm : 2≤M) (le : M≤p) : wt s b p ≤ B M :=
      (weight_upper ..).trans (B_anti hm le)
    have nonneg : 0≤W q := by unfold W; positivity
    conv_rhs => unfold wt
    split <;> rename_i h
    · obtain ⟨rfl,rfl⟩ := h
      by_cases eq : p=43
      · subst p
        cases b <;> first | exact False.elim (no43 rfl rfl rfl) | norm_num [wt,W,B]
      · have large : 109≤p := by by_contra! lo; exact eq (low11 p (mem_range.mpr lo) pp edge)
        have v:=mul_le_mul_of_nonneg_left (ub 109 (by decide) large) nonneg
        cases b <;> apply v.trans <;> norm_num [W,B]
    · split <;> rename_i h
      · obtain ⟨rfl,rfl⟩:=h
        have large : 229≤p := by by_contra! lo; exact low23 p (mem_range.mpr lo) pp edge (mod3 (by omega))
        exact mul_le_mul_of_nonneg_left (ub _ (by decide) large) nonneg
      · split <;> rename_i h
        · subst q
          by_cases eq : p=61
          · subst p; simp [wt]
          · have large : 123≤p := by by_contra! lo; exact eq (low31 p (mem_range.mpr lo) pp edge)
            exact (mul_le_mul_of_nonneg_left (ub 123 (by decide) large) nonneg).trans (by norm_num [W,B])
        · split <;> rename_i h
          · obtain ⟨rfl,rfl⟩:=h
            have large : 343≤p := by by_contra! lo; exact low43 p (mem_range.mpr lo) pp edge (mod3 (by omega))
            exact mul_le_mul_of_nonneg_left (ub _ (by decide) large) nonneg
          · split <;> rename_i h
            · subst q
              have large : 487≤p := by by_contra! lo; exact low61 p (mem_range.mpr lo) pp edge
              exact mul_le_mul_of_nonneg_left (ub _ (by decide) large) nonneg
            · split <;> rename_i h
              · subst q
                have large : 507≤p := by by_contra! lo; exact low127 p (mem_range.mpr lo) pp edge
                exact mul_le_mul_of_nonneg_left (ub _ (by decide) large) nonneg
              · exact (mul_le_mul_of_nonneg_left (weight_upper ..) nonneg).trans
                  (B_step (by omega) (two_mul_le qp (by omega) pp (by omega) edge))
  -- With one ternary charge, the possible terminal primes give a strict upper bound.
  have pure_gap {a b j k : ℕ} (ha : a+1=2^j) (hb : b+1=2^k) (lt : a<b) : 2*a+1≤b := by
    have jk : j<k := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0<2) bad
      omega
    have := Nat.pow_le_pow_right (by decide : 0<2) jk
    rw [pow_succ] at this
    omega
  have charged_small {q e : ℕ} (small : q<47) (h : q+1=3*2^e) (lo : 3<q) :
      q=5 ∨ q=11 ∨ q=23 := by
    have he : e<4 := by
      by_contra! big
      have v:=Nat.pow_le_pow_right (by decide : 0<2) big
      norm_num at v
      omega
    interval_cases e <;> simp at h <;> omega
  have leaf_weights {s : ℕ} (b : Bool) (L : Finset ℕ)
      (prime : ∀q∈L,q.Prime) (big : ∀q∈L,3<q)
      (leaf : ∀q∈L,(∃e,q+1=2^e) ∨ (q=s ∧ ∃e,q+1=3*2^e))
      (smod : s%3=2) (no5 : 5∉L) (no7 : 7∉L)
      (skip31 : s=11 → 31∉L) (skip127 : b=false → 127∉L) :
      ∏ q∈L,wt s b q < (9/8:ℚ)/(1+1/8192) := by
    classical
    let Z := L.filter (fun q => q≠s ∧ 8191≤q)
    let V := L \ Z
    have zin : Z⊆L := filter_subset _ _
    have vin : V⊆L := sdiff_subset
    have pos (q : ℕ) (hq : 2≤q) : 1≤wt s b q := by
      apply le_trans _ (weight_lower _ _ hq)
      unfold W; apply le_add_of_nonneg_right; positivity
    have zp (q : ℕ) (h : q∈Z) : ∃ e,q+1=2^e :=
      (leaf q (zin h)).resolve_right (fun x => (mem_filter.mp h).2.1 x.1)
    have tail : ∏ q∈Z,wt s b q ≤ (8192/8188:ℚ) := by
      apply (prod_le_prod (fun q h => zero_le_one.trans (pos _ (prime _ (zin h)).two_le)) (fun q _ => weight_upper s b q)).trans
      apply (tail_bound _ Z 8191 rfl (by decide) (fun q h => (mem_filter.mp h).2.2) ?_).trans
      · norm_num
      · intro q h r hr lt
        obtain ⟨i,hi⟩:=zp _ h
        obtain ⟨j,hj⟩:=zp _ hr
        exact pure_gap hi hj lt
    have menu (q : ℕ) (h : q∈V) (diff : q≠s) : q=31 ∨ q=127 := by
      have ml := vin h
      have small : q<8191 := by
        by_contra! ge
        exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨ml,diff,ge⟩)
      obtain ⟨e,he⟩ := (leaf q ml).resolve_right (fun w => diff w.1)
      rcases mersenne_small (prime _ ml) he small with h|h|h|h
      · have := big q ml; omega
      · exact False.elim (no7 (h ▸ ml))
      · exact Or.inl h
      · exact Or.inr h
    have monot {U F : Finset ℕ} (sub : U⊆F) (good : ∀q∈F,2≤q) :
        ∏q∈U,wt s b q ≤ ∏q∈F,wt s b q :=
      prod_le_prod_of_subset_of_one_le sub (fun q h => zero_le_one.trans (pos q (good q (sub h))))
        (fun q h _ => pos q (good q h))
    have split := prod_sdiff (f:=wt s b) zin
    change (∏q∈V,wt s b q)*(∏q∈Z,wt s b q)=_ at split
    rw [←split]
    have tp : 0≤∏ q∈Z,wt s b q := prod_nonneg fun q h => zero_le_one.trans (pos _ (prime _ (zin h)).two_le)
    by_cases e : s=11
    · subst s
      cases b with
      | false =>
        have sub : V⊆{11} := by
          intro q h
          apply mem_singleton.mpr
          by_contra ne
          rcases menu q h ne with rfl|rfl
          · exact skip31 rfl (vin h)
          · exact skip127 rfl (vin h)
        have sm := monot sub (by decide)
        exact (mul_le_mul sm tail tp (by norm_num [wt,W,B])).trans_lt (by norm_num [wt,W,B])
      | true =>
        have sub : V⊆{11,127} := by
          intro q h
          by_cases hin : q=11
          · simp [hin]
          rcases menu q h hin with rfl|rfl
          · exact False.elim (skip31 rfl (vin h))
          · simp
        have sm:=monot sub (by decide)
        exact (mul_le_mul sm tail tp (by norm_num [wt,W,B])).trans_lt (by norm_num [wt,W,B])
    · have sub : V.erase s ⊆ {31,127} := by
        intro q h
        rcases menu q (mem_erase.mp h).2 (mem_erase.mp h).1 with rfl|rfl <;> simp
      have sm := monot sub (by decide)
      let C := W 23*B 229
      have head : (∏q∈V,wt s b q) ≤ C*(∏q∈({31,127}:Finset ℕ),wt s b q) := by
        by_cases live : s∈V
        · have bound : wt s b s ≤ C := by
            by_cases gs : 47 ≤ s
            · exact ((weight_upper ..).trans (B_anti (by decide : 2≤47) gs)).trans (by norm_num [B,C,W])
            have ml:=vin live
            rcases leaf s ml with ⟨j,hm⟩|⟨_,j,hm⟩
            · rcases mersenne_small (prime _ ml) hm (by omega) with h|h|h|h <;> omega
            · rcases charged_small (by omega) hm (big _ ml) with h|h|h
              · exact False.elim (no5 (h ▸ ml))
              · exact False.elim (e h)
              · subst s; norm_num [wt,C]
          rw [←mul_prod_erase V _ live]
          exact mul_le_mul bound sm (prod_nonneg fun q h => zero_le_one.trans (pos q (prime _ (vin (mem_erase.mp h).2)).two_le)) (by norm_num [C,W,B])
        · rw [erase_eq_of_notMem live] at sm
          apply sm.trans
          apply le_mul_of_one_le_left
          · norm_num [wt,W,B]
          · norm_num [C,W,B]
      exact (mul_le_mul head tail tp (by norm_num [wt,W,B,C])).trans_lt (by norm_num [wt,W,B,C])
  have no_single_charge (P : Finset ℕ) (prime : ∀q∈P,q.Prime) (big : ∀q∈P,3<q)
      (seven : 7∉P) (closed : ∀q∈P,∀r,r.Prime → r≠2 → r≠3 → r∣q+1 → r∈P)
      (unique : ∀r∈P,∀p∈P,∀q∈P,r∣p+1 → r∣q+1 → p=q)
      (charge : ∑q∈P,(q+1).factorization 3=1)
      (lower : (9/8:ℚ)/(1+1/8192) ≤ ∏q∈P,W q) (upper : ∏q∈P,W q ≤ 9/8) : False := by
    classical
    let v (q : ℕ) := (q+1).factorization 3
    have ex : ∃s∈P,0<v s := by
      by_contra! none
      have z : ∑q∈P,v q=0 := sum_eq_zero (fun q mq => Nat.eq_zero_of_le_zero (none q mq))
      change ∑q∈P,v q=1 at charge
      omega
    obtain ⟨s,ms,sp⟩:=ex
    have sum := sum_erase_add P v ms
    change ∑q∈P,v q=1 at charge
    rw [charge] at sum
    have vs : v s=1 := by omega
    have zero (q : ℕ) (mq : q∈P) (ne : q≠s) : v q=0 := by
      have := single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mq⟩)
      omega
    have three : 3∣s+1 := Nat.dvd_of_factorization_pos sp.ne'
    have mod3 (q : ℕ) (mq : q∈P) (ne : q≠s) : q%3≠2 := by
      intro h
      have dv : 3∣q+1 := by omega
      have hi := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) dv
      have z:=zero q mq ne
      exact hi.ne' z
    obtain ⟨g,hg⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_child {3}
    have gin (q : ℕ) (mq : q∈P) (ne : g q≠1) : g q∈P := by
      obtain ⟨pr,n2,n3⟩:=(hg q).2.2.1 ne
      exact closed q mq _ pr n2 (fun eq => n3 (by simp [eq])) (hg q).1
    let L:=P.filter (fun q => g q∉P)
    have lin : L⊆P:=filter_subset _ _
    have leaves (q : ℕ) (mq : q∈L) : (∃e,q+1=2^e) ∨ (q=s ∧ ∃e,q+1=3*2^e) := by
      obtain ⟨mem,notin⟩:=mem_filter.mp mq
      have one : g q=1 := by by_contra ne; exact notin (gin _ mem ne)
      have only (r : ℕ) (pr : r.Prime) (n2 : r≠2) (dv : r∣q+1) : r=3 :=
        mem_singleton.mp ((hg q).2.1 one r pr n2 dv)
      by_cases eq : q=s
      · subst q
        obtain ⟨a,ha⟩:=three
        have pure := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime (M:=a) (by
          intro r pr n2 dv
          have e := only r pr n2 (dv.trans (ha ▸ dvd_mul_left a 3))
          subst r
          have sq : 3^2∣s+1 := by rw [ha,pow_two]; exact Nat.mul_dvd_mul_left 3 dv
          have two := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero s)).mp sq
          change 2 ≤ v s at two
          omega)
        obtain ⟨k,hk⟩:=pure
        exact Or.inr ⟨rfl,k,ha.trans (congrArg (3*·) hk)⟩
      · left
        apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime
        intro r pr n2 dv
        have e:=only r pr n2 dv
        subst r
        exact mod3 q mem eq (by omega)
    have subset_weight {S : Finset ℕ} (sub : S⊆P) : ∏q∈S,W q ≤ 9/8 := by
      apply le_trans _ upper
      exact prod_le_prod_of_subset_of_one_le sub (fun _ _ => by unfold W; positivity)
        (fun q _ _ => by unfold W; apply le_add_of_nonneg_right; positivity)
    have no5 : 5∉P := by
      intro h
      have := subset_weight (singleton_subset_iff.mpr h)
      norm_num [W] at this
    have no31 (eq : s=11) : 31∉P := by
      intro h
      have := subset_weight (S:={11,31}) (by simp [insert_subset_iff,←eq,ms,h])
      norm_num [W] at this
    let b := decide (127∈P)
    have no43 (yes : b=true) (eq : s=11) : 43∉P := by
      intro h
      have h127 : 127∈P := of_decide_eq_true yes
      have := subset_weight (S:={11,43,127}) (by simp [insert_subset_iff,←eq,ms,h,h127])
      norm_num [W] at this
    have dec (q : ℕ) (mq : q∈P) (mg : g q∈P) : g q<q := by
      have a := big (g q) mg
      have d := two_mul_le (prime _ mg) (by omega) (prime _ mq) (by have := big _ mq; omega) (hg q).1
      omega
    have bounds := path_bound g (wt s b) P.card P rfl (fun q h => (prime q h).pos) dec (by
      intro x mx y my mg same
      exact unique _ mg _ mx _ my (hg x).1 (same ▸ (hg y).1))
      (fun q mq => weight_lower s b (prime q mq).two_le) (fun q mq mg =>
        weight_step b (prime q mq) (prime _ mg) (big q mq) (big _ mg) (hg q).1 (dec q mq mg)
          (mod3 q mq) (fun yes eq bad => no43 yes eq (bad ▸ mq)))
    have small := leaf_weights b L (fun q mq => prime q (lin mq)) (fun q mq => big q (lin mq))
      leaves (by omega : s%3=2) (fun h => no5 (lin h)) (fun h => seven (lin h))
      (fun e h => no31 e (lin h)) (fun eq h => by have yes : b=true := decide_eq_true (lin h); exact Bool.noConfusion (eq.symm.trans yes))
    exact (not_lt_of_ge lower) (bounds.trans_lt small)
  -- The exact integer balance places the same product above that upper bound.
  have charge_one_interval {p w : ℕ} {A : ℚ} (large : 13≤p)
      (lo : 1≤A) (hi : A<2) (bal : ((2:ℚ)^p+1)*A=9*2^w) :
      (9/8:ℚ)/(1+1/8192) ≤ A ∧ A≤9/8 := by
    have low : (8192:ℚ)≤2^p := by
      calc (8192:ℚ) = 2^13 := by norm_num
           _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) large
    have pos : 0<(2:ℚ)^p+1 := by positivity
    have eq : w+3=p := by
      rcases lt_trichotomy (w+3) p with h|h|h
      · have exp := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show w+4≤p by omega)
        rw [pow_add] at exp
        norm_num at exp
        nlinarith [mul_nonneg pos.le (sub_nonneg.mpr lo),pow_pos (by norm_num : (0:ℚ)<2) w]
      · exact h
      · have exp := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show p≤w+2 by omega)
        rw [pow_add] at exp
        norm_num at exp
        nlinarith [mul_pos pos (sub_pos.mpr hi)]
    have power : (2:ℚ)^p=2^w*8 := by rw [←eq,pow_add]; norm_num
    constructor
    · apply (mul_le_mul_iff_of_pos_left pos).mp
      rw [bal]
      norm_num
      linarith
    · apply (mul_le_mul_iff_of_pos_left pos).mp
      rw [bal]
      linarith
  have no_first_layer {p w Q : ℕ} (large : 13≤p) (index : 2^p+1=3*Q)
      (P : Finset ℕ) (prime : ∀q∈P,q.Prime) (big : ∀q∈P,3<q) (seven : 7∉P)
      (closed : ∀q∈P,∀r,r.Prime → r≠2 → r≠3 → r∣q+1 → r∈P)
      (unique : ∀r∈P,∀x∈P,∀y∈P,r∣x+1 → r∣y+1 → x=y)
      (charge : ∑q∈P,(q+1).factorization 3=1)
      (hi : ∏q∈P,W q < 2)
      (bal : Q*(∏q∈P,(q+1))=3*2^w*(∏q∈P,q)) : False := by
    let A:=∏q∈P,W q
    let D:=∏q∈P,(q:ℚ)
    have dp : 0<D := prod_pos fun q h => by exact_mod_cast (prime q h).pos
    have num : A*D=∏q∈P,((q:ℚ)+1) := by
      unfold A D
      rw [←prod_mul_distrib]
      apply prod_congr rfl
      intro q mq
      unfold W
      have ne : (q:ℚ)≠0 := by exact_mod_cast (prime q mq).ne_zero
      field_simp
    have rat := congrArg (fun z : ℕ => (z:ℚ)) bal
    push_cast at rat
    have rel : (Q:ℚ)*A=3*2^w := by
      apply mul_right_cancel₀ dp.ne'
      rw [mul_assoc,num]
      exact rat
    have idx : (2:ℚ)^p+1=3*Q := by exact_mod_cast index
    have exactA : ((2:ℚ)^p+1)*A=9*2^w := by rw [idx,mul_assoc,rel]; ring
    have low : 1≤A := one_le_prod (fun q _ => by unfold W; apply le_add_of_nonneg_right; positivity)
    obtain ⟨left,right⟩:=charge_one_interval large low hi exactA
    exact no_single_charge P prime big seven closed unique charge left right
  -- A forest with zero successor charges consists of paths to Mersenne primes.
  have pure_bound (T : Finset ℕ) (pr : ∀q∈T,q.Prime ∧ 3<q) (seven : 7∉T)
      (closed : ∀q∈T,∀r,r.Prime → r≠2 → r∣q+1 → r∈T)
      (uniq : ∀r∈T,∀x∈T,∀y∈T,r∣x+1 → r∣y+1 → x=y) :
      ∏q∈T,W q ≤ (32/28:ℚ) := by
    obtain ⟨g,hg⟩:=exists_child ∅
    have mem (q : ℕ) (hq : q∈T) (ne : g q≠1) : g q∈T := by
      obtain ⟨prime,nn,_⟩:=(hg q).2.2.1 ne
      exact closed q hq _ prime nn (hg q).1
    have edge (q : ℕ) (hq : q∈T) (hc : g q∈T) : 2*g q ≤ q+1 :=
      two_mul_le (pr _ hc).1 (by have := (pr _ hc).2; omega) (pr _ hq).1 (by have := (pr _ hq).2; omega) (hg q).1
    let L:=T.filter (fun q => g q∉T)
    have sub : L⊆T:=filter_subset _ _
    have leaf (q : ℕ) (hq : q∈L) : ∃ k,q+1=2^k := by
      obtain ⟨mq,stop⟩:=mem_filter.mp hq
      have one : g q=1 := by by_contra ne; exact stop (mem _ mq ne)
      exact two_pow_of_no_odd_prime fun r rp nr dv => notMem_empty r ((hg q).2.1 one r rp nr dv)
    apply (path_bound g B T.card T rfl (fun q h => (pr _ h).1.pos)
      (fun q h hh => by have := edge q h hh; have := (pr _ hh).2; omega)
      (fun q h r hr hh eq => uniq _ hh _ h _ hr (hg q).1 (eq ▸ (hg r).1))
      (fun q h => one_add_le_B (pr q h).1.two_le) (fun q h hh => B_step (pr _ hh).1.two_le (edge q h hh))).trans
    apply (tail_bound L.card L 31 rfl (by decide) ?_ ?_).trans (by norm_num)
    · intro q h
      obtain ⟨i,hi⟩:=leaf q h
      by_contra! low
      rcases mersenne_small (pr _ (sub h)).1 hi (by omega) with he|he|he|he
      · have := (pr _ (sub h)).2; omega
      · exact seven (he ▸ sub h)
      · omega
      · omega
    · intro q h r hr lt
      obtain ⟨i,hi⟩:=leaf q h
      obtain ⟨j,hj⟩:=leaf r hr
      have ij : i<j := by by_contra! bad; have := Nat.pow_le_pow_right (by decide : 0<2) bad; omega
      have := Nat.pow_le_pow_right (by decide : 0<2) ij
      rw [pow_succ] at this
      omega

  let K:=2^u*3^v
  have tern (c : ℕ) (pc : c.Prime) (div : c∣K) : c∈({2,3}:Finset ℕ) := by
    rcases pc.dvd_mul.mp div with a|b
    · have := (Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp (pc.dvd_of_dvd_pow a)
      simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq pc Nat.prime_three).mp (pc.dvd_of_dvd_pow b)
      simp [this]
  have padded : (2^0+1)*(2^p+1)*(∏q∈T,(q+1))=2^(0+1)*K*(∏q∈T,q) := by
    dsimp [K]; linear_combination 2*bal
  obtain ⟨fc,_,fu,_⟩:=facts (fun q mq => ⟨(pr q mq).1,by have := (pr q mq).2; omega⟩) tern padded
  have closed (q) (mq : q∈T) (r : ℕ) (rp : r.Prime) (r2 : r≠2) (r3 : r≠3) (dv : r∣q+1) : r∈T :=
    fc r rp r2 (by simp [r2,r3]) q mq dv
  have unique (r : ℕ) (mr : r∈T) := fu r (pr _ mr).1 (by have := (pr _ mr).2; omega)
    (show r∉({2,3}:Finset ℕ) by have := (pr _ mr).2; simp only [mem_insert,mem_singleton]; omega)
  obtain ⟨Q,hq,hmod⟩:=exists_quot_mod (z:=2) odd
  change 1+2^p=3*Q at hq
  have eq : 2^p+1=3*Q := (Nat.add_comm ..).trans hq
  have nz : Q≠0 := by intro h; simp [h] at eq
  have nod : ¬3∣Q := by
    change Q%3=p%3 at hmod
    omega
  have vq : (2^p+1).factorization 3=1 := by
    rw [eq,Nat.factorization_mul (by decide) nz,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nod]
    norm_num [Nat.prime_three.factorization]
  have val:=congrArg (fun x : ℕ => x.factorization 3) bal
  have num : (∏q∈T,(q+1))≠0 := prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have den : (∏q∈T,q)≠0 := prod_ne_zero_iff.mpr (fun q mq => (pr q mq).1.ne_zero)
  have den3 : ¬3∣∏q∈T,q := by
    intro h
    obtain ⟨q,mq,dv⟩:=(Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr q mq).1).mp dv
    have := (pr q mq).2; omega
  have cost : 1+(∑q∈T,(q+1).factorization 3)=v := by
    simpa [Nat.factorization_mul (by positivity : 2^p+1≠0) num,
      Nat.factorization_mul (by positivity : 2^u*3^v≠0) den,Nat.factorization_mul (by positivity : (2:ℕ)^u≠0) (by positivity : (3:ℕ)^v≠0),
      Finsupp.add_apply,Nat.factorization_prod_apply (fun q (_ : q∈T) => Nat.succ_ne_zero q),vq,
      Nat.factorization_eq_zero_of_not_dvd den3,Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow] using val
  let A:=∏q∈T,W q
  have gain : (∏q∈T,((q:ℚ)+1))=A*(∏q∈T,(q:ℚ)) := by
    unfold A; rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro q mq; unfold W; field_simp [(show (q:ℚ)≠0 by exact_mod_cast (pr q mq).1.ne_zero)]
  have eqA : ((2:ℚ)^p+1)*A=2^u*3^v := by
    have cast := congrArg (fun z : ℕ => (z:ℚ)) bal
    push_cast at cast
    rw [gain,←mul_assoc] at cast
    exact mul_right_cancel₀ (ne_of_gt (prod_pos (fun q (mq : q∈T) => by exact_mod_cast (pr q mq).1.pos) : 0<∏q∈T,(q:ℚ))) cast
  have one : 1≤A := one_le_prod fun q _ => by unfold W; apply le_add_of_nonneg_right; positivity
  have small : A<2 := by
    have cap' : (4096:ℚ)*(2^u*3^v)≤6561*(2^p+1) := by exact_mod_cast cap
    rw [←eqA] at cap'
    have pos : 0<(2:ℚ)^p+1 := by positivity
    by_contra! ge; nlinarith [mul_nonneg pos.le (sub_nonneg.mpr ge)]
  by_contra! vv
  have split : v=1 ∨ v=2 := by omega
  rcases split with rfl|rfl
  · have all (q : ℕ) (mq : q∈T) : ¬3∣q+1 := by
      intro dv
      have h:=Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) dv
      have le : (q+1).factorization 3 ≤ ∑r∈T,(r+1).factorization 3 := single_le_sum (f:=fun r => (r+1).factorization 3) (fun _ _ => Nat.zero_le _) mq
      have zero : (∑r∈T,(r+1).factorization 3)=0 := by omega
      rw [zero] at le
      exact (Nat.not_lt_of_ge le) h
    have Bnd:=pure_bound T pr seven (fun q mq r rp r2 dv => closed q mq r rp r2 (fun h => all q mq (h ▸ dv)) dv) unique
    change A≤32/28 at Bnd
    have lp : (8192:ℚ)≤2^p := le_trans (by norm_num : (8192:ℚ)≤2^13) (pow_le_pow_right₀ (by norm_num) large)
    norm_num at eqA
    by_cases h : u+2≤p
    · have v:=pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) h
      rw [pow_add] at v; norm_num at v
      nlinarith [mul_nonneg (show 0≤(2:ℚ)^p+1 by positivity) (sub_nonneg.mpr one),pow_pos (by norm_num : (0:ℚ)<2) u]
    · have v:=pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show p≤u+1 by omega)
      rw [pow_succ] at v
      nlinarith [mul_nonneg (show 0≤(2:ℚ)^p+1 by positivity) (sub_nonneg.mpr Bnd)]
  · apply no_first_layer large eq T (fun q mq => (pr q mq).1) (fun q mq => (pr q mq).2) seven closed unique (by omega) small
    rw [eq] at bal
    nlinarith only [bal]

private theorem local_profile {p a : ℕ} {Q : Finset ℕ} (a12 : 12 ≤ a) (ao : Odd a)
    (dp : p ∣ a) (p7 : 13 ≤ p) (pm : p%3=1)
    (pr : ∀ r ∈ Q, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (whole : (2^a+1)*(∏ r ∈ Q, (r+1)) = 2^(a-12)*3^8*(∏ r ∈ Q, r)) :
    ∃ (T : Finset ℕ) (u v : ℕ), (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) ∧
      (2^p+1)*(∏ r ∈ T, (r+1)) = 2^u*3^v*(∏ r ∈ T, r) ∧
      ((v=4 ∧ u+6=p) ∨ (v=6 ∧ u+9=p) ∨
       (v=7 ∧ u+11=p) ∨ (v=8 ∧ u+12=p)) := by
  have po := ao.of_dvd_nat dp
  have dseed : 2^p+1 ∣ 2^a+1 := by
    obtain ⟨k,hk⟩ := dp
    have ko : Odd k := ao.of_dvd_nat (hk ▸ dvd_mul_left k p)
    rw [hk, pow_mul]
    simpa using ko.nat_add_dvd_pow_add_pow (2^p) 1
  obtain ⟨k,hk⟩ := dseed
  have split := whole
  rw [hk] at split
  obtain ⟨T,sub,m,md,part⟩ := isolate Q (fun r hr => ⟨(pr r hr).1,(pr r hr).2.1⟩) split
  obtain ⟨u,v,_,hv,rfl⟩ := smooth_divisor md
  have hT (r : ℕ) (hr : r ∈ T) := pr r (sub hr)
  obtain ⟨low,hi⟩ := subset_gain sub (fun r hr => (pr r hr).1.pos) part whole
  have bound : 4096*(2^u*3^v) ≤ 6561*(2^p+1) := by
    have pw : 4096*2^(a-12) = 2^a := by
      change 2^12*2^(a-12) = 2^a
      rw [← pow_add, Nat.add_sub_of_le a12]
    have scaled : (4096*(2^u*3^v))*2^(a-12) ≤ (6561*(2^p+1))*2^(a-12) := calc
      _ = (2^u*3^v)*(4096*2^(a-12)) := by ac_rfl
      _ = (2^u*3^v)*2^a := by rw [pw]
      _ ≤ (2^u*3^v)*(2^a+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := hi
      _ = _ := by norm_num1; ac_rfl
    exact Nat.le_of_mul_le_mul_right scaled (by positivity)
  have lowV := profile_cost p7 po pm T (fun r hr => ⟨(hT r hr).1,(hT r hr).2.1⟩)
    (fun h => (hT 7 h).2.2 (by decide)) part bound
  have cases := prime_seed_spectrum (by omega) (by omega) hv low bound
  exact ⟨T,u,v,hT,part,by omega⟩

private theorem product_mod (l : List ℕ) :
    (l.filter (fun p => p%3==1)).prod%3=1 := by
  induction l with
  | nil => decide
  | cons p l ih =>
    by_cases h : p%3=1
    · simp [h,Nat.mul_mod,ih]
    · simpa [List.filter_cons,h] using ih

private theorem product_support (l : List ℕ) (allowed : ∀p∈l,p.Prime ∧ p%3=1)
    (q : ℕ) (prime : q.Prime) (dv : q∣l.prod) : q%3=1 := by
  induction l with
  | nil => exact (prime.not_dvd_one dv).elim
  | cons p l ih =>
    rcases prime.dvd_mul.mp dv with h|h
    · have hp := allowed p (by simp)
      exact (Nat.prime_dvd_prime_iff_eq prime hp.1).mp h ▸ hp.2
    · exact ih (fun r hr => allowed r (by simp [hr])) h

/-- Bound the one-mod-three inputs in the balance with ternary valuation 4. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ d : ℕ, 13 ≤ d → Odd d → (∀ q : ℕ, q.Prime → q ∣ d → q%3=1) →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^d+1)*(∏ r ∈ T, (r+1)) = 2^(d-6)*3^4*(∏ r ∈ T, r) → d ≤ L

/-- Bound the one-mod-three inputs in the balance with ternary valuation 6. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ d : ℕ, 13 ≤ d → Odd d → (∀ q : ℕ, q.Prime → q ∣ d → q%3=1) →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^d+1)*(∏ r ∈ T, (r+1)) = 2^(d-9)*3^6*(∏ r ∈ T, r) → d ≤ L

/-- Bound the one-mod-three inputs in the balance with ternary valuation 7. -/
def H3 : Prop :=
  ∃ L : ℕ, ∀ d : ℕ, 13 ≤ d → Odd d → (∀ q : ℕ, q.Prime → q ∣ d → q%3=1) →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^d+1)*(∏ r ∈ T, (r+1)) = 2^(d-11)*3^7*(∏ r ∈ T, r) → d ≤ L

/-- Bound the one-mod-three inputs in the balance with ternary valuation 8. -/
def H4 : Prop :=
  ∃ L : ℕ, ∀ d : ℕ, 13 ≤ d → Odd d → (∀ q : ℕ, q.Prime → q ∣ d → q%3=1) →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^d+1)*(∏ r ∈ T, (r+1)) = 2^(d-12)*3^8*(∏ r ∈ T, r) → d ≤ L

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨max 12 (max A (max B (max C D))), ?_⟩
  intro n good only e odd large _ _ _
  let a := padicValNat 2 n
  let l := a.primeFactorsList.filter (fun p => p%3==1)
  let d := l.prod
  change d ≤ _
  by_cases small : d ≤ 12
  · omega
  have twelve : 12≤a := by dsimp [a]; omega
  have ao : Odd a := Nat.odd_iff.mpr odd
  have nz : a≠0 := by omega
  have dvd : d∣a := (List.filter_sublist (p := fun p : ℕ => p%3==1) (l := a.primeFactorsList)).prod_dvd_prod.trans
    (by rw [Nat.prod_primeFactorsList nz])
  have hodd := ao.of_dvd_nat dvd
  have mod3 : d%3=1 := product_mod _
  have supp (q : ℕ) (qp : q.Prime) (dv : q∣d) : q%3=1 := by
    apply product_support l _ q qp dv
    intro p hp
    obtain ⟨member,rem⟩ := List.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactorsList member,beq_iff_eq.mp rem⟩
  obtain ⟨Q,pr,whole⟩ := normalized good only e twelve
  obtain ⟨T,u,v,allowed,part,cases⟩ := local_profile twelve ao dvd (by omega) mod3 pr whole
  rcases cases with h|h|h|h
  · have shift : d-6=u := by omega
    have lim := hA d (by omega) hodd supp T allowed (by simpa only [shift,←h.1] using part)
    omega
  · have shift : d-9=u := by omega
    have lim := hB d (by omega) hodd supp T allowed (by simpa only [shift,←h.1] using part)
    omega
  · have shift : d-11=u := by omega
    have lim := hC d (by omega) hodd supp T allowed (by simpa only [shift,←h.1] using part)
    omega
  · have shift : d-12=u := by omega
    have lim := hD d (by omega) hodd supp T allowed (by simpa only [shift,←h.1] using part)
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2
