import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib
-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R1.H2.R1.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R1.H2.R1.H1
-- Credit: @davidiach

/-!
A pure link from p to r in the simple odd tail has r+1 equal to a power
of two times p. The exact product bounds the number of tail primes
congruent to minus one modulo 3 or 5 using only the fixed odd core c.
Removing those primes and 3 and 5 leaves the classes 1, 7 and 13 modulo 15.
The possible transitions are 1 to 1, 1 to 7, 7 to 13 and 13 to 13.
The two stationary multipliers are, respectively, twice and eight times
a power of sixteen. For a multiplier m times 16^j, if (m-1)p and
(m-1)r are both one modulo 5^(d+1), then 5^d divides j.

The transition graph shows that a changing edge reaches a stationary edge,
an exceptional vertex or the end of its pure chain within two more links.
At a terminal prime the product identity supplies either the seed product
u or a tail factor with a larger odd cofactor. The proof
charges edges by iterating the uniquely determined odd part of r+1.

If the numbers of stationary inputs are bounded by X and Y, and the
terminal count by W, the total is at most X+3Y+2W plus four times
the sum of the 3-adic and 5-adic valuations of c and four. Conversely,
the original bound controls each of the three counts. For the terminal
count this uses the fact that a simple odd prime can occur in at most
one other component's successor. The related reduction at
Erdos1052.erdos_1052.R2.H2.R10.H1.R2.H2.R1 handles minus-one residues
modulo three for a particular residual product.
-/

namespace PureDyadicLinks
open Finset

/-- Every odd prime has only its multiplicity in the fixed core, plus at most
one occurrence in the simple tail, to supply all divisibilities l | q+1. -/
theorem residue_budget {l a c u : ℕ} {S : Finset ℕ} (lp : l.Prime) (ltwo : l≠2)
    (cp : 0<c) (prime : ∀q∈S, q.Prime)
    (bal : u*(∏q∈S,(1+q))=(2*(2^a*c))*∏q∈S,q) :
    (S.filter (fun q => l∣1+q)).card ≤ c.factorization l+1 := by
  let B := S.filter (fun q => l∣1+q)
  have div : l^B.card∣∏q∈B,(1+q) := by
    rw [←prod_const]
    exact prod_dvd_prod_of_dvd _ _ (fun q h => (mem_filter.mp h).2)
  have all := div.trans (prod_dvd_prod_of_subset B S (fun q => 1+q) (filter_subset _ _))
  have rhs := all.mul_left u
  rw [bal] at rhs
  have sp := prod_pos (fun q h => (prime q h).pos)
  have bp : 0<2*(2^a*c) := by positivity
  have bound := (lp.pow_dvd_iff_le_factorization (mul_pos bp sp).ne').mp rhs
  have nt : ¬l∣2 := fun h => ltwo ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp h)
  have ntp : ¬l∣2^a := fun h => nt (lp.dvd_of_dvd_pow h)
  rw [Nat.factorization_mul bp.ne' sp.ne',Finsupp.add_apply,
      Nat.factorization_mul (by decide) (mul_pos (by positivity) cp).ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nt,zero_add,
      Nat.factorization_mul (by positivity) cp.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd ntp,zero_add,
      Nat.factorization_prod_apply (fun q h => (prime q h).ne_zero)] at bound
  have vals : (∑q∈S,q.factorization l) = ∑q∈S,if q=l then 1 else 0 := by
    apply sum_congr rfl
    intro q hq
    by_cases eq : q=l
    · subst q; simp [lp.factorization]
    · simp only [eq,if_false]
      exact Nat.factorization_eq_zero_of_not_dvd (fun h => eq ((Nat.prime_dvd_prime_iff_eq lp (prime q hq)).mp h).symm)
  rw [vals,sum_ite_eq'] at bound
  change B.card ≤ _
  split at bound <;> omega

theorem bad_count {c a u : ℕ} {S : Finset ℕ} (cp : 0<c) (prime : ∀q∈S,q.Prime)
    (bal : u*(∏q∈S,(1+q))=(2*(2^a*c))*∏q∈S,q) :
    (S.filter (fun p => ¬(p%15=1 ∨ p%15=7 ∨ p%15=13))).card ≤
      c.factorization 3+c.factorization 5+4 := by
  let A := S.filter (fun q => 3∣1+q)
  let B := S.filter (fun q => 5∣1+q)
  have h3 : A.card ≤ c.factorization 3+1 := residue_budget Nat.prime_three (by decide) cp prime bal
  have h5 : B.card ≤ c.factorization 5+1 := residue_budget (by decide : Nat.Prime 5) (by decide) cp prime bal
  have sub : S.filter (fun p => ¬(p%15=1 ∨ p%15=7 ∨ p%15=13)) ⊆ ({3,5} ∪ A) ∪ B := by
    intro p hp
    obtain ⟨pm,irr⟩ := mem_filter.mp hp
    have tab : ∀ k : Fin 15, k.val%3=0 ∨ k.val%5=0 ∨ k.val%3=2 ∨ k.val%5=4 ∨
        k.val=1 ∨ k.val=7 ∨ k.val=13 := by decide
    have t := tab ⟨p%15,Nat.mod_lt _ (by decide)⟩
    simp only [Nat.mod_mod_of_dvd p (by decide : 3∣15),Nat.mod_mod_of_dvd p (by decide : 5∣15)] at t
    rcases t with h | h | h | h | h
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime p pm)).mp (Nat.dvd_of_mod_eq_zero h)
      simp [←eq]
    · have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (prime p pm)).mp (Nat.dvd_of_mod_eq_zero h)
      simp [←eq]
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨pm,by omega⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨pm,by omega⟩)
    · exact (irr h).elim
  have c2 : ({3,5}:Finset ℕ).card=2 := by decide
  have e := card_le_card sub
  have e1 := card_union_le ({3,5}:Finset ℕ) A
  have e2 := card_union_le (({3,5}:Finset ℕ) ∪ A) B
  omega

/-- All regular pure links move monotonically through three residue classes. -/
theorem transition {p r : ℕ} (pp : p%15=1 ∨ p%15=7 ∨ p%15=13)
    (rr : r%15=1 ∨ r%15=7 ∨ r%15=13) (edge : ordCompl[2] (r+1)=p) :
    (p%15=1 ∧ r%15=1) ∨ (p%15=1 ∧ r%15=7) ∨
    (p%15=7 ∧ r%15=13) ∨ (p%15=13 ∧ r%15=13) := by
  have fac := Nat.ordProj_mul_ordCompl_eq_self (r+1) 2
  change 2^(r+1).factorization 2 * ordCompl[2] (r+1)=r+1 at fac
  rw [edge] at fac
  have powers (k : ℕ) : 2^k%15=1 ∨ 2^k%15=2 ∨ 2^k%15=4 ∨ 2^k%15=8 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h|h|h|h <;> rw [h] <;> decide
  have red := congrArg (· % 15) fac
  change (2^(r+1).factorization 2*p)%15=(r+1)%15 at red
  rw [Nat.mul_mod,Nat.add_mod] at red
  rcases powers ((r+1).factorization 2) with h|h|h|h <;>
    rcases pp with hp|hp|hp <;> rcases rr with hr|hr|hr <;>
    rw [h,hp,hr] at red <;> norm_num at red <;> simp [hp,hr]

end PureDyadicLinks

namespace PureDyadicLinks
open Finset

theorem edge_cover {a c u X Y W : ℕ} {S : Finset ℕ} (cp : 0<c)
    (prime : ∀p∈S, p.Prime) (bal : u*(∏p∈S,(1+p))=(2*(2^a*c))*∏p∈S,p)
    (station1 : (S.filter (fun p => p%15=1 ∧ ∃ r∈S, r%15=1 ∧ ordCompl[2] (r+1)=p)).card ≤ X)
    (station13 : (S.filter (fun p => p%15=13 ∧ ∃ r∈S, r%15=13 ∧ ordCompl[2] (r+1)=p)).card ≤ Y)
    (terminals : (S.filter (fun r => (r%15=7 ∨ r%15=13) ∧
      (r∣u ∨ ∃ q∈S, r∣1+q ∧ ordCompl[2] (q+1)≠r) ∧
      ∃ p∈S, ordCompl[2] (r+1)=p ∧ (p%15=1 ∨ p%15=7) ∧ p%15≠r%15)).card ≤ W) :
    (S.filter (fun p => ∃r∈S, 2*p≤r+1 ∧ ordCompl[2] (r+1)=p)).card ≤
      X+3*Y+2*W+4*(c.factorization 3+c.factorization 5+4) := by
  classical
  let f := fun r : ℕ => ordCompl[2] (r+1)
  let reg := fun r : ℕ => r%15=1 ∨ r%15=7 ∨ r%15=13
  let Z := S.filter fun r => ¬reg r
  let A := S.filter fun p => p%15=1 ∧ ∃r∈S, r%15=1 ∧ f r=p
  let B := S.filter fun p => p%15=13 ∧ ∃r∈S, r%15=13 ∧ f r=p
  let T := S.filter fun r => (r%15=7 ∨ r%15=13) ∧
    (r∣u ∨ ∃q∈S, r∣1+q ∧ f q≠r) ∧ ∃p∈S, f r=p ∧ (p%15=1 ∨ p%15=7) ∧ p%15≠r%15
  let K := (B ∪ T) ∪ Z.image f
  let D := (A ∪ B) ∪ (Z ∪ Z.image f)
  change A.card ≤ X at station1
  change B.card ≤ Y at station13
  change T.card ≤ W at terminals
  have exceptional : Z.card ≤ _ := bad_count cp prime bal
  have step {p r : ℕ} (pm : p∈S) (rm : r∈S) (edge : f r=p)
      (pc : p%15=1 ∨ p%15=7) (rc : r%15=7 ∨ r%15=13) (diff : p%15≠r%15) :
      r∈K ∨ ∃s∈S, reg s ∧ f s=r := by
    by_cases parent : ∃s∈S, f s=r
    · obtain ⟨s,sm,e⟩ := parent
      by_cases good : reg s
      · exact Or.inr ⟨s,sm,good,e⟩
      · exact Or.inl (mem_union_right _ (mem_image.mpr ⟨s,mem_filter.mpr ⟨sm,good⟩,e⟩))
    · left
      have div : r∣∏q∈S,q := dvd_prod_of_mem (fun q => q) rm
      have supply := dvd_mul_of_dvd_right div (2*(2^a*c))
      rw [←bal] at supply
      have source : r∣u ∨ ∃ q∈S, r∣1+q ∧ f q≠r := by
        rcases (prime r rm).dvd_mul.mp supply with h|h
        · exact Or.inl h
        · obtain ⟨q,qm,hit⟩ := ((prime r rm).prime.dvd_finsetProd_iff (fun q => 1+q)).mp h
          exact Or.inr ⟨q,qm,hit,fun e => parent ⟨q,qm,e⟩⟩
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨rm,rc,source,p,pm,edge,pc,diff⟩))
  have upper {p r : ℕ} (pm : p∈S) (rm : r∈S) (edge : f r=p)
      (pc : p%15=7) (rc : r%15=13) : r∈K := by
    rcases step pm rm edge (Or.inr pc) (Or.inr rc) (by omega) with done|⟨s,sm,good,e⟩
    · exact done
    · have tr := transition (Or.inr (Or.inr rc)) good e
      have same : s%15=13 := by omega
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨rm,rc,s,sm,same,e⟩))
  have sub : S.filter (fun p => ∃r∈S, 2*p≤r+1 ∧ f r=p) ⊆ D ∪ (K.image f ∪ (K.image f).image f) := by
    intro p hp
    obtain ⟨pm,r,rm,_,edge⟩ := mem_filter.mp hp
    by_cases preg : reg p
    · by_cases rreg : reg r
      · rcases transition preg rreg edge with ⟨pc,rc⟩|⟨pc,rc⟩|⟨pc,rc⟩|⟨pc,rc⟩
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨pm,pc,r,rm,rc,edge⟩)))
        · rcases step pm rm edge (Or.inl pc) (Or.inl rc) (by omega) with done|⟨s,sm,good,e⟩
          · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨r,done,edge⟩))
          · have tr := transition (Or.inr (Or.inl rc)) good e
            have top := upper rm sm e rc (by omega)
            exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨r,mem_image.mpr ⟨s,top,e⟩,edge⟩))
        · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨r,upper pm rm edge pc rc,edge⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨pm,pc,r,rm,rc,edge⟩)))
      · exact mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨rm,rreg⟩,edge⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨pm,preg⟩)))
  have kbound : K.card ≤ Y+W+Z.card := (card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add station13 terminals)) card_image_le)
  have dbound : D.card ≤ X+Y+(Z.card+Z.card) := (card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add station1 station13))
      ((card_union_le ..).trans (Nat.add_le_add_left card_image_le Z.card)))
  have ends : (K.image f ∪ (K.image f).image f).card ≤ K.card+K.card := (card_union_le ..).trans
    (Nat.add_le_add card_image_le (card_image_le.trans card_image_le))
  have total := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add dbound ends))
  change (S.filter (fun p => ∃r∈S, 2*p≤r+1 ∧ f r=p)).card ≤ _
  omega

end PureDyadicLinks

namespace PureDyadicLinks
open Finset

theorem sixteen_mod (k : ℕ) : 16^k%15=1 := by
  induction k with
  | zero => decide
  | succ k h => rw [pow_succ,Nat.mul_mod,h]

/-- A regular stationary link has one of two explicit multipliers. -/
theorem stationary_power {p r : ℕ} (edge : ordCompl[2] (r+1)=p) :
    (p%15=1 → r%15=1 → ∃ j, r+1=2*16^j*p) ∧
    (p%15=13 → r%15=13 → ∃ j, r+1=8*16^j*p) := by
  let k := (r+1).factorization 2
  have h := Nat.ordProj_mul_ordCompl_eq_self (r+1) 2
  change 2^k * ordCompl[2] (r+1)=r+1 at h
  rw [edge] at h
  have split : 2^k = 2^(k%4)*16^(k/4) := by
    conv_lhs => rw [←Nat.mod_add_div k 4]
    rw [pow_add,pow_mul]; rfl
  rw [split] at h
  have rem := Nat.mod_lt k (by decide : 0<4)
  have red := congrArg (·%15) h
  change ((2^(k%4)*16^(k/4))*p)%15=(r+1)%15 at red
  rw [Nat.mul_mod,Nat.mul_mod (2^(k%4)) (16^(k/4)),sixteen_mod,Nat.add_mod] at red
  constructor
  · intro pc rc
    have n : k%4=1 := by
      rw [pc,rc] at red
      interval_cases k%4 <;> norm_num at *
    exact ⟨k/4,by simpa only [n,pow_one] using h.symm⟩
  · intro pc rc
    have n : k%4=3 := by
      rw [pc,rc] at red
      interval_cases k%4 <;> norm_num at *
    exact ⟨k/4,by simpa only [n,show (2:ℕ)^3=8 by decide] using h.symm⟩

theorem one_source {c a u p : ℕ} {S : Finset ℕ} (cp : 0<c)
    (prime : ∀r∈S,r.Prime) (pp : p.Prime) (pt : p≠2) (pc : ¬p∣c)
    (bal : u*(∏q∈S,(1+q))=(2*(2^a*c))*∏q∈S,q)
    {r s : ℕ} (rm : r∈S) (sm : s∈S)
    (re : ordCompl[2] (r+1)=p) (se : ordCompl[2] (s+1)=p) : r=s := by
  have card := residue_budget pp pt cp prime bal
  rw [Nat.factorization_eq_zero_of_not_dvd pc,zero_add] at card
  have dvd {x : ℕ} (e : ordCompl[2] (x+1)=p) : p∣1+x := by
    rw [add_comm 1 x,←e]
    exact Nat.ordCompl_dvd _ _
  exact card_le_one.mp card _ (mem_filter.mpr ⟨rm,dvd re⟩) _ (mem_filter.mpr ⟨sm,dvd se⟩)

theorem size_edge {p r : ℕ} (rp : r.Prime) (rt : r≠2) (pp : p.Prime) (pt : p≠2)
    (e : ordCompl[2] (r+1)=p) : 2*p≤r+1 := by
  have hit : p∣r+1 := e ▸ Nat.ordCompl_dvd _ _
  have ev : 2∣r+1 := by have := rp.eq_two_or_odd.resolve_left rt; omega
  have cop := (Nat.coprime_primes Nat.prime_two pp).mpr pt.symm
  exact Nat.le_of_dvd (Nat.succ_pos _) (cop.mul_dvd_of_dvd_of_dvd ev hit)

theorem pure16 {p r k : ℕ} (odd : ¬2∣p) :
    (r+1=2*16^k*p ∨ r+1=8*16^k*p) → ordCompl[2] (r+1)=p := by
  have eq (j : ℕ) : (2^j*16^k)*p=2^(j+4*k)*p := by rw [pow_add,pow_mul]; rfl
  have c1 : 2*16^k*p = 2^(1+4*k)*p := by simpa only [pow_one] using eq 1
  have c3 : 8*16^k*p = 2^(3+4*k)*p := by simpa only [show (2:ℕ)^3=8 by decide] using eq 3
  rintro (h|h)
  · rw [h.trans c1]; exact Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two odd
  · rw [h.trans c3]; exact Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two odd

end PureDyadicLinks

namespace PureDyadicLinks

/-- If the endpoints of a stationary link are both close to the fixed point
of x ↦ m*x-1 at 5, its sixteen-power index must be correspondingly divisible. -/
theorem stationary_depth {p r m j d : ℕ} (mult : m=2 ∨ m=8)
    (edge : r+1=m*16^j*p) (before : (m-1)*p ≡ 1 [MOD 5^(d+1)])
    (after : (m-1)*r ≡ 1 [MOD 5^(d+1)]) : 5^d ∣ j := by
  by_cases zero : j=0
  · simp [zero]
  let N := 5^(d+1)
  have mp : 0 < m := by omega
  have finish : (m-1)*(r+1) ≡ m [MOD N] := by
    simpa only [mul_add,mul_one,show 1+(m-1)=m by omega] using after.add_right (m-1)
  have jump : m*16^j ≡ m*1 [MOD N] := by
    rw [mul_one]
    calc
      m*16^j ≡ (m*16^j)*((m-1)*p) [MOD N] := by simpa only [mul_one] using (before.mul_left (m*16^j)).symm
      _ = (m-1)*(r+1) := by rw [edge]; ring
      _ ≡ m [MOD N] := finish
  have cm : Nat.Coprime 5 m := by rcases mult with rfl|rfl <;> decide
  have residue := Nat.ModEq.cancel_left_of_coprime (cm.pow_left (d+1)) jump
  have div : N∣16^j-1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp residue.symm
  have fp : Nat.Prime 5 := by decide
  have val := (fp.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide : 1<(16:ℕ)) zero))).mp div
  have : Fact (Nat.Prime 5) := ⟨fp⟩
  have fifteen : padicValNat 5 (16-1)=1 := by
    rw [←Nat.factorization_def _ fp]
    change (3*5:ℕ).factorization 5=1
    rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣3),zero_add,fp.factorization]
    simp
  have lift : (16^j-1).factorization 5=1+j.factorization 5 := by
    have h := padicValNat.pow_sub_pow (by decide : Odd 5) (by decide : 1<16) (by decide : 5∣16-1)
      (by decide : ¬5∣16) zero
    simpa only [one_pow, Nat.factorization_def _ fp,fifteen] using h
  exact (fp.pow_dvd_iff_le_factorization zero).mpr (by omega)

end PureDyadicLinks

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R2
open Finset PureDyadicLinks
open scoped Classical

/-- The first stationary class has multipliers twice a power of sixteen. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∃ bound : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      (S.filter (fun p => p%15=1 ∧ ∃ r∈S, ∃ k : ℕ, r+1=2*16^k*p)).card ≤ bound

/-- The second stationary class has multipliers eight times a power of sixteen. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∃ bound : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      (S.filter (fun p => p%15=13 ∧ ∃ r∈S, ∃ k : ℕ, r+1=8*16^k*p)).card ≤ bound

/-- A change of residue class terminates at a factor of the fixed or binary seed,
or at an odd prime supplied inside a larger odd cofactor. Count only such terminal
primes that already have a pure child of a different regular residue. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∃ bound : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      (S.filter (fun r => (r%15=7 ∨ r%15=13) ∧
      (r∣u ∨ ∃ q∈S, r∣1+q ∧ ordCompl[2] (q+1)≠r) ∧
      ∃ p∈S, ordCompl[2] (r+1)=p ∧ (p%15=1 ∨ p%15=7) ∧ p%15≠r%15)).card ≤ bound

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 c odd powerful one nine big
  obtain ⟨X,s1⟩ := h1 c odd powerful one nine big
  obtain ⟨Y,s2⟩ := h2 c odd powerful one nine big
  obtain ⟨W,s3⟩ := h3 c odd powerful one nine big
  refine ⟨X+3*Y+2*W+4*(c.factorization 3+c.factorization 5+4),?_⟩
  intro a S b u ha hs sub prime bal ledger
  apply edge_cover (by omega : 0<c) (fun p pm => (prime p pm).1) bal
  · apply le_trans (card_le_card ?_) (s1 a S ha hs sub prime bal ledger)
    intro p hp
    obtain ⟨pm,pc,r,rm,rc,e⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨pm,pc,r,rm,(stationary_power e).1 pc rc⟩
  · apply le_trans (card_le_card ?_) (s2 a S ha hs sub prime bal ledger)
    intro p hp
    obtain ⟨pm,pc,r,rm,rc,e⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨pm,pc,r,rm,(stationary_power e).2 pc rc⟩
  · exact s3 a S ha hs sub prime bal ledger

/-- The original target bounds all three restricted counts, including the
terminal count, since two different suppliers cannot have the same simple child. -/
theorem necessary (old : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R1.H1) : H1 ∧ H2 ∧ H3 := by
  have bounds (c : ℕ) (odd : Odd c) (powerful : ∀p∈c.primeFactors, 2≤c.factorization p)
      (one : c.primeFactors.card=1) (nine : c≠9) (big : 25≤c) := old c odd powerful one nine big
  refine ⟨?_,?_,?_⟩
  all_goals
    intro c odd powerful one nine big
    obtain ⟨N,le⟩ := bounds c odd powerful one nine big
    refine ⟨N,?_⟩
    intro a S b u ha hs sub prime bal ledger
    let E := S.filter (fun p => ∃r∈S, 2*p≤r+1 ∧ ordCompl[2] (r+1)=p)
    have limit : E.card ≤ N := le a S ha hs sub prime bal ledger
    have nt (p) (pm : p∈S) : p≠2 := by have low := (mem_Icc.mp (sub pm)).1; omega
    have edge {p r} (pm : p∈S) (rm : r∈S) (e : ordCompl[2] (r+1)=p) : p∈E :=
      mem_filter.mpr ⟨pm,r,rm,size_edge (prime r rm).1 (nt r rm) (prime p pm).1 (nt p pm) e,e⟩
    apply le_trans _ limit
  · apply card_le_card
    intro p h
    obtain ⟨pm,_,r,rm,k,e⟩ := mem_filter.mp h
    have od := Nat.not_even_iff_odd.mpr ((prime p pm).1.odd_of_ne_two (nt p pm))
    exact edge pm rm (pure16 (fun h => od (even_iff_two_dvd.mpr h)) (Or.inl e))
  · apply card_le_card
    intro p h
    obtain ⟨pm,_,r,rm,k,e⟩ := mem_filter.mp h
    have od := Nat.not_even_iff_odd.mpr ((prime p pm).1.odd_of_ne_two (nt p pm))
    exact edge pm rm (pure16 (fun h => od (even_iff_two_dvd.mpr h)) (Or.inr e))
  · apply card_le_card_of_injOn (fun r => ordCompl[2] (r+1))
    · intro r hr
      obtain ⟨rm,_,_,p,pm,e,_,_⟩ := mem_filter.mp hr
      change ordCompl[2] (r+1) ∈ E
      rw [e]; exact edge pm rm e
    · intro r hr s hs' eq
      obtain ⟨rm,_,_,p,pm,re,_,_⟩ := mem_filter.mp hr
      have sm := (mem_filter.mp hs').1
      have pc : ¬p∣c := fun d => (prime p pm).2 (dvd_mul_of_dvd_right d (2^a))
      exact one_source (by omega : 0<c) (fun q hq => (prime q hq).1) (prime p pm).1
        (nt p pm) pc bal rm sm re (eq.symm.trans re)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R2
