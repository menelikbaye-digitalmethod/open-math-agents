import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H1
-- Credit: @Pixelstorm44

/-!
# Large simple prime factors in two marked shifts

A prime divisor of a binary power plus one cannot be 7 modulo 8: in this
class 2 is a quadratic residue and -1 is a nonresidue. Each marked shift
therefore equals a divisor of 4c times the product of its simple support
primes. The two sets of simple primes are disjoint and avoid the seed.
Together the two coefficients times gcd(2^a+1,c) divide 16c.
If all simple factors on one side are at most K, that shift is at most
4c K!. It suffices to bound the smaller of one simple factor on each side,
first for two affine prime values and then when either product branches.

The odd-part balance and squarefreeness lemmas come from the registered
reductions by @eltociear and @DPS0340.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R2

open Finset

private theorem seed_residue {p a : ℕ} (hp : p.Prime)
    (hd : p ∣ 2^a+1) : ¬ 8 ∣ 1+p := by
  let : Fact p.Prime := ⟨hp⟩
  intro h
  have h7 : p%8 = 7 := by omega
  have hs := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).2 (Or.inr h7)
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have neg : (2 : ZMod p)^a = -1 := by linear_combination hz
  have hneg : IsSquare (-1 : ZMod p) := neg ▸ hs.pow a
  have := ZMod.exists_sq_eq_neg_one_iff.mp hneg
  omega

/-- Remove every unused simple prime and cap the power of two at four. -/
private theorem ledger {p a c : ℕ} {S : Finset ℕ}
    (prime : ∀ q ∈ S, Nat.Prime q) (hc : 0 < c)
    (no8 : ¬ 8 ∣ 1+p) (source : 1+p ∣ 2^(a+1)*c*(∏ q ∈ S,q)) :
    ∃ d : ℕ, d ∣ 4*c ∧ 1+p = d*(∏ q ∈ S.filter (fun q => q ∣ 1+p), q) := by
  classical
  let T := S.filter fun q => q ∣ 1+p
  let U := S.filter fun q => ¬ q ∣ 1+p
  have split : (∏ q ∈ T, q)*(∏ q ∈ U,q) = ∏ q ∈ S,q :=
    Finset.prod_filter_mul_prod_filter_not S _ _
  have cop : Nat.Coprime (1+p) (∏ q ∈ U,q) := Nat.coprime_prod_right_iff.mpr (by
    intro q hq
    obtain ⟨hq,hn⟩ := mem_filter.mp hq
    exact ((prime q hq).coprime_iff_not_dvd.mpr hn).symm)
  rw [← split, ← Nat.mul_assoc] at source
  have short := cop.dvd_of_dvd_mul_right source
  have tp : 0 < ∏ q ∈ T,q := prod_pos (fun q hq => (prime q (mem_filter.mp hq).1).pos)
  have small : 1+p ∣ 4*c*(∏ q ∈ T,q) := by
    apply (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mp
    intro q
    by_cases hq : q = 2
    · subst q
      have cap : (1+p).factorization 2 ≤ 2 := by
        by_contra! hf
        exact no8 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).2 (show 3 ≤ _ by omega))
      have four : 4 ∣ 4*c*(∏ q ∈ T,q) := (dvd_mul_right 4 c).trans (dvd_mul_right _ _)
      exact cap.trans ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).1
        (show 2^2 ∣ _ from four))
    · have bound := (Nat.factorization_le_iff_dvd (by omega) (by positivity)).2 short q
      simp [Nat.factorization_mul, Nat.factorization_pow, Nat.prime_two.factorization, hq,
        tp.ne',hc.ne'] at bound ⊢
      omega
  have div : (∏ q ∈ T,q) ∣ 1+p := by
    apply Finset.prod_primes_dvd
    · exact fun q hq => (prime q (mem_filter.mp hq).1).prime
    · exact fun q hq => (mem_filter.mp hq).2
  obtain ⟨d,hd⟩ := div
  refine ⟨d,?_, by simpa [Nat.mul_comm] using hd⟩
  rw [hd, Nat.mul_comm (∏ q ∈ T,q) d] at small
  exact Nat.dvd_of_mul_dvd_mul_right tp small

private theorem large_factor {T : Finset ℕ} {c d p K : ℕ} (hc : 0 < c)
    (pos : ∀ q ∈ T, 0 < q) (hd : d ∣ 4*c) (hit : 1+p = d*∏ q ∈ T,q)
    (large : 4*c*K.factorial < p) : ∃ x ∈ T, K < x := by
  by_contra! bounded
  have sub : T ⊆ Ico 1 (K+1) := fun q hq => mem_Ico.mpr ⟨pos q hq, by have := bounded q hq; omega⟩
  have dvd := prod_dvd_prod_of_subset T (Ico 1 (K+1)) (fun q => q) sub
  rw [prod_Ico_id_eq_factorial] at dvd
  have := Nat.mul_le_mul (Nat.le_of_dvd (by positivity) hd) (Nat.le_of_dvd (Nat.factorial_pos K) dvd)
  omega

/-- A simple support prime can be spent at only one place in the odd balance. -/
private theorem independent {p r a c : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (low : ∀ q ∈ S, 3 ≤ q) (pm : p ∈ S) (rm : r ∈ S) (ne : p ≠ r)
    (oddLedger : (2^a+1)*(∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S,q) :
    let T := S.filter fun q => q ∣ 1+p
    let U := S.filter fun q => q ∣ 1+r
    Disjoint T U ∧ ∀ x ∈ T ∪ U, ¬ x ∣ 2^a+1 := by
  classical
  intro T U
  have noSquare (x : ℕ) (hx : x ∈ S) :
      ¬ x*x ∣ (2^a+1)*(∏ q ∈ S, ordCompl[2] (1+q)) := by
    have cop := (hS x hx).1.coprime_iff_not_dvd.mpr (fun h => (hS x hx).2 (dvd_mul_of_dvd_right h _))
    have sf := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.squarefree_prod_primes
      (fun q hq => (hS q hq).1)
    intro h
    exact (hS x hx).1.not_isUnit (sf x ((cop.mul_left cop).dvd_of_dvd_mul_left (h.trans oddLedger)))
  have oddDvd (x s : ℕ) (hx : x ∈ S) (hd : x ∣ 1+s) : x ∣ ordCompl[2] (1+s) := by
    apply Nat.dvd_ordCompl_of_dvd_not_dvd hd
    intro h
    have := ((hS x hx).1.dvd_iff_eq (by decide : 2 ≠ 1)).mp h
    have := low x hx
    omega
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨xm,xp⟩ := mem_filter.mp hx
    have xr := (mem_filter.mp hy).2
    apply noSquare x xm
    apply dvd_mul_of_dvd_right
    have rr := mem_erase.mpr ⟨ne.symm,rm⟩
    rw [← Finset.mul_prod_erase S _ pm, ← Finset.mul_prod_erase (S.erase p) _ rr, ← mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (oddDvd x p xm xp) (oddDvd x r xm xr)) _
  · intro x hx seed
    obtain ⟨s,sm,xs⟩ : ∃ s ∈ S, x ∈ S ∧ x ∣ 1+s := by
      rcases mem_union.mp hx with h | h
      · exact ⟨p,pm,mem_filter.mp h⟩
      · exact ⟨r,rm,mem_filter.mp h⟩
    exact noSquare x xs.1 (Nat.mul_dvd_mul seed ((oddDvd x s xs.1 xs.2).trans
      (dvd_prod_of_mem (fun q : ℕ => ordCompl[2] (1+q)) sm)))

/-- The common part of the seed and c is already spent before either shift is counted. -/
private theorem paired {a c p r d e : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c) (low : ∀ q ∈ S, 3 ≤ q)
    (pm : p ∈ S) (rm : r ∈ S) (ne : p ≠ r)
    (oddLedger : (2^a+1)*(∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S,q)
    (pd : ¬8 ∣ 1+p) (rd : ¬8 ∣ 1+r)
    (dc : d ∣ 4*c) (ec : e ∣ 4*c) (dp : d ∣ 1+p) (er : e ∣ 1+r) :
    Nat.gcd (2^a+1) c * (d*e) ∣ 16*c := by
  let g := Nat.gcd (2^a+1) c
  have strip (v : ℕ) (nv : ¬8 ∣ 1+v) : 1+v ∣ 4*ordCompl[2] (1+v) := by
    have cap : (1+v).factorization 2 ≤ 2 := by
      by_contra! hf
      exact nv ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).2 (show 3 ≤ _ by omega))
    have h := Nat.mul_dvd_mul_right (pow_dvd_pow (2:ℕ) cap) (ordCompl[2] (1+v))
    change ordProj[2] (1+v) * ordCompl[2] (1+v) ∣ 4*ordCompl[2] (1+v) at h
    rwa [Nat.ordProj_mul_ordCompl_eq_self] at h
  have rr := mem_erase.mpr ⟨ne.symm,rm⟩
  have take2 : ordCompl[2] (1+p)*ordCompl[2] (1+r) ∣ ∏ q ∈ S, ordCompl[2] (1+q) := by
    rw [← mul_prod_erase S _ pm, ← mul_prod_erase (S.erase p) _ rr, ← mul_assoc]
    exact dvd_mul_right _ _
  have consume := (Nat.mul_dvd_mul (Nat.gcd_dvd_left (2^a+1) c) take2).trans oddLedger
  have heds := Nat.mul_dvd_mul (dp.trans (strip p pd)) (er.trans (strip r rd))
  have heds' : d*e ∣ 16*(ordCompl[2] (1+p)*ordCompl[2] (1+r)) := by
    convert heds using 1 <;> ring
  have total : g*(d*e) ∣ (16*c)*(∏ q ∈ S,q) := by
    have t := Nat.mul_dvd_mul_left g heds'
    rw [Nat.mul_left_comm g 16] at t
    exact (t.trans (Nat.mul_dvd_mul_left 16 consume)).trans (by rw [Nat.mul_assoc])
  have cop : Nat.Coprime (g*(d*e)) (∏ q ∈ S,q) := Nat.coprime_prod_right_iff.mpr (by
    intro q hq
    have qp := (hS q hq).1
    have co := qp.coprime_iff_not_dvd.mpr (fun h => (hS q hq).2 (dvd_mul_of_dvd_right h _))
    have co2 : Nat.Coprime q 2 := qp.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      have := low q hq
      omega)
    have co4 : Nat.Coprime q (4*c) := (co2.pow_right 2).mul_right co
    exact ((co.coprime_dvd_right (Nat.gcd_dvd_right _ _)).mul_right
      ((co4.coprime_dvd_right dc).mul_right (co4.coprime_dvd_right ec))).symm)
  exact cop.dvd_of_dvd_mul_right total


/-- Two affine prime values with slopes dividing the fixed integer 4c. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = 2*b*(∏ q ∈ S,q) →
      ∀ d e x y : ℕ, d ∣ 4*c → e ∣ 4*c → Nat.gcd (2^a+1) c * (d*e) ∣ 16*c →
        (¬d.Coprime c ∨ ¬e.Coprime c) →
        x ∈ S → y ∈ S → x ≠ y → ¬x ∣ 2^a+1 → ¬y ∣ 2^a+1 →
        let p := d*x-1
        let r := e*y-1
        p ∈ S → r ∈ S → p ≠ r → 3 < p → 3 < r → p*r ∣ 2^a+1 → min x y ≤ K

/-- At least one of the two disjoint products uses two or more simple primes. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = 2*b*(∏ q ∈ S,q) →
      ∀ (d e : ℕ) (T U : Finset ℕ), d ∣ 4*c → e ∣ 4*c → Nat.gcd (2^a+1) c * (d*e) ∣ 16*c →
        (¬d.Coprime c ∨ ¬e.Coprime c) →
        T ⊆ S → U ⊆ S → Disjoint T U → (∀ z ∈ T ∪ U, ¬z ∣ 2^a+1) →
        (2 ≤ T.card ∨ 2 ≤ U.card) →
        let p := d*(∏ q ∈ T,q)-1
        let r := e*(∏ q ∈ U,q)-1
        p ∈ S → r ∈ S → p ≠ r → 3 < p → 3 < r → p*r ∣ 2^a+1 →
        ∀ x ∈ T, ∀ y ∈ U, min x y ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H1 := by
  classical
  intro linear branch c hc powerful
  obtain ⟨L,hL⟩ := linear c hc powerful
  obtain ⟨M,hM⟩ := branch c hc powerful
  let K := max L M
  refine ⟨4*c*K.factorial, ?_⟩
  intro a S b u ha hcard range support balance p r pp rp seeds pm rm ne pl rl _ _ hit
  let T := S.filter fun q => q ∣ 1+p
  let U := S.filter fun q => q ∣ 1+r
  have primes := fun q hq => (support q hq).1
  have factors (v : ℕ) (mem : v ∈ S) (dv : v ∣ 2^a+1) :=
    ledger primes hc.pos (seed_residue (primes v mem) dv) (by
      have h := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q : ℕ => 1+q) mem) u
      rw [balance] at h
      simpa only [b,pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h)
  obtain ⟨d,hd,decomp⟩ := factors p pm ((dvd_mul_right p r).trans seeds)
  obtain ⟨e,he,ecomp⟩ := factors r rm ((dvd_mul_left r p).trans seeds)
  change 1+p = d*∏ q ∈ T,q at decomp
  change 1+r = e*∏ q ∈ U,q at ecomp
  have low := fun q hq => (mem_Icc.mp (range (show q ∈ S from hq))).1
  obtain ⟨disj,avoid⟩ := independent support low pm rm ne
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S balance)
  change Disjoint T U at disj
  change ∀ x ∈ T ∪ U, ¬x ∣ 2^a+1 at avoid
  have core (V : Finset ℕ) (sub : V ⊆ S) : Nat.Coprime (∏ q ∈ V,q) c :=
    Nat.coprime_prod_left_iff.mpr (fun q hq => (primes q (sub hq)).coprime_iff_not_dvd.mpr
      (fun h => (support q (sub hq)).2 (dvd_mul_of_dvd_right h _)))
  have Ts : T ⊆ S := filter_subset _ _
  have Us : U ⊆ S := filter_subset _ _
  have ch : ¬d.Coprime c ∨ ¬e.Coprime c := by
    rw [decomp,ecomp] at hit
    rcases hit with h | h
    · exact Or.inl (fun hd => h (hd.mul_left (core T Ts)))
    · exact Or.inr (fun he => h (he.mul_left (core U Us)))
  have joint := paired support low pm rm ne
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S balance)
    (seed_residue pp ((dvd_mul_right p r).trans seeds))
    (seed_residue rp ((dvd_mul_left r p).trans seeds)) hd he
    (decomp ▸ dvd_mul_right _ _) (ecomp ▸ dvd_mul_right _ _)
  by_contra! lt
  obtain ⟨x,xm,xl⟩ := large_factor hc.pos (fun q hq => (primes q (Ts hq)).pos)
    hd decomp (lt_min_iff.mp lt).1
  obtain ⟨y,ym,yl⟩ := large_factor hc.pos (fun q hq => (primes q (Us hq)).pos)
    he ecomp (lt_min_iff.mp lt).2
  have xy : x ≠ y := fun h => (Finset.disjoint_left.mp disj) xm (h ▸ ym)
  by_cases fork : 2 ≤ T.card ∨ 2 ≤ U.card
  · have bound := hM a S ha hcard range support balance d e T U hd he joint ch Ts Us disj avoid fork
    dsimp only at bound
    rw [←decomp,←ecomp] at bound
    have lim := bound (by simpa using pm) (by simpa using rm) (by simpa using ne)
        (by simpa using pl) (by simpa using rl) (by simpa using seeds) x xm y ym
    dsimp [K] at xl yl
    omega
  · have singleton (V : Finset ℕ) (z : ℕ) (zm : z ∈ V) (lim : ¬ 2 ≤ V.card) : V = {z} := by
      obtain ⟨v,hv⟩ := card_eq_one.mp (show V.card = 1 by have := card_pos.mpr ⟨z,zm⟩; omega)
      simpa [hv] using (show v = z from (mem_singleton.mp (hv ▸ zm)).symm)
    have tx := singleton T x xm (fun h => fork (Or.inl h))
    have uy := singleton U y ym (fun h => fork (Or.inr h))
    simp [tx] at decomp
    simp [uy] at ecomp
    have bound := hL a S ha hcard range support balance d e x y hd he joint ch (Ts xm) (Us ym) xy
      (avoid x (mem_union_left _ xm)) (avoid y (mem_union_right _ ym))
    dsimp only at bound
    rw [←decomp,←ecomp] at bound
    have lim := bound (by simpa using pm) (by simpa using rm) (by simpa using ne)
      (by simpa using pl) (by simpa using rl) (by simpa using seeds)
    dsimp [K] at xl yl
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R2
