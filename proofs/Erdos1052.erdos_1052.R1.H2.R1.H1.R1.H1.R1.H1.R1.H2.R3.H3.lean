import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3

/-! In the exponent-seven balance, the two endpoints 1291 and 10663
reserve four small primes for their shifts. If 13 is absent, the remaining
support below 512 has insufficient product. The endpoint constraints are
from drdedge PR 44080. The stripped equation follows futurum-dev PR 43597.
The weighted path and tail arguments use the merged Graham reductions. -/

/-! The normalized exponent-seven problem. Stripping and valuation arguments
are reused from futurum-dev reduction PR 43597. -/
namespace X1Seven
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem stripped_seven {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^7)*∏ p ∈ P,(p+1) = 2^(a+1)*3^7*∏ p ∈ P,p) :
    let T := P \ {23,137,547}
    (2^a+1)*256*∏ p ∈ T,(p+1) = 2^(a+1)*243*∏ p ∈ T,p := by
  have hK : ∀ r : ℕ, r.Prime → r ∣ 3^7 → r ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨s,_,_,_,_,_,seed,_⟩ := facts hP hK E
  have h547 := seed 547 (by norm_num) (by decide) (by decide) (by decide)
  have h137 := s 137 (by norm_num) (by decide) (by decide) 547 h547 (by decide)
  have h23 := s 23 (by norm_num) (by decide) (by decide) 137 h137 (by decide)
  have hsub : ({23,137,547} : Finset ℕ) ⊆ P := by simp [insert_subset_iff,h23,h137,h547]
  rw [← prod_sdiff (f := fun p : ℕ => p+1) hsub, ← prod_sdiff (f := fun p : ℕ => p) hsub] at E
  have hn : (∏ p ∈ ({23,137,547} : Finset ℕ),(p+1)) = 1814976 := by decide
  have hd : (∏ p ∈ ({23,137,547} : Finset ℕ),p) = 1723597 := by decide
  rw [hn,hd] at E
  dsimp only
  nlinarith only [E]

theorem stripped_budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2^a+1)*256*∏ p ∈ Q,(p+1) = 2^(a+1)*243*∏ p ∈ Q,p) :
    ∑ q ∈ Q,(q+1).factorization 3 ≤ 5 := by
  have dn : (∏ p ∈ Q, (p+1)) ∣ 2^(a+1)*243*∏ p ∈ Q,p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p+1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 243 3 = 5 := by change (3^5).factorization 3 = 5; rw [Nat.factorization_pow_self (by decide : Nat.Prime 3)]
  rw [Nat.factorization_prod_apply hd,Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  simpa [hz] using v



structure Seven (a : ℕ) (T : Finset ℕ) : Prop where
  primes : ∀ p ∈ T, p.Prime ∧ p ≠ 2
  noThree : 3 ∉ T
  excluded : ∀ p ∈ T, p ∉ ({23,137,547} : Finset ℕ)
  balance : (2^a+1)*256*(∏ p ∈ T,(p+1)) = 2^(a+1)*243*(∏ p ∈ T,p)
  budget : (∑ p ∈ T, (p+1).factorization 3) ≤ 5

end X1Seven

/-! The remaining odd factors in the stripped balance, before and after exposing a prime. -/
namespace X1Seven

open Finset

def fee (p : ℕ) := ordCompl[2] (p+1)

def capacity (u : ℕ) (s : Finset ℕ) : Prop :=
  (∏ p ∈ s, fee p) ∣ u * ∏ p ∈ s, p

theorem fee_dvd (p : ℕ) : fee p ∣ p+1 := Nat.ordCompl_dvd _ _

theorem fee_odd (p : ℕ) : (fee p).Coprime 2 :=
  (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero p)).symm

theorem fee_lt {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : fee p < p := by
  have hEven := hp.odd_of_ne_two h2
  have hdiv : 2 ∣ p+1 := even_iff_two_dvd.mp (by simpa using hEven.add_odd (by decide : Odd 1))
  have h2p : 2*fee p ∣ p+1 :=
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (fee_odd p).symm hdiv (fee_dvd p))
  have hle := Nat.le_of_dvd (Nat.succ_pos p) h2p
  have := hp.two_le
  omega

theorem capacity_root {a : ℕ} {s : Finset ℕ}
    (eqn : (2^a+1)*256*(∏ p ∈ s,(p+1)) = 2^(a+1)*243*(∏ p ∈ s,p)) :
    capacity 243 s := by
  have hdiv : (∏ p ∈ s, fee p) ∣ 2^(a+1)*(243*(∏ p ∈ s,p)) := by
    rw [← Nat.mul_assoc, ← eqn]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => fee_dvd p)).trans (dvd_mul_left _ _)
  have hc : (∏ p ∈ s, fee p).Coprime 2 := Nat.Coprime.prod_left fun p _ => fee_odd p
  exact (hc.pow_right _).dvd_of_dvd_mul_left hdiv

theorem capacity_consume {u p : ℕ} {s : Finset ℕ} (hp : p ∉ s)
    (pr : p.Prime) (p2 : p ≠ 2) (order : ∀ r ∈ s, r.Prime ∧ p < r)
    (cap : capacity u (insert p s)) :
    fee p ∣ u ∧ capacity (u / fee p * p) s := by
  unfold capacity at cap ⊢
  simp only [prod_insert hp] at cap
  have fpos : 0 < fee p := Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)
  have flt := fee_lt pr p2
  have cop {r : ℕ} (rp : r.Prime) (h : p ≤ r) : (fee p).Coprime r := by
    rw [Nat.coprime_comm]
    apply (Nat.Prime.coprime_iff_not_dvd rp).mpr
    exact fun d => (Nat.le_of_dvd fpos d).not_gt (by omega)
  have hc : (fee p).Coprime (p * ∏ r ∈ s,r) :=
    (cop pr le_rfl).mul_right (Nat.Coprime.prod_right fun r hr => cop (order r hr).1 (order r hr).2.le)
  have d := hc.dvd_of_dvd_mul_right ((dvd_mul_right (fee p) _).trans cap)
  refine ⟨d, ?_⟩
  obtain ⟨j,hj⟩ := d
  rw [hj,Nat.mul_div_cancel_left _ fpos]
  rw [hj, mul_assoc] at cap
  simpa only [mul_assoc] using (Nat.mul_dvd_mul_iff_left fpos).mp cap

end X1Seven

/-! A sound integer checker for branches of an ascending prime prefix. -/
namespace X1Seven
open Finset

structure Row where
  p : ℕ
  cost : ℕ
  mark : ℕ
  upperN : ℕ
  upperD : ℕ
  deriving DecidableEq, Repr

structure Cell where
  x : ℕ
  y : ℕ
  u : ℕ
  mask : ℕ
  deriving DecidableEq, Repr

def Cell.add (c : Cell) (r : Row) : Cell :=
  ⟨c.x*(r.p+1), c.y*r.p, c.u/r.cost*r.p, c.mask+r.mark⟩

def rise (s : Finset ℕ) := ∏ p ∈ s,(p+1)
def base (s : Finset ℕ) := ∏ p ∈ s,p
def domain (rows : List Row) := (rows.map Row.p).toFinset
def floorN := 243*2^262*511^8*2047
def floorD := 128*(2^262+1)*513^8*2048

def live (n d : ℕ) (c : Cell) : Bool :=
  decide (128*c.x ≤ 243*c.y) && decide (floorN*c.y*d ≤ floorD*c.x*n)

def walk (k : Cell → Bool) : List Row → Cell → Bool
  | [], c => !live 1 1 c || k c
  | r::rs, c => !live r.upperN r.upperD c ||
      (walk k rs c && (c.u % r.cost != 0 || walk k rs (c.add r)))

def follow (s : Finset ℕ) : List Row → Cell → Cell
  | [], c => c
  | r::rs, c => if r.p ∈ s then follow (s.erase r.p) rs (c.add r) else follow s rs c

def tableOK : List Row → Prop
  | [] => True
  | r::rs => r.cost = fee r.p ∧ (∀ q ∈ domain rs, r.p < q) ∧
      rise (domain (r::rs))*r.upperD = base (domain (r::rs))*r.upperN ∧
      0 < r.upperD ∧ (∀ q ∈ domain (r::rs), 0 < q) ∧ tableOK rs

def fits (c : Cell) (s : Finset ℕ) : Prop :=
  capacity c.u s ∧ 128*c.x*rise s ≤ 243*c.y*base s ∧ floorN*c.y*base s ≤ floorD*c.x*rise s

theorem base_pos {s : Finset ℕ} (h : ∀ p ∈ s, 0 < p) : 0 < base s := prod_pos h

theorem base_le_rise (s : Finset ℕ) : base s ≤ rise s :=
  prod_le_prod' (fun i _ => Nat.le_succ i)

theorem mass_subset {s t : Finset ℕ} (sub : s ⊆ t) :
    rise s * base t ≤ rise t * base s := by
  unfold rise base
  rw [← prod_sdiff (f := fun p : ℕ => p) sub, ← prod_sdiff (f := fun p : ℕ => p+1) sub]
  have h := base_le_rise (t \ s)
  unfold base rise at h
  simpa only [mul_comm, mul_left_comm, mul_assoc] using
    Nat.mul_le_mul_right ((∏ p ∈ s,p)*(∏ p ∈ s,(p+1))) h

theorem ratio_trans {a b c d e f : ℕ} (hd : 0 < d)
    (h1 : a*d ≤ c*b) (h2 : c*f ≤ e*d) : a*f ≤ e*b := by
  apply (mul_le_mul_iff_left₀ hd).mp
  calc
    a*f*d = (a*d)*f := by ring
    _ ≤ (c*b)*f := Nat.mul_le_mul_right _ h1
    _ = (c*f)*b := by ring
    _ ≤ (e*d)*b := Nat.mul_le_mul_right _ h2
    _ = e*b*d := by ring

theorem branch_live {c : Cell} {s : Finset ℕ} {n d : ℕ}
    (pos : 0 < base s) (h : fits c s) (cap : rise s*d ≤ n*base s) :
    live n d c = true := by
  have hi : 128*c.x ≤ 243*c.y := by
    apply (mul_le_mul_iff_left₀ pos).mp
    exact (Nat.mul_le_mul_left _ (base_le_rise s)).trans h.2.1
  simp [live,hi,show floorN*c.y*d ≤ floorD*c.x*n by
    have hh := Nat.mul_le_mul_left (floorD*c.x) cap
    apply (mul_le_mul_iff_left₀ pos).mp
    calc
      floorN*c.y*d*base s = (floorN*c.y*base s)*d := by ring
      _ ≤ (floorD*c.x*rise s)*d := Nat.mul_le_mul_right _ h.2.2
      _ = floorD*c.x*(rise s*d) := by ring
      _ ≤ floorD*c.x*(n*base s) := hh
      _ = floorD*c.x*n*base s := by ring]

theorem walk_sound (k : Cell → Bool) (rs : List Row) (c : Cell) (s : Finset ℕ)
    (tbl : tableOK rs) (sub : s ⊆ domain rs) (pr : ∀ p ∈ s, p.Prime ∧ p ≠ 2)
    (fit : fits c s) (ok : walk k rs c = true) : k (follow s rs c) = true := by
  induction rs generalizing s c with
  | nil =>
    have empty : s = ∅ := Finset.subset_empty.mp (by simpa [domain] using sub)
    subst s
    have l := branch_live (n:=1) (d:=1) (by simp [base]) fit (by simp [rise,base])
    simpa [walk,follow,l] using ok
  | cons r rs ih =>
    obtain ⟨feeEq,sort,rat,_den,pos,tbl'⟩ := tbl
    have bp := base_pos (fun p hp => pos p (sub hp))
    have md : rise s*r.upperD ≤ r.upperN*base s := by
      have m := mass_subset sub
      have cap : rise (domain (r::rs))*r.upperD ≤ r.upperN*base (domain (r::rs)) := by
        rw [rat, mul_comm]
      exact ratio_trans (base_pos pos) m cap
    have l := branch_live bp fit md
    simp only [walk,l,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at ok
    have dom : domain (r::rs) = insert r.p (domain rs) := by simp [domain]
    rw [dom] at sub
    by_cases hp : r.p ∈ s
    · let rest := s.erase r.p
      have rsSub : rest ⊆ domain rs := fun _ hx =>
        (mem_insert.mp (sub (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
      have has := pr _ hp
      have pins : insert r.p rest = s := insert_erase hp
      have cu := capacity_consume (u:=c.u) (s:=rest) (notMem_erase _ _) has.1 has.2
        (fun q hq => ⟨(pr q (mem_of_mem_erase hq)).1, sort q (rsSub hq)⟩) (pins.symm ▸ fit.1)
      have fd : c.u % r.cost = 0 := Nat.mod_eq_zero_of_dvd (feeEq.symm ▸ cu.1)
      have followOk := ok.2.resolve_left (by simpa using fd)
      have hnot : r.p ∉ rest := notMem_erase _ _
      have hu : rise s = (r.p+1)*rise rest := by rw [← pins]; simp [rise,hnot]
      have hb : base s = r.p*base rest := by rw [← pins]; simp [base,hnot]
      obtain ⟨_,hi,lo⟩ := fit
      rw [hu,hb] at hi lo
      have fit' : fits (c.add r) rest := by
        refine ⟨?_,?_,?_⟩
        · simpa [Cell.add,feeEq] using cu.2
        · simpa only [Cell.add,mul_assoc] using hi
        · simpa only [Cell.add,mul_assoc] using lo
      simpa only [follow,if_pos hp] using ih (c.add r) rest tbl' rsSub
        (fun p h => pr p (mem_of_mem_erase h)) fit' followOk
    · have sub' : s ⊆ domain rs := fun p h => (mem_insert.mp (sub h)).resolve_left
        (fun eq => hp (eq ▸ h))
      simpa only [follow,if_neg hp] using ih c s tbl' sub' pr fit ok.1

end X1Seven

/-! A truncated product bound for a unitary balance whose remaining odd denominator is a power of three. -/

namespace X1TruncatedTail

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

-- Weighted form of the path bound in the merged Graham reduction.
theorem weighted_paths (g : ℕ → ℕ) (w β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < w p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, w p ≤ β p) →
    (∀ p ∈ P, g p ∈ P → w (g p) * β p ≤ β (g p)) →
    ∏ p ∈ P, w p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      exact lt_of_lt_of_le (hpos p hp) (hβ p hp)
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ w q := (hpos q hqP).le
    have key : w q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, w p
        = w q * ∏ p ∈ P.erase q, w p :=
          (Finset.mul_prod_erase P (fun p : ℕ => w p) hqP).symm
      _ ≤ w q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL



theorem large_prime_product {a k left B v : ℕ} {T : Finset ℕ} (hB : 128 ≤ B)
    (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2) (h3 : 3 ∉ T)
    (budget : ∑ p ∈ T, (p+1).factorization 3 ≤ v)
    (E : (2^a+1)*left*∏ p ∈ T,(p+1) = 2^(a+1)*(3^k)*∏ p ∈ T,p) :
    ∏ p ∈ T.filter (fun p => B ≤ p), (1+1/(p:ℚ)) ≤
      ((((B:ℚ)+1)/((B:ℚ)-1)))^(v+3) * (2048/2047) := by
  classical
  let C : ℚ := (((B:ℚ)+1)/((B:ℚ)-1))
  let w (p : ℕ) : ℚ := if B ≤ p then 1+1/(p:ℚ) else 1
  let β (p : ℕ) : ℚ := if p = 3 then 1 else if B ≤ p then ((p:ℚ)+1)/(p-1:ℚ) else C
  have b : (2 : ℚ) ≤ B := by exact_mod_cast (by omega : 2 ≤ B)
  have hC : 1 ≤ C := by unfold C; rw [le_div_iff₀ (by linarith)]; linarith
  have cap (p : ℕ) : β p ≤ C := by
    unfold β
    split_ifs with h h
    · exact hC
    · exact B_anti (by omega) h
    · rfl
  have geone (p : ℕ) : 1 ≤ β p := by
    unfold β
    split_ifs with h h
    · rfl
    · have hp : (B : ℚ) ≤ p := by exact_mod_cast h
      rw [le_div_iff₀ (by linarith)]; linarith
    · exact hC
  have hK : ∀ r : ℕ, r.Prime → r ∣ 3^k → r ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (e := k) (by decide : Nat.Prime 3)
  obtain ⟨S1, _, S2, _⟩ := facts hT hK E
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  have child (p : ℕ) (hp : p ∈ T) (hn : g p ≠ 1) : g p ∈ T :=
    S1 _ ((hg p).2.2.1 hn).1 ((hg p).2.2.1 hn).2.1 ((hg p).2.2.1 hn).2.2 p hp (hg p).1
  have hg1 {p : ℕ} (h : g p ∈ T) : g p ≠ 1 := (hT _ h).1.ne_one
  have hgrowth (p : ℕ) (hp : p ∈ T) (hc : g p ∈ T) : 2*g p ≤ p+1 :=
    two_mul_le (hT _ hc).1 (hT _ hc).2 (hT _ hp).1 (hT _ hp).2 (hg p).1
  have hpath := weighted_paths g w β T.card T rfl (fun p _ => by dsimp [w]; split <;> positivity)
    (fun p hp hc => by have := hgrowth p hp hc; have := (hT _ hc).1.two_le; omega)
    (fun p hp p' hp' hc ee => S2 _ (hT _ hc).1 (hT _ hc).2 ((hg p).2.2.1 (hg1 hc)).2.2
      p hp p' hp' (hg p).1 (ee ▸ (hg p').1))
    (fun p hp => by
      have hn : p ≠ 3 := fun e => h3 (e ▸ hp)
      dsimp [w,β]; rw [if_neg hn]; split_ifs with h
      · exact one_add_le_B (hT p hp).1.two_le
      · exact hC)
    (fun p hp hc => by
      have hn : g p ≠ 3 := fun e => h3 (e ▸ hc)
      have hn' : p ≠ 3 := fun e => h3 (e ▸ hp)
      by_cases h : B ≤ g p
      · have hh := hgrowth p hp hc
        have hp' : B ≤ p := by omega
        simpa [w,β,hn,hn',h,hp'] using B_step (hT _ hc).1.two_le hh
      · simpa only [w,β,if_neg hn,if_neg h,one_mul] using cap p)
  let L := T.filter (fun q => g q ∉ T)
  let M (q : ℕ) := ∃ k : ℕ, q+1 = 2^k
  have subsetL : L ⊆ T := Finset.filter_subset _ _
  have m3 : β 3 = 1 := by simp [β]
  have m7 : β 7 = C := by simp [β, show ¬ B ≤ 7 by omega]
  have m31 : β 31 = C := by simp [β, show ¬ B ≤ 31 by omega]
  have m127 : β 127 = C := by simp [β, show ¬ B ≤ 127 by omega]
  have hm : ∏ q ∈ L.filter M, β q ≤ (1*C*C*C)*(2048/2047) := by
    calc
      _ ≤ (β 3 * β 7 * β 31 * β 127) * (2048/2047) := ?_
      _ = _ := by rw [m3,m7,m31,m127]
    apply mersenne_bound β _ (fun q hq => (hT q (subsetL (mem_filter.mp hq).1)).1)
      (fun q hq => (mem_filter.mp hq).2)
    · intro q hq
      have hp := subsetL (mem_filter.mp hq).1
      refine ⟨lt_of_lt_of_le zero_lt_one (geone q), ?_⟩
      have hn : q ≠ 3 := fun e => h3 (e ▸ hp)
      dsimp [β]; rw [if_neg hn]; split_ifs with h
      · rfl
      · exact B_anti (hT _ hp).1.two_le (by omega)
    · exact ⟨geone _, geone _, geone _, geone _⟩
  have hnon (q : ℕ) (hq : q ∈ L.filter (fun q => ¬ M q)) : 1 ≤ (q+1).factorization 3 := by
    obtain ⟨hqL,hnm⟩ := mem_filter.mp hq
    obtain ⟨hp,hgout⟩ := mem_filter.mp hqL
    have hgq : g q = 1 := by by_contra hn; exact hgout (child q hp hn)
    obtain ⟨k,j,_,hj,he⟩ := zleaf_form Nat.prime_three (by decide) (hT _ hp).1 (hT _ hp).2
      ((hg q).2.1 hgq) hnm
    apply Nat.prime_three.factorization_pos_of_dvd (by omega)
    rw [he]
    exact (dvd_pow_self 3 (by omega : j ≠ 0)).trans (dvd_mul_left _ _)
  have hc5 : (L.filter (fun q => ¬ M q)).card ≤ v := calc
    _ = ∑ _q ∈ L.filter (fun q => ¬ M q), 1 := by simp
    _ ≤ ∑ q ∈ L.filter (fun q => ¬ M q), (q+1).factorization 3 := sum_le_sum hnon
    _ ≤ ∑ q ∈ T, (q+1).factorization 3 := sum_le_sum_of_subset (fun q hq => subsetL (mem_filter.mp hq).1)
    _ ≤ v := budget
  have hz : ∏ q ∈ L.filter (fun q => ¬ M q), β q ≤ C^v := calc
    _ ≤ ∏ _q ∈ L.filter (fun q => ¬ M q), C :=
      prod_le_prod (fun q _ => zero_le_one.trans (geone q)) (fun q _ => cap q)
    _ = C^((L.filter (fun q => ¬ M q)).card) := by simp
    _ ≤ C^v := pow_le_pow_right₀ hC hc5
  have upper : ∏ q ∈ L, β q ≤ (1*C*C*C)*(2048/2047)*C^v := by
    rw [← prod_filter_mul_prod_filter_not L M β]
    exact mul_le_mul hm hz (prod_nonneg (fun q _ => zero_le_one.trans (geone q))) (by positivity)
  have factor : ∏ p ∈ T.filter (fun p => B ≤ p), (1+1/(p:ℚ)) = ∏ p ∈ T, w p := by
    rw [Finset.prod_filter]
  calc
    _ = _ := factor
    _ ≤ _ := hpath.trans upper
    _ = _ := by rw [pow_add]; dsimp [C]; ring

end X1TruncatedTail

/-! Both bounds on the small support follow from the exact equation and the truncated tail. -/
namespace X1Seven
open Finset

def gain (s : Finset ℕ) : ℚ := ∏ p ∈ s,(1+1/(p:ℚ))

theorem gain_one (s : Finset ℕ) : 1 ≤ gain s :=
  Finset.one_le_prod fun p _ => le_add_of_nonneg_right (by positivity)

theorem gain_eq {s : Finset ℕ} (pos : ∀ p ∈ s, 0 < p) :
    gain s = (rise s : ℚ)/(base s : ℚ) := by
  unfold gain rise base
  push_cast
  rw [← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h : (p:ℚ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
  field_simp

theorem normalized {a : ℕ} {T : Finset ℕ} (h : Seven a T) :
    (1+1/(2:ℚ)^a)*gain T = 243/128 := by
  rw [gain_eq fun p hp => (h.primes p hp).1.pos]
  have v := congrArg (Nat.cast : ℕ → ℚ) h.balance
  push_cast at v
  have bp : (base T : ℚ) ≠ 0 := by
    exact_mod_cast (base_pos fun p hp => (h.primes p hp).1.pos).ne'
  field_simp
  unfold base rise at *
  push_cast
  rw [pow_succ] at v
  linarith

theorem capacity_front {u : ℕ} {T : Finset ℕ} (pr : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hcap : capacity u T) (B : ℕ) : capacity u (T.filter (· < B)) := by
  let S := T.filter (· < B)
  let R := T.filter (fun p => ¬ p < B)
  have ssub : S ⊆ T := filter_subset _ _
  have hsplit := prod_filter_mul_prod_filter_not T (· < B) (fun p : ℕ => p)
  change (∏ p ∈ S,p)*(∏ p ∈ R,p) = ∏ p ∈ T,p at hsplit
  have hc : (∏ p ∈ S, fee p).Coprime (∏ r ∈ R,r) := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro r hr
    rw [Nat.coprime_comm]
    apply (Nat.Prime.coprime_iff_not_dvd (pr _ (mem_filter.mp hr).1).1).mpr
    intro h
    have he := Nat.le_of_dvd (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)) h
    have le := fee_lt (pr p (ssub hp)).1 (pr p (ssub hp)).2
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp hr).2
    change r ≤ fee p at he
    omega
  have hd := (prod_dvd_prod_of_subset S T fee ssub).trans hcap
  rw [← hsplit, ← mul_assoc] at hd
  exact hc.dvd_of_dvd_mul_right hd

def initial : Cell := ⟨1,1,243,0⟩

theorem front_fits {a : ℕ} {T : Finset ℕ} (ha : 262 ≤ a) (seven : Seven a T) :
    fits initial (T.filter (· < 512)) := by
  let S := T.filter (· < 512)
  let R := T.filter (fun p => 512 ≤ p)
  have cap := capacity_front seven.primes (capacity_root seven.balance) 512
  have pos : ∀ p ∈ S, 0 < p := fun p hp => (seven.primes p (mem_filter.mp hp).1).1.pos
  have den : (0:ℚ) < base S := by exact_mod_cast base_pos pos
  have hsplit : gain R*gain S = gain T := by
    simpa only [gain,R,S,not_le] using
      prod_filter_mul_prod_filter_not T (fun p => 512 ≤ p) (fun p : ℕ => 1+1/(p:ℚ))
  have h := normalized seven
  rw [← hsplit] at h
  have tail := X1TruncatedTail.large_prime_product (B := 512) (k := 5) (by decide)
    seven.primes seven.noThree seven.budget seven.balance
  have tailBound : gain R ≤ (513/511:ℚ)^8*(2048/2047) := by
    simpa only [gain,R, Nat.cast_ofNat, show (512:ℚ)+1=513 by norm_num,
      show (512:ℚ)-1=511 by norm_num] using tail
  let seed : ℚ := 1+1/(2:ℚ)^a
  have seedlo : 1 ≤ seed := le_add_of_nonneg_right (by positivity)
  have seedhi : seed ≤ 1+1/((2:ℚ)^131)^2 := by
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (by simpa only [← pow_mul] using (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha))) _
  have glo := gain_one R
  have gs := gain_one S
  change seed*(gain R*gain S)=243/128 at h
  have up : gain S ≤ 243/128 := by nlinarith [mul_le_mul seedlo glo (by norm_num) (by linarith : 0 ≤ seed), mul_nonneg (sub_nonneg.mpr (show 1 ≤ seed*gain R from one_le_mul_of_one_le_of_one_le seedlo glo)) (by linarith : 0 ≤ gain S)]
  have low : (243/128:ℚ) ≤ ((1+1/((2:ℚ)^131)^2)*((513/511)^8*(2048/2047)))*gain S := by
    rw [← h, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul seedhi tailBound (by linarith) (by positivity)) (by linarith)
  rw [gain_eq pos, div_le_iff₀ den] at up
  rw [gain_eq pos] at low
  field_simp at up low
  refine ⟨cap,?_,?_⟩
  · change 128*1*rise S ≤ 243*1*base S
    norm_num at up ⊢
    exact_mod_cast (by linarith : 128*(rise S:ℚ) ≤ 243*(base S:ℚ))
  · have eQ : (2:ℚ)^262 = 7410693711188236507108543040556026102609279018600996098525285376506440296955904 := by
      rw [show 262 = 131+131 by decide,pow_add]
      norm_num
    rw [eQ] at low
    have eN : floorN = 17137607076701228281399226755121968069956306196261041684606258876535478916085948871365230411522463450005504 := by decide +kernel
    have eD : floorD = 9318321852832695698775242419637382413058276078396019819026086931052844020985865138337911783313217291550720 := by decide +kernel
    simp only [initial,eN,eD,mul_one]
    exact_mod_cast (by linarith only [low] : (17137607076701228281399226755121968069956306196261041684606258876535478916085948871365230411522463450005504:ℚ)*(base S:ℚ) ≤
        (9318321852832695698775242419637382413058276078396019819026086931052844020985865138337911783313217291550720:ℚ)*(rise S:ℚ))

end X1Seven

/-! Prefix rows after the two large endpoints have spent their four prime factors. -/

namespace X1Seven

def endClean (p : ℕ) := p≠13 ∧ ¬17∣p+1 ∧ ¬19∣p+1 ∧ ¬31∣p+1 ∧ ¬43∣p+1
instance (p : ℕ) : Decidable (endClean p) := by unfold endClean; infer_instance
instance endTableDec (rs : List Row) : Decidable (tableOK rs) := by
  induction rs with
  | nil => exact isTrue trivial
  | cons r rs ih =>
    letI : Decidable (tableOK rs) := ih
    unfold tableOK
    infer_instance

def er55 : List Row := []

def er54 : List Row := ⟨503,63,0,504,503⟩ :: er55

def er53 : List Row := ⟨491,123,0,247968,246973⟩ :: er54

def er52 : List Row := ⟨479,15,0,119024640,118300067⟩ :: er53

def er51 : List Row := ⟨463,29,0,55227432960,54772931021⟩ :: er52

def er50 : List Row := ⟨461,231,0,25515074027520,25250321200681⟩ :: er51

def er49 : List Row := ⟨439,55,0,11226632572108800,11084891007098959⟩ :: er50

def er48 : List Row := ⟨431,27,0,4849905271151001600,4777588024059651329⟩ :: er49

def er47 : List Row := ⟨421,211,0,2046660024425722675200,2011364558129113209509⟩ :: er48

def er46 : List Row := ⟨419,105,0,859597210258803523584000,842761749856098434784271⟩ :: er47

def er45 : List Row := ⟨409,205,0,352434856206109444669440000,344689555691144259826766839⟩ :: er46

def er44 : List Row := ⟨383,3,0,135334984783146026753064960000,132016099829708251513651699337⟩ :: er45

def er43 : List Row := ⟨359,45,0,48720594521932569631103385600000,47393779838865262293400960061983⟩ :: er44

def er42 : List Row := ⟨353,177,0,17247090460764129649410598502400000,16730004283119437589570538901879999⟩ :: er43

def er41 : List Row := ⟨347,87,0,6001987480345917117994888278835200000,5805311486242444843580976998952359653⟩ :: er42

def er40 : List Row := ⟨331,83,0,1992659843474844483174302908573286400000,1921558101946249243225303386653231045143⟩ :: er41

def er39 : List Row := ⟨317,159,0,633665830225000545649428324926305075200000,609133918316961010102421173569074241310331⟩ :: er40

def er38 : List Row := ⟨313,157,0,198971070690650171333920494026859793612800000,190658916433208796162057827327120237530133603⟩ :: er39

def er37 : List Row := ⟨307,77,0,61283089772720252770847512160272816432742400000,58532287344995100421751752989425912921751016121⟩ :: er38

def er36 : List Row := ⟨283,71,0,17404397495452551786920693453517479866898841600000,16564637318633613419355746096007533356855537562243⟩ :: er37

def er35 : List Row := ⟨281,141,0,4908040093717619603911635553891929322465473331200000,4654663086536045370838964652978116873276406054990283⟩ :: er36

def er34 : List Row := ⟨277,139,0,1364435146053498249887434683981956351645401586073600000,1289341674970484567722393208874938373897564477232308391⟩ :: er35

def er33 : List Row := ⟨269,135,0,368397489434444527469607364675128214944258428239872000000,346832910567060348717323773187358422578444844375490957179⟩ :: er34

def er32 : List Row := ⟨263,33,0,97256937210693355251976344274233848745284225055326208000000,91217055479136871712656152348275265138130994070754121738077⟩ :: er33

def er31 : List Row := ⟨251,63,0,24508748177094725523498038757106929883811624713942204416000000,22895480925263354799876694239417091549670879511759284556257327⟩ :: er32

def er30 : List Row := ⟨239,15,0,5882099562502734125639529301705663172114789931346129059840000000,5472019941137941797170529923220684880371340203310469008945501153⟩ :: er31

def er29 : List Row := ⟨223,7,0,1317590302000612444143254563582068550553712944621532909404160000000,1220260446873761020769028172878212728322808865338234588994846757119⟩ :: er30

def er28 : List Row := ⟨211,53,0,1323834805801563214020710746347860344632166560472819795230720000000,1220260446873761020769028172878212728322808865338234588994846757119⟩ :: er29

def er27 : List Row := ⟨197,99,0,262119291548709516376100727776876348237168978973618319455682560000000,240391308034130921091498550057007907479593346471632214031984811152443⟩ :: er28

def er26 : List Row := ⟨191,3,0,50326903977352227144211339733160258861536443962934717335491051520000000,45914739834519005928476223060888510328602329176081752880109098930116613⟩ :: er27

def er25 : List Row := ⟨179,45,0,9058842715923400885958041151968846595076559913328249120388389273600000000,8218738430378902061197243927899043348819816922518633765539528708490873727⟩ :: er26

def er24 : List Row := ⟨173,87,0,1576238632570671754156699160442579307543321424919115346947579733606400000000,1421841748455550056587123199526534499345828327595723641438338466568921154771⟩ :: er25

def er23 : List Row := ⟨167,21,0,264808090271872854698325458954353323667277999386411378287193395245875200000000,237447571992076859450049574320931261390753330708485848120202523917009832846757⟩ :: er24

def er22 : List Row := ⟨163,41,0,43428526804587148170525375268513945081433591899371466039099716820323532800000000,38703954234708528090358080614311795606692792905483193243593011398472602754021391⟩ :: er23

def er21 : List Row := ⟨157,79,0,43705141624998531279891778932644607152015971465609500854635383806440243200000000,38703954234708528090358080614311795606692792905483193243593011398472602754021391⟩ :: er22

def er20 : List Row := ⟨139,35,0,44019567104315067476149993169570107922893784209966403738481681531666432000000000,38703954234708528090358080614311795606692792905483193243593011398472602754021391⟩ :: er21

def er19 : List Row := ⟨131,33,0,5810582857769588906851799098383254245821979515715565293479581962179969024000000000,5070218004746817179836908560474845224476755870618298314910684493199910960776802221⟩ :: er20

def er18 : List Row := ⟨127,1,0,743754605794507380077030284593056543465213378011592357565386491159036035072000000000,643917686602845781839287387180305343508547995568523885993656930636388692018653882067⟩ :: er19

def er17 : List Row := ⟨109,55,0,81813006637395811808473331305236219781173471581275159332192514027493963857920000000000,70187027839710190220482325202653282442431731516969103573308605439366367430033273145303⟩ :: er18

def er16 : List Row := ⟨107,27,0,8835804716838747675315119780965511736366734930777717207876791514969348096655360000000000,7510011978848990353591608796683901221340195272315694082344020782012201315013560226547421⟩ :: er17

def er15 : List Row := ⟨89,45,0,795222424515487290778360780286896056273006143769994548708911236347241328698982400000000000,668391066117560141469653182904867208699277379236096773328617849599085917036206860162720469⟩ :: er16

def er14 : List Row := ⟨83,21,0,804803417581938944884124163181918900324488145502163157729500528351424959165235200000000000,668391066117560141469653182904867208699277379236096773328617849599085917036206860162720469⟩ :: er15

def er13 : List Row := ⟨79,5,0,814990802614621716338353582969031797796950020761684210358987876811569578901504000000000000,668391066117560141469653182904867208699277379236096773328617849599085917036206860162720469⟩ :: er14

def er12 : List Row := ⟨71,9,0,826469546313419205300865605264370273822259175983679762617565170851169150435328000000000000,668391066117560141469653182904867208699277379236096773328617849599085917036206860162720469⟩ :: er13

def er11 : List Row := ⟨59,15,0,840477504725511056238168412133257905581958484051199758594134072052036424171520000000000000,668391066117560141469653182904867208699277379236096773328617849599085917036206860162720469⟩ :: er12

def er10 : List Row := ⟨53,27,0,856335570852407491261530080286715601913693549788014848378929054543584281231360000000000000,668391066117560141469653182904867208699277379236096773328617849599085917036206860162720469⟩ :: er11

def er9 : List Row := ⟨47,3,0,874555476615224671926669018165156359401218944464355589833799885491320117002240000000000000,668391066117560141469653182904867208699277379236096773328617849599085917036206860162720469⟩ :: er10

def er8 : List Row := ⟨43,11,0,38480440971069885564773436799266879813653633556431645952687194961618085148098560000000000000,28740815843055086083195086864909289974068927307152161253130567532760694432556894986996980167⟩ :: er9

def er7 : List Row := ⟨41,21,0,39418988311827687651719130379736803711547624618783637317386882643608770151710720000000000000,28740815843055086083195086864909289974068927307152161253130567532760694432556894986996980167⟩ :: er8

def er6 : List Row := ⟨31,1,0,1261407625978486004855012172151577718769523987801076394156380244595480644854743040000000000000,890965291134707668579047692812187989196136746521716998847047593515581527409263744596906385177⟩ :: er7

def er5 : List Row := ⟨29,15,0,1304904440667399315367253971191287295278817918414906614644531287512566184332492800000000000000,890965291134707668579047692812187989196136746521716998847047593515581527409263744596906385177⟩ :: er6

def er4 : List Row := ⟨19,5,0,26098088813347986307345079423825745905576358368298132292890625750251323686649856000000000000000,16928340531559445703001906163431571794726598183912622978093904276796049020776011147341221318363⟩ :: er5

def er3 : List Row := ⟨17,9,0,469765598640263753532211429628863426300374450629366381272031263504523826359697408000000000000000,287781789036510576951032404778336720510352169126514590627596372705532833353192189504800762412171⟩ :: er4

def er2 : List Row := ⟨11,3,0,512471562153015003853321559595123737782226673413854234114943196550389628756033536000000000000000,287781789036510576951032404778336720510352169126514590627596372705532833353192189504800762412171⟩ :: er3

def er1 : List Row := ⟨7,1,0,585681785317731432975224639537284271751116198187261981845649367486159575721181184000000000000000,287781789036510576951032404778336720510352169126514590627596372705532833353192189504800762412171⟩ :: er2

def er0 : List Row := ⟨5,3,0,702818142381277719570269567444741126101339437824714378214779240983391490865417420800000000000000,287781789036510576951032404778336720510352169126514590627596372705532833353192189504800762412171⟩ :: er1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem end_table : tableOK er0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem end_covers : ∀ p : Fin 512, 3 < p.val → p.val.Prime →
    p.val ∉ ({23,137,547}:Finset ℕ) → endClean p.val →
    (∀ q ∈ (p.val+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ domain er0 ∧ ¬ q*q ∣ p.val+1) →
    p.val ∈ domain er0 := by decide +kernel

theorem ejoin {r : Row} {rs : List Row} {c : Cell}
    (h0 : walk (fun _ => false) rs c=true)
    (h1 : c.u%r.cost≠0 ∨ walk (fun _ => false) rs (c.add r)=true) :
    walk (fun _ => false) (r::rs) c=true := by
  simp only [walk,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne]
  exact Or.inr ⟨h0,h1⟩

set_option maxHeartbeats 0 in
theorem ex1 : walk (fun _ => false) er1 ⟨1,1,243,0⟩=true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ex3 : walk (fun _ => false) er2 ⟨6,5,405,0⟩=true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ex5 : walk (fun _ => false) er3 ⟨48,35,2835,0⟩=true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ex8 : walk (fun _ => false) er5 ⟨576,385,10395,0⟩=true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ex9 : walk (fun _ => false) er5 ⟨11520,7315,39501,0⟩=true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ex7 : walk (fun _ => false) er4 ⟨576,385,10395,0⟩=true := ejoin ex8 (Or.inr ex9)

set_option maxHeartbeats 0 in
theorem ex11 : walk (fun _ => false) er5 ⟨10368,6545,19635,0⟩=true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ex12 : walk (fun _ => false) er5 ⟨207360,124355,74613,0⟩=true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ex10 : walk (fun _ => false) er4 ⟨10368,6545,19635,0⟩=true := ejoin ex11 (Or.inr ex12)

set_option maxHeartbeats 0 in
theorem ex6 : walk (fun _ => false) er3 ⟨576,385,10395,0⟩=true := ejoin ex7 (Or.inr ex10)

set_option maxHeartbeats 0 in
theorem ex4 : walk (fun _ => false) er2 ⟨48,35,2835,0⟩=true := ejoin ex5 (Or.inr ex6)

set_option maxHeartbeats 0 in
theorem ex2 : walk (fun _ => false) er1 ⟨6,5,405,0⟩=true := ejoin ex3 (Or.inr ex4)

set_option maxHeartbeats 0 in
theorem ex0 : walk (fun _ => false) er0 ⟨1,1,243,0⟩=true := ejoin ex1 (Or.inr ex2)

end X1Seven

/-! The four spent factors exclude every remaining prefix without 13. The endpoint identities are those of drdedge PR 44080. -/

namespace X1Seven
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def unitSupport (n : ℕ) : Finset ℕ :=
  ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3}:Finset ℕ))) \ {23,137,547}

theorem concrete_seven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpow : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3 = 7) : Seven (padicValNat 2 n) (unitSupport n) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hl =>
      hr3 ((hpow r).mp ⟨hrp,hr2,(hrp.pow_dvd_iff_le_factorization hn0).mpr hl⟩)
    omega
  have h3pf : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let T : Finset ℕ := P \ {23,137,547}
  obtain ⟨hP,E₀⟩ := kernel_balance_one hn h3pf (by decide) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E₀
  have E : (2^a+1)*256*∏ p ∈ T,(p+1) = 2^(a+1)*243*∏ p ∈ T,p := stripped_seven hP E₀
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 := hP p (mem_sdiff.mp hp).1
  have h3 : 3 ∉ T := fun hp => (mem_filter.mp (mem_sdiff.mp hp).1).2 (mem_singleton_self 3)
  have core (p : ℕ) (hp : p ∈ T) : p ∉ ({23,137,547} : Finset ℕ) := (mem_sdiff.mp hp).2
  have budget := stripped_budget (fun q hq => ⟨(hT q hq).1, fun e => h3 (e ▸ hq)⟩) E
  exact ⟨hT, h3, core, E, budget⟩

theorem endpoint_table_subset {a : ℕ} {T : Finset ℕ} (seven : Seven a T) (clean : ∀ p ∈ T,p<512 → endClean p) :
    T.filter (· < 512) ⊆ domain er0 := by
  have hK : ∀ r : ℕ, r.Prime → r ∣ 243 → r ∈ ({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=5) Nat.prime_three
  obtain ⟨s1,_,_,_,_,s6,_⟩ := facts seven.primes hK seven.balance
  have all (p : ℕ) : p ∈ T → p < 512 → p ∈ domain er0 := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp lt
      have pp := seven.primes p hp
      have not3 : p≠3 := fun eq => seven.noThree (eq ▸ hp)
      apply end_covers ⟨p,lt⟩ (by change 3 < p; have := pp.1.two_le; have := pp.2; omega) pp.1 (seven.excluded p hp) (clean p hp lt)
      intro q hq q2 q3
      have qp := Nat.prime_of_mem_primeFactors hq
      have qd := Nat.dvd_of_mem_primeFactors hq
      have qn : q ∉ ({3}:Finset ℕ) := by simpa using q3
      have hqp := two_mul_le qp q2 pp.1 pp.2 qd
      have hl : q < p := by have := qp.two_le; omega
      exact ⟨ih q hl (s1 q qp q2 qn p hp qd) (hl.trans lt),s6 q qp q2 qn p hp⟩
  intro p h
  exact all p (mem_filter.mp h).1 (mem_filter.mp h).2

theorem missing_thirteen_impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpow : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=7)
    (large : 262 ≤ padicValNat 2 n) (h1 : 1291∣n) (h2 : 10663∣n) (h13 : ¬13∣n) : False := by
  let T := unitSupport n
  have seven := concrete_seven hn hpow he
  have big {p : ℕ} (pr : p.Prime) (dv : p∣n) (e2 : p≠2) (e3 : p≠3)
      (core : p ∉ ({23,137,547}:Finset ℕ)) : p ∈ T := by
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr
      ⟨e2,Nat.mem_primeFactors.mpr ⟨pr,dv,hn.2.ne'⟩⟩,by simpa using e3⟩,core⟩
  have p1 := big (by norm_num : Nat.Prime 1291) h1 (by decide) (by decide) (by decide)
  have p2 := big (by norm_num : Nat.Prime 10663) h2 (by decide) (by decide) (by decide)
  have hK : ∀ q : ℕ, q.Prime → q ∣ 243 → q ∈ ({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=5) Nat.prime_three
  have uni := (facts seven.primes hK seven.balance).2.2.1
  have clean (p : ℕ) (hp : p∈T) (hl : p<512) : endClean p := by
    have stop (q e : ℕ) (qp : q.Prime) (q2 : q≠2) (q3 : q ∉ ({3}:Finset ℕ))
        (he : e ∈ T) (hbig : 512≤e) (hd : q∣e+1) : ¬q∣p+1 := by
      intro h
      exact (hl.trans_le hbig).ne (uni q qp q2 q3 p hp e he h hd)
    refine ⟨?_,stop 17 1291 (by decide) (by decide) (by decide) p1 (by decide) (by decide),
      stop 19 1291 (by decide) (by decide) (by decide) p1 (by decide) (by decide),
      stop 31 10663 (by decide) (by decide) (by decide) p2 (by decide) (by decide),
      stop 43 10663 (by decide) (by decide) (by decide) p2 (by decide) (by decide)⟩
    rintro rfl
    exact h13 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp (mem_sdiff.mp hp).1).1))
  have sub := endpoint_table_subset seven clean
  have no := walk_sound (fun _ => false) er0 initial _ end_table sub
    (fun p hp => seven.primes p (mem_filter.mp hp).1) (front_fits large seven) ex0
  exact Bool.noConfusion no

end X1Seven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.H3 := by
  refine ⟨261,?_⟩
  intro n hn hp he large _ _ _ h1 h2 h13 _
  exact (X1Seven.missing_thirteen_impossible hn hp he large h1 h2 h13).elim
