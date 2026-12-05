import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! In the exponent-seven balance, the residue 6 modulo 12 forces
both 5 and 13 to divide the seed. The prefix calculation and bounded
continuation then contradict the stripped balance. The stripped equation
follows futurum-dev PR 43597 and the weighted path estimates use the
earlier merged Graham reductions. The target is H1 of PR 44992. -/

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

theorem from_unitary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpow : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3 = 7) : ∃ T, Seven (padicValNat 2 n) T := by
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
  exact ⟨T, hT, h3, core, E, budget⟩

theorem five_classes {a : ℕ}
    (hd : ∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11,13} : Finset ℕ) → a%(2*d) ≠ d)
    (hf : ∀ d ∈ ({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288} : Finset ℕ),
      a%(2*d) ≠ d) :
    a%2=1 ∨ a%4=2 ∨ a%8=4 ∨ a%16=8 ∨ 1048576 ∣ a := by
  by_cases e2 : a%2=1
  · exact Or.inl e2
  apply Or.inr
  by_cases e4 : a%4=2
  · exact Or.inl e4
  apply Or.inr
  by_cases e8 : a%8=4
  · exact Or.inl e8
  apply Or.inr
  by_cases e16 : a%16=8
  · exact Or.inl e16
  apply Or.inr
  have d4 : 16 ∣ a := by omega
  have d5 : 32 ∣ a := by
    have e := hd 16 (by decide) (by decide) (by decide)
    clear * - d4 e
    omega
  have d6 : 64 ∣ a := by
    have e := hd 32 (by decide) (by decide) (by decide)
    clear * - d5 e
    omega
  have d7 : 128 ∣ a := by
    have e := hd 64 (by decide) (by decide) (by decide)
    clear * - d6 e
    omega
  have d8 : 256 ∣ a := by
    have e := hd 128 (by decide) (by decide) (by decide)
    clear * - d7 e
    omega
  have d9 : 512 ∣ a := by
    have e := hd 256 (by decide) (by decide) (by decide)
    clear * - d8 e
    omega
  have d10 : 1024 ∣ a := by
    have e := hf 512 (by decide)
    clear * - d9 e
    omega
  have d11 : 2048 ∣ a := by
    have e := hf 1024 (by decide)
    clear * - d10 e
    omega
  have d12 : 4096 ∣ a := by
    have e := hf 2048 (by decide)
    clear * - d11 e
    omega
  have d13 : 8192 ∣ a := by
    have e := hf 4096 (by decide)
    clear * - d12 e
    omega
  have d14 : 16384 ∣ a := by
    have e := hf 8192 (by decide)
    clear * - d13 e
    omega
  have d15 : 32768 ∣ a := by
    have e := hf 16384 (by decide)
    clear * - d14 e
    omega
  have d16 : 65536 ∣ a := by
    have e := hf 32768 (by decide)
    clear * - d15 e
    omega
  have d17 : 131072 ∣ a := by
    have e := hf 65536 (by decide)
    clear * - d16 e
    omega
  have d18 : 262144 ∣ a := by
    have e := hf 131072 (by decide)
    clear * - d17 e
    omega
  have d19 : 524288 ∣ a := by
    have e := hf 262144 (by decide)
    clear * - d18 e
    omega
  have d20 : 1048576 ∣ a := by
    have e := hf 524288 (by decide)
    clear * - d19 e
    omega
  exact d20


theorem leaf_of_exhaustion
    (exclude : ∀ (a : ℕ) (T : Finset ℕ), 262 ≤ a → Seven a T →
      (a%2=1 ∨ a%4=2 ∨ a%8=4 ∨ a%16=8 ∨ 1048576 ∣ a) → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨261, ?_⟩
  intro n hn hpow he h262 hd hf _
  obtain ⟨T,h⟩ := from_unitary hn hpow he
  exact (exclude _ T h262 h (five_classes hd hf)).elim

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

/-! A path bound on a residual support with a finite supply of odd factors. -/
namespace X1Seven
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def pathPrice (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

def roots (R : Finset ℕ) := R.filter (fun p => ∀ q ∈ R, ¬ q ∣ p+1)

theorem root_fees_dvd {u : ℕ} {R : Finset ℕ} (pr : ∀ p ∈ R, p.Prime) (cap : capacity u R) :
    (∏ r ∈ roots R, fee r) ∣ u := by
  have hdiv := (prod_dvd_prod_of_subset (roots R) R fee (filter_subset _ _)).trans cap
  apply Nat.Coprime.dvd_of_dvd_mul_right _ hdiv
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Nat.coprime_comm]
  exact (Nat.Prime.coprime_iff_not_dvd (pr q hq)).mpr
    (fun d => (mem_filter.mp hp).2 q hq (d.trans (fee_dvd p)))

theorem forest_paths {a : ℕ} {T R : Finset ℕ} (seven : Seven a T) (sub : R ⊆ T) :
    (∏ p ∈ R,(1+1/(p:ℚ))) ≤ ∏ p ∈ roots R, pathPrice p := by
  classical
  let has (p : ℕ) := ∃ r ∈ R, r ∣ p+1
  let g (p : ℕ) := if h : has p then h.choose else 1
  have pr (p : ℕ) (hp : p ∈ R) := seven.primes p (sub hp)
  have child (p : ℕ) (hp : has p) : g p ∈ R ∧ g p ∣ p+1 := by
    simpa only [g,dif_pos hp] using hp.choose_spec
  have eqv (p : ℕ) : g p ∈ R ↔ has p := by
    constructor
    · intro hg
      by_contra hn
      have e : g p = 1 := dif_neg hn
      exact (pr (g p) hg).1.ne_one e
    · intro h
      exact (child p h).1
  have hK : ∀ p : ℕ, p.Prime → p ∣ 243 → p ∈ ({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=5) Nat.prime_three
  have un := (facts seven.primes hK seven.balance).2.2.1
  have grow (p : ℕ) (hp : p ∈ R) (hg : g p ∈ R) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ hg).1 (pr _ hg).2 (pr p hp).1 (pr p hp).2 (child p ((eqv p).mp hg)).2
  have same : R.filter (fun p => g p ∉ R) = roots R := by
    ext p
    simp [roots,eqv,has]
  rw [← same]
  refine path_bound g pathPrice _ R rfl (fun p hp => (pr p hp).1.pos) ?_ ?_
    (fun p hp => one_add_le_B (pr p hp).1.two_le)
    (fun p hp hg => B_step (pr _ hg).1.two_le (grow p hp hg))
  · intro p hp hg
    have := grow p hp hg
    have := (pr _ hg).1.two_le
    omega
  · intro p hp r hr hg eq
    have ht : g p ∉ ({3}:Finset ℕ) := by
      intro h
      exact seven.noThree (mem_singleton.mp h ▸ sub hg)
    exact un _ (pr _ hg).1 (pr _ hg).2 ht p (sub hp) r (sub hr)
      (child p ((eqv p).mp hg)).2 (eq ▸ (child r ((eqv r).mp (eq ▸ hg))).2)

def bill (w : ℕ → ℚ) (n : ℕ) : ℚ := (n.primeFactorsList.map w).prod

theorem bill_one_le (w : ℕ → ℚ) (hw : ∀ p, 1 ≤ w p) (n : ℕ) : 1 ≤ bill w n := by
  unfold bill
  induction n.primeFactorsList with
  | nil => simp
  | cons p l ih =>
    simpa using one_le_mul_of_one_le_of_one_le (hw p) ih

theorem bill_mul {w : ℕ → ℚ} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bill w (a*b) = bill w a * bill w b := by
  simpa [bill] using ((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq

theorem bill_mono {w : ℕ → ℚ} (hw : ∀ p, 1 ≤ w p) {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    bill w a ≤ bill w b := by
  obtain ⟨k,rfl⟩ := hab
  rw [bill_mul (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)]
  exact le_mul_of_one_le_right (zero_le_one.trans (bill_one_le _ hw _)) (bill_one_le _ hw _)

theorem bill_prod {w : ℕ → ℚ} (s : Finset ℕ) :
    bill w (∏ p ∈ s, fee p) = ∏ p ∈ s,bill w (fee p) := by
  induction s using Finset.induction_on with
  | empty => simp [bill]
  | insert p s hp ih =>
    simp only [prod_insert hp]
    rw [bill_mul (w:=w) (a:=fee p) (b:=∏ q ∈ s,fee q) (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)).ne'
      (prod_ne_zero_iff.mpr (fun r _ => (Nat.ordCompl_pos 2 (Nat.succ_ne_zero r)).ne')), ih]

theorem mersenne_gap {q r : ℕ} (hq : fee q = 1) (hr : fee r = 1) (hlt : q < r) :
    2*q+1 ≤ r := by
  have eq1 := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
  have eq2 := Nat.ordProj_mul_ordCompl_eq_self (r+1) 2
  change 2^((q+1).factorization 2)*fee q=q+1 at eq1
  change 2^((r+1).factorization 2)*fee r=r+1 at eq2
  rw [hq,mul_one] at eq1
  rw [hr,mul_one] at eq2
  have e : (q+1).factorization 2 < (r+1).factorization 2 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show (q+1).factorization 2 + 1 ≤ (r+1).factorization 2 from e)
  rw [pow_succ] at h
  omega

theorem priced_forest {a u : ℕ} {T R : Finset ℕ} (seven : Seven a T)
    (sub : R ⊆ T) (cap : capacity u R) (hu : u ≠ 0) (w : ℕ → ℚ)
    (hw : ∀ p, 1 ≤ w p) (mers : ℚ)
    (hm : (∏ p ∈ (roots R).filter (fun p => fee p = 1),pathPrice p) ≤ mers)
    (hpay : ∀ p ∈ roots R, fee p ≠ 1 → pathPrice p ≤ bill w (fee p)) :
    (∏ p ∈ R,(1+1/(p:ℚ))) ≤ mers*bill w u := by
  let V := (roots R).filter (fun p => ¬ fee p = 1)
  have pr (p : ℕ) (hp : p ∈ roots R) := (seven.primes _ (sub (mem_filter.mp hp).1)).1
  have pp (p : ℕ) (hp : p ∈ roots R) : 0 ≤ pathPrice p := by
    have pos : (2:ℚ) ≤ p := by exact_mod_cast (pr p hp).two_le
    exact div_nonneg (by positivity) (by linarith)
  have hd := (prod_dvd_prod_of_subset V (roots R) fee (filter_subset _ _)).trans
    (root_fees_dvd (fun p hp => (seven.primes p (sub hp)).1) cap)
  have v : (∏ p ∈ V,pathPrice p) ≤ bill w u := by
    refine (prod_le_prod (fun p hp => pp p (mem_filter.mp hp).1)
      (fun p hp => hpay p (mem_filter.mp hp).1 (mem_filter.mp hp).2)).trans ?_
    rw [← bill_prod]
    exact bill_mono hw hd hu
  have mpos : 0 ≤ mers := (prod_nonneg (fun p hp => pp p (mem_filter.mp hp).1)).trans hm
  refine (forest_paths seven sub).trans ?_
  rw [← prod_filter_mul_prod_filter_not (roots R) (fun p => fee p = 1) pathPrice]
  exact mul_le_mul hm v (prod_nonneg (fun p hp => pp p (mem_filter.mp hp).1)) mpos

end X1Seven

/-! Rational inequalities used to determine the next-prime cutoff in the search. -/
namespace X1NextPrime

theorem reciprocal_bound (b : ℕ) (H : ℚ) (hH : 4 ≤ H) :
    1 - (2*(b:ℚ)+4)/(H+1) ≤ ((H-1)/(H+1))^b * ((H-3)/(H+1)) := by
  have hp : 0 < H+1 := by linarith
  have he : 1 + (-2/(H+1)) = (H-1)/(H+1) := by field_simp; ring
  have hx : -2 ≤ -2/(H+1) := by rw [le_div_iff₀ hp]; linarith
  have bern := one_add_mul_le_pow hx b
  rw [he] at bern
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bern (div_nonneg (by linarith) hp.le))
  field_simp
  nlinarith [show (0:ℚ) ≤ b by positivity]

theorem tail_below_target {b : ℕ} {H seed target : ℚ}
    (hH : 4 ≤ H) (_hs : 0 ≤ seed) (ht : 0 < target)
    (cut : (2*(b:ℚ)+4)*target < (H+1)*(target-seed)) :
    seed * (((H+1)/(H-1))^b * ((H+1)/(H-3))) < target := by
  have hp : 0 < H+1 := by linarith
  have he : seed/target < 1 - (2*(b:ℚ)+4)/(H+1) := by
    rw [div_lt_iff₀ ht]
    field_simp
    linarith
  have lower := lt_of_lt_of_le he (reciprocal_bound b H hH)
  rw [div_lt_iff₀ ht] at lower
  have hfactor : 0 < ((H+1)/(H-1))^b * ((H+1)/(H-3)) :=
    mul_pos (pow_pos (div_pos hp (by linarith)) _) (div_pos hp (by linarith))
  have hcancel : (((H-1)/(H+1))^b * ((H-3)/(H+1))) *
      (((H+1)/(H-1))^b * ((H+1)/(H-3))) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow]
    have h1 : (H-1)/(H+1)*((H+1)/(H-1))=1 := by field_simp [show H-1 ≠ 0 by linarith, show H-3 ≠ 0 by linarith]
    have h2 : (H-3)/(H+1)*((H+1)/(H-3))=1 := by field_simp [show H-1 ≠ 0 by linarith, show H-3 ≠ 0 by linarith]
    rw [h1,h2,one_pow,one_mul]
  have hlt := mul_lt_mul_of_pos_right lower hfactor
  calc
    _ < _ := hlt
    _ = target := by linear_combination target * hcancel

end X1NextPrime

/-! Certified next-prime bounds for an arbitrary residual node. -/
namespace X1Seven
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def powerFloor : ℕ := 2^262
def gap (N D : ℕ) := N*powerFloor-D*(powerFloor+1)
def cutoff (N D b : ℕ) := max 4 (N*powerFloor*(2*b+4)/gap N D+1)
def lower (N D start : ℕ) := max start (D/(N-D)+1)

structure Node where
  N : ℕ
  D : ℕ
  start : ℕ
  atoms : List ℕ
  deriving DecidableEq, Repr

structure Represents (a : ℕ) (T R : Finset ℕ) (st : Node) : Prop where
  sub : R ⊆ T
  lo : ∀ p ∈ R, st.start ≤ p
  atoms : ∀ p ∈ st.atoms, p.Prime
  cap : capacity st.atoms.prod R
  den : 0 < st.D
  mass : (1+1/(2:ℚ)^a)*gain R = (st.N:ℚ)/st.D

theorem bill_atoms (w : ℕ → ℚ) (xs : List ℕ) (pr : ∀ p ∈ xs,p.Prime) :
    bill w xs.prod = (xs.map w).prod := by
  induction xs with
  | nil => simp [bill]
  | cons a xs ih =>
    have hp := pr a (List.mem_cons_self ..)
    have hps := fun p hp => pr p (List.mem_cons_of_mem a hp)
    have nz : xs.prod ≠ 0 := List.prod_ne_zero fun h => (hps _ h).ne_zero rfl
    rw [List.prod_cons,bill_mul hp.ne_zero nz,ih hps]
    simp [bill,Nat.primeFactorsList_prime hp]

theorem bill_atom_le {w : ℕ → ℚ} (hw : ∀ p,1 ≤ w p) {p d : ℕ} (hp : p.Prime)
    (hd : p ∣ d) (nz : d ≠ 0) : w p ≤ bill w d := by
  simpa [bill,Nat.primeFactorsList_prime hp] using (bill_mono (w:=w) hw hd nz)

theorem coarse_forest {a H : ℕ} {T R : Finset ℕ} {st : Node}
    (seven : Seven a T) (r : Represents a T R st)
    (hH : 4 ≤ H) (lo : ∀ p ∈ R,H ≤ p) :
    gain R ≤ (pathPrice H)^st.atoms.length * (((H:ℚ)+1)/((H:ℚ)-3)) := by
  let w := fun _ : ℕ => pathPrice H
  have hq : (4:ℚ) ≤ H := by exact_mod_cast hH
  have hw (p : ℕ) : 1 ≤ w p := by
    dsimp [w,pathPrice]
    rw [le_div_iff₀ (by linarith)]
    linarith
  let U := (roots R).filter (fun p => fee p=1)
  have mem (p : ℕ) (hp : p ∈ U) : p ∈ R := (mem_filter.mp (mem_filter.mp hp).1).1
  have mers := tail_bound U.card U H rfl hH (fun p hp => lo p (mem p hp))
    (fun p hp q hq pq => mersenne_gap (mem_filter.mp hp).2 (mem_filter.mp hq).2 pq)
  have hu : st.atoms.prod ≠ 0 := List.prod_ne_zero fun h => (r.atoms 0 h).ne_zero rfl
  have priced := priced_forest seven r.sub r.cap hu w hw _ mers (by
    intro p hp hn
    have pos : 0 < fee p := Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)
    have q := Nat.minFac_prime hn
    exact (B_anti (by omega : 2 ≤ H) (lo p (mem_filter.mp hp).1)).trans
      (bill_atom_le hw q (Nat.minFac_dvd _) pos.ne'))
  rw [bill_atoms w st.atoms r.atoms] at priced
  simpa [w,List.map_const',mul_comm,gain] using priced

theorem node_bounds {a : ℕ} {T R : Finset ℕ} {st : Node}
    (r : Represents a T R st) :
    st.D < st.N ∧ ∀ p ∈ R, (1+1/(p:ℚ)) < (st.N:ℚ)/st.D := by
  have seed : (1:ℚ) < 1+1/(2:ℚ)^a := by linarith [show (0:ℚ)<1/(2:ℚ)^a by positivity]
  have gain1 := gain_one R
  have gpos : 0 < gain R := by linarith
  have gt := mul_lt_mul_of_pos_right seed gpos
  rw [one_mul,r.mass] at gt
  have den : (0:ℚ) < st.D := by exact_mod_cast r.den
  refine ⟨?_,?_⟩
  · have h := (lt_div_iff₀ den).mp (gain1.trans_lt gt)
    rw [one_mul] at h
    exact_mod_cast h
  · intro p hp
    have eq := mul_prod_erase R (fun p : ℕ => (1+1/(p:ℚ))) hp
    have h1 := gain_one (R.erase p)
    change (1+1/(p:ℚ))*gain (R.erase p) = gain R at eq
    exact (le_mul_of_one_le_right (by positivity) h1).trans_lt (eq ▸ gt)

theorem lower_mem {a : ℕ} {T R : Finset ℕ} {st : Node}
    (seven : Seven a T) (r : Represents a T R st) (p : ℕ) (hp : p ∈ R) :
    lower st.N st.D st.start ≤ p := by
  obtain ⟨gt,all⟩ := node_bounds r
  have ppos := (seven.primes p (r.sub hp)).1.pos
  have h := all p hp
  have dpos : (0:ℚ)<st.D := by exact_mod_cast r.den
  have ppos' : (0:ℚ)<p := by exact_mod_cast ppos
  field_simp at h
  have hn : st.D < (st.N-st.D)*p := by
    have e : ((st.N-st.D:ℕ):ℚ) = st.N-st.D := Nat.cast_sub gt.le
    exact_mod_cast (by rw [e]; nlinarith only [h] : (st.D:ℚ) < (st.N-st.D:ℕ)*(p:ℚ))
  exact max_le (r.lo p hp) ((Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt gt)).mpr (by simpa [mul_comm] using hn))

theorem cutoff_test {N D b : ℕ} (dpos : 0 < D) (ng : 0 < gap N D) :
    (2*(b:ℚ)+4)*((N:ℚ)/D) <
      ((cutoff N D b:ℚ)+1)*((N:ℚ)/D-(powerFloor+1:ℕ)/(powerFloor:ℚ)) := by
  have sp : 0 < powerFloor := pow_pos (by decide : 0<2) _
  have ng' : D*(powerFloor+1) ≤ N*powerFloor := by unfold gap at ng; omega
  have cut := Nat.lt_mul_div_succ (N*powerFloor*(2*b+4)) ng
  have h : N*powerFloor*(2*b+4) < (cutoff N D b+1)*gap N D := by
    refine cut.trans_le ?_
    rw [mul_comm]
    apply Nat.mul_le_mul_right
    dsimp [cutoff]; omega
  have h' : (N:ℚ)*powerFloor*(2*b+4) < (cutoff N D b+1:ℕ)*(gap N D:ℚ) := by exact_mod_cast h
  unfold gap at h'
  rw [Nat.cast_sub ng'] at h'
  push_cast at h'
  have dp : (D:ℚ) ≠ 0 := by exact_mod_cast dpos.ne'
  have sp' : (powerFloor:ℚ) ≠ 0 := by exact_mod_cast sp.ne'
  field_simp
  push_cast
  nlinarith only [h']

theorem must_extend {a : ℕ} {T R : Finset ℕ} {st : Node} (ha : 262 ≤ a)
    (seven : Seven a T) (r : Represents a T R st) (ng : 0 < gap st.N st.D) :
    ∃ p ∈ R, p < cutoff st.N st.D st.atoms.length := by
  let H := cutoff st.N st.D st.atoms.length
  have H4 : 4 ≤ H := le_max_left _ _
  by_contra! none
  have co := coarse_forest seven r H4 none
  have sp : (0:ℚ) < (powerFloor:ℚ) := by exact_mod_cast (pow_pos (by decide : 0<2) 262)
  have se : 1+1/(2:ℚ)^a ≤ (powerFloor+1:ℕ)/(powerFloor:ℚ) := by
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
    have h' : (powerFloor:ℚ) = (2:ℚ)^262 := by simp only [powerFloor,Nat.cast_pow,Nat.cast_ofNat]
    rw [← h'] at hp
    have z := one_div_le_one_div_of_le sp hp
    push_cast
    rw [add_div,div_self sp.ne']
    linarith
  have nn := (node_bounds r).1
  have pp : (0:ℚ) < (st.N:ℚ)/st.D := by exact div_pos (by exact_mod_cast (r.den.trans nn)) (by exact_mod_cast r.den)
  have cmp := X1NextPrime.tail_below_target (b:=st.atoms.length) (H:=(H:ℚ)) (by exact_mod_cast H4)
    (show 0 ≤ (powerFloor+1:ℕ)/(powerFloor:ℚ) by positivity) pp (cutoff_test (b:=st.atoms.length) r.den ng)
  have le := mul_le_mul se co (zero_le_one.trans (gain_one R)) (by positivity)
  exact (r.mass ▸ le).not_gt cmp

end X1Seven

/-! Enumerating bounded divisors together with unused prime factors. -/
namespace X1Seven

structure Pick where
  d : ℕ
  rest : List ℕ
  key : ℕ
  deriving DecidableEq, Repr

def Pick.skip (a : ℕ) (v : Pick) : Pick := ⟨v.d,a::v.rest,v.key⟩
def Pick.take (a : ℕ) (v : Pick) : Pick := ⟨a*v.d,v.rest,a⟩

def picks : List ℕ → ℕ → List Pick
  | [], B => if B=0 then [] else [⟨1,[],1⟩]
  | a::as, B => if B=0 then [] else
      (picks as B).map (Pick.skip a) ++
      (if a ≤ B then (picks as (B/a)).map (Pick.take a) else [])

theorem picks_complete (as : List ℕ) (B d : ℕ) (pr : ∀ p ∈ as, p.Prime)
    (dvd : d ∣ as.prod) (le : d ≤ B) : ∃ v ∈ picks as B, v.d=d := by
  have hprod : as.prod ≠ 0 := List.prod_ne_zero (fun h => (pr 0 h).ne_zero rfl)
  have pos := Nat.pos_of_dvd_of_pos dvd (Nat.pos_of_ne_zero hprod)
  induction as generalizing B d with
  | nil =>
    have e : d=1 := Nat.eq_one_of_dvd_one dvd
    subst d
    exact ⟨⟨1,[],1⟩,by simp [picks,show B≠0 by omega],rfl⟩
  | cons a as ih =>
    have ha := pr a (List.mem_cons_self ..)
    have ps : ∀ p ∈ as, p.Prime := fun p hp => pr p (List.mem_cons_of_mem a hp)
    have ps' : as.prod ≠ 0 := List.prod_ne_zero (fun h => (ps 0 h).ne_zero rfl)
    have nz : B ≠ 0 := by omega
    rw [List.prod_cons] at dvd
    by_cases ad : a ∣ d
    · obtain ⟨j,rfl⟩ := ad
      have jp : j ≠ 0 := right_ne_zero_of_mul (Nat.ne_of_gt pos)
      have ab : a ≤ B := (Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero jp)).trans le
      have jl : j ≤ B/a := (Nat.le_div_iff_mul_le ha.pos).mpr (by simpa [mul_comm] using le)
      obtain ⟨v,hv,ev⟩ := ih (B/a) j ps ((Nat.mul_dvd_mul_iff_left ha.pos).mp dvd) jl ps' (Nat.pos_of_ne_zero jp)
      refine ⟨v.take a,?_,by simp [Pick.take,ev]⟩
      simp only [picks,if_neg nz,if_pos ab,List.mem_append,List.mem_map]
      exact Or.inr ⟨v,hv,rfl⟩
    · have cop := (ha.coprime_iff_not_dvd.mpr ad).symm
      obtain ⟨v,hv,ev⟩ := ih B d ps (cop.dvd_of_dvd_mul_left dvd) le ps' pos
      refine ⟨v.skip a,?_,ev⟩
      simp only [picks,if_neg nz,List.mem_append,List.mem_map]
      exact Or.inl ⟨v,hv,rfl⟩

theorem picks_account (as : List ℕ) (B : ℕ) (v : Pick) (h : v ∈ picks as B)
    (pr : ∀ p ∈ as, p.Prime) :
    v.d*v.rest.prod=as.prod ∧ (∀ p ∈ v.rest, p ∈ as) ∧
      (v.d=1 ∨ v.key.Prime ∧ v.key ∣ v.d ∧ v.key ∈ as) := by
  induction as generalizing B v with
  | nil =>
    by_cases z : B=0
    · simp [picks,z] at h
    · simp only [picks,if_neg z,List.mem_singleton] at h
      subst v
      simp
  | cons a as ih =>
    by_cases z : B=0
    · simp [picks,z] at h
    · simp only [picks,if_neg z,List.mem_append,List.mem_map] at h
      have ps : ∀ p ∈ as, p.Prime := fun p hp => pr p (List.mem_cons_of_mem a hp)
      rcases h with ⟨w,hw,rfl⟩ | hh
      · obtain ⟨eq,sub,key⟩ := ih _ _ hw ps
        refine ⟨?_,?_,?_⟩
        · simp only [Pick.skip,List.prod_cons]
          rw [mul_left_comm,eq]
        · intro p hp
          simp only [Pick.skip,List.mem_cons] at hp ⊢
          exact hp.imp_right (sub p)
        · rcases key with e | ⟨key,hd,hm⟩
          · exact Or.inl e
          · exact Or.inr ⟨key,hd,List.mem_cons_of_mem _ hm⟩
      · split_ifs at hh with ab
        · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hh
          obtain ⟨eq,sub,_⟩ := ih _ _ hw ps
          refine ⟨?_,fun p hp => List.mem_cons_of_mem a (sub p hp),
            Or.inr ⟨pr a (by simp),dvd_mul_right _ _,by simp [Pick.take]⟩⟩
          simp only [Pick.take,List.prod_cons,mul_assoc,eq]
        · simp at hh

end X1Seven

/-! Untrusted hints for composite successors. Each rejection checks a proper divisor. -/

namespace X1Seven

def dispWord0 : Array ℕ := #[5193802193622635546403267395256322,46731067912356275308707318070247426,2852224731307070012674480865296,124617422223966683733079876142497802,15577207779605957622758156246777856,15578237461621038553687211800395792,25962276576717132438205558725869572,93461422689042966501485517547241515,129807659318316774073626924157960193,5194436018922878795631143102709829,98653798781785306427870949806112770,9190466852208076179339133845518,25962593488158651049404103074447361,186923162279855971270275864659820551,20772752734093597120461122332459008,31154335759230808707821426075893764,10386415969643352661876534996959248,31154494205880593766382483286720548,15576890575604648911073437431234560,77885641304087606829547428648517635,10384593721905838150865447280574518,41542890875959859539988529960583185,25961721977161939216822614568796161,31154415033328611869433553603395600,119423144773799506546669312580517888,109039026310856559742760016893247500,83077146011560782291821154360164368,140192965922017589751375390107041800,31153781158463977981652601854230535,41538374868278805497373759454248961,20769187515137395771349304191483927,5192296865788511675960105086681088,88269046595092161924086839292067888,16925035266084780221005824,249232467603059341483514933887107072,1901512168135379285198300577818,228462884026897224108979656205664261,10384673022603680246633206606659623,233656686241071967538631362017230944,358268720941524610248161110781853746,228461378722032469451129932796592130,10384989878434020852711386814545925,181731023981613589745345730760671278,218076705748995061421078913696661507,31153781152417891597553015181082634,5192376089115322665216873062400005,41539008702041234340220520823783447,38685681568463364806279185,10384989891732167975265785616859144,57120811416468194258341340407201792,223268764935131641351860555209506817,10384672952486480774170740395081730,316733356739794993624551971784818710,5195228346487036565073492518633472,98653640319415741037095596954091538,259616982087129358811997506489745410,290768624081577751847539042240823413,36346078038758013110715564886589541,36349009456592801165735204082417664,15582753474138238577759444596490244,41548278389801848337927787893686279,607499445508082256051076106640687123,62864142621368091974172672]

def dispWord (i : ℕ) : ℕ := (#[dispWord0][i/64]?.getD #[])[i%64]?.getD 0

def factWord0 : Array ℕ := #[22874158868285278333842177627812959651121828367196317010113612218369,1645504647738453056728834367706823210481099020315295471252800059,87211741539556415870704878060119122894602215041536967098574569711,2150674456420348792638837858250555067289153880786531248733908107265,128123921348391408642162899783963232216765857091491509044468760741985,1645505763395196705036748404611648750357205256372873063510836477,194125109159816207747274910040456057117560328249176533597030666239519,580863108824803395095905265819058200536015963410839892234365566977,1015276311868716623808813707026225110766341377771276351472092053505,12964930407135314901681295325921758520903992113211284295796540833965,1645505144266998526339114335622144925478006996626773194840211457,176068988572788813062802816722649292397903512299792160614749611751,2121055374468256852321923621491535042177180420936178251641292593837,5017143397811702339878162211475981550584901638210858438878933549513,1645506738065040995546579477879109924186614411508084456149745821,939583103139178505805386745238108637209434559059545615321308072431,1645504905197695070407966534358169486940096920417011772258517345,2486357386592013434091370734994248113304467362251528549751624567177,1645504770338086223940768268156505364963687996329111037948198913,1645504638543469992069369642337050900643483315928705901187302215,129994862898739426012886618113357702186712870659294145267367936001,467588220875351178162142424743589138644971134663134447172615216846579,1591202908908057986134470283398684009071493268840717341753960562771,268217242844889082294665583091686580830911818047608170388649969929,1548419788529672122580340691974350405213686239764994126529089765377,788196684475560775514311323323675153345426878727634454173274079233,1645523546473452912811061406315429952737956599998063695852732643,11125256312050206580677532112525820838868349609155860867468033523713,1645504558853701584448108231241061580941998995370210644233027781,87211741539556416278897691156135405691465710121658365337481291585,1645505257671674813177765447891819450935076586859151124875706369,432767698577009687112461016873346910757108570950627480986349207635,1645507409295407997485237334920513609579144843331704007283441665,179359997117344100847780353867193589923139334373140284381176266805,1645504558853701584448105838630669145810507130555941779155190581,2456738304082093116579569467766156116646565570918489878313480224847,3279490745159638549731377501636653693990653833035519201778826478185,245180184344826767741731652253370361635013301400157333487012020283,1645504558853749597060488363441284210954199213060312016537780225,1645504558853702309489933629578575981208844211631896836748345417,413021644210979276235963203419838246782368900622083245957009375233,8936735328749595736835791427801899501855988420766377569920819362569,1645504558853889552969488670741314764176316461873517962494738665,126155897896354855522995076340413519896180884632846778303309001261057,208979079130734654605613340819890015827271135516672618128539197663,100375777998126070165276473897243068597977240150237615492178116609,97084768883483652029436329424989435559203119674227896986460225607,1645504712103699824809971075451741448058255406759166285086458037,1645504785663041632599657981583721711575634221478244291377627195,146449905814604218007794936832435301236644332018425554643787765971,258344215500961870681739924076044079709590935426790253432173232129,1645504558853701584448106221448331867493403558338952711173571117,758577602075980137070451853604351871019562677546929757525414772737,455804762489846248655391324016761023073974224624357846979117580289,16894395290018354932531050703969358474991210235337478956384859996809,1645520447767469281983789194292863266098294561373022787936987509,1645504558853701584448105734950885410214186932043923065854231181,1645506544967922546640066167368636880287424829345595694409318401,1645504558853701584448207139096228441611637796088709241936806045,738831546238754008595472096555863605027693463823134093392675346131,1645504647738442954669659692534652436971183059425709885868736513,1645504899067711656675432290503925437582825695404008158401658881,1645504659998407281596942160077231070158361345611359415326213187,37387509055751414214468453757141480177146822619295189632229425807361]

def factWord1 : Array ℕ := #[1380578323594024364995947142453167840990414751067193735371714204519,185937078463797491141715558069048689242587081269276375102531913646081,45335296058865354850900096166914494406360111651915685083914510008321,23953609841015213592562401080824528963892445031765645647992179392513,722376500766686654076594737123623858570910872561621442188514689025,18385222419610340687112096022692066959052587235297915625380316711485,1645504669193380526792103536751871699280259034041132347622948865,12352802719425264101021382638555343654615107553218883206271467529091,1645555590955216751671084290683816048201330091986095179556716767,1645504558853701584448150062046129917963347504019456992212944415,327455406908452551278796261953671415676099209581575697890789032043,1645507728054480095106265000787544983802137370514188029864706049,1645510826760463962856688801804182479824254448219395942976061777,136576878259192597041155587594530462628315885894659090912305479681,1645517152902056420322743723846754531455060115227946365535388235,1645504558853713176553868149786176208399983109105802738474680547,248471188157034607990473849295499134259005153261100194604144132197,166195964508402034262871162192856954782119091830999335451395883061,1541837775204373029328144427247650451794835579489732548868425384103,807942737735129403610604559089808824315512698807849804317002301441,762610732595071793938304915762258057138647530924378414776600582160385,100375777998126087748968047899087546034393992953698173261975671111,1645504558853711600872434094010544247539277573304565437600629199,146449905603119835075290516431775823172324941902264664662611070979,1645504638543469709474326369584932426400556519322582266553565185,1645504558853701584448106553755331303946620197799662244010655745,408119685820004586136361693485599896354780348287141944899712443219969,1645504558853702026894890473798449028507093018398408678809010177,100375777998126064256471026317879492090389554919671466454796993795,1645504558853709288731150961722323362841850020418670161863639147,1645510829825454807665314206426778813016793426263559996996321893,465677790688905996500254440849708568283219087615735324889269141505,110248805342053300366676072036289337938208791290748230872416124929,801360719536494490504789062555199399056073784088049103862923003993,176068987634901544362161606378745940922679603288862705762468626433,455804763286743929411825804396526962295407558788953868996597252097,166195960530043610175023685894588073233323242991538590381850492999,97090203802294555860978043591472549294831315030023063522945019597,1645508466717332057006150286216262974964092031232548395139727361,269485927412518036001628762787786112261298626206373683911486934614087,169486978324740765723728118094426294747135529831616528727605772637,1645508941790949014662345409735817131066735220839614417488421595,146449905603119833294085394706531223290920218485252716506575280763,2585087660993692996181685249206837383754400153437672565700001005569,2318515921267111808938644725563714810216283510231422471855170126191,1645728787471259054858083794626658516448152210220794005342402253,1645504558853701821371223091007153505257870808488914792419950651,248471188157034607907693483286036189998161530358031383999568416121,1449689515001515018755037866406129462485279755869336957776434298881,14057545433297740419369343527791489803527235421617229669650535647241,1645505870669884565648968697055508882166672489581550784214990849,120121836740963737833528365244215544781016620100102715679835161609,9440259645353291563124740292650818747581940828280447937127278182479,87211741649896097287896347993507845593511284854502269701308022785,1645505184111882417582501528223979166068362583630264715083513909,1645504659998407281596770687007316321326103027662427374995117343,1645504558853701584448105995479606988887276550481877995647664409,1645505263801650382756980579790570360779396423894178607054982371,192937054850663356582520721067539338031833807181951716483213788446799,1645504899067711656675434603360638316262132536433867382107144193,455804762379506569219219719121245175425827724848930451624604729345,37219667582049891976233309757420173908162572757770543986315232280577,185942018727312871366530635988854661834670538452756290467816013825,1645504558855744563922420644247756393762340500440526726417612801]

def factWord2 : Array ℕ := #[97084771078017266760621822012912219975081941559351258188559155297,1645506560292878115150702794067669705465972057360727878360105733,1645504558853701584448110328762839605454507887395372629506394697,1645504558853701584448106210814538250552074855526836262594936905,245180179042392196782494030959804131815064012627410251089570693121,10437435407384181568639645599006331047873883519760192475702673539073,97084768883483652029436318881552972928877546844049598557280276235,22834666742101158298126271923004898669536570196638747960562340069377,1645504666128389445060496572663516150513872986553018480003645441,1645508206193088845263588704912033783475164573063843429954355261,1645535717553038569607712366279833191036328994981184589776552037,136576903790568309579561190201866956551541974843005094395732033537,1645504905197693820138987723937313806151473239294562532285481159,300803169591989960620633306713062416042727390085045338686723331194881,1645504770338086223940769485729328939286710218324914410950230207,1646293239293971644666696616495686450441750686055094241944667079,462386780884640710726704006374734852834863513226289086641435836513,1645527638236547098951194028056423683063029190626263434088415293,85765343032140112621630154166149734840746954433921572843820532367361,1403615387396521261871864850135571211891054081401236202726864454075,1645505119747069986664709889918398302574119782432546894076968961,208979111993569024815549118078818118674530961800044369536784269913,1645505993269527951954387960252415681736515462895883652807262525,1548420653316905833800867493935903745806499769586776698988106088449,1645695648787689645058268966826185162446160502251844325093672105,179359997390127090219126332215961127336131250544789886237115693467,110248805342053300366676071783736018857916998095817108092056764517,1645511022919893170854464196352694046406511978370860506188611781,1645505800175090770526328152940045049626823819040839158993009101,1645504558853701838498195124340792034669939462828139711354109953,1645504558853760601140199126391967170339023786265805921523335269,1645504558853701584448105734952647291043943537664300386422358017,41336719985108132616599215514369384630522566573268264403878398656583,179359996841493686589138109032399241606713492768890024333227854199,5349535315999892910596858141106803349770546532986078343804580004289,1645505119747069755450619823895927320462756254411660836042964993,122394274478110159117071055904438410493874182204376474215779695329351,1645506440758226150262005521293509140482024725794770384007988783,136576878259192597640599609641156784986641173652825731829250129921,1645505098292131969240983877089039313746230634921861219568582889,79785579471319118453020494308863475007794145563844152419237958254705,1645599791191602072513542012151486118470585088209953261245956097,860598883480523305657191080181124599144055897383158923541335769089,1645509616088987914800957190046673280924085954589281618078203905,185942014978828782698873089471607314516131540027769176924797009921,1645513358443097236381931250042416702367528725396725794271658951,1645510330231908485385546312485790958115613689864745827610657277,1645504797923005959526779418471520291586886135549158616847089665,32204169691334855946639975374559245941110391470516684131516316405271,8686618579496881933647915691671888044113478837959395979317152317441,100375778108465743866766943947178114105107031247512474511361441793,110248805636293543336375094777726284078915117429414961269016887297,208979079421908825693138078358783117927896707707314953588763000833,1114006624834113976625148849608823426882132159988966812592170337533,1645504558853701584448392111805665413469224572768620515938009147,1645504767273098153701622376350045199890961937275507197136076801,738831548031773791685448121346985810237516302773905924976514433025,1645504558853704741520002183967605900296867531582922131364642817,185942015086103466260615222285457313162599431143513690609115201619,1645505337361436838147347457253324707561237820540073709655818377,3799470025924253319691626475039338794417940804465965960411874858869,1645504558853745583639976777346081714014872253828461620688368869,1645505309776517002654009889569695210808595399014911562557228169,1645531297835906428085272384227625409815007579395884367541698561]

def factWord3 : Array ℕ := #[1645506167974019493631407598735202164266988084525234811442298881,1645505303646534445270092361916792079083986052775406132837538735,1645504899067712316063866320657390560787423428353818164992147457,1645504684518460320087411521834382831860952883924426923215696095,1235774000964490068377764352559696196830837588365358483307239571457,445931735035579350432947060028935893146848100395335727324835348481,1645504678388353771987454884033215932375327615393764410036060227,1645505138137016031754094290110477369545001189001419655865171969,1645504558853701584448105734950886922976915326160253158336495617,11859151344777908968684940254428587608670417712543891297766157058905,123233481803692570274729032567511433107030331116999908224889272664065,129994860029907772872535701974424236524635636677877266609155868623,115443663245750073104725849741882389840901923595847305898570152935923,136576879681348459264422454910226250601923347011461716441068208181,284672288418101140835102805134815172435604601500484456261082939393,1645504666128389690546929053189324936043956192417729850858536961,1645504659998407281596954282636550385443708075261794364969457189,1645504666128390318535913835836304367012878995365100326318243943,127719127246584510815105921296597940641767522821895772660628409287543,51032032885378812396350282337749947964155190845585832983325971578881,1645504558853701584448105734950885410214186932043926963537051649,1618483726985436050232284726753851881078071496444806804088995316760577,157190113847224382084554251123570173498854734966972433009899342921729,788196682958390189734523380516319066717039560415057413237723103233,10829065491851924111251591996403685474398473841220693223672570183681,1645504751948140812549357573808280911217337040998665945834881683,2654198981235018779611317764068891747156428799948548488254153818113,751995586280298231351562203822918065342979738835756608386385313793,1645508714981608412738689602788023041852692906064422593139572737,129994860223002211021637698127575950544146832053132145347195307135,1645504558853701584448105804070741191029814342960367113441640731,159614568548931579090906071587360908823535289198422843243945265521,1645518259363842146366652234183883130059151250975061977400868865,1645508843711234042433535407308332634685751970733072545191297337,208979079893917428613210609760187691361915258436059553717781825311,284680120356097388670025432026725032262909541536965356458952655853,228725133579519814344177850729666293840893152911752423321641158497,245180181387110373348193498389967446751639950212867055456486424577,6379621169747295378099883561559512836776305949434377459898521747587,482132835385530645979441573168349317784618932062190369311385714827,3931110387561428382438053845000721886263348331308745036965863227393,1645504558853713116609462799106724361164820083964628573205049319,393275589326965374062532006241963815027551189861351677003839832873,1645504558853704795755414323360625523531103569893177344248512513,1252229316658431152751327749514848330728746941165227243217629478913,1413488415013232692170264650664141961445628514891391834248047496899,1216027867861903760840394627206012513677222873542562659646996217857,1645504684518335935450993417661865522617432164257156038605675011,1645506137324108770511977902924044243306929248704338161710399489,185942015282262895397250662210192872714731084545024375249581375559,314291371093530976757565571152005080253478540369114248468571881473,1512218688179720848282709815322598649115587355747920546656105267351,1645506376393413134172657924896132711861465208640400944204349513,1651742609537715920632052836975147232451672314778075585604222977,1645505965684608099334086661593235941391337374090795175722877067,3690866722072997648349939102457797464005234824354594395623096582575,1645504788728032797111800793254500179493077960455500928227743343,24118160534961506065088723780347640411288853233482558195258213007497,245180179134341928275336876254939585034935829641914731253863546881,1645504558853701687209939750678173087475055241711052986477707265,110249127359211320609342908831221929225652667308388850089454469493,366947518307055614526649961121690512482463905336455409734197968897,1645508040683576526095241438440562028449154095990371470597423105,1645505616275698210950712338434294939562803736459058711510384747]

def factWord4 : Array ℕ := #[1645504669193386272891315591177652636248532599553433721496404179,116830824791204575064543479767209654459783490515458234503896500977,1645504666128389445060326226778944092720609172472677905561812993,91857000904829738061399050007207840935397747329252599944126127931393,88549536744607983934504098395200999950214646661061457759039599417621,1645519620219877214403805749905340800831881521785969286292963329,2381045094445317638540533543712879717558816110316247438307255921259,7564384454417638846030354525381237209868343711676217546584690262017,3269617555398768902097766619438362682174334615094252827401919660531,900090992856232200695259637008680077954129752920434926550897402677,129994860029907772872535701974424225598576854683618344283626536961,1645550153661038667226947396259053583283278563012767835211432003,1745881719711438911870559628446511614003339558499064728761908855671,1645504712103257029776795026859394892733348209837205105556848641,1645587543488705258564690245652172285636558921980490711767711745,1645504767273095142208990471686081102656235971061890934988865537,136576878259192609261250323793980295993044081075904248685386530817,159613942705337608794998467770962285529371174695531034109490318931,1645504558853701584448105734950886086129448504071243098757267583,73483297016294630727461312951774514898849654612279847532654206386447,169486969405616719448518433561532666558334672949909253304344379463,1645504678388354054582479842682009977478925299845174874641268885,9061793597169414170306279428248377218133560889404205893352419229929,1645504558853701584448105734950901624752826022936277621978169345,1645504558853701795680764255432947806840510733387224525385503635,179359996884403561807599908677575449172130981317026335588341514241,100375782445428148480721173634366604077463292896385935590677854789,1645513640422276755705480366515368538155016728440117916472442881,3476951129792880364263158639104860928333361903232292671485984636929,12902401234036798840204432717994055185076835382810964477405686664569,110248805535147738618539901811716855596210301422154243951955017787,570990081391990992895109274997440702465458101636279107713620770817,87211741628441157472140530949676092263972870029324426967106191457,728958518894826772542356961111102175323896334405139270795712790529,1645504638543470052013772619015302736532694798853519024569974785,1443107496879504882823823600635357542260866539847794563033162149289,120121832685981897971272620753667116951829298386337137325517045873,294545315762028377187939958836548530600293785691820819758725464065,939583102231941145612780539792640673389022914743147036285385840477,1645504558853712440094056831324037779175617527389893466760676011,4059459747436874638411629136784406995269388857898397664756679840761,63445719362574824219570035893627308843234787590293183374162667835701,1645504678388353771987437027184329864648706719015074589510205501,1645504558853703713901663252243028295800065538106293162640150361,87211741539556415776506503307686791416411404319218499699209142373,1645512757704845411059194916230966379834454675036297419735207323,11513595387991784968534402498662928715755998227431586124576505992269,129994875505047744536281393809935304541181307923871514142015750437,1645504834702917454565170021164927385355435682267877898826285057,6257853831494079073857640938424125483465274822296913995005354313347,1364123289998797451982184767383635060606233221007682736985422712241,166195963892338827919492172255837378832013132261949661799895793665,761868610041250893060043868249246458164277220426792301108463167845,1645923040476037108556123471638405204230335499275903718521834123,1645504807117982019254550900860458346847924928595187746771843557,22252158128656201803835155518573563643612071687515055436169578807775,1788663453809683465257275105780144073736083659783493710771621199873,18869000758803802417453957892783851252901650495577442857987086483457,10871848610222740816060174525964020096826356172726348524948167852199,1645505432376159878004755102888477288009586344771059792597746121,1645507795484283893205375441144191944662830750140286600411613445,9509370836923226762170391209309682864665415274611170869519925117031,294545325156226042912780309747549646229648060683058703640561713745,314291387917267024468928319628739811717715954029113914118203506795]

def factWord5 : Array ℕ := #[1645504751948194933781865116729770403128013316843132735977423335,84037563247933643421817471648733576683654010382074293066740992573441,60362043683044133870011428413148476462168708932308121998861071810561,1645504558853701584448105734950885410214186932044038740060931367,1645527340932414580162859494212399764642040366284806257566026411,176068987806541342974149853493538779678596179342972331113270214753,1795245472158502939720903845791386067588192994336783194750063738981,1645844193580459364468672828535736516036078884245681065580036097,87211741539556424083088083818028609294113959646035966786805956721,29354155800923358734045732332532164908050262379497716434969571622965,1645504558853701584448105734950890176283338180757981324403278677,1645504558853850140951461644928728280780056129694199094106390529,1645504558853701821371260795889230163520665993867433097442623489,1645507161031248276434140332072722133976687477262083470275903549,169486977218278985218556362375650480921741891245633546990301216769,396566643371312056352953482195426801344227442972256013493823603569,248471188157034611384468862778898950179129749201707487874179399681,317582379726969789009986407771946967244832246691817168328389033985,120121832839230202653794799009181531335993832385130058241716256991,1645504650803434036401437236451707418042389970494634412923159981,228725135694363661124461352294794306405817882755250836338815009477,18869000759750884425188444067402990238321154698247278445562268094829,1645505217826824216768555268411084209615594022873970916921966593,10318959305735375741432249994137023974644558669975255479003782316033,1645526062831134063201637839206676323851482214312896904803909909,1645504987952453026896986383668950839573369879645818258880201063,1364123278020812305059661665974821055959233935773325160366087340033,97084768883483652300613380166036807375292731665035415608805556225,3286072605630767405958068723632477243758059184123001642215188463617,1645504558854138559165190747863829501396309466123766962333941833,102993775747412674532251508573972317161160191523650193044647570309121,297836325462084085928691367396723767958529622828437439474072291637,709212472123844263909901560250806938778907378091003150702313734145,890217965512304965064609806054312018738774322037730085339209400321,4454380836670037252594923695703145681304247055600041113578773676871,1645504558853702026894890473798448538282837931779389559106699265,258344215500961844160623298652542802796543220029138711537671752317,1645508353312660768388921319148733450281261170977657718338224129,100375782365738355581529504482465562825766524622119694837078818817,100375777998126064113746256996772810944204508140827390291572949053,97810436391731340851728829118266217149537332723008402696073862185141,1645504558853703365653226375545440515725991154717835143833190551,1645504715168246752768769869704144333338875993022806206250483869,119030863163221463164336375770467720162282621762099777658711091183809,327455407043312105527330223416840825246792342842690503038923177985,1645992514628887887395743638868218999048364983518647921617666049,1645504758078122108246315935064040454700516802549349767448625153,5826731637577067798805201966726141000974176170215936920417917206589,1645556078288794413899746025861244473648615066452730450043572503,1645504850027854348966989562087586225186157248660649909573124247,274799261074173908193109659141302043590389810621867419256099963197,97084769048993171299300967867938514531344008488124739646321065985,97084768883483652029436318323277217284031669316545367962445414909,21682813551823064522632262513177946897980295330881135242547187154997,1645504678388353889021747584495079664350341726757606976091324523,1645504684518335935450996522738484040294557290695036824004329701,1645504721298228916232338021190996112015184671123718319917498469,53529908754217686252996920937185224858251459179148758923844404641793,317582379791334601809134120265218067126704514355041970772387039535,248471188157034628799745208948394201252478230871174872670683541329,1645504813247961493783460228127795101918634920247141148712239105,3088620443528790322607409774144021054881295213473994478577524934485,445931735142854020938227325755688020315396692308070952540009700887,116830824040281760040257939392271482415519545773557876982284288607]

def factWord6 : Array ℕ := #[166195960290974305874161904011395853756727292016142585480783868953,1645505266866642003988386498251605929892814462181309699965932673,1645504788728036114035461233464280253077368030989448804023941861,1788663453809683463738683533481195022797385548048338060747340775927,1645504558853702078275807767446107126738600319315028325596921857,1645504558853702549267624949688890663339033832509504492742378853,116830823706197732257091966642574863949894649323232159007462490897,1645690757061916935523661023168631322930882206254887705774138195,169486969696790872498486855190810577928550606691407585600818118759,1645504724363302918200553417383069594656409865422832515963422299,55290598630551376717991412639661927866333589220745255375429361991861,1645504693713309180646325270485424004939443901568199868899394483,3911364334482694227915594395912940686159400011143699401640045969481,1645504559087978995262353724903524563741803077447355029033844903,373529534513446271193399542131957359363010365751108928729799202005,1645504987952453101113866095998078033961239065348120156565405697,462386780608791393387839476851009028053223788909109601798702759937,2446865276738165881379948446974143187388026688132472847805513204121,1645505548845820983812308362048954124277333476660106491687075941,3138597546029651549564930549471178152314001355498237162221015872307201,1645504558854074196003240607502920892284164904028264417625978567,72614470623481279788136271595544258847705147006855261934721783828177,32256825837469503666481058325345499656017987407354631322056228077569,208979079103149726477810883978717102214672480482359647101371246019,1645504638543482700282825379231768214549158580155471622330908673,245180184476621383733825436561257177877677138664622768034290860145,521624944672354816317541620131330947719454608522375166159220637869,1645504941977586800920320441509707956120953933120956197593153775,1645504558853720561133427953393463961184452829621303703733534721,61398711547327693546787507233172631255817979769755194268440221194433,179360734983295900053165625834074658795289593308655777680503865345,159613942153639214294511141517359812957836770780000002115574431815,6307218968314859960902219046555801829765459167724443836811166351907,116830823920747143585291842806080125124523728284411418730863526771,1645504558853701658664989533326766016485776679296003416214471077,100375780342844241638556209976662868846094040484870126324473135105,1645540566368929769372725109545568593844409396838727799621696913,1645504666128389445060328329617633352656997827743391324917727285,1645504558853701584448108582157252490442710149112112391814905857,7719061878395310159673887461014813577175796880783836230194995296337,1645504558853701807098745900760410771642364146459559831061665427,3967311487828624897528926722171279106537573149258693678157749290327,120121841761419129881449795378872076002922958720439962120482717749,1645505478351026103981420837688151212265441521598539819997200455,1645504981822931090869925297361214952001778984539417998941749249,268217248064568892602770565632773143297202692379471721221834407937,1645505631600580755760393652355418920344075321791902522573586433,1074514721373700875442454685207448077835447125330926050389226689149,208979078781325662895974222880733672582809820386166612697234859239,1645505429311168933288755782264145413185256294639277520229288395,1645504721298229281607734053661405313239022294652600509456711681,11727510981335454162437977424360139949909325921666167600889240486025,1645504558853857919451373974972797721754105949295851042131414275,5579905954076966604802359186509968929819608945037618810312735064065,324164407338192314702117321764963864477715559216679916786115674113,110248814601391358278376572501014738146824993907850580404750778477,1645504558855478059669752183946598762538445042277508275433898423,1645504822442934824613647893068678561703265538780173997453607543,455804762655355766575079594742254153301578210807007051159118544963,1645504822442934807487208813699907089784558008575139817061351825,100375778191220502262848252841543642724584067523315155895947625035,110248805725177185734436541967637253534573342680964915374235582465,1645504724363220115011184339836824263865064992024444388067246279,176068993452254615179788945595090363668377879527393154052223139979]

def factWord7 : Array ℕ := #[100375787098084585986626956552799304252873123059265678663798066861,1645504558853701769990305786725670712838307354135451040875544577,1568165843707925168163284755989003743196497827391940000257388052539,159613942061689529412723405528842170161726228646847697379886388201,17002998590801554529223788047803572383075088364484213111293646733313,258344215500961844160623298397331028086160107750428122218667966721,2318515925521319430382352185578471743926386224551720003635882492371,1645504684518335935450992120335341636539539988780553418739548161,8354226789722622709644064198225132756498617833352945541007336804089,1645504558853701658664986050749419243732418348154698272551731201,169486969512891405830502044003242522259352151279540462569436217345,1645504558853701764281315015901830423558219082680310147001090149,2012452073724902138010401605666611890266251325817435753871994519625,1645504558853829348807062631224923219057774632605320299053004257,1645506774842270672189046190245419622526108043723083387261427201,1645504684518335935450992120335341636539697636961227912872199367,1943340882197876833605199058711336451458867160003527887885137084417,245180241473195539617963856555779952196954617767176704096693387325,1953213912143981496081846157880503402797873357556792460958012276959,129994860701140819771795099232646633575130847978659057378273526097,297836325042180307585858556119438356634418044031464886814606622721,3404548930036995067770848356578860110330501177436955423199897583617,166195960290974334930070450404187419422222219017724950209439465581,499359622505710608902268635998048993931511101859023257894009972981813,1645506560292879793593983418799772204741033380952738152100921345,79183324808114813146333295732280504182359325164855044238501738512285,159613942061689481811158356541407478901900862183503980848840966145,1645504831637907858576322522736656339528706605958627231866552321,613773200008006983617099528100789585270932907490009771037809443909,1645513634292294734966694466865115682010889200869349762548105217,1645504724363219997964111287652360278417460556415155576005197885,177370581738613166817175439174630522274237164050513213095514975764583,97084769432117058893567801470704004315417952107581515040510967911,1645504558853701584448105734951216673065179385522443769224381011,545670702768224473069433312890049884861827694893778674853190779797505,689466409519117843464430939427313609055248338350387832022372559185,1645504558853701858479662862101070168757017591453014837489044211,1645504558853701584448105734950885410214186932043924506815758415,4016676631548700709468956103910304630411373421695784467670490939393,100375777998126064273597998566548117826452682869465402492437135361,19481128454127290843618201036057334876376509589410643464024913608943,116830823742977625323508159391234199425473266631186178910034329601,2259277775345230604191458129542793845356832021363215718106173276161,1645504558853701584448105851922966625462982573560892432786128897,366947517982166504934026735465054977748316751491949074261796192467,1645504558853709120315923222419060864196215845803941665739638117,258921787599130314412094040346443851676265736196721687663813572168295,1645505539650847738616975084292983133035275639328408302646202399,1114006587165373583023639785585243704878650441325878108618139631617,376820543628088679195781079435122024301803118385008849870741573483,1645680440301935680780601805722497396898582577864506049554284545,1541837770211502557195642011497969848983874962583968838231141649067,1645505092162152534675016897450943516240958775922655867856486581,89023442055715790350376087468899192923489421206664765343083559649281,225434124443422464687745468347534682011683289643259331007851004043,857307874365880843590666942227130740864733995228475160157883465729,1645505089097158849643447865838433853230571628131335635860455425,10345287154518912238226989082996483496320357567453854387604767637703,1645504558853703185820028539247539307066947795484171355794964481,97084768990758340087008737045145334128101000437800993907256852481,1645504558853701701482486488792101908252766376573033128526872733,1645514829638826495477523481762010148254505292993968728335974401,1137043999834350362156969187874106673413761084792604546334617239829,294545315872368057015177525999072579353016476576904477476221091841]

def factWord8 : Array ℕ := #[146449907212240152784659139245787374746345553724927596367982887001,801360719527299517014107269656740402063370447713218617595729557671,1645616522977917246288163072939960744496422294231076942867595493,1645504788728032825656754774979585529708241932267437777364209231,1645504558853701798535259640844867650661125295097271973224382465,1645504558853730254999785300287381957070735408228050611835240521,807942797861059453942888027977023663472551919414909746101318844697,87211741539556415876413841813054719039910414564766855372818350141,1645504693713310505132227700294455238571928343752590740051468519,1645505272996627607119020416881226441524181744015159622503497799,1645504558854706338278817642223278394482531713940980023653594847,1759044371857591523533094616809067450848952328032584614586091569259,1645504558853710650325449912204748042496885652675842405604261889,185944465172544399750497892811136049098628584057953496043804950839,801360719416959841108946218613201081774011433539567890530148870495,1645506471408138254957201751155764241516651355687135179310110587,100376117914832002851756048706570945662954288003099657701009916655,1645507832264182591540964168456547988456908587855125958828752897,1645504558853704119240007980735634169730073309091733698057863379,279131874576875583060571607941115208024391624801627961029237424521217,1645505827760010303443154547945430694175934313653126738271535105,1645525523392700772532459043829133931692152004881613270735126529,1645619321314780233852477640916408736146650696575140148977616715,5082963577566737959841773328765110859544048126256385674614988079175,87211741539556416176135858062892360820167365843623104578049803811,413021665607682017420146566801762551927097669386050346007050323043,1645519083846980451008184462716642122655708646092726325959720961,1645504558853701584448106641484378817777141679899016022133309511,97084769757006121635358180147772676894902759280934333068204837673,62803974167885933765590507395544975520918161300603669772670123114497,1645504647738443071703970321623723231711569178246485638211698689,1645531003596758105985847054150609830433463165434223109049679873,1645505073772203458111531413951476955970423391822817455295692903,258344261095769177746645292578121290616745269710480393809130773083,1645506140389103839973808699810277597702590140794833957204000949,176069114540857281294146978373442312531254070326888170012796781137,120121832685980536770894142305911869299798766499975253811886335525,1645504558853701584448134188405363714437579293579253896265597491,1630695016306847683317867597487574986105938084428539022951640472145,1645504558853701695773426707109177212853815088926794487802364007,136576878384857231691880481363801823513022953645515602031036858439,1645505456896088668874755232714391901890821675869400959161466981,376820548222510310905821562924361732314001286063924730442574464193,87211741941070247706020163977516547074942700242523246446942093365,1114006585580773192355335490370150836220320905103296064268777029633,1645504880677765166284765990203761111779115720257599108320068693,1645504638543469709474326369584930822030278575836672639633457585,16983252536386484263597209656020267890821484526244395101890006745089,890217965619579652208743686687276602751468541038019085891968958465,12389003812164842519490334763639004859018909592928108615826952683521,20119584222367918772971101332773743571864343727695120735933571268609,1645504669193401418843829629779753533440357677335371349309259777,3917946351237718349755252783806533862854715955320801891750504301113,7896776370586000291981006030598780953471732505088638746920335969345,1645504831637907858576322855043682612045940091875101346942156801,37259159692740482082591184716371906224927882413196741209852953493667,1645525155594188520304109397353720828341442718499023499399529727,107242468535166019231317120466177492801173554425860810872131871047681,1645504558853701584448148538750810041051704781394240803908354049,2456738304082096196063426660027559363055122734118590992018086821889,8216004254706314264267540868206669706254384068635139018860301362987,505169901471445848223819853085423858182409189606994168797338796631,376820543729233385295413593493656566183520730591581686669261144065,1645504558853701701482416536839595656993636537582988588417548289]

def factWord9 : Array ℕ := #[1645504721298229101774537549249950310335508772318148603240513537,1645504558854020160405594884809292715567140641514454334417403905,1645902425346021186513512838002840954930436788016078716437268039,3911364334976157792137209506849852062440023245482881865797769102283,1645504558853701670082967297308478273711345099013643334856999049,623646227318219317970979791462520403936602346728174510170148175975,837561819779171076779101507222627438809475469473033910608170319873,136576878259192600235335914980591840713898330291955158069368848385,2071690249941155193869437315572361420681903581724309959674563661399,413021643889155212123190401443408367436713808829605655310374014571,161215017994432052063591088859371300450828563334554338344241826103297,1645504558853701864188653505319022097638237186258486612566474753,228725133677599529344951614695209618970640776144604133598957666305,5546995863880689719296110906953538374864217607558580426091825988033,1645504558853702235273053608868690760116989352715299759121760827,949456129575868388057110845923533964066639702755650495018776397385,38720367738326831873490872971309408267653989105370882612878024661503,505169899099142750483868675892588755132880209843385598487226745709,2140801429165306297756129596924044349209583697450445420701249700007,87211742455988751249563250324923426631547930354774094560068894721,1645506278313698710006961812560547036051997086572284824527044789,1645505695965392906937638636844379887511531820922417616378660369,738831547237941101294267044451237118357825475288471527318139976267,1645582173622864361035592328740095566153686795480728306169413883,327455406908452498333615853224386971855232531882882747163511619637,1645504558853701584448106912646899688108688187182327782690521197,1645504558853701958387053731076663743231927075612039675948040193,237902112383829538521528383572368373336498727410416369978952569061377,3555935349169556434189165761873420005526250173153295301636498915395,1645504730493203386006178433451177699354212187041506839958128291,1645525063644038444257910590344022682072940114906084835325903099,1645508555602072274011568441680078251542840194095881702789349527,1645505089097158724045843169909730552771417521478028910049361921,268217273215885709516389148386212905494601670662321148164405464111,1645504684518338812782340615550465962480864904995999206615285761,376820543628088680206272447038003800390225687785420795935828475905,1645558882755634284111218639205671888575509634346031566850883645,100375780269284459504871858189311013945169744320491223110805094401,34731664695275832092553692573561698686306117560752434702761049725781,1645504558853701584448105804070743025656950543975457637441475167,4737407620700924191825968411520570877562263932278562790468466256791,5313334215818516145888673387348064620597875875449943440652681347929,116830823571338133772443015706937770968232492080228206977367408641,613773313734501077671635866251765566874212739159473689822385668097,268217283603141637068766708664974095380546134387308283424543866881,1645507544155015191199601894106118054541625459451922076401664001,1645509042935654232255785575371343971112355846764730288107945985,1645504558853703337108272377869622172292646986690977545798549505,1858917092815847113496998994215964005028328654357017919835]

def factWord (i : ℕ) : ℕ := (#[factWord0,factWord1,factWord2,factWord3,factWord4,factWord5,factWord6,factWord7,factWord8,factWord9][i/64]?.getD #[])[i%64]?.getD 0

def hintFactor (p : ℕ) : ℕ :=
  let h := p%503
  let t := (dispWord (h/8) >>> (16*(h%8))) % 65536
  let i := (p/503 + t*(1+p/2514497%65521))%4999
  (factWord (i/8) >>> (30*(i%8)))%1073741824

def passesHint (p : ℕ) : Bool :=
  let d := hintFactor p
  !(1 < d && d < p && p%d == 0)

theorem passesHint_prime {p : ℕ} (hp : p.Prime) : passesHint p = true := by
  simp only [passesHint,Bool.not_eq_true',Bool.and_eq_false_imp,Bool.and_eq_true,decide_eq_true_eq,
    beq_eq_false_iff_ne]
  intro ⟨h1,h2⟩ eq
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero eq) with h | h <;> omega


end X1Seven

/-! One-sided compositeness tests for candidate successors. -/
namespace X1Seven

def binaryPow (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1%q
  | f+1, x, e =>
    if e=0 then 1%q else
      let r := binaryPow q f (x*x%q) (e/2)
      if e%2=0 then r else r*x%q

theorem binaryPow_eq (q f x e : ℕ) (lt : e < 2^f) :
    binaryPow q f x e = x^e % q := by
  induction f generalizing x e with
  | zero =>
    have : e=0 := by simpa using lt
    simp [this,binaryPow]
  | succ f ih =>
    by_cases h : e=0
    · simp [h,binaryPow]
    rw [pow_succ] at lt
    have hh : e/2 < 2^f := by omega
    simp only [binaryPow,if_neg h,ih _ _ hh,← Nat.pow_mod,← sq,← pow_mul]
    split_ifs with even
    · rw [show 2*(e/2)=e by omega]
    · have ep : e=2*(e/2)+1 := by omega
      conv_rhs => rw [ep,pow_succ]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

def fermatPass (b p : ℕ) : Bool :=
  if p ≤ b then true else binaryPow p ((p-1).log2+1) b (p-1) == 1

theorem fermatPass_prime (hp : p.Prime) (hb : 0 < b) : fermatPass b p = true := by
  unfold fermatPass
  split_ifs with h
  · rfl
  have hb' : b < p := by omega
  have cp : b.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun d => (Nat.le_of_dvd hb d).not_gt hb')).symm
  rw [binaryPow_eq _ _ _ _ Nat.lt_log2_self]
  have he := Nat.pow_totient_mod_eq_one hp.one_lt cp
  simpa [Nat.totient_prime hp,he] using congrArg (fun n : ℕ => n == 1) he

def smallTests : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47]

def plausible (p : ℕ) : Bool :=
  smallTests.all (fun b => b == p || p % b != 0) && passesHint p

theorem plausible_prime {p : ℕ} (hp : p.Prime) : plausible p = true := by
  have ht : ∀ b ∈ smallTests, b.Prime := by decide
  simp only [plausible, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_,passesHint_prime hp⟩
  intro b hm
  simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  by_cases h : p%b=0
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (ht b hm) hp).mp (Nat.dvd_of_mod_eq_zero h))
  · exact Or.inr h

end X1Seven

/-! Complete generation of the smallest permissible prime and of all path roots in a window. -/
namespace X1Seven

structure Candidate where
  p : ℕ
  take : Pick
  deriving DecidableEq, Repr

def exponents (lo H d : ℕ) :=
  let j := (lo/d).log2+1
  List.range' j ((H/d).log2+1-j)

def candidates (lo H : ℕ) (atoms : List ℕ) : List Candidate :=
  (picks atoms (H/2)).flatMap fun v =>
    (exponents lo H v.d).filterMap fun j =>
      let p := 2^j*v.d-1
      if lo ≤ p ∧ p < H ∧ p ∉ ({23,137,547}:Finset ℕ) ∧ plausible p = true
      then some ⟨p,v⟩ else none

theorem exponent_mem {lo H d j : ℕ} (jpos : 0 < j) (dpos : 0 < d)
    (lower : lo < 2^j*d) (upper : 2^j*d ≤ H) : j ∈ exponents lo H d := by
  have hb : (lo/d).log2 < j := by
    by_cases eq : lo/d = 0
    · simpa [eq] using jpos
    · exact (Nat.log2_lt eq).mpr ((Nat.div_lt_iff_lt_mul dpos).mpr lower)
  have hd := (Nat.le_div_iff_mul_le dpos).mpr upper
  have he : j ≤ (H/d).log2 := (Nat.le_log2 (by have := Nat.two_pow_pos j; omega)).mpr hd
  simp only [exponents,List.mem_range'_1]
  omega

theorem candidate_complete {atoms : List ℕ} {p lo H : ℕ}
    (atpr : ∀ r ∈ atoms,r.Prime) (hp : p.Prime) (not2 : p ≠ 2)
    (notCore : p ∉ ({23,137,547}:Finset ℕ)) (lower : lo ≤ p) (upper : p < H)
    (hd : fee p ∣ atoms.prod) :
    ∃ v ∈ candidates lo H atoms, v.p=p ∧ v.take.d=fee p ∧
      v.take.d*v.take.rest.prod=atoms.prod ∧ (∀ r ∈ v.take.rest,r.Prime) ∧
      (v.take.d=1 ∨ v.take.key.Prime ∧ v.take.key ∣ v.take.d ∧ v.take.key ∈ atoms) := by
  let j := (p+1).factorization 2
  have jp : 0<j := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) <|
    even_iff_two_dvd.mp (by simpa using (hp.odd_of_ne_two not2).add_odd (by decide : Odd 1))
  have eq : 2^j*fee p=p+1 := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have powle : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0<2) jp
  have le : fee p ≤ H/2 := (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr <| by
    have h := Nat.mul_le_mul_right (fee p) powle
    rw [eq] at h
    omega
  obtain ⟨pick,mem,val⟩ := picks_complete _ _ _ atpr hd le
  obtain ⟨product,sub,tag⟩ := picks_account _ _ _ mem atpr
  have ej := exponent_mem (d:=pick.d) (j:=j) (lo:=lo) (H:=H) jp
    (val ▸ Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)) (by rw [val,eq]; omega)
    (by rw [val,eq]; omega)
  refine ⟨⟨p,pick⟩,?_,rfl,val,product,fun r h => atpr r (sub r h),tag⟩
  apply List.mem_flatMap.mpr
  refine ⟨pick,mem,List.mem_filterMap.mpr ⟨j,ej,?_⟩⟩
  simp only [val,eq,Nat.add_sub_cancel]
  simp [lower,upper,notCore,plausible_prime hp]

end X1Seven

/-! A finite, fail-open search of continuations of a prime prefix. -/
namespace X1Seven
open Finset

def options (s : Node) : List Candidate :=
  candidates (lower s.N s.D s.start) (cutoff s.N s.D s.atoms.length) s.atoms

def extend (s : Node) (v : Candidate) : Node :=
  ⟨s.N*v.p,s.D*(v.p+1),v.p+1,v.p::v.take.rest⟩

theorem true_child {a : ℕ} {T R : Finset ℕ} {s : Node} (ha : 262 ≤ a)
    (seven : Seven a T) (r : Represents a T R s) (ng : 0 < gap s.N s.D) :
    ∃ v ∈ options s, Represents a T (R.erase v.p) (extend s v) := by
  obtain ⟨t,ht,hCut⟩ := must_extend ha seven r ng
  let p := R.min' ⟨t,ht⟩
  let small := R.erase p
  have mem : p ∈ R := min'_mem _ _
  have le (q : ℕ) (hq : q ∈ R) : p ≤ q := min'_le _ _ hq
  have lt (q : ℕ) (hq : q ∈ small) : p < q :=
    lt_of_le_of_ne (le q (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm
  have notmem : p ∉ small := notMem_erase _ _
  have eq : insert p small = R := insert_erase mem
  have pr (q : ℕ) (hq : q ∈ R) := seven.primes q (r.sub hq)
  obtain ⟨hd,cap⟩ := capacity_consume notmem (pr p mem).1 (pr p mem).2
    (fun q hq => ⟨(pr q (mem_of_mem_erase hq)).1,lt q hq⟩) (eq.symm ▸ r.cap)
  obtain ⟨v,hv,eqp,eqd,parts,apr,_⟩ := candidate_complete r.atoms (pr p mem).1 (pr p mem).2
    (seven.excluded _ (r.sub mem)) (lower_mem seven r _ mem) ((le t ht).trans_lt hCut) hd
  refine ⟨v,hv,?_⟩
  have dp : fee p > 0 := Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)
  have quot : s.atoms.prod / fee p = v.take.rest.prod := by
    rw [← parts,eqd,Nat.mul_div_cancel_left _ dp]
  have ppos := (pr p mem).1.pos
  have denom := r.den
  refine ⟨fun q h => r.sub (mem_of_mem_erase h),?_,?_,?_,?_,?_⟩
  · intro q h
    rw [eqp] at h
    change v.p+1 ≤ q
    rw [eqp]; exact lt q h
  · intro q h
    rcases List.mem_cons.mp h with e | h
    · exact e ▸ eqp ▸ (pr p mem).1
    · exact apr _ h
  · change capacity (v.p*v.take.rest.prod) (R.erase v.p)
    rwa [eqp,mul_comm,← quot]
  · change 0 < s.D*(v.p+1)
    positivity
  · change (1+1/(2:ℚ)^a)*gain (R.erase v.p) = (↑(s.N*v.p):ℚ)/↑(s.D*(v.p+1))
    rw [eqp]
    have gainEq := Finset.mul_prod_erase R (fun p : ℕ => 1+1/(p:ℚ)) mem
    change (1+1/(p:ℚ))*gain small = gain R at gainEq
    have e := r.mass
    rw [← gainEq] at e
    change (1+1/(2:ℚ)^a)*gain small = _
    push_cast
    have pd : (p:ℚ) ≠ 0 := by exact_mod_cast ppos.ne'
    have sd : (s.D:ℚ) ≠ 0 := by exact_mod_cast denom.ne'
    have p1 : (p:ℚ)+1 ≠ 0 := by positivity
    field_simp at e ⊢
    linear_combination e

def closes (prune : Node → List Candidate → Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, st =>
    if st.N ≤ st.D then true else
    if gap st.N st.D = 0 then false else
    let opts := options st
    prune st opts || opts.all (fun v => closes prune fuel (extend st v))

theorem closes_sound {a : ℕ} {T : Finset ℕ} (ha : 262 ≤ a) (seven : Seven a T)
    (prune : Node → List Candidate → Bool)
    (valid : ∀ s R, Represents a T R s → prune s (options s) = false)
    (fuel : ℕ) (s : Node) (R : Finset ℕ) (r : Represents a T R s) :
    closes prune fuel s = false := by
  induction fuel generalizing s R with
  | zero => rfl
  | succ fuel ih =>
    simp only [closes,if_neg (not_le.mpr (node_bounds r).1)]
    split_ifs with h
    · rfl
    rw [valid s R r,Bool.false_or]
    obtain ⟨v,hv,child⟩ := true_child ha seven r (Nat.pos_of_ne_zero h)
    apply Bool.eq_false_iff.mpr
    intro yes
    have ok := List.all_eq_true.mp yes v hv
    rw [ih _ _ child] at ok
    contradiction

end X1Seven

/-! Checking a large subtree by referring to separate proofs for its largest children. -/
namespace X1Seven

def plain (fuel : ℕ) (s : Node) := closes (fun _ _ => false) fuel s

def memo (fuel : ℕ) (saved : List Node) (s : Node) : Bool :=
  if s.N ≤ s.D then true else
    if gap s.N s.D = 0 then false else
      (options s).all (fun v => decide (extend s v ∈ saved) || plain fuel (extend s v))

theorem memo_sound {fuel : ℕ} {saved : List Node} {s : Node}
    (ok : memo fuel saved s = true) (prior : saved.all (plain fuel) = true) :
    plain (fuel+1) s = true := by
  by_cases d : s.N ≤ s.D
  · simp [plain,closes,d]
  by_cases g : gap s.N s.D=0
  · simp [memo,d,g] at ok
  simp only [memo,if_neg d,if_neg g] at ok
  simp only [plain,closes,if_neg d,if_neg g,Bool.false_or]
  apply List.all_eq_true.mpr
  intro v hv
  have hop := List.all_eq_true.mp ok v hv
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hop
  rcases hop with found | done
  · exact List.all_eq_true.mp prior _ found
  · exact done

end X1Seven

/-! Concrete tables for the stripped exponent-seven support below 512. -/
namespace X1Seven


instance tableDec (rs : List Row) : Decidable (tableOK rs) := by
  induction rs with
  | nil => exact isTrue trivial
  | cons r rs ih =>
    letI : Decidable (tableOK rs) := ih
    unfold tableOK
    infer_instance


def rs79 : List Row := []

def rs78 : List Row := ⟨509,255,302231454903657293676544,510,509⟩ :: rs79

def rs77 : List Row := ⟨503,63,151115727451828646838272,257040,256027⟩ :: rs78

def rs76 : List Row := ⟨491,123,75557863725914323419136,126463680,125709257⟩ :: rs77

def rs75 : List Row := ⟨487,61,37778931862957161709568,61714275840,61220408159⟩ :: rs76

def rs74 : List Row := ⟨479,15,18889465931478580854784,29622852403200,29324575508161⟩ :: rs75

def rs73 : List Row := ⟨467,117,9444732965739290427392,13863494924697600,13694576762311187⟩ :: rs74

def rs72 : List Row := ⟨463,29,4722366482869645213696,6432661645059686400,6340589040950079581⟩ :: rs73

def rs71 : List Row := ⟨461,231,2361183241434822606848,2971889680017575116800,2923011547877986686841⟩ :: rs72

def rs70 : List Row := ⟨443,111,1180591620717411303424,1319519017927803351859200,1294894115709948102270563⟩ :: rs71

def rs69 : List Row := ⟨439,55,590295810358705651712,580588367888233474818048000,568458516796667216896777157⟩ :: rs70

def rs68 : List Row := ⟨433,217,295147905179352825856,251975351663493328071032832000,246142537772956904916304508981⟩ :: rs69

def rs67 : List Row := ⟨431,27,147573952589676412928,108853351918629117726686183424000,106087433780144426018927243370811⟩ :: rs68

def rs66 : List Row := ⟨421,211,73786976294838206464,45936114509661487680661569404928000,44662809621440803353968369459111431⟩ :: rs67

def rs65 : List Row := ⟨419,105,36893488147419103232,19293168094057824825877859150069760000,18713717231383696605312746803367689589⟩ :: rs66

def rs64 : List Row := ⟨409,205,18446744073709551616,7910198918563708178609922251528601600000,7653910347635931911572913442577385041901⟩ :: rs65

def rs63 : List Row := ⟨401,201,9223372036854775808,3179899965262610687801188745114497843200000,3069218049402008696540738290473531401802301⟩ :: rs64

def rs62 : List Row := ⟨389,195,4611686018427387904,1240160986452418168242463610594654158848000000,1193925821217381382954347194994203715301095089⟩ :: rs63

def rs61 : List Row := ⟨383,3,2305843009213693952,476221818797728576605106026468347196997632000000,457273589526257069671514975682780022960319419087⟩ :: rs62

def rs60 : List Row := ⟨379,95,1152921504606846976,180964291143136859109940290057971934859100160000000,173306690430451429405504175783773628701961059833973⟩ :: rs61

def rs59 : List Row := ⟨373,187,576460752303423488,67680644887533185307117668481681503637303459840000000,64643395530558383168253057567347563505831475318071929⟩ :: rs60

def rs58 : List Row := ⟨359,45,288230376151711744,24365032159511946710562360653405341309429245542400000000,23206978995470459557402847666677775298593499639187822511⟩ :: rs59

def rs57 : List Row := ⟨353,177,144115188075855872,8625221384467229135539075671305490823537952922009600000000,8192063585401072223763205226337254680403505372633301346383⟩ :: rs58

def rs56 : List Row := ⟨347,87,72057594037927936,3001577041794595739167598333614310806591207616859340800000000,2842646064134172061645832213539027374100016364303755567194901⟩ :: rs57

def rs55 : List Row := ⟨331,83,36028797018963968,996523577875805785403642646759951187788280928797301145600000000,940915847228410952404770462681418060827105416584543092741512231⟩ :: rs56

def rs54 : List Row := ⟨317,159,18014398509481984,316894497764506239758358361669664477716673335357541764300800000000,298270323571406271912312236670009525282192417057300160399059377227⟩ :: rs55

def rs53 : List Row := ⟨313,157,9007199254740992,99504872298054959284124525564274646003035427302268113990451200000000,93358611277850163108553730077712981413326226538934950204905585072051⟩ :: rs54

def rs52 : List Row := ⟨311,39,4503599627370496,31045520156993147296646851976053689552947053318307651565020774400000000,29034528107411400726760210054168737219544456453608769513725636957407861⟩ :: rs53

def rs51 : List Row := ⟨307,77,2251799813685248,9562020208353889367367230408624536382307692422038756682026398515200000000,8913600128975300023115384486629802326400148131257892240713770545924213327⟩ :: rs52

def rs50 : List Row := ⟨283,71,1125899906842624,2715613739172504580332293436049368332575384647859006897695497178316800000000,2522548836500009906541653809716234058371241921145983504121997064496552371541⟩ :: rs51

def rs49 : List Row := ⟨281,141,562949953421312,765803074446646291653706748965921869786258470696239945150130204285337600000000,708836223056502783738204720530261770402318979842021364658281175123531216403021⟩ :: rs50

def rs48 : List Row := ⟨277,139,281474976710656,212893254696167669079730476212526279800579854853554704751736196791323852800000000,196347633786651271095482707586882510401442357416239918010343885509218146943636817⟩ :: rs49

def rs47 : List Row := ⟨271,17,140737488355328,57906965277357605989686689529807148105757720520166879692472245527240087961600000000,53210208756182494466875813756045160318790878859801017780803192972998117821725577407⟩ :: rs48

def rs46 : List Row := ⟨269,135,70368744177664,15634880624886553617215406173047929988554584540445057516967506292354823749632000000000,14313546155413091011589593900376148125754746413286473783036058909736493694044180322483⟩ :: rs47

def rs45 : List Row := ⟨263,33,35184372088832,4127608484970050154944867229684653516978410318677495184479421661181673469902848000000000,3764462638873642936048063195798926957073498306694342604938483493260697841533619424813029⟩ :: rs46

def rs44 : List Row := ⟨257,129,17592186044416,1064922989122272939975775745258640607380429862218793757595690788584871755234934784000000000,967466898190526234564352241320324227967889064820446049469190257767999345274140192176948453⟩ :: rs45

def rs43 : List Row := ⟨251,63,8796093022208,268360593258812780873895487805177433059868325279136026914114078723387682319203565568000000000,242834191445822084875652412571401381219940155269931958416766754699767835663809188236414061703⟩ :: rs44

def rs42 : List Row := ⟨239,15,4398046511104,64406542382115067409734917073242583934368398066992646459387378893613043756608855736320000000000,58037371755551478285280926604564930111565697109513738061607254373244512723650395988502960747017⟩ :: rs43

def rs41 : List Row := ⟨233,117,2199023255552,15071130917414925773877970595138764640642205147676279271496646661105452239046472242298880000000000,13522707619043494440470455898863628715994807426516700968354490268965971464610542265321189854054961⟩ :: rs42

def rs40 : List Row := ⟨227,57,1099511627776,3436217849170603076444177295691638338066422773670191673901235438732043110502595671244144640000000000,3069654629522873237986793489042043718530821285819291119816469291055275522466593094227910096870476147⟩ :: rs41

def rs39 : List Row := ⟨223,7,549755813888,769712798214215089123495714234926987726878701302122934953876738275977656752581430358688399360000000000,684532982383600732071054948056375749232373146737701919719072651905326441510050260012823951602116180781⟩ :: rs40

def rs38 : List Row := ⟨211,53,274877906944,773360726167836961583796641790542755441224097990758588674037291537949114841456223867497349120000000000,684532982383600732071054948056375749232373146737701919719072651905326441510050260012823951602116180781⟩ :: rs39

def rs37 : List Row := ⟨197,99,137438953472,153125423781231718393591735074527465577362371402170200557459383724513924738608332325764475125760000000000,134852997529569344217997824767106022598777509907327278184657312425349308977479901222526318465616887613857⟩ :: rs38

def rs36 : List Row := ⟨191,3,68719476736,29400081365996489931569613134309273390853575309216678507032201675106673549812799806546779224145920000000000,25756922528147744745637584530517250316366504392299510133269546673241718014698661133502526826932825534246687⟩ :: rs37

def rs35 : List Row := ⟨181,91,34359738368,5350814808611361167545669590444287757135350706277435488279860704869414586065929564791513818794557440000000000,4662002977594741798960402800023622307262337295006211334121787947856750960660457665163957355674841421698650347⟩ :: rs36

def rs34 : List Row := ⟨179,45,17179869184,963146665550045010158220526279971796284363127129938387890374926876494625491867321662472487383020339200000000000,834498532989458782013912101204228392999958375806111828807800042666358421958221922064348366665796614484058412113⟩ :: rs35

def rs33 : List Row := ⟨173,87,8589934592,167587519805707831767530371572715092553479184120609279492925237276510064835584913969270212804645539020800000000000,144368246207176369288406793508331511988992799014457346383749407381280006998772392517132267433182814305742105295549⟩ :: rs34

def rs32 : List Row := ⟨167,21,4294967296,28154703327358915736945102424216135548984502932262358954811439862453690892378265546837395751180450555494400000000000,24109497116598453671163934515891362502161797435414376846086151032673761168794989550361088661341529989058931584356683⟩ :: rs33

def rs31 : List Row := ⟨163,41,2147483648,4617371345686862180858996797571446230033458480891026868589076137442405306350035549681332903193593891101081600000000000,3929848030005547948399721326090292087852372981972543425912042618325823070513583296708857451798669388216605848250139329⟩ :: rs32

def rs30 : List Row := ⟨157,79,1073741824,4646781354258116080100136904562347161434945477584600288134229488636305977091118578660194896207565826713190400000000000,3929848030005547948399721326090292087852372981972543425912042618325823070513583296708857451798669388216605848250139329⟩ :: rs31

def rs29 : List Row := ⟨151,19,536870912,706310765847233644175220809493476768538111712592859243796402882272718508517850023956349624223550005660404940800000000000,593407052530837740208357920239634105265708320277854057312718435367199283647551077803037475221599077620707483085771038679⟩ :: rs30

def rs28 : List Row := ⟨139,35,268435456,711392138263400792694467002367530558239824746496404993751772687181155332320136714776179477635230221528465408000000000000,593407052530837740208357920239634105265708320277854057312718435367199283647551077803037475221599077620707483085771038679⟩ :: rs29

def rs27 : List Row := ⟨131,33,134217728,93903762250768904635669644312514033687656866537525459175233994707912503866258046350455691047850389241757433856000000000000,77736323881539743967294887551392067789807789956398881507966115033103106157829191192197909254029479168312680284236006066949⟩ :: rs28

def rs26 : List Row := ⟨127,1,67108864,12019681568098419793365714472001796312020078916803258774429951322612800494881029932858328454124849822944951533568000000000000,9872513132955547483846450719026792609305589324462657951511696609204094482044307281409134475261743854375710396097972770502523⟩ :: rs27

def rs25 : List Row := ⟨113,57,33554432,1370243698763219856443691449808204779570288996515571500285014450777859256416437412345849443770232879815724474826752000000000000,1115593984023976865674648931250027564851531593664280348520821716840062676471006722799232195704577055544455274759070923066785099⟩ :: rs26

def rs24 : List Row := ⟨109,55,16777216,150726806863954184208806059478902525752731789616712865031351589585564518205808115358043438814725616779729692230942720000000000000,121599744258613478358536733506253004568816943709406557988769567135566831735339732785116309331798899054345624948738730614279575791⟩ :: rs25

def rs23 : List Row := ⟨107,27,8388608,16278495141307051894551054423721472781295033278604989423385971675240967966227276458668691391990366612210806760941813760000000000000,13011172635671642184363430485169071488863412976906501704798343683505650995681351408007445098502482198814981869515044175727914609637⟩ :: rs24

def rs22 : List Row := ⟨103,13,4194304,1692963494695933397033309660067033169254683460974918900032141054225060668487636751701543904766998127669923903137948631040000000000000,1340150781474179144989433339972414363352931536621369675594229399401082052555179195024766845145755666477943132560049550099975204792611⟩ :: rs23

def rs21 : List Row := ⟨101,51,2097152,172682276458985206497397585326837383263977713019441727803278387530956188185738948673557478286233809022332238120070760366080000000000000,135355228928892093643932767337213850698646085198758337235017169339509287308073098697501451359721322314272256388565004560097495684053711⟩ :: rs22

def rs20 : List Row := ⟨89,45,1048576,15541404881308668584765782679415364493757994171749755502295054877786056936716505380620173045761042812009901430806368432947200000000000000,12046615374671396334310016293012032712179501582689492013916528071216326570418505784077629171015197685970230818582285405848677115880780279⟩ :: rs21

def rs19 : List Row := ⟨83,21,524288,15728650723252146519521996928564947198502066390686499544491380840169021478122728337013187178842501159142550845635360823705600000000000000,12046615374671396334310016293012032712179501582689492013916528071216326570418505784077629171015197685970230818582285405848677115880780279⟩ :: rs20

def rs18 : List Row := ⟨79,5,262144,15927747567850274956477971573230326276964117863986328652649499584981287572782509708367784484903798642169671742415555264512000000000000000,12046615374671396334310016293012032712179501582689492013916528071216326570418505784077629171015197685970230818582285405848677115880780279⟩ :: rs19

def rs17 : List Row := ⟨73,37,131072,1178653320020920346779369896419044144495344721934988320296062969288615280385905718419216051882881099520555708938751089573888000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs18

def rs16 : List Row := ⟨71,9,65536,1195254071007130492508656796368608146530490422243931817765021602658877467433594531354697968106583650218028324557606738722816000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs17

def rs15 : List Row := ⟨67,17,32768,1213093684007236917769980032135303790508557443471453188179424910161248772917678031822678534794741615146655612983839675121664000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs16

def rs14 : List Row := ⟨61,31,16384,1232980465712273588553094458891620246090664942544755699461054826721269244604853081524689658315966887526108983688492784549888000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs15

def rs13 : List Row := ⟨59,15,8192,1253878439707396869715011314127071436702371128011615965553615078021629740276121777821718296592508699179093881717111306321920000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs14

def rs12 : List Row := ⟨53,27,4096,1277536523475460961596426621940789765696755488917495512073494607795622754243595773629675245584820184069265464391019066818560000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs13

def rs11 : List Row := ⟨47,3,2048,1304718151634513322481456975599104441562643903575314565521866833493401961780693556047327910384497209262228559378062025687040000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs12

def rs10 : List Row := ⟨43,11,1024,1335060434230664795097304812240944079738519343193345136813073038923481077170942243397265768765532028082280386340342537912320000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs11

def rs9 : List Row := ⟨41,21,512,1367622883846046863270409807661454910951653961320012091369489454506980615638526200553296641174447443401360395763277721763840000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs10

def rs8 : List Row := ⟨37,19,256,1404585664490534616331772234895548286923320284598931337082178358682844956601729611379061415260243320250045811864987930460160000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs9

def rs7 : List Row := ⟨31,1,128,1449894879474100249116668113440565973598266100231154928600958305737130277782430566584837589946057620903273096118697218539520000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs8

def rs6 : List Row := ⟨29,15,64,1499891254628379568051725634593688938205102862308091305449267212831514080464583344742935437875232021624075616674514364006400000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs7

def rs5 : List Row := ⟨19,5,32,1578832899608820597949184878519672566531687223482201374157123381927909558383771941834668881973928443814816438604751962112000000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs6

def rs4 : List Row := ⟨17,9,16,1671705423115221809593254577256123893974727648392919102048718874982492473582817350177884698560630116980393876169737371648000000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs5

def rs3 : List Row := ⟨13,7,8,1800298147970238871869658775506594962742014390576989802206312634596530356166110992499260444603755510594270328182794092544000000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs4

def rs2 : List Row := ⟨11,3,4,1963961615967533314766900482370830868445833880629443420588704692287124024908484719090102303204096920648294903472139010048000000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs3

def rs1 : List Row := ⟨7,1,2,2244527561105752359733600551280949563938095863576506766387091076899570314181125393245831203661825052169479889682444582912000000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs2

def rs0 : List Row := ⟨5,3,1,2693433073326902831680320661537139476725715036291808119664509292279484377017350471894997444394190062603375867618933499494400000000000000000,879402922351011932404631189389878387989103615536332917015906549198791839640550922237666929484109431075826849756506834626953429459296960367⟩ :: rs1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem rs_valid : tableOK rs0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem rs_covers : ∀ p : Fin 512, 3 < p.val → p.val.Prime →
    p.val ∉ ({23,137,547}:Finset ℕ) →
    (∀ q ∈ (p.val+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ domain rs0 ∧ ¬ q*q ∣ p.val+1) →
    p.val ∈ domain rs0 := by decide +kernel

end X1Seven

/-! Integer quantities tracked by an actual branch of the prefix checker. -/
namespace X1Seven
open Finset

def fees (s : Finset ℕ) := ∏ p ∈ s, fee p

theorem fees_pos (s : Finset ℕ) : 0 < fees s := prod_pos fun p _ =>
  Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)

theorem follow_account (rs : List Row) (c : Cell) (s : Finset ℕ)
    (tbl : tableOK rs) (sub : s ⊆ domain rs) (pr : ∀ p ∈ s, p.Prime ∧ p ≠ 2)
    (cap : capacity c.u s) :
    let v := follow s rs c
    v.u * fees s = c.u * base s ∧ v.x = c.x * rise s ∧ v.y = c.y * base s := by
  induction rs generalizing s c with
  | nil =>
    have e : s=∅ := subset_empty.mp (by simpa [domain] using sub)
    simp [e,follow,fees,rise,base]
  | cons r rs ih =>
    obtain ⟨cost,order,_,_,_,tbl⟩ := tbl
    rw [show domain (r::rs) = insert r.p (domain rs) by simp [domain]] at sub
    by_cases hp : r.p ∈ s
    · let t := s.erase r.p
      have nmem : r.p ∉ t := notMem_erase _ _
      have eq : insert r.p t = s := insert_erase hp
      have sub' : t ⊆ domain rs := fun _ hx =>
        (mem_insert.mp (sub (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
      have pr' : ∀ p ∈ t, p.Prime ∧ p ≠ 2 := fun p h => pr p (mem_of_mem_erase h)
      have d := capacity_consume (s:=t) nmem (pr _ hp).1 (pr _ hp).2
        (fun q hq => ⟨(pr' q hq).1,order q (sub' hq)⟩) (eq.symm ▸ cap)
      have c' : capacity (c.add r).u t := by simpa [Cell.add,cost] using d.2
      obtain ⟨eu,ex,ey⟩ := ih (c.add r) t tbl sub' pr' c'
      have hfee : fees s = fee r.p * fees t := by rw [← eq]; simp [fees,nmem]
      have hr : rise s = (r.p+1)*rise t := by rw [← eq]; simp [rise,nmem]
      have hb : base s = r.p*base t := by rw [← eq]; simp [base,nmem]
      simp only [follow,if_pos hp,hfee,hr,hb]
      refine ⟨?_,?_,?_⟩
      · change (follow t rs (c.add r)).u * (fee r.p * fees t) = _
        calc
          _ = ((follow t rs (c.add r)).u * fees t) * fee r.p := by ring
          _ = (c.u/fee r.p * fee r.p) * (r.p * base t) := by rw [eu]; simp only [Cell.add,cost]; ring
          _ = _ := by rw [Nat.div_mul_cancel d.1]
      · simpa only [Cell.add,mul_assoc] using ex
      · simpa only [Cell.add,mul_assoc] using ey
    · have sub' : s ⊆ domain rs := fun p h => (mem_insert.mp (sub h)).resolve_left
        (fun eq => hp (eq ▸ h))
      simpa only [follow,if_neg hp] using ih c s tbl sub' pr cap

theorem ordCompl_prod (s : Finset ℕ) (f : ℕ → ℕ) :
    ordCompl[2] (∏ p ∈ s,f p) = ∏ p ∈ s,ordCompl[2] (f p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih => simp only [prod_insert hp,Nat.ordCompl_mul,ih]

theorem odd_balance {a : ℕ} {T : Finset ℕ} (ha : 0 < a) (seven : Seven a T) :
    (2^a+1)*fees T = 243*base T := by
  have seedOdd : ¬ 2 ∣ 2^a+1 := by
    have d := dvd_pow_self 2 (show a ≠ 0 by omega)
    omega
  have hSeed := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr seedOdd)
  have hT (p : ℕ) (hp : p ∈ T) : ordCompl[2] p = p := by
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    exact Or.inr (fun h => (seven.primes _ hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (seven.primes _ hp).1).mp h).symm)
  have h := congrArg (fun n : ℕ => ordCompl[2] n) seven.balance
  change ordCompl[2] ((2^a+1)*256*(∏ p ∈ T,(p+1))) = ordCompl[2] (2^(a+1)*243*(∏ p ∈ T,p)) at h
  simp only [Nat.ordCompl_mul,ordCompl_prod,Nat.ordCompl_self_pow Nat.prime_two,hSeed,
    show ordCompl[2] 256 = 1 from Nat.ordCompl_self_pow (k:=8) Nat.prime_two,
    show ordCompl[2] 243 = 243 from (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by decide)),one_mul,mul_one] at h
  rw [prod_congr rfl hT] at h
  exact h

theorem remaining_odd_balance {a : ℕ} {T : Finset ℕ} (seven : Seven a T)
    (ha : 0 < a) (B u : ℕ)
    (hu : u*fees (T.filter (· < B)) = 243*base (T.filter (· < B))) :
    (2^a+1)*fees (T.filter (fun p => ¬ p<B)) = u*base (T.filter (fun p => ¬ p<B)) := by
  let S := T.filter (· < B)
  let R := T.filter (fun p => ¬ p<B)
  have fe : fees S*fees R=fees T := prod_filter_mul_prod_filter_not T (· < B) fee
  have be : base S*base R=base T := prod_filter_mul_prod_filter_not T (· < B) id
  have h := odd_balance ha seven
  change u*fees S = 243*base S at hu
  rw [← fe,← be,← mul_assoc 243,← hu] at h
  change (2^a+1)*fees R = u*base R
  apply (Nat.mul_right_inj (fees_pos S).ne').mp
  simpa only [mul_comm,mul_left_comm,mul_assoc] using h

end X1Seven

/-! Specialized initial resources when the seed contains five. -/
namespace X1Seven
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def pool := (rs0.map Row.p).reverse ++ List.replicate 5 3

set_option maxHeartbeats 0 in
theorem pool_primes : ∀ p ∈ pool,p.Prime := by decide +kernel

def collect : List ℕ → ℕ → List ℕ
  | [], _ => []
  | p::ps, u => if u%p=0 then p::collect ps (u/p) else collect ps u

theorem collect_prime {ps : List ℕ} (pr : ∀ p ∈ ps,p.Prime) (u : ℕ) :
    ∀ p ∈ collect ps u,p.Prime := by
  induction ps generalizing u with
  | nil => simp [collect]
  | cons q qs ih =>
    have pr' := fun p hp => pr p (List.mem_cons_of_mem q hp)
    simp only [collect]
    split_ifs with h
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact pr p (List.mem_cons_self ..)
      · exact ih pr' _ p hp
    · exact ih pr' u

theorem start_mass {a : ℕ} {T : Finset ℕ} (seven : Seven a T) :
    let S := T.filter (· < 512)
    let R := T.filter (fun p => ¬ p<512)
    (1+1/(2:ℚ)^a)*gain R = (243*(base S:ℚ))/(128*(rise S:ℚ)) := by
  let S := T.filter (· < 512)
  let R := T.filter (fun p => ¬ p<512)
  have eq : gain S*gain R=gain T := prod_filter_mul_prod_filter_not T (· < 512) _
  have pos (p : ℕ) (hp : p ∈ S) := (seven.primes p (mem_filter.mp hp).1).1.pos
  have bp : (base S:ℚ) ≠ 0 := by exact_mod_cast (base_pos pos).ne'
  have xp : 0 < rise S := prod_pos (fun p _ => Nat.succ_pos p)
  have xq : (rise S:ℚ) ≠ 0 := by exact_mod_cast xp.ne'
  have h := normalized seven
  rw [← eq,gain_eq pos] at h
  change (1+1/(2:ℚ)^a)*gain R = (243*(base S:ℚ))/(128*(rise S:ℚ))
  field_simp at h ⊢
  linarith only [h]

theorem small_in_table {a : ℕ} {T : Finset ℕ} (seven : Seven a T) :
    T.filter (· < 512) ⊆ domain rs0 := by
  have hK : ∀ r : ℕ, r.Prime → r ∣ 243 → r ∈ ({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=5) Nat.prime_three
  obtain ⟨s1,_,_,_,_,s6,_⟩ := facts seven.primes hK seven.balance
  have all (p : ℕ) : p ∈ T → p < 512 → p ∈ domain rs0 := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp lt
      have pp := seven.primes p hp
      have not3 : p≠3 := fun eq => seven.noThree (eq ▸ hp)
      apply rs_covers ⟨p,lt⟩ (by change 3 < p; have := pp.1.two_le; have := pp.2; omega) pp.1 (seven.excluded p hp)
      intro q hq q2 q3
      have qp := Nat.prime_of_mem_primeFactors hq
      have qd := Nat.dvd_of_mem_primeFactors hq
      have qn : q ∉ ({3}:Finset ℕ) := by simpa using q3
      have hqp := two_mul_le qp q2 pp.1 pp.2 qd
      have hl : q < p := by have := qp.two_le; omega
      exact ⟨ih q hl (s1 q qp q2 qn p hp qd) (hl.trans lt),s6 q qp q2 qn p hp⟩
  intro p h
  exact all p (mem_filter.mp h).1 (mem_filter.mp h).2

def seedCell : Cell := ⟨6,5,81,1⟩
def seedNode (v : Cell) : Node := ⟨243*v.y,128*v.x,512,collect pool v.u⟩

def seedTest (saved : List Node) (v : Cell) : Bool :=
  let n := seedNode v
  n.atoms.prod == v.u && (decide (n ∈ saved) || plain 90 n)

theorem seed5_dvd {a : ℕ} (ha : a%4=2) : 5 ∣ 2^a+1 := by
  have e : a=2*(2*(a/4)+1) := by omega
  have h : Odd (2*(a/4)+1) := ⟨_,rfl⟩
  have hh : (2^2+1:ℕ) ∣ (2^2)^(2*(a/4)+1)+1 := by
    simpa only [one_pow] using h.nat_add_dvd_pow_add_pow (2^2) 1
  rw [← pow_mul,← e] at hh
  exact hh

end X1Seven

/-! Both 5 and 13 divide the seed in the residue class 6 modulo 12. -/
namespace X1Seven
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def doubleNode (v : Cell) : Node := ⟨243*v.y,128*v.x,512,collect pool (v.u/13)⟩

def doubleTest (saved : List Node) (v : Cell) : Bool :=
  v.u % 13 != 0 ||
    let n := doubleNode v
    n.atoms.prod == v.u / 13 && (decide (n ∈ saved) || plain 90 n)

theorem double_dvd {a : ℕ} (ha : a%12=6) : 65∣2^a+1 := by
  have e : a=6*(2*(a/12)+1) := by omega
  have h : Odd (2*(a/12)+1) := ⟨_,rfl⟩
  have hh : (2^6+1:ℕ) ∣ (2^6)^(2*(a/12)+1)+1 := by
    simpa only [one_pow] using h.nat_add_dvd_pow_add_pow (2^6) 1
  rw [← pow_mul,← e] at hh
  exact hh

theorem double_exclusion {a : ℕ} {T : Finset ℕ} (ha : 262 ≤ a) (h4 : a%4=2)
    (h12 : a%12=6) (seven : Seven a T) (saved : List Node) (already : saved.all (plain 90)=true)
    (checked : walk (doubleTest saved) rs1 seedCell = true) : False := by
  let S := T.filter (· < 512)
  let S0 := S.erase 5
  let R := T.filter (fun p => ¬ p<512)
  have hK : ∀ q : ℕ, q.Prime → q ∣ 243 → q ∈ ({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=5) Nat.prime_three
  have hd5 := seed5_dvd h4
  have fiveT := (facts seven.primes hK seven.balance).2.1 5 (by decide) (by decide) (by decide) hd5
  have fiveS : 5 ∈ S := mem_filter.mpr ⟨fiveT,by decide⟩
  have nz : 5 ∉ S0 := notMem_erase _ _
  have eq : insert 5 S0=S := insert_erase fiveS
  have up : rise S = 6*rise S0 := by rw [← eq]; simp [rise,nz]
  have dn : base S = 5*base S0 := by rw [← eq]; simp [base,nz]
  have fees5 : fees S = 3*fees S0 := by
    rw [← eq]; simp only [fees,prod_insert nz,show fee 5=3 by decide +kernel]
  let P := T.erase 5
  have prP (p : ℕ) (hp : p ∈ P) := seven.primes p (mem_of_mem_erase hp)
  have eP : insert 5 P=T := insert_erase fiveT
  have nP : 5 ∉ P := notMem_erase _ _
  obtain ⟨j,ej⟩ := hd5
  have capP : capacity 81 P := by
    have h := odd_balance (by omega : 0<a) seven
    rw [← eP,ej] at h
    simp only [fees,base,prod_insert nP,show fee 5=3 by decide +kernel] at h
    change fees P ∣ 81*base P
    have e : j*fees P = 81*base P := by unfold fees base; nlinarith only [h]
    rw [← e]; exact dvd_mul_left _ _
  have eq0 : P.filter (· < 512)=S0 := by ext p; simp [P,S0,S,and_assoc,and_left_comm,and_comm]
  have cap0 := capacity_front prP capP 512
  rw [eq0] at cap0
  have fit : fits seedCell S0 := by
    have fitS : fits initial S := front_fits ha seven
    obtain ⟨_,lo,hi⟩ := fitS
    simp only [initial] at lo hi
    simp only [up,dn] at lo hi
    refine ⟨cap0,?_,?_⟩
    · simpa only [seedCell,Nat.mul_one,Nat.mul_assoc] using lo
    · simpa only [seedCell,Nat.mul_one,Nat.mul_assoc] using hi
  have dom : domain rs0 = insert 5 (domain rs1) := by simp [rs0,domain]
  have sub0 : S0 ⊆ domain rs1 := by
    intro p hp
    have h := small_in_table seven (mem_of_mem_erase hp)
    rw [dom] at h
    exact (mem_insert.mp h).resolve_left (ne_of_mem_erase hp)
  have tbl : tableOK rs1 := rs_valid.2.2.2.2.2
  have pr0 (p : ℕ) (hp : p ∈ S0) := seven.primes p (mem_filter.mp (mem_of_mem_erase hp)).1
  let v := follow S0 rs1 seedCell
  have ok : doubleTest saved v = true := walk_sound _ _ _ _ tbl sub0 pr0 fit checked
  obtain ⟨acc,hx,hy⟩ := follow_account rs1 seedCell S0 tbl sub0 pr0 cap0
  change v.u * fees S0 = 81*base S0 at acc
  change v.x = 6*rise S0 at hx
  change v.y = 5*base S0 at hy
  have hu : (5*v.u)*fees S = 243*base S := by rw [fees5,dn]; nlinarith only [acc]
  have bel := remaining_odd_balance seven (by omega) 512 _ hu
  change (2^a+1)*fees R=(5*v.u)*base R at bel
  rw [ej] at bel
  obtain ⟨k,ek⟩ := double_dvd h12
  have jk : j=13*k := by omega
  have balance : 13*(k*fees R)=v.u*base R := by rw [jk] at bel; nlinarith only [bel]
  have hdU : 13 ∣ v.u := by
    have h : 13 ∣ v.u*base R := balance ▸ dvd_mul_right 13 _
    apply ((show Nat.Prime 13 by decide).dvd_mul.mp h).resolve_right
    intro bad
    obtain ⟨p,hm,dv⟩ := (Prime.dvd_finsetProd_iff (show Nat.Prime 13 by decide).prime _).mp bad
    have e := (Nat.prime_dvd_prime_iff_eq (show Nat.Prime 13 by decide)
      (seven.primes p (mem_filter.mp hm).1).1).mp dv
    have := (mem_filter.mp hm).2
    omega
  have cap : capacity (v.u/13) R := by
    obtain ⟨b,eb⟩ := hdU
    change fees R ∣ v.u/13*base R
    rw [eb,Nat.mul_div_cancel_left _ (by decide : 0<13)]
    rw [eb] at balance
    have z : k*fees R=b*base R := by nlinarith only [balance]
    rw [← z]; exact dvd_mul_left _ _
  simp only [doubleTest,Nat.mod_eq_zero_of_dvd hdU,bne_self_eq_false,Bool.false_or,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  have rep : Represents a T R (doubleNode v) := by
    refine ⟨filter_subset _ _,fun p hp => Nat.le_of_not_gt (mem_filter.mp hp).2,
      collect_prime pool_primes _,ok.1 ▸ cap,?_,?_⟩
    · change 0 < 128*v.x
      rw [hx]; exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (prod_pos fun p _ => Nat.succ_pos p))
    · change _ = (↑(243*v.y):ℚ)/↑(128*v.x)
      rw [hx,hy,← dn,← up]
      push_cast
      exact start_mass seven
  have no := closes_sound ha seven (fun _ _ => false) (fun _ _ _ => rfl) 90 _ _ rep
  have yes : plain 90 (doubleNode v)=true := ok.2.elim (fun h => List.all_eq_true.mp already _ h) id
  exact Bool.noConfusion (no.symm.trans yes)

end X1Seven

/-! Checkpoints for the largest seed-five subtrees. -/

namespace X1Seven

def doubleJob654_1 : Node := ⟨2719506686640728985,2710487752368979968,512,[271,127,61,47,43]⟩

def doubleJobs : List Node := [doubleJob654_1]

end X1Seven

/-! Seed-five continuation at checkpoint 654. -/

namespace X1Seven

def doubleJob654_854 : Node := ⟨82143241165881660124180793547372843045,82143212036891322158755917446799949824,131072,[131071,69247,8191,751,127,61,43]⟩

set_option maxHeartbeats 0 in
theorem doubleDone654_854 : plain 85 doubleJob654_854 = true := by decide +kernel

def doubleJob654_2065 : Node := ⟨164267054384497011671606625245061403845,164266369578656450147062919874691989504,262112,[262111,69247,751,127,61,43]⟩

set_option maxHeartbeats 0 in
theorem doubleDone654_2065 : plain 85 doubleJob654_2065 = true := by decide +kernel

def doubleJob654_26 : Node := ⟨1186235377213188443169823870310235,1186217826318324314908097236697088,131072,[131071,8191,751,541,127,61,43]⟩

set_option maxHeartbeats 0 in
theorem doubleDone654_26 : plain 86 doubleJob654_26 = true := by decide +kernel

def doubleJob654_853 : Node := ⟨626707976332534734031027409170395,626702972693567826528594340872192,69248,[69247,8191,751,127,61,43]⟩

set_option maxHeartbeats 0 in
theorem doubleDone654_853 : plain 86 doubleJob654_853 = true := by
  apply memo_sound (saved:=[doubleJob654_854,doubleJob654_2065])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, doubleDone654_854,doubleDone654_2065, Bool.and_self]

def doubleJob654_25 : Node := ⟨9050326748198979508585605285,9050123796984285849823739904,8192,[8191,751,541,127,61,43]⟩

set_option maxHeartbeats 0 in
theorem doubleDone654_25 : plain 87 doubleJob654_25 = true := by
  apply memo_sound (saved:=[doubleJob654_26,doubleJob654_853])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, doubleDone654_26,doubleDone654_853, Bool.and_self]

def doubleJob654_24 : Node := ⟨1104911091221948420044635,1104751440061558331277312,752,[751,541,127,61,43]⟩

set_option maxHeartbeats 0 in
theorem doubleDone654_24 : plain 88 doubleJob654_24 = true := by
  apply memo_sound (saved:=[doubleJob654_25])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, doubleDone654_25, Bool.and_self]

def doubleJob654_18 : Node := ⟨1471253117472634380885,1469084361783987142656,542,[541,127,61,47,43]⟩

set_option maxHeartbeats 0 in
theorem doubleDone654_18 : plain 89 doubleJob654_18 = true := by
  apply memo_sound (saved:=[doubleJob654_24])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, doubleDone654_24, Bool.and_self]

set_option maxHeartbeats 0 in
theorem doubleDone654_1 : plain 90 doubleJob654_1 = true := by
  apply memo_sound (saved:=[doubleJob654_18])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, doubleDone654_18, Bool.and_self]

end X1Seven

/-! Small prefix subtrees and light continuations for the seed-five input. -/

namespace X1Seven

theorem double_walk_join {r : Row} {rs : List Row} {c : Cell}
    (h0 : walk (doubleTest doubleJobs) rs c = true)
    (h1 : c.u % r.cost ≠ 0 ∨ walk (doubleTest doubleJobs) rs (c.add r) = true) :
    walk (doubleTest doubleJobs) (r::rs) c = true := by
  simp only [walk,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne]
  exact Or.inr ⟨h0,h1⟩

set_option maxHeartbeats 0 in
theorem db1 : walk (doubleTest doubleJobs) rs2 ⟨6,5,81,1⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db4 : walk (doubleTest doubleJobs) rs4 ⟨48,35,567,3⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db5 : walk (doubleTest doubleJobs) rs4 ⟨672,455,1053,11⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db3 : walk (doubleTest doubleJobs) rs3 ⟨48,35,567,3⟩ = true := double_walk_join db4 (Or.inr db5)

set_option maxHeartbeats 0 in
theorem db8 : walk (doubleTest doubleJobs) rs5 ⟨576,385,2079,7⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db12 : walk (doubleTest doubleJobs) rs8 ⟨10368,6545,3927,23⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db15 : walk (doubleTest doubleJobs) rs10 ⟨331776,202895,121737,151⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db16 : walk (doubleTest doubleJobs) rs10 ⟨13934592,8318695,237677,663⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db14 : walk (doubleTest doubleJobs) rs9 ⟨331776,202895,121737,151⟩ = true := double_walk_join db15 (Or.inr db16)

set_option maxHeartbeats 0 in
theorem db13 : walk (doubleTest doubleJobs) rs8 ⟨331776,202895,121737,151⟩ = true := double_walk_join db14 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db11 : walk (doubleTest doubleJobs) rs7 ⟨10368,6545,3927,23⟩ = true := double_walk_join db12 (Or.inr db13)

set_option maxHeartbeats 0 in
theorem db10 : walk (doubleTest doubleJobs) rs6 ⟨10368,6545,3927,23⟩ = true := double_walk_join db11 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db9 : walk (doubleTest doubleJobs) rs5 ⟨10368,6545,3927,23⟩ = true := double_walk_join db10 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db7 : walk (doubleTest doubleJobs) rs4 ⟨576,385,2079,7⟩ = true := double_walk_join db8 (Or.inr db9)

set_option maxHeartbeats 0 in
theorem db21 : walk (doubleTest doubleJobs) rs8 ⟨8064,5005,3861,15⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db26 : walk (doubleTest doubleJobs) rs12 ⟨258048,155155,119691,143⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db27 : walk (doubleTest doubleJobs) rs12 ⟨12386304,7292285,1875159,2191⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db25 : walk (doubleTest doubleJobs) rs11 ⟨258048,155155,119691,143⟩ = true := double_walk_join db26 (Or.inr db27)

set_option maxHeartbeats 0 in
theorem db29 : walk (doubleTest doubleJobs) rs12 ⟨11354112,6671665,467883,1167⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db30 : walk (doubleTest doubleJobs) rs12 ⟨544997376,313568255,7330167,3215⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db28 : walk (doubleTest doubleJobs) rs11 ⟨11354112,6671665,467883,1167⟩ = true := double_walk_join db29 (Or.inr db30)

set_option maxHeartbeats 0 in
theorem db24 : walk (doubleTest doubleJobs) rs10 ⟨258048,155155,119691,143⟩ = true := double_walk_join db25 (Or.inr db28)

set_option maxHeartbeats 0 in
theorem db23 : walk (doubleTest doubleJobs) rs9 ⟨258048,155155,119691,143⟩ = true := double_walk_join db24 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db22 : walk (doubleTest doubleJobs) rs8 ⟨258048,155155,119691,143⟩ = true := double_walk_join db23 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db20 : walk (doubleTest doubleJobs) rs7 ⟨8064,5005,3861,15⟩ = true := double_walk_join db21 (Or.inr db22)

set_option maxHeartbeats 0 in
theorem db19 : walk (doubleTest doubleJobs) rs6 ⟨8064,5005,3861,15⟩ = true := double_walk_join db20 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db18 : walk (doubleTest doubleJobs) rs5 ⟨8064,5005,3861,15⟩ = true := double_walk_join db19 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db34 : walk (doubleTest doubleJobs) rs8 ⟨145152,85085,7293,31⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db42 : walk (doubleTest doubleJobs) rs15 ⟨4644864,2637635,226083,159⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db43 : walk (doubleTest doubleJobs) rs15 ⟨287981568,160895735,444873,16543⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db41 : walk (doubleTest doubleJobs) rs14 ⟨4644864,2637635,226083,159⟩ = true := double_walk_join db42 (Or.inr db43)

set_option maxHeartbeats 0 in
theorem db40 : walk (doubleTest doubleJobs) rs13 ⟨4644864,2637635,226083,159⟩ = true := double_walk_join db41 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db39 : walk (doubleTest doubleJobs) rs12 ⟨4644864,2637635,226083,159⟩ = true := double_walk_join db40 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db44 : walk (doubleTest doubleJobs) rs12 ⟨222953472,123968845,3541967,2207⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db38 : walk (doubleTest doubleJobs) rs11 ⟨4644864,2637635,226083,159⟩ = true := double_walk_join db39 (Or.inr db44)

set_option maxHeartbeats 0 in
theorem db49 : walk (doubleTest doubleJobs) rs15 ⟨204374016,113418305,883779,1183⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db50 : walk (doubleTest doubleJobs) rs15 ⟨12671188992,6918516605,1739049,17567⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db48 : walk (doubleTest doubleJobs) rs14 ⟨204374016,113418305,883779,1183⟩ = true := double_walk_join db49 (Or.inr db50)

set_option maxHeartbeats 0 in
theorem db47 : walk (doubleTest doubleJobs) rs13 ⟨204374016,113418305,883779,1183⟩ = true := double_walk_join db48 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db46 : walk (doubleTest doubleJobs) rs12 ⟨204374016,113418305,883779,1183⟩ = true := double_walk_join db47 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db51 : walk (doubleTest doubleJobs) rs12 ⟨9809952768,5330660335,13845871,3231⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db45 : walk (doubleTest doubleJobs) rs11 ⟨204374016,113418305,883779,1183⟩ = true := double_walk_join db46 (Or.inr db51)

set_option maxHeartbeats 0 in
theorem db37 : walk (doubleTest doubleJobs) rs10 ⟨4644864,2637635,226083,159⟩ = true := double_walk_join db38 (Or.inr db45)

set_option maxHeartbeats 0 in
theorem db36 : walk (doubleTest doubleJobs) rs9 ⟨4644864,2637635,226083,159⟩ = true := double_walk_join db37 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db35 : walk (doubleTest doubleJobs) rs8 ⟨4644864,2637635,226083,159⟩ = true := double_walk_join db36 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db33 : walk (doubleTest doubleJobs) rs7 ⟨145152,85085,7293,31⟩ = true := double_walk_join db34 (Or.inr db35)

set_option maxHeartbeats 0 in
theorem db32 : walk (doubleTest doubleJobs) rs6 ⟨145152,85085,7293,31⟩ = true := double_walk_join db33 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db31 : walk (doubleTest doubleJobs) rs5 ⟨145152,85085,7293,31⟩ = true := double_walk_join db32 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db17 : walk (doubleTest doubleJobs) rs4 ⟨8064,5005,3861,15⟩ = true := double_walk_join db18 (Or.inr db31)

set_option maxHeartbeats 0 in
theorem db6 : walk (doubleTest doubleJobs) rs3 ⟨576,385,2079,7⟩ = true := double_walk_join db7 (Or.inr db17)

set_option maxHeartbeats 0 in
theorem db2 : walk (doubleTest doubleJobs) rs2 ⟨48,35,567,3⟩ = true := double_walk_join db3 (Or.inr db6)

set_option maxHeartbeats 0 in
theorem db0 : walk (doubleTest doubleJobs) rs1 ⟨6,5,81,1⟩ = true := double_walk_join db1 (Or.inr db2)

end X1Seven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨261,?_⟩
  intro n hn hp he large h4 _ h12 _
  obtain ⟨T,hT⟩ := X1Seven.from_unitary hn hp he
  have done : X1Seven.doubleJobs.all (X1Seven.plain 90)=true := by
    simp only [X1Seven.doubleJobs,List.all_cons,List.all_nil,X1Seven.doubleDone654_1,Bool.and_self]
  exact (X1Seven.double_exclusion large h4 h12 hT X1Seven.doubleJobs done X1Seven.db0).elim
