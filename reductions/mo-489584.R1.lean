import OMAStatements.S_mo_489584
import Mathlib.Algebra.Ring.Parity

/-!
# A parity descent for the sumset characterization of powers of two

Source: https://mathoverflow.net/questions/489584
The question and its elementary binary-gap argument are due to JetfiRex.
The upstream Lean statement is by Sudharsan Rajendiran.

When one is the sole odd coin, halving all even coins preserves the
hypotheses, including uniqueness of the shortest multiset. Strong induction
then reduces the question to excluding a second odd coin. Three-coin ties
restrict both the first extra odd coin and the first departure from the
binary denominations. They also force a subsequent coin at certain offsets.
-/

open OMA.S_mo_489584

namespace OMA.R_mo_489584_R1

/-- A common sum of two genuinely different pairs must itself be a coin. -/
theorem pair_forces {S : Set ℕ} (h : UniqueSSR S) {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hp : 0 < a+b) (he : a+b = c+d) (hnc : a ≠ c) (hnd : a ≠ d) :
    a+b ∈ S := by
  have rep {r s : ℕ} (hr : r ∈ S) (hs : s ∈ S) :
      IsRep S (r+s) (r ::ₘ {s}) := by
    constructor
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl <;> assumption
    · simp
  have left := rep ha hb
  have right : IsRep S (a+b) (c ::ₘ {d}) := he ▸ rep hc hd
  obtain ⟨M,hm,hmin,hu⟩ := h (a+b) hp
  have hcard : M.card ≤ 2 := by simpa using hmin _ left
  have hsum := hm.2
  have h0 : M.card ≠ 0 := by
    intro hz
    rw [Multiset.card_eq_zero.mp hz,Multiset.sum_zero] at hsum
    omega
  have h2 : M.card ≠ 2 := by
    intro hz
    have hfirst := hu _ left (by simp [hz])
    have hother := hu _ right (by simp [hz])
    have mem : a ∈ (c ::ₘ {d} : Multiset ℕ) :=
      (hfirst.trans hother.symm) ▸ Multiset.mem_cons_self a {b}
    simp [hnc,hnd] at mem
  obtain ⟨r,hr⟩ := Multiset.card_eq_one.mp (show M.card = 1 by omega)
  rw [hr,Multiset.sum_singleton] at hsum
  rw [← hsum]
  exact hm.1 r (by simp [hr])

/-- A repeated step d, in the presence of d and 2d, forces an entire tail
arithmetic progression. Unbounded gaps rule it out. -/
theorem no_doubled_step {S : Set ℕ} (hu : UniqueSSR S)
    (hgaps : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c)
    {d x : ℕ} (hd : 0 < d) (hdS : d ∈ S) (h2d : 2*d ∈ S)
    (hbig : 2*d ≤ x) (hx : x ∈ S) : x+d ∉ S := by
  intro hx'
  have prog (n : ℕ) : x+n*d ∈ S ∧ x+(n+1)*d ∈ S := by
    induction n with
    | zero => simpa using And.intro hx hx'
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have hn : x+(n+1)*d+d = (x+n*d)+2*d := by ring
      have ⟨h₁,h₂⟩ := ih
      have hh : x+(n+1)*d+d ∈ S :=
        pair_forces hu h₂ hdS h₁ h2d (by omega) hn
          (by rw [Nat.add_mul]; omega)
          (by rw [Nat.add_mul]; omega)
      convert hh using 1; ring
  obtain ⟨a,_,hg⟩ := hgaps (x+d)
  have h₁ := Nat.lt_mul_div_succ a hd
  have h₂ := Nat.mul_div_le a d
  specialize hg _ (prog (a/d+1)).1 (by rw [Nat.mul_comm (a/d+1)]; omega)
  rw [Nat.add_mul, Nat.one_mul,Nat.mul_comm (a/d)] at hg
  omega

/-- Beyond the binary prefix, differences between two prefix powers forbid
a pair of coins by the preceding arithmetic progression. -/
theorem no_power_difference {S : Set ℕ} (hu : UniqueSSR S)
    (hgaps : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c)
    {low high x y : ℕ} (hp : 0 < low) (hl : low ∈ S) (hll : 2*low ∈ S)
    (hh : high ∈ S) (hlt : low<high) (hxl : 2*low ≤ x)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : y+low=x+high) : False := by
  have hyx : x < y := by omega
  have hsum := pair_forces hu hx hh hy hl (by omega) hxy.symm (by omega) (by omega)
  rw [← hxy] at hsum
  exact no_doubled_step hu hgaps hp hl hll (by omega) hy hsum

/-- Two distinct three-coin representations force a shorter one. The two
forbidden pair sums and the gap below x force this representation to contain
a new coin in the displayed interval. -/
theorem triple_obstruction {S : Set ℕ} (hpos : ∀ c ∈ S, 0 < c) (hunique : UniqueSSR S)
    {B x a b p q : ℕ} (hB : B ∈ S) (hx : x ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hp : p ∈ S) (hq : q ∈ S) (hBx : B < x) (hpB : p ≤ B) (hqB : q ≤ B)
    (hsum : x+a+b = B+p+q) (hab : a+b ∉ S) (hpq : p+q ∉ S)
    (hsmall : ∀ c ∈ S, c < x → c = B ∨ 2*c ≤ B) :
    ∃ z ∈ S, x < z ∧ z ≤ x+a+b := by
  have apos := hpos a ha
  have bpos := hpos b hb
  let L : Multiset ℕ := {x,a,b}
  let R : Multiset ℕ := {B,p,q}
  have hL : IsRep S (x+a+b) L := by
    constructor
    · intro v hv
      simp [L] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · simp [L, Nat.add_assoc]
  have hR : IsRep S (x+a+b) R := by
    constructor
    · intro v hv
      simp [R] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · simp [R,hsum,Nat.add_assoc]
  have hLR : L ≠ R := by
    intro h
    have hmem : x ∈ R := h ▸ (show x ∈ L by simp [L])
    simp [R] at hmem
    omega
  obtain ⟨m,hm,hmin,huniq⟩ := hunique (x+a+b) (by omega)
  have hlc : L.card = 3 := by simp [L]
  have hrc : R.card = 3 := by simp [R]
  have hcard : m.card ≤ 2 := by
    have hh := hmin L hL
    by_contra! h
    have h3 : m.card = 3 := by omega
    exact hLR ((huniq L hL (hlc.trans h3.symm)).trans (huniq R hR (hrc.trans h3.symm)).symm)
  rcases (show m.card=0 ∨ m.card=1 ∨ m.card=2 by omega) with hempty | hone | htwo
  · obtain rfl : m=0 := Multiset.card_eq_zero.mp hempty
    have := hm.2
    simp at this
    omega
  · obtain ⟨v,rfl⟩ := Multiset.card_eq_one.mp hone
    have hv := hm.1 v (by simp)
    have hval := hm.2
    simp at hval
    exact ⟨v,hv,by omega,by omega⟩
  · obtain ⟨c,d,rfl⟩ := Multiset.card_eq_two.mp htwo
    have hc := hm.1 c (by simp)
    have hd := hm.1 d (by simp)
    have hval := hm.2
    simp at hval
    by_cases hcx : x<c
    · exact ⟨c,hc,hcx,by omega⟩
    by_cases hdx : x<d
    · exact ⟨d,hd,hdx,by omega⟩
    exfalso
    by_cases hcxe : c=x
    · exact hab ((show d=a+b by omega) ▸ hd)
    by_cases hdxe : d=x
    · exact hab ((show c=a+b by omega) ▸ hc)
    rcases hsmall c hc (by omega) with h | hcsmall
    · exact hpq ((show d=p+q by omega) ▸ hd)
    rcases hsmall d hd (by omega) with h | hdsmall
    · exact hpq ((show c=p+q by omega) ▸ hc)
    omega

/-- When the initial coins through B=2^k are binary, a first departure x
cannot satisfy x+3=B+2^p+2^q with p<q<k. This is a uniform obstruction from
two equal-length three-coin representations. If the same sum occurs at
x+5 or x+6, it forces x+5 to be a coin. -/
theorem first_deviation_three_offsets {S : Set ℕ} (hpos : ∀ c ∈ S, 0 < c)
    (hu : UniqueSSR S) (hgaps : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c)
    {k x p q : ℕ} (hk : 3 ≤ k)
    (hpref : ∀ r ≤ k, 2^r ∈ S)
    (hfirst : ∀ c ∈ S, c<x → ∃ r ≤ k, c=2^r)
    (hx : x ∈ S) (hBx : 2^k < x) (hpq : p<q) (hqk : q<k) :
    (x+3 ≠ 2^k + 2^p + 2^q) ∧ (x+5 = 2^k + 2^p + 2^q → x+5 ∈ S) ∧
    (x+6 = 2^k + 2^p + 2^q → x+5 ∈ S) := by
  have ht (i j : ℕ) (h : i<j) : 2^i < 2^j :=
    Nat.pow_lt_pow_right (by decide) h
  have hle (i j : ℕ) (h : i≤j) : 2^i ≤ 2^j :=
    Nat.pow_le_pow_right (by decide) h
  have between (a n : ℕ) (hl : 2^a<n) (hh : n<2^(a+1)) (hnx : n<x) :
      n ∉ S := by
    intro hn
    obtain ⟨j,_,rfl⟩ := hfirst n hn hnx
    rcases Nat.le_total j a with h | h
    · exact (not_le_of_gt hl) (hle _ _ h)
    · have haj : a+1 ≤ j := by by_contra! e; have := hle j a (by omega); omega
      exact (not_le_of_gt hh) (hle _ _ haj)
  have hB8 : 8 ≤ 2^k := hle 3 k hk
  have h₁ : 1 ∈ S := hpref 0 (by omega)
  have h₂ : 2 ∈ S := hpref 1 (by omega)
  have h₄ : 4 ∈ S := hpref 2 (by omega)
  have h₃ : 1+2 ∉ S := between 1 3 (by decide) (by decide) (by omega)
  have htw : 2^p+2^q < 2^(q+1) := by
    have hh := ht _ _ hpq
    rw [pow_succ]
    omega
  have hsum_small := htw.trans_le (hle _ _ (show q+1 ≤ k by omega))
  have hp0 : 0 < (2:ℕ)^p := by positivity
  have hnot := between q (2^p+2^q) (by omega)
    htw (by omega)
  have hsmall (c : ℕ) (hc : c ∈ S) (hc' : c < x) : c = 2^k ∨ 2*c ≤ 2^k := by
    obtain ⟨r,hr,rfl⟩ := hfirst _ hc hc'
    by_cases he : r = k
    · exact Or.inl (he ▸ rfl)
    · right
      have hh := hle (r+1) k (by omega)
      rw [pow_succ] at hh
      omega
  have h₈ : 8 ∈ S := hpref 3 hk
  have h₅ : 1+4 ∉ S := between 2 5 (by decide) (by decide) (by omega)
  have stop (z : ℕ) (hz : z ∈ S) (hxz : x<z) (hzx : z≤x+4) : False := by
    rcases (show z=x+1 ∨ z=x+2 ∨ z=x+3 ∨ z=x+4 by omega) with h | h | h | h
    · exact no_power_difference hu hgaps (by decide) h₁ h₂ h₂ (by decide) (by omega) hx hz (by omega)
    · exact no_power_difference hu hgaps (by decide) h₂ h₄ h₄ (by decide) (by omega) hx hz (by omega)
    · exact no_power_difference hu hgaps (by decide) h₁ h₂ h₄ (by decide) (by omega) hx hz (by omega)
    · exact no_power_difference hu hgaps (by decide) h₄ h₈ h₈ (by decide) (by omega) hx hz (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro hsum
    obtain ⟨z,hz,hxz,hzx⟩ := triple_obstruction hpos hu (hpref k (by omega)) hx h₁ h₂
      (hpref p (by omega)) (hpref q (by omega)) hBx (hle p k (by omega)) (hle q k (by omega))
      (by omega) h₃ hnot hsmall
    exact stop z hz hxz (by omega)
  · intro hsum
    obtain ⟨z,hz,hxz,hzx⟩ := triple_obstruction hpos hu (hpref k (by omega)) hx h₁ h₄
      (hpref p (by omega)) (hpref q (by omega)) hBx (hle p k (by omega)) (hle q k (by omega))
      (by omega) h₅ hnot hsmall
    by_cases h : z≤x+4
    · exact (stop z hz hxz h).elim
    · exact (show z=x+5 by omega) ▸ hz

  · intro hsum
    have hsix : 2 + 4 ∉ S := between 2 6 (by decide) (by decide) (by omega)
    obtain ⟨z, hz, hxz, hzx⟩ := triple_obstruction hpos hu (hpref k (by omega)) hx h₂ h₄
      (hpref p (by omega)) (hpref q (by omega)) hBx (hle p k (by omega)) (hle q k (by omega))
      (by omega) hsix hnot hsmall
    have above : x + 4 < z := by
      by_contra! h
      exact stop z hz hxz h
    have ne : z ≠ x + 6 := by
      intro he
      exact no_power_difference hu hgaps (by decide) h₂ h₄ h₈ (by decide)
        (by omega) hx hz (by omega)
    exact (show z = x + 5 by omega) ▸ hz

theorem first_deviation_offsets {S : Set ℕ} (hpos : ∀ c ∈ S, 0 < c)
    (hu : UniqueSSR S) (hgaps : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c)
    {k x p q : ℕ} (hk : 3 ≤ k)
    (hpref : ∀ r ≤ k, 2^r ∈ S)
    (hfirst : ∀ c ∈ S, c<x → ∃ r ≤ k, c=2^r)
    (hx : x ∈ S) (hBx : 2^k < x) (hpq : p<q) (hqk : q<k) :
    (x+3 ≠ 2^k + 2^p + 2^q) ∧ (x+5 = 2^k + 2^p + 2^q → x+5 ∈ S) := by
  obtain ⟨at_three, at_five, _⟩ := first_deviation_three_offsets hpos hu hgaps hk
    hpref hfirst hx hBx hpq hqk
  exact ⟨at_three, at_five⟩

theorem first_deviation_two_bits {S : Set ℕ} (hpos : ∀ c ∈ S, 0 < c)
    (hu : UniqueSSR S) (hgaps : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c)
    {k x p q : ℕ} (hk : 3 ≤ k)
    (hpref : ∀ r ≤ k, 2^r ∈ S)
    (hfirst : ∀ c ∈ S, c<x → ∃ r ≤ k, c=2^r)
    (hx : x ∈ S) (hBx : 2^k < x) (hpq : p<q) (hqk : q<k) :
    x+3 ≠ 2^k + 2^p + 2^q :=
  (first_deviation_offsets hpos hu hgaps hk hpref hfirst hx hBx hpq hqk).1

/-- In particular, inserting 2^k+2^r+1 as the first nonbinary coin cannot work
for any 3 ≤ r < k. These offsets have two nonadjacent binary digits. -/
theorem no_isolated_bit_offset {S : Set ℕ} (hpos : ∀ c ∈ S, 0 < c)
    (hu : UniqueSSR S) (hgaps : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c)
    {k x r : ℕ} (hr : 3 ≤ r) (hrk : r<k)
    (hpref : ∀ i ≤ k, 2^i ∈ S)
    (hfirst : ∀ c ∈ S, c<x → ∃ i ≤ k, c=2^i)
    (hx : x ∈ S) (hBx : 2^k < x) : x ≠ 2^k+2^r+1 := by
  intro he
  apply first_deviation_two_bits hpos hu hgaps (k:=k) (p:=2) (q:=r)
    (by omega) hpref hfirst hx hBx (by omega) hrk
  omega

/-- Adjacent exponents in the five-offset condition force a coin whose
difference from the last prefix power is itself forbidden. -/
theorem no_adjacent_offset_five {S : Set ℕ} (hpos : ∀ c ∈ S, 0 < c)
    (hu : UniqueSSR S) (hgaps : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c)
    {k x i : ℕ} (hk : 3 ≤ k) (hi : i+2 ≤ k)
    (hpref : ∀ r ≤ k, 2^r ∈ S)
    (hfirst : ∀ c ∈ S, c<x → ∃ r ≤ k, c=2^r)
    (hx : x ∈ S) (hBx : 2^k < x) : x+5 ≠ 2^k + 3*2^i := by
  intro eq
  have hc := (first_deviation_offsets hpos hu hgaps hk hpref hfirst hx hBx
    (p:=i) (q:=i+1) (by omega) (by omega)).2 (by rw [pow_succ]; omega)
  have hpow : 2*2^i ≤ 2^k := by
    have h := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show i+1 ≤ k by omega))
    rwa [pow_succ,Nat.mul_comm] at h
  apply no_power_difference hu hgaps (low:=2^i) (high:=2^(i+2))
    (x:=2^k) (y:=x+5) (by positivity) (hpref _ (by omega)) _ (hpref _ hi)
    (Nat.pow_lt_pow_right (by decide) (by omega)) hpow (hpref k le_rfl) hc
  · rw [pow_succ,pow_succ]
    omega
  · simpa only [pow_succ,Nat.mul_comm] using hpref (i+1) (by omega)


/-- A first departure cannot be five below the sum of the largest prefix power
and a smaller nontrivial prefix power. At x+6 the three-coin collision forces
x+5 to be a denomination; its distance from the largest power is forbidden. -/
theorem no_power_offset_five {S : Set ℕ} (hpos : ∀ c ∈ S, 0 < c)
    (hu : UniqueSSR S) (hgaps : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c)
    {k x j : ℕ} (hk : 3 ≤ k) (hj : 0 < j) (hjk : j < k)
    (hpref : ∀ r ≤ k, 2^r ∈ S)
    (hfirst : ∀ c ∈ S, c < x → ∃ r ≤ k, c = 2^r)
    (hx : x ∈ S) (hBx : 2^k < x) : x+5 ≠ 2^k + 2^j := by
  intro he
  have forced := (first_deviation_three_offsets hpos hu hgaps hk hpref hfirst hx hBx
    (p := 0) (q := j) hj hjk).2.2 (by simp only [pow_zero]; omega)
  have bound : 2*2^j ≤ 2^k := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show j+1 ≤ k by omega)
    rwa [pow_succ, Nat.mul_comm] at h
  apply no_power_difference hu hgaps (low := 2^j) (high := 2^(j+1))
    (x := 2^k) (y := x+5) (by positivity) (hpref _ (by omega)) _ (hpref _ (by omega))
    (Nat.pow_lt_pow_right (by decide) (by omega)) bound (hpref k le_rfl) forced
  · rw [pow_succ]
    omega
  · simpa only [pow_succ, Nat.mul_comm] using hpref (j+1) (by omega)

private lemma all_even_sum {m : Multiset ℕ} (h : ∀ c ∈ m, Even c) : Even m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons]
    exact (h a (by simp)).add (ih (fun c hc => h c (by simp [hc])))

/-- Doubling the denomination set recovers every optimal representation of
an even total once the only odd coin is one and the coin two is available. -/
theorem halve_uniqueSSR {S : Set ℕ} (h : UniqueSSR S) (h2 : 2∈S)
    (hodd : ∀ a ∈ S, Odd a → a=1) : UniqueSSR {a : ℕ | 2*a ∈ S} := by
  intro n hn
  obtain ⟨m,hm,hmin,huni⟩ := h (2*n) (by omega)
  have hones : 1 ∉ m := by
    intro hone
    obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hone
    have htone : 1 ∉ t := by
      intro hh
      obtain ⟨u,hu⟩ := Multiset.exists_cons_of_mem hh
      have huRep : IsRep S (2*n) (2 ::ₘ u) := by
        constructor
        · intro c hc
          rcases Multiset.mem_cons.mp hc with rfl | hcu
          · exact h2
          · exact hm.1 c (by rw [ht,hu]; simp [hcu])
        · have hs := hm.2
          rw [ht,hu] at hs
          simp only [Multiset.sum_cons] at hs ⊢
          omega
      have shorter := hmin (2 ::ₘ u) huRep
      rw [ht,hu] at shorter
      simp only [Multiset.card_cons] at shorter
      omega
    have hte : Even t.sum := all_even_sum (by
      intro c hc
      rcases Nat.even_or_odd c with hev | hod
      · exact hev
      · have hcs := hm.1 c (by rw [ht]; simp [hc])
        exact (htone ((hodd c hcs hod) ▸ hc)).elim)
    have hsum := hm.2
    rw [ht,Multiset.sum_cons] at hsum
    obtain ⟨r,hr⟩ := hte
    omega
  have he : ∀ a∈m, 2*(a/2)=a := by
    intro a ha
    rcases Nat.even_or_odd a with ⟨k,hk⟩ | ho
    · omega
    · exact (hones ((hodd a (hm.1 a ha) ho) ▸ ha)).elim
  let half := m.map (fun a => a/2)
  have inv : half.map (fun a => 2*a)=m := by
    rw [show half = m.map (fun a => a/2) from rfl, Multiset.map_map]
    exact (Multiset.map_congr rfl he).trans (Multiset.map_id m)
  have sum_double (u : Multiset ℕ) : (u.map (fun a => 2*a)).sum=2*u.sum := by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp [ih,Nat.mul_add]
  have lift {u : Multiset ℕ} (hr : IsRep {a : ℕ | 2*a ∈ S} n u) :
      IsRep S (2*n) (u.map (fun a => 2*a)) := by
    constructor
    · intro c hc
      obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hc
      exact hr.1 a ha
    · rw [sum_double,hr.2]
  refine ⟨half, ⟨?_,?_⟩,?_,?_⟩
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hc
    change 2*(a/2)∈S
    rw [he a ha]
    exact hm.1 a ha
  · have hs := sum_double half
    rw [inv,hm.2] at hs
    omega
  · intro u hu
    have hl := hmin _ (lift hu)
    simpa [half] using hl
  · intro u hu hc
    apply Multiset.map_injective (f:=fun a : ℕ => 2*a) (fun x y hxy => by change 2*x=2*y at hxy; omega)
    rw [inv]
    apply huni _ (lift hu)
    simpa [half] using hc

/-- Write the first odd coin after one as 2q+1. In the halved even
denominations, q+1 is not a two-coin sum. A three-coin sum for q+2
forces a two-coin sum for the same value. -/
theorem odd_frontier {S : Set ℕ} (hu : UniqueSSR S)
    (hgaps : ∀ D : ℕ, ∃ a∈S, ∀ c∈S, a<c → a+D<c)
    (h1 : 1∈S) (h2 : 2∈S) (h4 : 4∈S) {q : ℕ}
    (hq : 0<q) (hz : 2*q+1∈S)
    (hfirst : ∀ c∈S, c<2*q+1 → Odd c → c=1) :
    (∀ a b : ℕ, 2*a∈S → 2*b∈S → a+b ≠ q+1) ∧
    (∀ a b c : ℕ, 2*a∈S → 2*b∈S → 2*c∈S → a+b+c=q+2 →
      ∃ i j : ℕ, 2*i∈S ∧ 2*j∈S ∧ i+j=q+2) := by
  let z := 2*q+1
  have hzS : z∈S := hz
  have hzbig : 5≤z := by
    have h3 : 2+1∉S := no_doubled_step hu hgaps (by decide) h1 h2 (by decide) h2
    by_contra! hh
    have hz3 : z=2+1 := by dsimp [z] at *; omega
    exact h3 (hz3 ▸ hzS)
  have gap (n : ℕ) (hn : z<n) (hle : n≤z+3) : n∉S := by
    intro h
    rcases (show n=z+1 ∨ n=z+2 ∨ n=z+3 by omega) with hh | hh | hh
    · exact no_power_difference hu hgaps (by decide) h1 h2 h2 (by decide) (by omega) hzS h (by omega)
    · exact no_power_difference hu hgaps (by decide) h2 h4 h4 (by decide) (by omega) hzS h (by omega)
    · exact no_power_difference hu hgaps (by decide) h1 h2 h4 (by decide) (by omega) hzS h (by omega)
  constructor
  · intro a b ha hb hsum
    have hp := pair_forces hu hzS h1 ha hb (by omega)
      (show z+1=2*a+2*b by dsimp [z]; omega)
      (show z≠2*a by dsimp [z]; omega) (show z≠2*b by dsimp [z]; omega)
    exact gap _ (by omega) (by omega) hp
  · intro a b c ha hb hc hsum
    let U : Multiset ℕ := {z,1,2}
    let V : Multiset ℕ := {2*a,2*b,2*c}
    have hU : IsRep S (z+3) U := by
      constructor
      · intro x hx
        simp [U] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · simp [U]
    have hV : IsRep S (z+3) V := by
      constructor
      · intro x hx
        simp [V] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · simp [V,z]
        omega
    have hUV : U≠V := by
      intro he
      have ho : z∈V := he ▸ (show z∈U by simp [U])
      simp [V,z] at ho
      omega
    obtain ⟨M,hM,hmin,huniq⟩ := hu (z+3) (by omega)
    have cm : M.card≤2 := by
      have hle := hmin U hU
      have cu : U.card=3 := by simp [U]
      have cv : V.card=3 := by simp [V]
      by_contra! hh
      have heq : M.card=3 := by omega
      exact hUV ((huniq U hU (cu.trans heq.symm)).trans (huniq V hV (cv.trans heq.symm)).symm)
    have htwo : M.card=2 := by
      by_contra! hh
      rcases (show M.card=0 ∨ M.card=1 by omega) with h | h
      · obtain rfl := Multiset.card_eq_zero.mp h
        have := hM.2; simp at this
      · obtain ⟨v,rfl⟩ := Multiset.card_eq_one.mp h
        have hv := hM.1 v (by simp)
        have hvv := hM.2
        simp at hvv
        exact gap v (by omega) (by omega) hv
    obtain ⟨u,v,rfl⟩ := Multiset.card_eq_two.mp htwo
    have huS := hM.1 u (by simp)
    have hvS := hM.1 v (by simp)
    have hval := hM.2
    simp at hval
    have odd_options (t : ℕ) (ht : t∈S) (htb : t≤z+3) (hto : Odd t) : t=1 ∨ t=z := by
      by_cases htlo : t<z
      · exact Or.inl (hfirst t ht htlo hto)
      · right
        by_contra! hne
        exact gap t (by omega) htb ht
    rcases Nat.even_or_odd u with ⟨i,hi⟩ | ho
    · have ev : Even v := ⟨v/2,by dsimp [z] at hval; omega⟩
      obtain ⟨j,hj⟩ := ev
      refine ⟨i,j,(show u=2*i by omega) ▸ huS,(show v=2*j by omega) ▸ hvS,?_⟩
      dsimp [z] at hval; omega
    · have hvo : Odd v := by
        obtain ⟨i,hi⟩ := ho
        exact ⟨v/2,by dsimp [z] at hval; omega⟩
      rcases odd_options u huS (by omega) ho with hu1 | huz <;>
        rcases odd_options v hvS (by omega) hvo with hv1 | hvz <;> omega

theorem first_two {S : Set ℕ} (h : ((∀ c ∈ S, 0 < c) ∧
      (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a) ∧
      (∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c) ∧ UniqueSSR S)) : 1∈S ∧ 2∈S := by
  obtain ⟨M,hm,_⟩ := h.2.2.2 1 (by decide)
  have hz : M ≠ 0 := by
    intro he
    have := hm.2
    simp [he] at this
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hz
  have haS := hm.1 a ha
  have hle := Multiset.le_sum_of_mem ha
  have hp := h.1 a haS
  rw [hm.2] at hle
  have h1 : (1:ℕ)∈S := (show a=1 by omega) ▸ haS
  obtain ⟨b,hb,hb1,hb2⟩ := h.2.1 1 h1
  exact ⟨h1,(show b=2 by omega) ▸ hb⟩

/-- If one is the only odd coin, halving the even coins preserves all four
properties of the original problem. -/
theorem halve_admissible {S : Set ℕ} (h : ((∀ c ∈ S, 0 < c) ∧
      (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a) ∧
      (∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c) ∧ UniqueSSR S))
    (ho : ∀ a∈S, Odd a → a=1) : ((∀ c : ℕ, 2*c∈S → 0<c) ∧
      (∀ a : ℕ, 2*a∈S → ∃ b : ℕ, 2*b∈S ∧ a<b ∧ b≤2*a) ∧
      (∀ D : ℕ, ∃ a : ℕ, 2*a∈S ∧ ∀ c : ℕ, 2*c∈S → a<c → a+D<c) ∧
      UniqueSSR {a | 2*a∈S}) := by
  have h2 := (first_two h).2
  have ev (a : ℕ) (ha : a∈S) (hgt : 1<a) : ∃ t, a=2*t := by
    rcases Nat.even_or_odd a with ⟨r,hr⟩ | hodd
    · exact ⟨r,by omega⟩
    · have := ho a ha hodd
      omega
  refine ⟨?_,?_,?_,halve_uniqueSSR h.2.2.2 h2 ho⟩
  · intro a ha
    have := h.1 (2*a) ha
    omega
  · intro a ha
    have hp := h.1 (2*a) ha
    obtain ⟨b,hb,hlo,hhi⟩ := h.2.1 (2*a) ha
    obtain ⟨v,rfl⟩ := ev b hb (by omega)
    exact ⟨v,hb,by omega,by omega⟩
  · intro D
    obtain ⟨a,ha,hg⟩ := h.2.2.1 (2*D+2)
    have ha1 : 1<a := by
      have ap := h.1 _ ha
      by_contra! hle
      have ht := hg 2 h2 (by omega)
      omega
    obtain ⟨v,rfl⟩ := ev a ha ha1
    refine ⟨v,ha,?_⟩
    intro c hc hvc
    have := hg (2*c) hc (by omega)
    omega

/-- It suffices to exclude a second odd coin from all admissible systems. This
allows systems with some even nonbinary coins to be rescaled before analysis. -/
theorem original_of_only_odd
    (oddCoin : ∀ S : Set ℕ, ((∀ c ∈ S, 0 < c) ∧
      (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a) ∧
      (∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c) ∧ UniqueSSR S) → ∀ a∈S, Odd a → a=1) :
    ∀ S : Set ℕ, ((∀ c ∈ S, 0 < c) ∧
      (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a) ∧
      (∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c) ∧ UniqueSSR S) → S = Set.range (fun k : ℕ => 2^k) := by
  have subsets (n : ℕ) : ∀ S : Set ℕ, ((∀ c ∈ S, 0 < c) ∧
      (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a) ∧
      (∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c) ∧ UniqueSSR S) → n∈S → ∃ r : ℕ, n=2^r := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hs hn
      have hp := hs.1 _ hn
      rcases Nat.even_or_odd n with ⟨m,hem⟩ | ho
      · have htwo : n = 2*m := by omega
        have ht := halve_admissible hs (oddCoin S hs)
        obtain ⟨r,hr⟩ := ih m (by omega) {a | 2*a ∈ S} ht (show 2*m ∈ S by rw [← htwo]; exact hn)
        exact ⟨r+1,by rw [htwo,hr,pow_succ]; omega⟩
      · exact ⟨0,(oddCoin S hs n hn ho).trans (by decide)⟩
  intro S hs
  ext n
  constructor
  · intro hn
    obtain ⟨r,hr⟩ := subsets n S hs hn
    exact ⟨r,hr.symm⟩
  · rintro ⟨r,rfl⟩
    induction r with
    | zero => exact (first_two hs).1
    | succ r ih =>
      obtain ⟨b,hb,hlo,hhi⟩ := hs.2.1 (2^r) ih
      obtain ⟨s,rfl⟩ := subsets b S hs hb
      have hsr : s=r+1 := by
        have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hlo
        have hhi' : 2^s ≤ 2^(r+1) := by rw [pow_succ]; omega
        have hle := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hhi'
        omega
      simpa only [hsr] using hb

/-- The source's elementary start: no additional coin can occur among the
binary prefix through eight. -/
theorem first_eight {S : Set ℕ} (hs : ((∀ c ∈ S, 0 < c) ∧
      (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a) ∧
      (∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c) ∧ UniqueSSR S)) :
    4∈S ∧ 8∈S ∧ ∀ c∈S, c≤8 → c=1 ∨ c=2 ∨ c=4 ∨ c=8 := by
  obtain ⟨h1,h2⟩ := first_two hs
  have h3 : 3 ∉ S := no_doubled_step hs.2.2.2 hs.2.2.1 (d:=1) (x:=2)
    (by decide) h1 h2 (by decide) h2
  obtain ⟨a,ha,ha2,ha4⟩ := hs.2.1 2 h2
  have h4 : 4∈S := by
    have : a≠3 := fun e => h3 (e ▸ ha)
    exact (show a=4 by omega) ▸ ha
  have skip (c : ℕ) (hc : c∈S) : ¬(4<c ∧ c<8) := by
    rintro ⟨lo,hi⟩
    interval_cases c
    · exact no_power_difference hs.2.2.2 hs.2.2.1 (by decide) h1 h2 h2
        (by decide) (by decide) h4 hc (by decide)
    · exact no_power_difference hs.2.2.2 hs.2.2.1 (by decide) h2 h4 h4
        (by decide) (by decide) h4 hc (by decide)
    · exact no_power_difference hs.2.2.2 hs.2.2.1 (by decide) h1 h2 h4
        (by decide) (by decide) h4 hc (by decide)
  obtain ⟨b,hb,hb4,hb8⟩ := hs.2.1 4 h4
  have h8 : 8∈S := by
    have := skip b hb
    exact (show b=8 by omega) ▸ hb
  refine ⟨h4,h8,?_⟩
  intro c hc hle
  have hp := hs.1 c hc
  have := skip c hc
  have hne : c≠3 := fun e => h3 (e ▸ hc)
  omega

/-- Any discrepancy has a least nonbinary coin, immediately after an initial
segment of powers, and this first coin satisfies the three-summand obstruction. -/
theorem least_departure {S : Set ℕ} (hs : ((∀ c ∈ S, 0 < c) ∧
      (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a) ∧
      (∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c) ∧ UniqueSSR S)) {z : ℕ} (hz : z∈S)
    (hnz : ∀ r : ℕ, z ≠ 2^r) :
    ∃ k x : ℕ, 3 ≤ k ∧ x ≤ z ∧ x∈S ∧ 2^k < x ∧ x < 2^(k+1) ∧
      (∀ i ≤ k, 2^i∈S) ∧ (∀ a∈S, a<x → ∃ i≤k, a=2^i) ∧
      (∀ p q : ℕ, p<q → q<k → x+3 ≠ 2^k+2^p+2^q) := by
  classical
  let P (a : ℕ) := a∈S ∧ ∀ r : ℕ, a ≠ 2^r
  have someBad : ∃ a, P a := ⟨z,hz,hnz⟩
  let x := Nat.find someBad
  have hx : P x := Nat.find_spec someBad
  have hmin (a : ℕ) (ha : a∈S) (hle : a<x) : ∃ r : ℕ, a=2^r := by
    by_contra! h
    exact Nat.find_min someBad hle ⟨ha,h⟩
  have xz : x ≤ z := Nat.find_min' someBad ⟨hz,hnz⟩
  have hx8 : 8<x := by
    by_contra! h
    rcases (first_eight hs).2.2 x hx.1 h with h | h | h | h
    · exact hx.2 0 h
    · exact hx.2 1 h
    · exact hx.2 2 h
    · exact hx.2 3 h
  let k := x.log2
  have kx : 2^k < x := lt_of_le_of_ne (Nat.log2_self_le (by omega)) (hx.2 k).symm
  have xk : x<2^(k+1) := Nat.lt_log2_self
  have hk : 3 ≤ k := (Nat.le_log2 (by omega)).mpr (show 2^3 ≤ x by omega)
  have initialCoins (i : ℕ) (hi : i ≤ k) : 2^i∈S := by
    induction i with
    | zero => exact (first_two hs).1
    | succ i ih =>
      obtain ⟨v,hv,hlo,hhi⟩ := hs.2.1 _ (ih (by omega))
      have hi' : 2*2^i ≤ 2^k := by simpa [pow_succ,Nat.mul_comm] using
        (Nat.pow_le_pow_right (by decide : 0<2) hi)
      obtain ⟨r,rfl⟩ := hmin v hv (by omega)
      have lt := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hlo
      have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
        (show 2^r ≤ 2^(i+1) by rw [pow_succ]; omega)
      simpa only [show r=i+1 by omega] using hv
  have precise (a : ℕ) (ha : a∈S) (hax : a<x) : ∃ i≤k, a=2^i := by
    obtain ⟨i,rfl⟩ := hmin a ha hax
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (hax.trans xk)
    exact ⟨i,by omega,rfl⟩
  exact ⟨k,x,hk,xz,hx.1,kx,xk,initialCoins,precise,fun _ _ hpq hqk =>
    first_deviation_two_bits hs.1 hs.2.2.2 hs.2.2.1 hk initialCoins precise hx.1 kx hpq hqk⟩

/-- Exclude a least odd coin greater than one when it is also the first coin
outside the binary system. Two numerical conditions restrict its offset. -/
def H1 : Prop :=
  ∀ S : Set ℕ, ((∀ c ∈ S, 0 < c) ∧
      (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a) ∧
      (∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c) ∧ UniqueSSR S) → ∀ k q : ℕ, 3 ≤ k → 0 < q →
    2^k < 2*q+1 → 2*q+1 < 2^(k+1) →
    (∀ i ≤ k, 2^i ∈ S) → (∀ a∈S, a < 2*q+1 → ∃ i≤k, a=2^i) →
    (∀ i j : ℕ, i<j → j<k → (2*q+1)+3 ≠ 2^k+2^i+2^j) →
    (∀ i j : ℕ, i<j → j<k → (2*q+1)+5 = 2^k+2^i+2^j → (2*q+1)+5∈S) →
    (∀ a b : ℕ, 2*a∈S → 2*b∈S → a+b ≠ q+1) →
    (∀ a b c : ℕ, 2*a∈S → 2*b∈S → 2*c∈S → a+b+c=q+2 →
      ∃ i j : ℕ, 2*i∈S ∧ 2*j∈S ∧ i+j=q+2) → 2*q+1∉S

/-- Exclude a least extra odd coin after an earlier even departure from the
binary system. Before the odd coin the even denominations satisfy two explicit
sumset restrictions after division by two. -/
def H2 : Prop :=
  ∀ S : Set ℕ, ((∀ c ∈ S, 0 < c) ∧
      (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a) ∧
      (∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c) ∧ UniqueSSR S) → ∀ k x q : ℕ, 3 ≤ k → 0 < q →
    Even x → x∈S → 2^k < x → x < 2^(k+1) → x < 2*q+1 →
    (∀ i ≤ k, 2^i ∈ S) → (∀ a∈S, a<x → ∃ i≤k, a=2^i) →
    (∀ i j : ℕ, i<j → j<k → x+3 ≠ 2^k+2^i+2^j) →
    (∀ i j : ℕ, i<j → j<k → x+5 = 2^k+2^i+2^j → x+5∈S) →
    (∀ a∈S, a < 2*q+1 → Odd a → a=1) →
    (∀ a b : ℕ, 2*a∈S → 2*b∈S → a+b ≠ q+1) →
    (∀ a b c : ℕ, 2*a∈S → 2*b∈S → 2*c∈S → a+b+c=q+2 →
      ∃ i j : ℕ, 2*i∈S ∧ 2*j∈S ∧ i+j=q+2) → 2*q+1∉S

theorem main : H1 → H2 → type_of% @OMA.S_mo_489584.main := by
  intro ho he S hp hg hu hSSR
  apply original_of_only_odd _ S ⟨hp,hg,hu,hSSR⟩
  intro T ht a ha haodd
  by_contra hnot
  have ha0 := ht.1 a ha
  let P (t : ℕ) := t∈T ∧ Odd t ∧ 1<t
  have hex : ∃ t, P t := ⟨a,ha,haodd,by omega⟩
  classical
  let z := Nat.find hex
  have hz : P z := Nat.find_spec hex
  have hfirst (c : ℕ) (hc : c∈T) (hcs : c<z) (ho' : Odd c) : c=1 := by
    have hpos := ht.1 c hc
    by_contra hne
    exact Nat.find_min hex hcs ⟨hc, ho',by omega⟩
  have nonpower (r : ℕ) : z ≠ 2^r := by
    intro eq
    obtain ⟨n,hn⟩ := hz.2.1
    have hz1 := hz.2.2
    cases r with
    | zero => simp at eq; omega
    | succ r => rw [pow_succ] at eq; omega
  obtain ⟨k,x,hk,hxz,hxs,hlo,hhi,hpows,hsmall,holes⟩ := least_departure ht hz.1 nonpower
  have forced (i j : ℕ) (hij : i<j) (hjk : j<k) :=
    (first_deviation_offsets ht.1 ht.2.2.2 ht.2.2.1 hk hpows hsmall hxs hlo hij hjk).2
  obtain ⟨q,hq⟩ := hz.2.1
  have hq0 : 0<q := by have hgt := hz.2.2; omega
  obtain ⟨h1,h2⟩ := first_two ht
  have h4 := (first_eight ht).1
  have zform : z = 2*q+1 := by omega
  have hzmem : 2*q+1 ∈ T := zform ▸ hz.1
  have firstOdd (c : ℕ) (hc : c∈T) (hcz : c<2*q+1) (hcOdd : Odd c) : c=1 :=
    hfirst _ hc (by omega) hcOdd
  obtain ⟨hpair,htriple⟩ := odd_frontier ht.2.2.2 ht.2.2.1 h1 h2 h4 hq0 hzmem firstOdd
  rcases hxz.eq_or_lt with e | l
  · have ex : x=2*q+1 := e.trans zform
    apply ho T ht k q hk hq0 (by omega) (by omega) hpows
      (fun c hc hc' => hsmall c hc (by omega)) (fun i j hij hjk => ex ▸ holes i j hij hjk)
      (fun i j hij hjk => ex ▸ forced i j hij hjk) hpair htriple hzmem
  · have hxEven : Even x := by
      rcases Nat.even_or_odd x with h | h
      · exact h
      · have hx1 := hfirst _ hxs l h
        have hb : 0 < (2:ℕ)^k := by positivity
        omega
    exact he T ht k x q hk hq0 hxEven hxs hlo hhi (by omega) hpows hsmall holes forced
      firstOdd hpair htriple hzmem

end OMA.R_mo_489584_R1
