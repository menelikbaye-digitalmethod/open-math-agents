import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
The ladder contraction and the fixed-seed cutoff are due to @neurofoo
(team notes 365561, 365591 and 365604). Extend the observed ladder to
maximal height before contracting it. If its top divides the binary seed,
removing the height from the seed exponent gives a positive quotient and
forces the remaining exponent to exceed the height. An exterior supplier
instead has multiplier at least six, with its predecessor coprime to the
bottom offset. The two uniform bounds on maximal ladders remain open.
-/

-- uses note #365561
-- uses note #365591
-- uses note #365604
namespace OMA.LadderEndpoint
open Finset

/-- Remove a chain with q(i+1)+1 = 2*q(i) from the balance. -/
theorem contract {A C L : ℕ} {P : Finset ℕ} {q : ℕ → ℕ}
    (inj : Function.Injective q) (pos : ∀ i, 0 < q i)
    (mem : ∀ i ≤ L, q i ∈ P) (edge : ∀ i, q (i+1)+1 = 2*q i)
    (eqn : A*(∏ p ∈ P, (p+1)) = C*(∏ p ∈ P, p)) :
    let U := P \ ((range (L+1)).image q)
    A*(q 0+1)*2^L*(∏ p ∈ U,(p+1)) = C*q L*(∏ p ∈ U,p) := by
  classical
  let T := (range (L+1)).image q
  let U := P \ T
  change A*(q 0+1)*2^L*(∏ p ∈ U,(p+1)) = C*q L*(∏ p ∈ U,p)
  have sub : T ⊆ P := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem i (by simpa using hi)
  have split (g : ℕ → ℕ) : (∏ p ∈ U,g p)*(∏ i ∈ range (L+1),g (q i)) = ∏ p ∈ P,g p := by
    simpa [U,T,prod_image (fun _ _ _ _ he => inj he)] using (prod_sdiff (f:=g) sub)
  rw [← split (fun p => p+1), ← split (fun p => p)] at eqn
  have tel (l : ℕ) : (∏ i ∈ range (l+1), (q i+1))*q l =
      (q 0+1)*2^l*(∏ i ∈ range (l+1),q i) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [prod_range_succ (n:=l+1),prod_range_succ (n:=l+1),edge l,pow_succ]
      linear_combination (2*q (l+1))*ih
  have pp : 0 < ∏ i ∈ range (L+1), q i := prod_pos fun i _ => pos i
  apply Nat.eq_of_mul_eq_mul_right pp
  linear_combination (q L)*eqn - A*(∏ p ∈ U,(p+1))*(tel L)

/-- A divisor congruent to 1 modulo D has complementary divisor congruent to N modulo D. -/
theorem exclude_endpoint {N D q : ℕ} (hq : D < q)
    (cong : q % D = 1) (cert : N < (D+1)*(N%D)) : ¬q ∣ N := by
  rintro ⟨v,hv⟩
  have rem : N%D = v%D := by rw [hv,Nat.mul_mod,cong,one_mul,Nat.mod_mod]
  have lo : N%D ≤ v := rem.trans_le (Nat.mod_le v D)
  have := Nat.mul_le_mul (show D+1≤q by omega) lo
  omega

theorem double_le_successor {p s : ℕ} (op : Odd p) (os : Odd s)
    (hd : p ∣ s+1) : 2*p ≤ s+1 := by
  obtain ⟨c, hc⟩ := hd
  have c2 : 2 ≤ c := by
    obtain ⟨a, ha⟩ := op
    obtain ⟨b, hb⟩ := os
    by_contra! small
    interval_cases c <;> simp only [Nat.mul_zero,Nat.mul_one] at hc <;> omega
  have v := Nat.mul_le_mul_left p c2
  omega

theorem wheel_multiple {b : ℕ} (hb : 1<b) (od : Odd b) (h15 : b%15=1)
    (hw : 78793 ∣ b-1) : 2363790 ∣ b-1 := by
  have h2 : 2 ∣ b-1 := by
    obtain ⟨s, hs⟩ := od
    exact ⟨s, by omega⟩
  have h15' : 15 ∣ b-1 := by
    refine ⟨b / 15, ?_⟩
    have decomp := Nat.mod_add_div b 15
    rw [h15] at decomp
    exact Nat.sub_eq_of_eq_add (by simpa [Nat.add_comm] using decomp.symm)
  exact (show Nat.Coprime 30 78793 by decide).mul_dvd_of_dvd_of_dvd
    ((show Nat.Coprime 2 15 by decide).mul_dvd_of_dvd_of_dvd h2 h15') hw

theorem progression_exclusion {N k L x w : ℕ} (pos : 0<x) (high : k≤L)
    (hw : w ∣ x) (big : 1<2^k*w)
    (cert : N < (2^k*w+1)*(N%(2^k*w))) : ¬(2^L*x+1) ∣ N := by
  have den := Nat.mul_dvd_mul (pow_dvd_pow 2 high) hw
  have above := Nat.le_of_dvd (Nat.mul_pos (by positivity : 0<2^L) pos) den
  apply exclude_endpoint (D:=2^k*w) (by omega) _ cert
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd den,zero_add,Nat.mod_eq_of_lt big,Nat.mod_eq_of_lt big]

/-- The cutoff uses the original wheel, parity and the residue modulo 15. -/
theorem fixed_endpoint {b L : ℕ} (hb : 1<b) (odd : Odd b)
    (h15 : b%15=1) (hw : 78793 ∣ b-1) (long : 585 ≤ L) :
    ¬(2^L*(b-1)+1) ∣ (3^764+1) :=
  progression_exclusion (Nat.sub_pos_of_lt hb) long (wheel_multiple hb odd h15 hw)
    (by
      rw [show (2:ℕ)^585 = (2^195)^3 from Nat.pow_mul 2 195 3]
      decide)
    (by
      rw [show (3:ℕ)^764 = (3^191)^4 from Nat.pow_mul 3 191 4,
        show (2:ℕ)^585 = (2^195)^3 from Nat.pow_mul 2 195 3]
      decide)

/-- Extend any ladder to the last consecutive rung in its finite support. -/
theorem maximal_height (q : ℕ → ℕ) (inj : Function.Injective q) (P : Finset ℕ)
    (n : ℕ) (members : ∀ i ≤ n, q i ∈ P) :
    ∃ L, n ≤ L ∧ (∀ i ≤ L, q i ∈ P) ∧ q (L+1) ∉ P := by
  classical
  let complete (k : ℕ) := ∀ i ≤ k, q i ∈ P
  have cap {k : ℕ} (h : complete k) : k ≤ P.card := by
    have sub : (range (k+1)).image q ⊆ P := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact h i (by have := mem_range.mp hi; omega)
    have count := card_le_card sub
    rw [card_image_of_injective _ inj,card_range] at count
    omega
  let L := Nat.findGreatest complete P.card
  have full : complete L := Nat.findGreatest_spec (cap members) members
  refine ⟨L,Nat.le_findGreatest (cap members) members,full,?_⟩
  intro more
  have next : complete (L+1) := by
    intro i hi
    by_cases last : i=L+1
    · simpa [last] using more
    · exact full i (by omega)
  exact Nat.findGreatest_is_greatest (P:=complete) (show L<L+1 by omega) (cap next) next

/-- Removing the height L from the seed exponent changes its residue from -1 to the bottom offset. -/
theorem seed_quotient {L m x : ℕ} (hx : 0<x) (wheel : 78793 ∣ x)
    (hit : 2^L*x+1 ∣ 2^m+1) :
    ∃ t k : ℕ, m=L+t ∧ L<t ∧ 0<k ∧ 2^t=x+k*(2^L*x+1) := by
  let q := 2^L*x+1
  have floorX := Nat.le_of_dvd hx wheel
  have pos : 0<(2:ℕ)^L := by positivity
  have big := Nat.mul_le_mul_left (2^L) (show 2≤x by omega)
  have above := Nat.mul_le_mul_right x (show 1≤2^L by omega)
  have xlt : x<q := by dsimp [q]; omega
  have size := Nat.le_of_dvd (by positivity : 0<2^m+1) hit
  have more : L < m := by
    by_contra! small
    have := Nat.pow_le_pow_right (by decide : 0<2) small
    omega
  let t := m-L
  have mt : m=L+t := by dsimp [t]; omega
  have div : q ∣ x*(2^m+1) := dvd_mul_of_dvd_right hit x
  have identity : x*(2^m+1)+2^t=q*2^t+x := by
    rw [mt, pow_add]
    dsimp only [q]
    ring
  have moduli := congrArg (fun n : ℕ => n%q) identity
  change (x*(2^m+1)+2^t)%q=(q*2^t+x)%q at moduli
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd div,zero_add,Nat.mod_mod,
      Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_right q (2^t)),zero_add,
      Nat.mod_mod,Nat.mod_eq_of_lt xlt] at moduli
  have parts := Nat.mod_add_div (2^t) q
  rw [moduli,Nat.mul_comm q] at parts
  let k := 2^t/q
  change x+k*q=2^t at parts
  have nz : 0<k := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,zero_mul,add_zero] at parts
    have prime : (11:ℕ).Prime := by decide
    have factor : 11 ∣ x := dvd_trans (by decide : 11∣78793) wheel
    exact (by decide : ¬11 ∣ (2:ℕ)) (prime.dvd_of_dvd_pow (parts ▸ factor : 11∣2^t))
  have rise := Nat.mul_le_mul_right q nz
  have tall : L<t := by
    by_contra! short
    have := Nat.pow_le_pow_right (by decide : 0<2) short
    dsimp only [q] at parts rise
    omega
  exact ⟨t,k,mt,tall,nz,parts.symm⟩

/-- At a maximal ladder the external multiplier is an even integer at least six.
Every prime divisor of the bottom offset is coprime to the multiplier minus one. -/
theorem outside_quotient {s x L : ℕ} (source : s.Prime) (oddS : Odd s)
    (oddQ : Odd (2^L*x+1)) (hx : 0<x) (three : 3∣x)
    (stop : s+1≠2*(2^L*x+1)) (hit : 2^L*x+1 ∣ s+1) :
    ∃ k : ℕ, 6≤k ∧ k%2=0 ∧ Nat.Coprime (k-1) x ∧ s+1=k*(2^L*x+1) := by
  let q := 2^L*x+1
  have grow := double_le_successor oddQ oddS hit
  obtain ⟨k,hk⟩ := hit
  change s+1=q*k at hk
  have posK : 0<k := by
    by_contra! hz
    rw [show k=0 by omega,mul_zero] at hk
    omega
  have eq := hk.trans (Nat.mul_comm q k)
  have parity := congrArg (fun n : ℕ => n%2) hk
  change (s+1)%2=(q*k)%2 at parity
  rw [Nat.add_mod,Nat.odd_iff.mp oddS,Nat.mul_mod,Nat.odd_iff.mp oddQ,one_mul,Nat.mod_mod] at parity
  have evenK : k%2=0 := by omega
  have powPos : 0 < (2:ℕ)^L := by positivity
  have above := Nat.mul_le_mul_right x (show 1≤2^L by omega)
  have cop : Nat.Coprime s x := source.coprime_iff_not_dvd.mpr (fun h =>
    by have := Nat.le_of_dvd hx h; omega)
  have rewriteS : s=(k-1)+(k*2^L)*x := by
    have expand : k*q=(k*2^L)*x+k := by dsimp only [q]; ring
    omega
  rw [rewriteS] at cop
  have co := (Nat.coprime_add_mul_right_left ..).mp cop
  have two : k≠2 := by
    intro same
    exact stop (by simpa only [same,q] using eq)
  have four : k≠4 := by
    rintro rfl
    exact (Nat.prime_three.coprime_iff_not_dvd.mp co) three
  exact ⟨k,by omega,evenK,co,eq⟩

end OMA.LadderEndpoint

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
open Finset

/-- Maximal ladders whose binary seed yields a positive quotient after the height is removed. -/
def H1 : Prop := ∃ Y D : ℕ, 29≤Y ∧ ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ b L : ℕ, 1 < b → b % 15 = 1 → 78793 ∣ b - 1 →
    let q : ℕ → ℕ := fun t => 2^t*(b-1)+1;
    585 ≤ L → (∀ i≤L, (q i).Prime ∧ q i≠2) →
    (∀ r ≤ Y, r.Prime → ∀ t < r, ¬ r ∣ q t) →
    ∀ U : Finset ℕ, (∀ p∈U, p.Prime ∧ p≠2) →
    q (L+1) ∉ U → 3 ∉ U → 41 ∈ U → 7 ∈ U → (∀ i≤L, q i ∉ U) →
    (2^m+1)*(1+3^764)*(b+1)*2^L*(∏ p∈U,(p+1)) =
      2^(m+1)*3^764*q L*(∏ p∈U,p) →
    (∃ t k : ℕ, m=L+t ∧ L<t ∧ 0<k ∧ 2^t=(b-1)+k*q L) → L≤D

/-- Maximal ladders with an exterior supplier passing the bottom-offset coprimality test. -/
def H2 : Prop := ∃ Y D : ℕ, 29≤Y ∧ ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ b L : ℕ, 1 < b → b % 15 = 1 → 78793 ∣ b - 1 →
    let q : ℕ → ℕ := fun t => 2^t*(b-1)+1;
    585 ≤ L → (∀ i≤L, (q i).Prime ∧ q i≠2) →
    (∀ r ≤ Y, r.Prime → ∀ t < r, ¬ r ∣ q t) →
    ∀ U : Finset ℕ, (∀ p∈U, p.Prime ∧ p≠2) →
    q (L+1) ∉ U → 3 ∉ U → 41 ∈ U → 7 ∈ U → (∀ i≤L, q i ∉ U) →
    (2^m+1)*(1+3^764)*(b+1)*2^L*(∏ p∈U,(p+1)) =
      2^(m+1)*3^764*q L*(∏ p∈U,p) →
    (∃ s∈U, ∃ k : ℕ, 6≤k ∧ k%2=0 ∧ Nat.Coprime (k-1) (b-1) ∧ s+1=k*q L) → L≤D
set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨Y₁,D₁,hY₁,h₁⟩ := h1
  obtain ⟨Y₂,D₂,hY₂,h₂⟩ := h2
  refine ⟨max Y₁ Y₂,max 584 (max D₁ D₂),by omega,?_⟩
  intro m hm he P primes no3 has41 has7 balance b n hb h15 hw initial safe
  let rung (i : ℕ) := 2^i*(b-1)+1
  have strict : StrictMono rung := strictMono_nat_of_lt_succ fun i => by
    have pos := Nat.mul_pos (by positivity : 0<(2:ℕ)^i) (show 0<b-1 by omega)
    dsimp only [rung]
    rw [pow_succ]
    nlinarith only [pos]
  obtain ⟨L,extend,members,stop⟩ := OMA.LadderEndpoint.maximal_height rung strict.injective P n initial
  apply le_trans extend
  by_cases long : 585 ≤ L
  · let q := fun i : ℕ => 2^i*(b-1)+1
    have q0 : q 0 = b := by dsimp [q]; omega
    have step (i : ℕ) : q (i+1)+1 = 2*q i := by dsimp [q]; rw [pow_succ]; ring
    have inc : StrictMono q := strictMono_nat_of_lt_succ fun i => by
      have big : 1 < q i := by
        have := Nat.mul_pos (by positivity : 0<2^i) (show 0<b-1 by omega)
        dsimp [q]; omega
      have := step i
      omega
    have qp (i : ℕ) (hi : i ≤ L) := primes (q i) (members i hi)
    let U := P \ ((range (L+1)).image q)
    have maximal : q (L+1) ∉ U := fun h => stop (mem_sdiff.mp h).1
    have exterior : ∀ p ∈ U, p.Prime ∧ p ≠ 2 := fun p hp => primes p (mem_sdiff.mp hp).1
    have disj (i : ℕ) (hi : i≤L) : q i ∉ U := fun h =>
      (mem_sdiff.mp h).2 (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
    have no3u : 3 ∉ U := fun h => no3 (mem_sdiff.mp h).1
    have floorB : 78793 ≤ b-1 := Nat.le_of_dvd (by omega) hw
    have keep (s : ℕ) (hs : s ∈ P) (lt : s < b) : s ∈ U := by
      apply mem_sdiff.mpr ⟨hs,?_⟩
      intro hit
      obtain ⟨i,_,eq⟩ := mem_image.mp hit
      have v := inc.monotone (Nat.zero_le i)
      rw [q0,eq] at v
      omega
    have u41 := keep 41 has41 (by omega)
    have u7 := keep 7 has7 (by omega)
    have residual := OMA.LadderEndpoint.contract inc.injective
      (fun i => by dsimp [q]; omega) members step balance
    change (2^m+1)*(1+3^764)*(q 0+1)*2^L*(∏ p∈U,(p+1)) =
      2^(m+1)*3^764*q L*(∏ p∈U,p) at residual
    rw [q0] at residual
    have pt := (qp L le_rfl).1
    have pn := (qp L le_rfl).2
    have qb := qp 0 (Nat.zero_le L)
    rw [q0] at qb
    have blocked := OMA.LadderEndpoint.fixed_endpoint hb (qb.1.odd_of_ne_two qb.2) h15 hw long
    have rise : b+1 < q L := by
      have x : q 0 < q 1 := inc (by decide : 0 < 1)
      have y : q 1 < q L := inc (by omega : 1 < L)
      rw [q0] at x
      exact lt_of_le_of_lt (Nat.succ_le_of_lt x) y
    have hit : q L ∣ (2^m+1)*(1+3^764)*(b+1)*2^L*(∏ p∈U,(p+1)) := by
      rw [residual]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    rcases pt.dvd_mul.mp hit with h | outer
    · rcases pt.dvd_mul.mp h with h | dyadic
      · rcases pt.dvd_mul.mp h with h | bottom
        · rcases pt.dvd_mul.mp h with binary | c
          · have ans := h₁ m hm he b L hb h15 hw long qp
              (fun r hr => safe r (le_trans hr (le_max_left _ _))) U exterior maximal no3u u41 u7 disj residual
              (OMA.LadderEndpoint.seed_quotient (by omega : 0<b-1) hw binary)
            omega
          · apply False.elim
            apply blocked
            change q L ∣ 3^764+1
            rw [Nat.add_comm (3^764) 1]
            exact c
        · have := Nat.le_of_dvd (by omega : 0<b+1) bottom
          omega
      · exact False.elim (pn ((Nat.prime_dvd_prime_iff_eq pt Nat.prime_two).mp
          (pt.dvd_of_dvd_pow dyadic)))
    · obtain ⟨s,hs,div⟩ := (pt.prime.dvd_finsetProd_iff (fun x : ℕ => x+1)).mp outer
      have sOdd := (exterior s hs).1.odd_of_ne_two (exterior s hs).2
      have qOdd := pt.odd_of_ne_two pn
      have off : s+1 ≠ 2*q L := by
        intro equal
        have same : s=q (L+1) := by have := step L; omega
        exact maximal (same ▸ hs)
      have three : 3∣b-1 := by omega
      have quotient := OMA.LadderEndpoint.outside_quotient (exterior s hs).1 sOdd qOdd
        (by omega : 0<b-1) three off div
      have ans := h₂ m hm he b L hb h15 hw long qp
        (fun r hr => safe r (le_trans hr (le_max_right _ _))) U exterior maximal no3u u41 u7 disj residual
        ⟨s,hs,quotient⟩
      omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
