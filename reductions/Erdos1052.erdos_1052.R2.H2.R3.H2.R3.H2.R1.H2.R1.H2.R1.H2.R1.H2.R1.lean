import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Team note 396788 observed that the binary expansion determines the word.
Reading the five binary multipliers from a prime gives two disjoint arithmetic
progressions. The five successors are odd, so the last parity bit distinguishes
the full word, including its final multiplier. Primality of the five sources
also sieves each progression modulo 23 via its five prefix offsets. The two
remaining uniform estimates count source primes satisfying these static tests.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Nat Finset
open scoped BigOperators Classical

/-- The source progression for the reversal starting with multiplier 128. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2≤c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors, (1+p^b.factorization p)
    5≤a → 4≤S.card → S ⊆ Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p∈S, (1+p))=(2*b)*(∏ p∈S,p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i≤L, g i∈S) →
    (∀ i<L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
    (∏ p∈c.primeFactors, (1+p^c.factorization p)) < g 0 →
    (∀ s∈S, 1+s≠128*g 0 ∧ 1+s≠2048*g 0) →
    (∃ s∈S, ∃ v : ℕ, 15≤v ∧ v%4=3 ∧ s%480=223 ∧ 1+s=2^v*g 0) →
    let W (j : ℕ) : ℕ := if j=0 ∨ j=3 then 128 else 2048
    ((range (L-4)).filter (fun i => g i%281474976710656=140668231745407 ∧
      ∀ j < 5, ¬23 ∣ g i + ∑ k∈range j, ∏ h∈range k,W h)).card ≤ K

/-- The source progression for the reversal starting with multiplier 2048. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2≤c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors, (1+p^b.factorization p)
    5≤a → 4≤S.card → S ⊆ Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p∈S, (1+p))=(2*b)*(∏ p∈S,p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i≤L, g i∈S) →
    (∀ i<L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
    (∏ p∈c.primeFactors, (1+p^c.factorization p)) < g 0 →
    (∀ s∈S, 1+s≠128*g 0 ∧ 1+s≠2048*g 0) →
    (∃ s∈S, ∃ v : ℕ, 15≤v ∧ v%4=3 ∧ s%480=223 ∧ 1+s=2^v*g 0) →
    let W (j : ℕ) : ℕ := if j=0 ∨ j=3 then 2048 else 128
    ((range (L-4)).filter (fun i => g i%17592186044416=8727339726847 ∧
      ∀ j < 5, ¬23 ∣ g i + ∑ k∈range j, ∏ h∈range k,W h)).card ≤ K

/-- Decode one multiplier and pass the remaining residue condition to its odd successor. -/
theorem code_edge {x y a w D r : ℕ} (edge : 1+x=a*y) (actual : a=128 ∨ a=2048)
    (expected : w=128 ∨ w=2048) (hy : Odd y) (evenD : D%2=0)
    (oddR : r%2=1) (room : r < D) :
    x%(w*D)=w*r-1 ↔ a=w ∧ y%D=r := by
  have wp : 0 < w := by rcases expected with e|e <;> omega
  have rp : 0 < r := by omega
  have pos := Nat.mul_pos wp rp
  have below := Nat.mul_lt_mul_of_pos_left room wp
  constructor
  · intro code
    let k := x/(w*D)
    let z := r+D*k
    have parts := Nat.mod_add_div x (w*D)
    rw [code] at parts
    have scaled : w*z=w*r+(w*D)*k := by dsimp only [z];ring
    have eq : a*y=w*z := by change w*r-1+(w*D)*k=x at parts; omega
    have oddZ : Odd z := Nat.odd_iff.mpr (by
      dsimp only [z]
      rw [Nat.add_mod,Nat.mul_mod,evenD,zero_mul,Nat.zero_mod,oddR])
    have same : a=w := by
      obtain ⟨i,hi⟩ := hy
      obtain ⟨j,hj⟩ := oddZ
      rcases actual with h|h <;> rcases expected with e|e <;> rw [h,e] at eq <;> omega
    rw [same] at eq
    have yz := Nat.eq_of_mul_eq_mul_left wp eq
    refine ⟨same,?_⟩
    rw [yz]; dsimp only [z]; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt room]
  · rintro ⟨same,code⟩
    have parts := Nat.mod_add_div y D
    rw [code] at parts
    have val := congrArg (fun t : ℕ => w*t) parts
    change w*(r+D*(y/D))=w*y at val
    rw [Nat.mul_add,←Nat.mul_assoc] at val
    rw [same] at edge
    rw [show x=w*r-1+(w*D)*(y/D) by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem short_first (g M : ℕ → ℕ) (edges : ∀ i < 5,1+g i=M i*g (i+1))
    (letters : ∀ i < 5,M i=128 ∨ M i=2048) (odd : ∀ i ≤ 5,Odd (g i)) :
    g 0%281474976710656=140668231745407 ↔ M 0=128 ∧ M 1=2048 ∧ M 2=2048 ∧ M 3=128 ∧ M 4=2048 := by
  have h0 : g 0%281474976710656=140668231745407 ↔ M 0=128 ∧ g 1%2199023255552=1098970560511 :=
    code_edge (w:=128) (D:=2199023255552) (r:=1098970560511) (edges 0 (by decide))
      (letters 0 (by decide)) (by decide) (odd 1 (by decide)) (by decide) (by decide) (by decide)
  have h1 : g 1%2199023255552=1098970560511 ↔ M 1=2048 ∧ g 2%1073741824=536606719 :=
    code_edge (w:=2048) (D:=1073741824) (r:=536606719) (edges 1 (by decide))
      (letters 1 (by decide)) (by decide) (odd 2 (by decide)) (by decide) (by decide) (by decide)
  have h2 : g 2%1073741824=536606719 ↔ M 2=2048 ∧ g 3%524288=262015 :=
    code_edge (w:=2048) (D:=524288) (r:=262015) (edges 2 (by decide))
      (letters 2 (by decide)) (by decide) (odd 3 (by decide)) (by decide) (by decide) (by decide)
  have h3 : g 3%524288=262015 ↔ M 3=128 ∧ g 4%4096=2047 :=
    code_edge (w:=128) (D:=4096) (r:=2047) (edges 3 (by decide))
      (letters 3 (by decide)) (by decide) (odd 4 (by decide)) (by decide) (by decide) (by decide)
  have h4 : g 4%4096=2047 ↔ M 4=2048 ∧ g 5%2=1 :=
    code_edge (w:=2048) (D:=2) (r:=1) (edges 4 (by decide))
      (letters 4 (by decide)) (by decide) (odd 5 (by decide)) (by decide) (by decide) (by decide)
  rw [h0,h1,h2,h3,h4]
  simp only [Nat.odd_iff.mp (odd 5 le_rfl),and_true]

theorem long_first (g M : ℕ → ℕ) (edges : ∀ i < 5,1+g i=M i*g (i+1))
    (letters : ∀ i < 5,M i=128 ∨ M i=2048) (odd : ∀ i ≤ 5,Odd (g i)) :
    g 0%17592186044416=8727339726847 ↔ M 0=2048 ∧ M 1=128 ∧ M 2=128 ∧ M 3=2048 ∧ M 4=128 := by
  have h0 : g 0%17592186044416=8727339726847 ↔ M 0=2048 ∧ g 1%8589934592=4261396351 :=
    code_edge (w:=2048) (D:=8589934592) (r:=4261396351) (edges 0 (by decide))
      (letters 0 (by decide)) (by decide) (odd 1 (by decide)) (by decide) (by decide) (by decide)
  have h1 : g 1%8589934592=4261396351 ↔ M 1=128 ∧ g 2%67108864=33292159 :=
    code_edge (w:=128) (D:=67108864) (r:=33292159) (edges 1 (by decide))
      (letters 1 (by decide)) (by decide) (odd 2 (by decide)) (by decide) (by decide) (by decide)
  have h2 : g 2%67108864=33292159 ↔ M 2=128 ∧ g 3%524288=260095 :=
    code_edge (w:=128) (D:=524288) (r:=260095) (edges 2 (by decide))
      (letters 2 (by decide)) (by decide) (odd 3 (by decide)) (by decide) (by decide) (by decide)
  have h3 : g 3%524288=260095 ↔ M 3=2048 ∧ g 4%256=127 :=
    code_edge (w:=2048) (D:=256) (r:=127) (edges 3 (by decide))
      (letters 3 (by decide)) (by decide) (odd 4 (by decide)) (by decide) (by decide) (by decide)
  have h4 : g 4%256=127 ↔ M 4=128 ∧ g 5%2=1 :=
    code_edge (w:=128) (D:=2) (r:=1) (edges 4 (by decide))
      (letters 4 (by decide)) (by decide) (odd 5 (by decide)) (by decide) (by decide) (by decide)
  rw [h0,h1,h2,h3,h4]
  simp only [Nat.odd_iff.mp (odd 5 le_rfl),and_true]

theorem prefix_identity (g W : ℕ → ℕ) (n : ℕ) (edge : ∀ i < n,1+g i=W i*g (i+1)) :
    (∏ h∈range n,W h)*g n=g 0+∑ k∈range n,∏ h∈range k,W h := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prior := ih (fun i hi => edge i (by omega))
    rw [sum_range_succ,prod_range_succ]
    nlinarith only [prior,congrArg (fun t : ℕ => (∏ h∈range n,W h)*t) (edge n (by omega))]

theorem sieve (g W : ℕ → ℕ) (edges : ∀ i < 5, 1+g i=W i*g (i+1))
    (letters : ∀ i < 5,W i=128 ∨ W i=2048) (clear : ∀ i < 5,¬23∣g i) :
    ∀ j < 5, ¬23 ∣ g 0 + ∑ k∈range j, ∏ h∈range k,W h := by
  intro j hj bad
  have pr : (23:ℕ).Prime := by decide
  rw [←prefix_identity g W j (fun i hi => edges _ (hi.trans hj))] at bad
  rcases pr.dvd_mul.mp bad with scale|node
  · obtain ⟨i,hi,dv⟩ := (pr.prime.dvd_finsetProd_iff W).mp scale
    rcases letters i ((mem_range.mp hi).trans hj) with h|h <;> rw [h] at dv <;> omega
  · exact clear j hj node

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro first second c oddCore factors
  obtain ⟨A,one⟩ := first c oddCore factors
  obtain ⟨B,two⟩ := second c oddCore factors
  refine ⟨A+B,?_⟩
  intro a S b u ha hs inside primes balance L g M member chain big maximal entrance
  let W (a b i : ℕ) := if i=0 ∨ i=3 then a else b
  let test (lo hi N R i : ℕ) := g i%N=R ∧ ∀ j < 5,¬23∣g i+∑ k∈range j,∏ h∈range k,W lo hi h
  let T := (range L).filter (fun i => i+4 < L ∧ M i≠M (i+1) ∧ M (i+1)=M (i+2) ∧
    M (i+2)≠M (i+3) ∧ M (i+3)≠M (i+4))
  have cover : T ⊆ (range (L-4)).filter (test 128 2048 281474976710656 140668231745407) ∪
      (range (L-4)).filter (test 2048 128 17592186044416 8727339726847) := by
    intro i hi
    obtain ⟨_,room,h₀,h₁,h₂,h₃⟩ := mem_filter.mp hi
    let v (j : ℕ) := g (i+j)
    let m (j : ℕ) := M (i+j)
    have step (j : ℕ) (hj : j < 5) : 1+v j=m j*v (j+1) := by
      simpa only [v,m,Nat.add_assoc] using (chain (i+j) (by omega)).2.1
    have low (j : ℕ) (hj : j < 5) : m j=128 ∨ m j=2048 := (chain _ (by omega : i+j < L)).2.2
    have odd (j : ℕ) (hj : j≤5) : Odd (v j) := by
      have p := primes _ (member (i+j) (by omega))
      have evenBase : 2∣b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a≠0)) c
      exact p.1.odd_of_ne_two (fun eq => p.2 (by rw [eq]; exact evenBase))
    have clear (j : ℕ) (hj : j < 5) : ¬23∣v j := by
      have pr := (primes _ (member (i+j) (by omega))).1
      have res := (chain (i+j) (by omega)).1
      intro hit
      rcases (Nat.dvd_prime pr).mp hit with bad|bad <;> omega
    have l₀ := low 0 (by decide)
    have l₁ := low 1 (by decide)
    have l₂ := low 2 (by decide)
    have l₃ := low 3 (by decide)
    have l₄ := low 4 (by decide)
    change m 0≠m 1 at h₀
    change m 1=m 2 at h₁
    change m 2≠m 3 at h₂
    change m 3≠m 4 at h₃
    have modes : (m 0=128 ∧ m 1=2048 ∧ m 2=2048 ∧ m 3=128 ∧ m 4=2048) ∨
        (m 0=2048 ∧ m 1=128 ∧ m 2=128 ∧ m 3=2048 ∧ m 4=128) := by omega
    have wheel (a b : ℕ) (word : ∀ j < 5,m j=W a b j) : ∀ j < 5,¬23∣g i+∑ k∈range j,∏ h∈range k,W a b h := by
      apply sieve v (W a b)
      · intro j hj; rw [←word j hj]; exact step j hj
      · intro j hj; rw [←word j hj]; exact low j hj
      · exact clear
    rcases modes with pattern|pattern
    · apply mem_union_left
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),(short_first v m step low odd).mpr pattern,?_⟩
      apply wheel
      obtain ⟨v₀,v₁,v₂,v₃,v₄⟩ := pattern
      intro j hj
      interval_cases j <;> simp_all only [W,reduceCtorEq,or_false,or_true,if_true,if_false] <;> decide
    · apply mem_union_right
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),(long_first v m step low odd).mpr pattern,?_⟩
      apply wheel
      obtain ⟨v₀,v₁,v₂,v₃,v₄⟩ := pattern
      intro j hj
      interval_cases j <;> simp_all only [W,reduceCtorEq,or_false,or_true,if_true,if_false] <;> decide
  have left := one a S ha hs inside primes balance L g M member chain big maximal entrance
  have right := two a S ha hs inside primes balance L g M member chain big maximal entrance
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add left right))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
