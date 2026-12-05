import OMAStatements.S_oeis_a400690
import Mathlib

namespace A400690Window
open OMA.S_oeis_a400690

theorem mono : StrictMono primeAt := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem residue {p : ℕ} (hp : p.Prime) (h : 7 < p) :
    p % 210 = 1 ∨ (11 ≤ p % 210 ∧ p % 210 ≤ 199) ∨ p % 210 = 209 := by
  have cop : Nat.Coprime p 210 := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    rw [show 210 = 2*3*5*7 by decide] at hd
    simp only [hp.dvd_mul] at hd
    rcases hd with ((a | a) | a) | a <;> have := Nat.le_of_dvd (by decide) a <;> omega)
  have hc : (p % 210).Coprime 210 := by
    unfold Nat.Coprime at *
    rw [← Nat.gcd_rec 210 p, Nat.gcd_comm 210 p]; exact cop
  have table : ∀ r : Fin 210, r.val.Coprime 210 →
      r.val = 1 ∨ (11 ≤ r.val ∧ r.val ≤ 199) ∨ r.val = 209 := by decide +kernel
  exact table ⟨p % 210,Nat.mod_lt _ (by decide)⟩ hc

private theorem later_large {i j : ℕ} (h : IsLaterCluster i j) : 11 ≤ primeAt i := by
  rcases h with ⟨hi,_,hgap,_,_⟩
  by_cases h4 : 4 ≤ i
  · exact le_trans (show 11 ≤ primeAt 4 from Nat.nth_prime_four_eq_eleven.ge) (mono.monotone h4)
  interval_cases i <;> simp [gap,primeAt,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five,Nat.nth_prime_three_eq_seven] at *

private theorem stay {i j m : ℕ} (hij : i ≤ j) (large : 7 < primeAt i)
    (steps : ∀ k ∈ Finset.Ico i j, gap k ≤ 8) :
    (210*m+11 ≤ primeAt i ∧ primeAt i ≤ 210*m+199 → primeAt j ≤ 210*m+199) ∧
    (210*m ≤ primeAt i+1 ∧ primeAt i ≤ 210*m+1 → primeAt j ≤ 210*m+1) := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨fun h => h.2, fun h => h.2⟩
  | succ j hij ih =>
    have ih' := ih (fun k hk => steps k (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hk).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hk).2⟩))
    have step := steps j (Finset.mem_Ico.mpr ⟨hij,Nat.lt_succ_self _⟩)
    change primeAt (j+1)-primeAt j ≤ 8 at step
    have hlate := mono.monotone (Nat.le_succ_of_le hij)
    have R := residue (Nat.prime_nth_prime (j+1)) (lt_of_lt_of_le large hlate)
    change primeAt (j+1) % 210 = 1 ∨ (11 ≤ primeAt (j+1) % 210 ∧ primeAt (j+1) % 210 ≤ 199) ∨ primeAt (j+1) % 210 = 209 at R
    change primeAt i ≤ primeAt (j+1) at hlate
    constructor
    · intro hi
      have prev := ih'.1 hi
      rcases R with rr | ⟨rr,ss⟩ | rr <;> omega
    · intro hi
      have prev := ih'.2 hi
      rcases R with rr | ⟨rr,ss⟩ | rr <;> omega

theorem window {i j : ℕ} (h : IsLaterCluster i j) :
    ∃ m, (210*m+11 ≤ primeAt i ∧ primeAt j ≤ 210*m+199) ∨
      (210*m ≤ primeAt i+1 ∧ primeAt j ≤ 210*m+1) := by
  have large := later_large h
  have R := residue (Nat.prime_nth_prime i) (show 7 < primeAt i by omega)
  change primeAt i % 210 = 1 ∨ (11 ≤ primeAt i % 210 ∧ primeAt i % 210 ≤ 199) ∨ primeAt i % 210 = 209 at R
  rcases R with h1 | ⟨lo,hi⟩ | h209
  · refine ⟨primeAt i / 210, Or.inr ⟨by omega,?_⟩⟩
    apply (stay h.2.1 (by omega) h.2.2.2.1).2
    constructor <;> omega
  · refine ⟨primeAt i / 210, Or.inl ⟨by omega,?_⟩⟩
    apply (stay h.2.1 (by omega) h.2.2.2.1).1
    constructor <;> omega
  · refine ⟨primeAt i / 210 + 1, Or.inr ⟨by omega,?_⟩⟩
    apply (stay h.2.1 (by omega) h.2.2.2.1).2
    constructor <;> omega

theorem span_le {i j : ℕ} (h : IsLaterCluster i j) : primeAt j - primeAt i ≤ 188 := by
  obtain ⟨m,hm⟩ := window h
  rcases hm with h | h <;> omega

end A400690Window

namespace OMA.R_oeis_a400690_R1
open OMA.S_oeis_a400690 A400690Window

private theorem next_le {k p : ℕ} (hp : p.Prime) (hlt : primeAt k < p) :
    primeAt (k+1) ≤ p := by
  have hq : primeAt (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  rw [← hq] at hlt ⊢
  exact mono.monotone (mono.lt_iff_lt.mp hlt)

theorem from_window : (
  ∃ m : ℕ, ∃ a b : Fin 210,
  11 ≤ a.val ∧ b.val ≤ 199 ∧ 111 < b.val - a.val ∧
  (210*m+a.val).Prime ∧ (210*m+b.val).Prime ∧
  (∀ d : Fin 8, ¬ (210*m+a.val-(d.val+1)).Prime) ∧
  (∀ d : Fin 8, ¬ (210*m+b.val+(d.val+1)).Prime) ∧
  ∀ t : Fin 210, a.val ≤ t.val → t.val+8 ≤ b.val →
    ∃ d : Fin 8, (210*m+t.val+(d.val+1)).Prime
  ) → type_of% @OMA.S_oeis_a400690.main := by
  rintro ⟨m,a,b,ha,hb,width,pa,pb,before,after,inside⟩
  let i := Nat.count Nat.Prime (210*m+a.val)
  let j := Nat.count Nat.Prime (210*m+b.val)
  have ei : primeAt i = 210*m+a.val := Nat.nth_count pa
  have ej : primeAt j = 210*m+b.val := Nat.nth_count pb
  have ij : i ≤ j := mono.le_iff_le.mp (by omega)
  have ip : 0 < i := by
    by_contra! hz
    have iz : i = 0 := by omega
    rw [iz,show primeAt 0 = 2 from Nat.nth_prime_zero_eq_two] at ei
    omega
  refine ⟨i,j,⟨ip,ij,?_,?_,?_⟩,by omega⟩
  · change 8 < primeAt (i-1+1) - primeAt (i-1)
    rw [show i-1+1=i by omega, ei]
    have smaller := mono (show i - 1 < i by omega)
    by_contra! small
    let d : Fin 8 := ⟨210*m+a.val-primeAt (i-1)-1,by omega⟩
    have id : 210*m+a.val-(d.val+1)=primeAt (i-1) := by dsimp [d]; omega
    exact before d (id ▸ Nat.prime_nth_prime (i-1))
  · intro k hk
    obtain ⟨lik,ltj⟩ := Finset.mem_Ico.mp hk
    have low := mono.monotone lik
    have high := mono ltj
    have ns := mono.monotone (show k+1 ≤ j from ltj)
    change primeAt (k+1) - primeAt k ≤ 8
    by_cases far : primeAt k+8 ≤ 210*m+b.val
    · let t : Fin 210 := ⟨primeAt k-210*m,by omega⟩
      have loc : 210*m+t.val=primeAt k := by dsimp [t]; omega
      obtain ⟨d,pd⟩ := inside t (by omega) (by omega)
      rw [loc] at pd
      have near := next_le pd (show primeAt k < primeAt k+(d.val+1) by omega)
      omega
    · omega
  · change 8 < primeAt (j+1) - primeAt j
    have bigger : primeAt j < primeAt (j+1) := mono (Nat.lt_succ_self j)
    by_contra! small
    let d : Fin 8 := ⟨primeAt (j+1)-primeAt j-1,by omega⟩
    have id : 210*m+b.val+(d.val+1)=primeAt (j+1) := by dsimp [d]; omega
    exact after d (id ▸ Nat.prime_nth_prime (j+1))

end OMA.R_oeis_a400690_R1

namespace A400690Window
open OMA.S_oeis_a400690 OMA.R_oeis_a400690_R1

private theorem prime_index {p : ℕ} (hp : p.Prime) :
    primeAt (Nat.count Nat.Prime p) = p := Nat.nth_count hp

/-- Each run of small gaps places a prime in each successive interval of eight. -/
private theorem covers {i j t : ℕ} (h : IsLaterCluster i j)
    (low : primeAt i ≤ t) (high : t < primeAt j) :
    ∃ p, p.Prime ∧ t < p ∧ p ≤ t+8 := by
  have existsIndex : ∃ k : ℕ, t < primeAt k := ⟨j,high⟩
  let k := Nat.find existsIndex
  have above : t < primeAt k := Nat.find_spec existsIndex
  have ik : i < k := mono.lt_iff_lt.mp (lt_of_le_of_lt low above)
  have kj : k ≤ j := Nat.find_min' existsIndex high
  have prev : primeAt (k-1) ≤ t := le_of_not_gt
    (Nat.find_min existsIndex (show k-1 < k by omega))
  have step := h.2.2.2.1 (k-1) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  change primeAt (k-1+1)-primeAt (k-1) ≤ 8 at step
  rw [show k-1+1=k by omega] at step
  exact ⟨primeAt k,Nat.prime_nth_prime k,above,by omega⟩

/-- Conversely every genuine solution is captured by the finite window tests. -/
theorem to_window (sol : type_of% @OMA.S_oeis_a400690.main) : (
  ∃ m : ℕ, ∃ a b : Fin 210,
  11 ≤ a.val ∧ b.val ≤ 199 ∧ 111 < b.val - a.val ∧
  (210*m+a.val).Prime ∧ (210*m+b.val).Prime ∧
  (∀ d : Fin 8, ¬ (210*m+a.val-(d.val+1)).Prime) ∧
  (∀ d : Fin 8, ¬ (210*m+b.val+(d.val+1)).Prime) ∧
  ∀ t : Fin 210, a.val ≤ t.val → t.val+8 ≤ b.val →
    ∃ d : Fin 8, (210*m+t.val+(d.val+1)).Prime
  ) := by
  obtain ⟨i,j,cl,width⟩ := sol
  obtain ⟨m,hm⟩ := window cl
  rcases hm with ⟨low,high⟩ | small
  · have ij := mono.monotone cl.2.1
    let a : Fin 210 := ⟨primeAt i-210*m,by omega⟩
    let b : Fin 210 := ⟨primeAt j-210*m,by omega⟩
    have ei : 210*m+a.val=primeAt i := by dsimp [a]; omega
    have ej : 210*m+b.val=primeAt j := by dsimp [b]; omega
    refine ⟨m,a,b,by omega,by omega,by omega,ei ▸ Nat.prime_nth_prime i,
      ej ▸ Nat.prime_nth_prime j,?_,?_,?_⟩
    · intro d hd
      let x := 210*m+a.val-(d.val+1)
      have eq := prime_index hd
      have small : x < primeAt i := by dsimp [x]; omega
      have ltIndex : Nat.count Nat.Prime x < i := mono.lt_iff_lt.mp (eq.trans_lt small)
      have prior := mono.monotone (show Nat.count Nat.Prime x ≤ i-1 by omega)
      change primeAt (Nat.count Nat.Prime x) ≤ primeAt (i-1) at prior
      change primeAt (Nat.count Nat.Prime x) = x at eq
      have g := cl.2.2.1
      change 8 < primeAt (i-1+1)-primeAt (i-1) at g
      rw [show i-1+1=i by have := cl.1; omega] at g
      have xp : x ≤ primeAt (i-1) := eq ▸ prior
      change 210*m+a.val-(d.val+1) ≤ primeAt (i-1) at xp
      omega
    · intro d hd
      have above : primeAt j < 210*m+b.val+(d.val+1) := by omega
      have next := OMA.R_oeis_a400690_R1.next_le hd above
      have g := cl.2.2.2.2
      change 8 < primeAt (j+1)-primeAt j at g
      omega
    · intro t hl hr
      obtain ⟨p,pp,lo,hi⟩ := covers cl (t := 210*m+t.val) (by omega) (by omega)
      let d : Fin 8 := ⟨p-(210*m+t.val)-1,by omega⟩
      have eq : 210*m+t.val+(d.val+1)=p := by dsimp [d]; omega
      exact ⟨d,eq ▸ pp⟩
  · omega

end A400690Window

namespace OMA.R_oeis_a400690_R1
open OMA.S_oeis_a400690 A400690Window

/-- Search one block. Only residues from 11 to 199 need to be tested. -/
def H1 : Prop := ∃ m : ℕ, ∃ a b : Fin 210,
  11 ≤ a.val ∧ b.val ≤ 199 ∧ 111 < b.val - a.val ∧
  (210*m+a.val).Prime ∧ (210*m+b.val).Prime ∧
  (∀ d : Fin 8, 11 ≤ a.val-(d.val+1) → ¬ (210*m+a.val-(d.val+1)).Prime) ∧
  (∀ d : Fin 8, b.val+(d.val+1) ≤ 199 → ¬ (210*m+b.val+(d.val+1)).Prime) ∧
  ∀ t : Fin 210, a.val ≤ t.val → t.val+8 ≤ b.val →
    ∃ d : Fin 8, (210*m+t.val+(d.val+1)).Prime

/-- The two eight-position boundary strips between consecutive blocks contain
no primes above seven. -/
def H2 : Prop := ∀ m r : ℕ, ((3 ≤ r ∧ r ≤ 10) ∨ (200 ≤ r ∧ r ≤ 207)) →
  7 < 210*m+r → ¬ (210*m+r).Prime

theorem boundary_strips : H2 := by
  intro m r hr h hp
  have rr := residue hp h
  have eq : (210*m+r)%210=r := by rcases hr with h|h <;> omega
  rw [eq] at rr
  rcases hr with h|h <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400690.main := by
  rintro ⟨m,a,b,ha,hb,w,pa,pb,prev,next,inside⟩ walls
  apply from_window
  refine ⟨m,a,b,ha,hb,w,pa,pb,?_,?_,inside⟩
  · intro d hd
    by_cases h : 11 ≤ a.val-(d.val+1)
    · exact prev d h hd
    · by_cases large : 7 < 210*m+a.val-(d.val+1)
      · have e : 210*m+a.val-(d.val+1)=210*m+(a.val-(d.val+1)) := by omega
        rw [e] at hd large
        exact walls m _ (Or.inl ⟨by omega,by omega⟩) large hd
      · -- A block at zero cannot contain a cluster spanning more than 111:
        -- its middle would cross the composite gap immediately after 113.
        have mz : m=0 := by omega
        subst m
        have aSmall : a.val ≤ 18 := by omega
        have bLarge : 121 ≤ b.val := by omega
        obtain ⟨e,pe⟩ := inside ⟨113,by decide⟩ (by simpa using (show a.val ≤ 113 by omega)) (by simpa using bLarge)
        change (113+(e.val+1)).Prime at pe
        have gap113 : ∀ d : Fin 8, ¬ (113+(d.val+1)).Prime := by decide +kernel
        exact gap113 e pe
  · intro d hd
    by_cases h : b.val+(d.val+1) ≤ 199
    · exact next d h hd
    · have e : 210*m+b.val+(d.val+1)=210*m+(b.val+(d.val+1)) := by omega
      rw [e] at hd
      exact walls m _ (Or.inr ⟨by omega,by omega⟩) (by omega) hd

end OMA.R_oeis_a400690_R1
