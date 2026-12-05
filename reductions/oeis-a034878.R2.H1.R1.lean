import OMAReductions.R_oeis_a034878_R2
import Mathlib

/-! A certificate for factorial products of the form k(k-1).
Each branch either removes the current maximal factorial or uses it once. -/
namespace OMA.R_oeis_a034878_R2_H1_R1

open OMA.S_oeis_a034878

private def weight : ℕ → ℕ
  | 2 => 2
  | 3 => 6
  | 4 => 120
  | 5 => 5040
  | 6 => 39916800
  | 7 => 6227020800
  | 8 => 87178291200
  | 9 => 1307674368000
  | 10 => 355687428096000
  | 11 => 6402373705728000
  | 12 => 121645100408832000
  | 13 => 2432902008176640000
  | 14 => 51090942171709440000
  | 15 => 1124000727777607680000
  | 16 => 25852016738884976640000
  | _ => 1

private def code : ℕ → List ℕ
  | 2 => [2]
  | 3 => [3]
  | 4 => [2, 2, 3]
  | 5 => [4]
  | 6 => [3, 4]
  | 7 => [5]
  | 8 => [2, 2, 2, 5]
  | 9 => [2, 3, 3, 5]
  | 10 => [3, 4, 5]
  | 11 => [6]
  | 12 => [2, 3, 6]
  | 13 => [7]
  | 14 => [8]
  | 15 => [9]
  | 16 => [2, 2, 2, 2, 9]
  | 17 => [10]
  | 18 => [11]
  | 19 => [12]
  | 20 => [13]
  | 21 => [14]
  | 22 => [15]
  | 23 => [16]
  | 24 => [2, 2, 3, 16]
  | _ => []


private theorem code_ok {m : ℕ} (hm : m ≤ 24) :
    ((code m).map weight).prod = m.factorial ∧ ∀ j ∈ code m, j ≤ 16 := by
  interval_cases m <;> decide

private theorem normalize (l : List ℕ) (hm : ∀ m ∈ l, m ≤ 24) :
    ∃ z : List ℕ, (∀ j ∈ z, j ≤ 16) ∧ (z.map weight).prod = (l.map Nat.factorial).prod := by
  induction l with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons m l ih =>
    obtain ⟨z,hz,eq⟩ := ih (fun a ha => hm a (by simp [ha]))
    obtain ⟨c1,c2⟩ := code_ok (hm m (by simp))
    refine ⟨code m ++ z, ?_, ?_⟩
    · intro i hi
      rcases List.mem_append.mp hi with h | h
      · exact c2 i h
      · exact hz i h
    · simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons,c1,eq]

private def leaf (v : ℕ) : Bool :=
  decide (v ≤ 90 ∨ v = 240 ∨ (4*v+1).sqrt ^ 2 ≠ 4*v+1)

private def walk (bound : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | t+1, m, v =>
      if bound < v then true
      else if m < 2 then leaf v
      else walk bound t (m-1) v && walk bound t m (v*weight m)

private theorem walk_sound {B t m v k : ℕ} (pass : walk B t m v = true)
    (l : List ℕ) (cap : ∀ a ∈ l, a ≤ m)
    (eqn : v * (l.map weight).prod = k*(k-1)) (small : k*(k-1) ≤ B)
    (hk : 11 ≤ k) : k = 16 := by
  induction t generalizing m v l with
  | zero => simp [walk] at pass
  | succ t ih =>
    have pos : 0 < (l.map weight).prod := List.prod_pos (by
      intro x hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      unfold weight
      split <;> decide)
    have hv : v ≤ B := by nlinarith
    simp only [walk, if_neg (Nat.not_lt.mpr hv)] at pass
    by_cases hm : m < 2
    · rw [if_pos hm] at pass
      have allone : ∀ a ∈ l, weight a = 1 := by
        intro a ha
        have ha' := cap a ha
        have : a ≤ 1 := by omega
        interval_cases a <;> decide
      have ones : (l.map weight).prod = 1 := List.prod_eq_one (by
        intro x hx
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        exact allone a ha)
      rw [ones, mul_one] at eqn
      subst v
      have pred : k-1+1=k := by omega
      have disc : 4*(k*(k-1))+1 = (2*(k-1)+1)^2 := by nlinarith
      simp only [leaf,decide_eq_true_eq,disc,Nat.sqrt_eq',ne_eq,not_true_eq_false,or_false] at pass
      rcases pass with low | special
      · nlinarith
      · by_contra! h; rcases lt_or_gt_of_ne h with h | h <;> nlinarith
    · simp only [if_neg hm, Bool.and_eq_true] at pass
      by_cases contains : m ∈ l
      · have perm := (List.perm_cons_erase contains).map weight
        have eqprod := perm.prod_eq
        simp only [List.map_cons,List.prod_cons] at eqprod
        apply ih pass.2 (l.erase m) (fun a ha => cap a (List.mem_of_mem_erase ha)) _ 
        rw [mul_assoc, ← eqprod]
        exact eqn
      · apply ih pass.1 l _ eqn
        intro a ha
        have ha' := cap a ha
        have : a ≠ m := fun h => contains (h ▸ ha)
        omega


private theorem fork {B t m v : ℕ} (hm : 2 ≤ m) (hv : v ≤ B)
    (a : walk B t (m-1) v = true) (b : walk B t m (v*weight m) = true) :
    walk B (t+1) m v = true := by simp [walk, Nat.not_lt.mpr hm, Nat.not_lt.mpr hv, a, b]



set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g0 : walk 1000000000000000000000000 107 3 1 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g1 : walk 1000000000000000000000000 107 4 120 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g2 : walk 1000000000000000000000000 108 4 1 = true := fork (by decide) (by decide) g0 g1

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g3 : walk 1000000000000000000000000 107 4 5040 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g4 : walk 1000000000000000000000000 107 5 25401600 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g5 : walk 1000000000000000000000000 108 5 5040 = true := fork (by decide) (by decide) g3 g4

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g6 : walk 1000000000000000000000000 109 5 1 = true := fork (by decide) (by decide) g2 g5

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g7 : walk 1000000000000000000000000 109 6 39916800 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g8 : walk 1000000000000000000000000 110 6 1 = true := fork (by decide) (by decide) g6 g7

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g9 : walk 1000000000000000000000000 110 7 6227020800 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g10 : walk 1000000000000000000000000 111 7 1 = true := fork (by decide) (by decide) g8 g9

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g11 : walk 1000000000000000000000000 111 8 87178291200 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g12 : walk 1000000000000000000000000 112 8 1 = true := fork (by decide) (by decide) g10 g11

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g13 : walk 1000000000000000000000000 112 9 1307674368000 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g14 : walk 1000000000000000000000000 113 9 1 = true := fork (by decide) (by decide) g12 g13

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g15 : walk 1000000000000000000000000 113 10 355687428096000 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g16 : walk 1000000000000000000000000 114 10 1 = true := fork (by decide) (by decide) g14 g15

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g17 : walk 1000000000000000000000000 114 11 6402373705728000 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g18 : walk 1000000000000000000000000 115 11 1 = true := fork (by decide) (by decide) g16 g17

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g19 : walk 1000000000000000000000000 115 12 121645100408832000 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g20 : walk 1000000000000000000000000 116 12 1 = true := fork (by decide) (by decide) g18 g19

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g21 : walk 1000000000000000000000000 116 13 2432902008176640000 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g22 : walk 1000000000000000000000000 117 13 1 = true := fork (by decide) (by decide) g20 g21

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g23 : walk 1000000000000000000000000 117 14 51090942171709440000 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g24 : walk 1000000000000000000000000 118 14 1 = true := fork (by decide) (by decide) g22 g23

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g25 : walk 1000000000000000000000000 118 15 1124000727777607680000 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g26 : walk 1000000000000000000000000 119 15 1 = true := fork (by decide) (by decide) g24 g25

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g27 : walk 1000000000000000000000000 119 16 25852016738884976640000 = true := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 0 in
private theorem g28 : walk 1000000000000000000000000 120 16 1 = true := fork (by decide) (by decide) g26 g27


theorem bounded_pair {k : ℕ} (hk : 11 ≤ k) (hmax : k ≤ 10^12)
    (mem : IsJordanPolya (k*(k-1))) : k = 16 := by
  obtain ⟨l,hl⟩ := mem
  have size : k*(k-1) ≤ 1000000000000000000000000 := by
    exact Nat.mul_le_mul hmax ((Nat.sub_le k 1).trans hmax)
  have cap : ∀ m ∈ l, m ≤ 24 := by
    intro m hm
    by_contra! big
    have d : m.factorial ∣ (l.map Nat.factorial).prod :=
      List.dvd_prod (List.mem_map.mpr ⟨m,hm,rfl⟩)
    have lower := Nat.factorial_le (show 25 ≤ m by omega)
    rw [hl] at d
    have upper := Nat.le_of_dvd (by
      have : 0 < k-1 := by omega
      positivity) d
    have fixed : 1000000000000000000000000 < (25:ℕ).factorial := by decide
    omega
  obtain ⟨z,hz,eqz⟩ := normalize l cap
  exact walk_sound g28 z hz (by simp [eqz,hl]) size hk




private theorem factor_smooth (l : List ℕ) (cap : ∀ i ∈ l, i < 5) :
    ∃ a b : ℕ, (l.map Nat.factorial).prod = 2^a * 3^b := by
  induction l with
  | nil => exact ⟨0,0,by simp⟩
  | cons m l ih =>
    obtain ⟨a,b,eq⟩ := ih (fun i hi => cap i (by simp [hi]))
    have hm := cap m (by simp)
    simp only [List.map_cons, List.prod_cons, eq]
    interval_cases m
    · exact ⟨a,b,by simp⟩
    · exact ⟨a,b,by simp⟩
    · exact ⟨a+1,b,by norm_num [Nat.factorial,pow_succ]; ring⟩
    · exact ⟨a+1,b+1,by norm_num [Nat.factorial,pow_succ]; ring⟩
    · exact ⟨a+3,b+1,by norm_num [Nat.factorial,pow_succ]; ring⟩

private theorem pow_three_mod (b : ℕ) : 3^b % 8 = 1 ∨ 3^b % 8 = 3 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

private theorem two_only {z i : ℕ} (hmod : z % 4 = 2) (hd : z ∣ 2^i) : z = 2 := by
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  by_contra ne
  cases j with
  | zero => simp at hmod
  | succ j =>
    cases j with
    | zero => simp at ne
    | succ j =>
      have dv : 4 ∣ 2^(j+2) := ⟨2^j,by ring⟩
      omega

private theorem exclude_smooth (E O a b : ℕ) (large : 10 ≤ O) (eight : 8 ∣ E)
    (oddO : Odd O) (neighbors : O+1 = E ∨ E+1 = O)
    (eq : E*O = 2^a * 3^b) : False := by
  have dO : O ∣ 3^b := (oddO.coprime_two_right.pow_right a).dvd_of_dvd_mul_left
    (eq ▸ (dvd_mul_left O E))
  obtain ⟨j,_,ho⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dO
  have hj : j ≠ 0 := by rintro rfl; simp at ho; omega
  have dv3 : 3 ∣ O := by rw [ho]; exact dvd_pow_self 3 hj
  have ne3 : ¬ 3 ∣ E := by rcases neighbors with h | h <;> omega
  have dE : E ∣ 2^a := ((Nat.prime_three.coprime_iff_not_dvd.mpr ne3).symm.pow_right b).dvd_of_dvd_mul_right
    (eq ▸ (dvd_mul_right E O))
  have mod8 := pow_three_mod j
  have up : E + 1 = O := by rcases neighbors with h | h <;> omega
  have je : Even j := by
    rcases Nat.even_or_odd j with h | ⟨t,ht⟩
    · exact h
    exfalso
    have e : j = 2*t+1 := by omega
    rw [e, pow_succ, pow_mul] at ho
    have sqmod : (3^2)^t % 8 = 1 := by
      have h : (3^2 : ℕ) ≡ 1 [MOD 8] := by decide
      simpa [Nat.ModEq] using h.pow t
    omega
  obtain ⟨t,ht⟩ := je
  let y := 3^t
  have hy : O = y^2 := by rw [ho,ht,pow_add]; simp [y,pow_two]
  have one : 1 ≤ y := Nat.one_le_pow _ _ (by decide)
  have fac : (y-1)*(y+1) = E := by
    have hh : y-1+1=y := by omega
    nlinarith [congrArg (fun x : ℕ => x*(y+1)) hh]
  have dy1 : y-1 ∣ 2^a := (Dvd.intro (y+1) fac).trans dE
  have dy2 : y+1 ∣ 2^a := (dvd_mul_left (y+1) (y-1)).trans (fac.symm ▸ dE)
  have oddy : Odd y := (by decide : Odd (3:ℕ)).pow
  have mods : (y-1)%4=2 ∨ (y+1)%4=2 := by rcases oddy with ⟨v,hv⟩; omega
  rcases mods with l | r
  · have h := two_only l dy1; nlinarith
  · have h := two_only r dy2; nlinarith


theorem five_factorial {k : ℕ} (hk : 11 ≤ k) (eight : 8 ∣ k*(k-1))
    (member : IsJordanPolya (k*(k-1))) : 120 ∣ k*(k-1) := by
  obtain ⟨l,hl⟩ := member
  by_contra fail
  have small (m : ℕ) (hm : m ∈ l) : m < 5 := by
    by_contra! big
    apply fail
    rw [← hl]
    exact (Nat.factorial_dvd_factorial big : (5:ℕ).factorial ∣ m.factorial).trans
      (List.dvd_prod (List.mem_map.mpr ⟨m,hm,rfl⟩))
  obtain ⟨a,b,eq⟩ := factor_smooth l small
  rw [hl] at eq
  by_cases even : Even k
  · have odd : Odd (k-1) := by rcases even with ⟨t,ht⟩; exact ⟨t-1,by omega⟩
    have d : 8 ∣ k := (odd.coprime_two_left.pow_left 3).dvd_of_dvd_mul_right eight
    exact exclude_smooth k (k-1) a b (by omega) d odd (Or.inl (by omega)) eq
  · have odd : Odd k := Nat.not_even_iff_odd.mp even
    have d : 8 ∣ k-1 := (odd.coprime_two_left.pow_left 3).dvd_of_dvd_mul_left eight
    exact exclude_smooth (k-1) k a b (by omega) d odd (Or.inr (by omega))
      ((Nat.mul_comm _ _).trans eq)

theorem factorial_of_prime {x p : ℕ} (hp : p.Prime) (member : IsJordanPolya x)
    (hd : p ∣ x) : p.factorial ∣ x := by
  obtain ⟨l, rfl⟩ := member
  induction l with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons m l ih =>
    simp only [List.map_cons,List.prod_cons] at hd ⊢
    rcases hp.dvd_mul.mp hd with left | right
    · exact dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial (hp.dvd_factorial.mp left)) _
    · exact dvd_mul_of_dvd_right (ih right) _

theorem prime_power_obstruction {k p q : ℕ} (hk : 11 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (mem : IsJordanPolya (k*(k-1))) (hd : p ∣ k*(k-1)) :
    q^(p/q) ∣ k ∨ q^(p/q) ∣ k-1 := by
  have fact := factorial_of_prime hp mem hd
  have divides : q^(p/q) ∣ p.factorial := by
    apply (Nat.Prime.pow_dvd_factorial_iff hq (show Nat.log q p < Nat.log q p + 2 by omega)).mpr
    have term := Finset.single_le_sum (f := fun i : ℕ => p / q^i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Ico.mpr (show 1 ≤ 1 ∧ 1 < Nat.log q p + 2 by omega))
    simpa using term
  have prod := divides.trans fact
  by_cases dk : q ∣ k
  · left
    have no : ¬ q ∣ k-1 := by
      intro d
      have eqn : k = k-1+1 := by omega
      have one : q ∣ 1 := (Nat.dvd_add_right d).mp (eqn ▸ dk)
      exact hq.not_dvd_one one
    exact ((hq.coprime_iff_not_dvd.mpr no).pow_left _).dvd_of_dvd_mul_right prod
  · right
    exact ((hq.coprime_iff_not_dvd.mpr dk).pow_left _).dvd_of_dvd_mul_left prod


private theorem small_generators (a b c : ℕ) : IsJordanPolya (2^a * 6^b * 120^c) := by
  refine ⟨(List.replicate a 2 ++ List.replicate b 3) ++ List.replicate c 5, ?_⟩
  simp [List.map_replicate,Nat.factorial, List.prod_replicate,mul_assoc]

/-- A putative odd endpoint must avoid the finite range and satisfy the factorial
divisibility and prime-power allocation rules for all its prime divisors. -/
def H1 : Prop :=
  ∀ k : ℕ, 10^12 < k → Odd k → ¬ k.Prime → ¬ (k-1).Prime →
    120 ∣ k*(k-1) →
    (∀ p : ℕ, p.Prime → p ∣ k*(k-1) → p.factorial ∣ k*(k-1)) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ∣ k*(k-1) → q^(p/q) ∣ k ∨ q^(p/q) ∣ k-1) →
    ¬ IsJordanPolya (k*(k-1))

/-- The even case remains only outside the explicit monoid generated by 2!, 3!, 5!. -/
def H2 : Prop :=
  ∀ k : ℕ, 10^12 < k → Even k → ¬ k.Prime → ¬ (k-1).Prime →
    120 ∣ k*(k-1) →
    (∀ p : ℕ, p.Prime → p ∣ k*(k-1) → p.factorial ∣ k*(k-1)) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ∣ k*(k-1) → q^(p/q) ∣ k ∨ q^(p/q) ∣ k-1) →
    (¬ ∃ a b c : ℕ, k = 2^a * 6^b * 120^c) →
    IsJordanPolya (k*(k-1)) → IsJordanPolya k

theorem main : H1 → H2 → OMA.R_oeis_a034878_R2.H1 := by
  intro oddCase evenCase k hk np np' eight jp
  by_cases small : k ≤ 10^12
  · have eq := bounded_pair hk small jp
    subst k
    exact ⟨[2,2,2,2],by decide⟩
  have large := lt_of_not_ge small
  have five := five_factorial hk eight jp
  have factorials (p : ℕ) (hp : p.Prime) (d : p ∣ k*(k-1)) :=
    factorial_of_prime hp jp d
  have powers (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (d : p ∣ k*(k-1)) :=
    prime_power_obstruction hk hp hq jp d
  rcases Nat.even_or_odd k with even | odd
  · by_cases easy : ∃ a b c : ℕ, k = 2^a * 6^b * 120^c
    · obtain ⟨a,b,c,rfl⟩ := easy
      exact small_generators a b c
    · exact evenCase k large even np np' five factorials powers easy jp
  · exact (oddCase k large odd np np' five factorials powers jp).elim

end OMA.R_oeis_a034878_R2_H1_R1
