import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-! Expand each ordinary prime p once into the prime factors of p+1, retaining its
label. Stop at 2 and 257. Multiplicities record both repeated prime factors and
collisions between branches. The two initial integers can be expanded independently. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R2


private theorem smaller_factor {p q : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hq : q ∈ (p+1).primeFactorsList) : q < p := by
  obtain ⟨prime, dv, _⟩ := Nat.mem_primeFactorsList'.mp hq
  have le := Nat.le_of_dvd (by omega : 0 < p+1) dv
  have neq : q ≠ p := by
    intro he
    subst q
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp dv)
  rcases prime.eq_two_or_odd with two | odd
  · have := hp.two_le; omega
  · have := hp.eq_two_or_odd.resolve_left h2
    omega

private theorem nodes_laws :
  let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  (nodes 2 = {2}) ∧ (nodes 257 = {257}) ∧
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → nodes p = {p} + forest (p+1) := by
  intro nodes forest
  refine ⟨?_, ?_, ?_⟩
  · unfold nodes
    rw [Nat.strongRecOn_eq]; simp
  · unfold nodes
    rw [Nat.strongRecOn_eq]; simp
  intro p hp h2 hz
  unfold nodes
  rw [Nat.strongRecOn_eq]
  simp only [h2, hz, or_self, if_false]
  change {p} + ((p+1).primeFactorsList.map (fun q => if _ : q < p then nodes q else 0)).sum = _
  congr 2
  apply List.map_congr_left
  intro q hq
  simp [smaller_factor hp h2 hq]


private theorem forest_mul (nodes : ℕ → Multiset ℕ) {x y : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ((x*y).primeFactorsList.map nodes).sum =
      (x.primeFactorsList.map nodes).sum + (y.primeFactorsList.map nodes).sum := by
  simpa using ((Nat.perm_primeFactorsList_mul hx hy).map nodes).sum_eq

private theorem forest_pow (nodes : ℕ → Multiset ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p^k).primeFactorsList.map nodes).sum = k • nodes p := by
  rw [hp.primeFactorsList_pow]; simp

private theorem forest_prod (nodes : ℕ → Multiset ℕ) (P : Finset ℕ)
    (f : ℕ → ℕ) (pos : ∀ p ∈ P, 0 < f p) :
    ((∏ p ∈ P, f p).primeFactorsList.map nodes).sum =
    ∑ p ∈ P, ((f p).primeFactorsList.map nodes).sum := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp, forest_mul nodes
      (pos p (Finset.mem_insert_self ..)).ne'
      (Finset.prod_pos fun q hq => pos q (Finset.mem_insert_of_mem hq)).ne',
      ih fun q hq => pos q (Finset.mem_insert_of_mem hq)]

private theorem forest_balance {a e : ℕ} {P : Finset ℕ}
    (ht : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (bal : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*257^e*(∏ p ∈ P,p)) :
  let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  forest (2^a+1) + forest (1+257^e) =
      (a+1) • ({2}:Multiset ℕ) + e • ({257}:Multiset ℕ) + P.val := by
  intro nodes forest
  obtain ⟨two,z,step⟩ := nodes_laws
  change nodes 2 = {2} at two
  change nodes 257 = {257} at z
  change ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → nodes p = {p} + forest (p+1) at step
  have plus (x y : ℕ) (hx : 0<x) (hy : 0<y) :
      forest (x*y) = forest x + forest y := forest_mul nodes hx.ne' hy.ne'
  have val : (∑ p ∈ P, ({p} : Multiset ℕ)) = P.val := by
    clear ht bal
    induction P using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih => simp [hp,ih,Finset.insert_val_of_notMem hp,Multiset.singleton_add]
  have nodeSum : (∑ p ∈ P, forest p) = P.val + ∑ p ∈ P, forest (p+1) := by
    rw [← val, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨pr,h2,hz⟩ := ht p hp
    simpa [forest,Nat.primeFactorsList_prime pr] using step p pr h2 hz
  have eqn := congrArg forest bal
  rw [plus _ _ (by positivity) (Finset.prod_pos fun p _ => Nat.succ_pos _),
      plus _ _ (by positivity) (by positivity),
      plus _ _ (by positivity) (Finset.prod_pos fun p hp => (ht p hp).1.pos),
      plus _ _ (by positivity) (by positivity)] at eqn
  have L := forest_prod nodes P (fun p => p+1) fun p _ => Nat.succ_pos _
  have R := forest_prod nodes P id fun p hp => (ht p hp).1.pos
  change forest (∏ p ∈ P, (p+1)) = ∑ p ∈ P, forest (p+1) at L
  change forest (∏ p ∈ P,p) = ∑ p ∈ P, forest p at R
  have T : forest (2^(a+1)) = (a+1) • nodes 2 := forest_pow nodes Nat.prime_two _
  have Z : forest (257^e) = e • nodes 257 := forest_pow nodes (by norm_num) _
  rw [L,R,T,Z,two,z,nodeSum,←add_assoc] at eqn
  exact add_right_cancel eqn


/-- Evaluating an ordinary label p as p/(p+1) telescopes the expansion.
This gives a left inverse to the complete multiset of labels. -/
private theorem forest_decode :
  let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  let w := fun p : ℕ => if p=2 ∨ p=257 then (p:ℚ) else p/(p+1:ℚ)
  ∀ x : ℕ, x ≠ 0 → ((forest x).map w).prod = x := by
  intro nodes forest w
  obtain ⟨two,z,rule⟩ := nodes_laws
  change nodes 2 = {2} at two
  change nodes 257 = {257} at z
  change ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → nodes p = {p} + forest (p+1) at rule
  have combine (l : List ℕ) (h : ∀ p ∈ l, ((nodes p).map w).prod = p) :
      (((l.map nodes).sum).map w).prod = (l.prod:ℕ) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons,List.sum_cons,Multiset.map_add,Multiset.prod_add,
        List.prod_cons,Nat.cast_mul]
      rw [h p (by simp),ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
  have decode_prime (p : ℕ) (pr : p.Prime) : ((nodes p).map w).prod = p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases p2 : p=2
      · subst p; rw [two]; norm_num [w]
      by_cases pz : p=257
      · subst p; rw [z]; norm_num [w]
      rw [rule p pr p2 pz,Multiset.map_add,Multiset.prod_add]
      have subs := combine (p+1).primeFactorsList (fun q hq =>
        ih q (smaller_factor pr p2 hq) (Nat.prime_of_mem_primeFactorsList hq))
      rw [Nat.prod_primeFactorsList (by omega : p+1 ≠ 0)] at subs
      change _ * (((((p+1).primeFactorsList.map nodes).sum).map w).prod) = _
      rw [subs]
      simp [w,p2,pz]
      field_simp
  intro x hx
  exact (combine x.primeFactorsList (fun p hp => decode_prime p
    (Nat.prime_of_mem_primeFactorsList hp))).trans (by rw [Nat.prod_primeFactorsList hx])

/-- The terminal labels of one input give its value rounded upwards by the
product of (p+1)/p over every ordinary label visited, with multiplicity. -/
private theorem terminal_bound :
  let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  let terminal := fun p : ℕ => if p=2 ∨ p=257 then p else 1
  ∀ x : ℕ, x ≠ 0 → x ≤ ((forest x).map terminal).prod := by
  intro nodes forest terminal x hx
  let w := fun p : ℕ => if p=2 ∨ p=257 then (p:ℚ) else p/(p+1:ℚ)
  have dec : ((forest x).map w).prod = x := forest_decode x hx
  have le : ((forest x).map w).prod ≤ ((forest x).map (fun p => (terminal p:ℚ))).prod := by
    apply Multiset.prod_map_le_prod_map₀
    · intro p hp
      dsimp [w]
      split <;> positivity
    · intro p hp
      dsimp [w,terminal]
      split
      · simp
      · exact (div_le_one (by positivity)).mpr (by linarith)
  rw [dec] at le
  apply (Nat.cast_le (α := ℚ)).mp
  rwa [Nat.cast_multiset_prod,Multiset.map_map]

/-- The number of 257 terminals in the binary seed determines the entire
two-adic cost of the 257 seed by a dyadic interval of width one exponent. -/
private theorem terminal_window {a e : ℕ} {P : Finset ℕ}
    (ht : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (bal : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*257^e*(∏ p ∈ P,p)) :
  let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  let B := forest (2^a+1)
  let Z := forest (1+257^e)
  2^(Z.count 2) < 2*257^(B.count 257) ∧ 257^(B.count 257) < 2^(Z.count 2) := by
  intro nodes forest B Z
  have eqn : B+Z = (a+1) • ({2}:Multiset ℕ) + e • ({257}:Multiset ℕ) + P.val :=
    forest_balance ht bal
  have noT : 2 ∉ P := fun h => (ht _ h).2.1 rfl
  have noZ : 257 ∉ P := fun h => (ht _ h).2.2 rfl
  have budgets (q : ℕ) := congrArg (Multiset.count q) eqn
  have b2 : B.count 2 + Z.count 2 = a+1 := by simpa [noT] using budgets 2
  have bz : B.count 257 + Z.count 257 = e := by simpa [noZ] using budgets 257
  let endval := fun p : ℕ => if p=2 ∨ p=257 then p else 1
  have weight (M : Multiset ℕ) :
      (M.map endval).prod = 2^(M.count 2)*257^(M.count 257) := by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons p M ih =>
      by_cases p2 : p=2
      · subst p; simp [endval,ih,pow_succ]; ring
      by_cases pz : p=257
      · subst p; simp [endval,ih,pow_succ]; ring
      simp [endval,p2,pz,ih,Ne.symm p2,Ne.symm pz]
  have lb : 2^a+1 ≤ (B.map endval).prod := terminal_bound _ (by positivity)
  have lz : 1+257^e ≤ (Z.map endval).prod := terminal_bound _ (by positivity)
  rw [weight] at lb lz
  have eb : (2:ℕ)^(B.count 2) * 2^(Z.count 2) = 2^a*2 := by rw [←pow_add,b2,pow_succ]
  have ez : (257:ℕ)^(B.count 257) * 257^(Z.count 257) = 257^e := by rw [←pow_add,bz]
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := (2:ℕ)^(B.count 2))
    rw [eb]
    nlinarith
  · apply Nat.lt_of_mul_lt_mul_right (a := (257:ℕ)^(Z.count 257))
    rw [ez]
    omega


/-- Each exponent has its own necessary numerical test. The two surviving
signatures must agree on the number of copies of 257 supplied by the binary seed. -/
private theorem signatures {a e : ℕ} {P : Finset ℕ}
    (ht : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (bal : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*257^e*(∏ p ∈ P,p)) :
  let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  let B := forest (2^a+1)
  let Z := forest (1+257^e)
  let j := e - Z.count 257
  a = B.count 2 + Nat.log 2 (257^(B.count 257)) ∧
  257^j < 2^(Z.count 2) ∧ 2^(Z.count 2) < 2*257^j ∧
  j = B.count 257 ∧ e = Z.count 257 + Nat.log 257 (2^(Z.count 2)) := by
  intro nodes forest B Z j
  have eqn : B+Z = (a+1) • ({2}:Multiset ℕ) + e • ({257}:Multiset ℕ) + P.val :=
    forest_balance ht bal
  have noT : 2 ∉ P := fun h => (ht _ h).2.1 rfl
  have noZ : 257 ∉ P := fun h => (ht _ h).2.2 rfl
  have b2 : B.count 2 + Z.count 2 = a+1 := by
    simpa [noT] using congrArg (Multiset.count 2) eqn
  have bz : B.count 257 + Z.count 257 = e := by
    simpa [noZ] using congrArg (Multiset.count 257) eqn
  obtain ⟨hi,lo⟩ := terminal_window ht bal
  change 2^(Z.count 2) < 2*257^(B.count 257) at hi
  change 257^(B.count 257) < 2^(Z.count 2) at lo
  have je : j = B.count 257 := by dsimp [j]; omega
  rw [je]
  have hpos : 1 ≤ 257^(B.count 257) := Nat.one_le_pow _ _ (by decide)
  have nonzero : Z.count 2 ≠ 0 := by intro h; rw [h,pow_zero] at lo; omega
  have exp : Z.count 2 = (Z.count 2-1)+1 := by omega
  have hp : 2^(Z.count 2-1)*2 = 2^(Z.count 2) := by rw [←pow_succ,←exp]
  have logB : Nat.log 2 (257^(B.count 257)) = Z.count 2-1 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [←exp]; exact lo)
  have logZ : Nat.log 257 (2^(Z.count 2)) = B.count 257 :=
    Nat.log_eq_of_pow_le_of_lt_pow lo.le (by rw [pow_succ]; omega)
  exact ⟨by omega,lo,hi,rfl,by omega⟩


def H1 : Prop :=
  let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  ∃ A : ℕ, ∀ a e : ℕ, a % 16 = 8 → 24 ≤ a → 0 < e → e % 2048 = 1024 →
    (∀ p : ℕ, p.Prime → p ∣ a → p=2 ∨ 151 ≤ p) → ¬257 ∣ a →
    let B := forest (2^a+1)
    let Z := forest (1+257^e)
    let F := B + Z
    let P := (F.toFinset.erase 2).erase 257
    {3,5,7,19,31,223,991,1783,4111} ⊆ P → 607 ∉ P →
    (∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q) →
    (let j := e - Z.count 257
     a = B.count 2 + Nat.log 2 (257^(B.count 257)) ∧
     257^j < 2^(Z.count 2) ∧ 2^(Z.count 2) < 2*257^j ∧
     j = B.count 257 ∧ e = Z.count 257 + Nat.log 257 (2^(Z.count 2))) →
    F = (a+1) • ({2} : Multiset ℕ) + e • ({257} : Multiset ℕ) + P.val →
    a ≤ A

def H2 : Prop :=
  let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  ∃ A : ℕ, ∀ a e : ℕ, a % 16 = 8 → 24 ≤ a → 0 < e → 524288 ∣ e →
    (∀ p : ℕ, p.Prime → p ∣ a → p=2 ∨ 151 ≤ p) → ¬257 ∣ a →
    let B := forest (2^a+1)
    let Z := forest (1+257^e)
    let F := B + Z
    let P := (F.toFinset.erase 2).erase 257
    {3,5,7,19,31,223,991,1783,4111} ⊆ P → 607 ∉ P →
    (∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q) →
    (let j := e - Z.count 257
     a = B.count 2 + Nat.log 2 (257^(B.count 257)) ∧
     257^j < 2^(Z.count 2) ∧ 2^(Z.count 2) < 2*257^j ∧
     j = B.count 257 ∧ e = Z.count 257 + Nat.log 257 (2^(Z.count 2))) →
    F = (a+1) • ({2} : Multiset ℕ) + e • ({257} : Multiset ℕ) + P.val →
    a ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem lucas_factors (p g : ℕ) (factors : List (ℕ × ℕ))
    (prod : p-1 = (factors.map fun x => x.1^x.2).prod)
    (full : (g : ZMod p)^(p-1) = 1)
    (cert : ∀ x ∈ factors, x.1.Prime ∧ (g : ZMod p)^((p-1)/x.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) full
  intro q hq hd
  rw [prod] at hd
  obtain ⟨r,hr,div⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  obtain ⟨px,pow⟩ := cert x hx
  exact ((Nat.prime_dvd_prime_iff_eq hq px).mp (hq.dvd_of_dvd_pow div)).symm ▸ pow

private theorem prime_124665857 : Nat.Prime 124665857 := by
  apply lucas_factors 124665857 3 [(2,14), (7,1), (1087,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (3 : ZMod 124665857)^62332928 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (3 : ZMod 124665857)^17809408 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (3 : ZMod 124665857)^114688 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_11272193 : Nat.Prime 11272193 := by
  apply lucas_factors 11272193 3 [(2,18), (43,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨(by norm_num), (by change (3 : ZMod 11272193)^5636096 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (3 : ZMod 11272193)^262144 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_409993217 : Nat.Prime 409993217 := by
  apply lucas_factors 409993217 3 [(2,20), (17,1), (23,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (3 : ZMod 409993217)^204996608 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (3 : ZMod 409993217)^24117248 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (3 : ZMod 409993217)^17825792 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_26214401 : Nat.Prime 26214401 := by
  apply lucas_factors 26214401 3 [(2,20), (5,2)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨(by norm_num), (by change (3 : ZMod 26214401)^13107200 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (3 : ZMod 26214401)^5242880 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_4278255361 : Nat.Prime 4278255361 := by
  apply lucas_factors 4278255361 23 [(2,8), (3,1), (5,1), (17,1), (65537,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (23 : ZMod 4278255361)^2139127680 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (23 : ZMod 4278255361)^1426085120 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (23 : ZMod 4278255361)^855651072 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (23 : ZMod 4278255361)^251662080 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (23 : ZMod 4278255361)^65280 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_2139127681 : Nat.Prime 2139127681 := by
  apply lucas_factors 2139127681 14 [(2,7), (3,1), (5,1), (17,1), (65537,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (14 : ZMod 2139127681)^1069563840 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (14 : ZMod 2139127681)^713042560 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (14 : ZMod 2139127681)^427825536 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (14 : ZMod 2139127681)^125831040 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (14 : ZMod 2139127681)^32640 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_22253377 : Nat.Prime 22253377 := by
  apply lucas_factors 22253377 5 [(2,6), (3,1), (115903,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (5 : ZMod 22253377)^11126688 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (5 : ZMod 22253377)^7417792 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (5 : ZMod 22253377)^192 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := by
  apply lucas_factors 78919881726271091143763623681 47 [(2,8), (3,2), (5,1), (7,1), (13,1), (17,1), (97,1), (193,1), (241,1), (673,1), (65537,1), (22253377,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (47 : ZMod 78919881726271091143763623681)^39459940863135545571881811840 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (47 : ZMod 78919881726271091143763623681)^26306627242090363714587874560 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (47 : ZMod 78919881726271091143763623681)^15783976345254218228752724736 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (47 : ZMod 78919881726271091143763623681)^11274268818038727306251946240 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (47 : ZMod 78919881726271091143763623681)^6070760132790083934135663360 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (47 : ZMod 78919881726271091143763623681)^4642345983898299479044919040 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (47 : ZMod 78919881726271091143763623681)^813607028105887537564573440 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (47 : ZMod 78919881726271091143763623681)^408911304281197363439189760 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (47 : ZMod 78919881726271091143763623681)^327468388905689174870388480 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (47 : ZMod 78919881726271091143763623681)^117265797513032824879292160 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (47 : ZMod 78919881726271091143763623681)^1204203453412134994640640 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨prime_22253377, (by change (47 : ZMod 78919881726271091143763623681)^3546422717157539331840 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 := by
  apply lucas_factors 39459940863135545571881811841 23 [(2,7), (3,2), (5,1), (7,1), (13,1), (17,1), (97,1), (193,1), (241,1), (673,1), (65537,1), (22253377,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (23 : ZMod 39459940863135545571881811841)^19729970431567772785940905920 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (23 : ZMod 39459940863135545571881811841)^13153313621045181857293937280 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (23 : ZMod 39459940863135545571881811841)^7891988172627109114376362368 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (23 : ZMod 39459940863135545571881811841)^5637134409019363653125973120 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (23 : ZMod 39459940863135545571881811841)^3035380066395041967067831680 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (23 : ZMod 39459940863135545571881811841)^2321172991949149739522459520 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (23 : ZMod 39459940863135545571881811841)^406803514052943768782286720 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (23 : ZMod 39459940863135545571881811841)^204455652140598681719594880 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (23 : ZMod 39459940863135545571881811841)^163734194452844587435194240 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (23 : ZMod 39459940863135545571881811841)^58632898756516412439646080 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (23 : ZMod 39459940863135545571881811841)^602101726706067497320320 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨prime_22253377, (by change (23 : ZMod 39459940863135545571881811841)^1773211358578769665920 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 := by
  apply lucas_factors 19729970431567772785940905921 22 [(2,6), (3,2), (5,1), (7,1), (13,1), (17,1), (97,1), (193,1), (241,1), (673,1), (65537,1), (22253377,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (22 : ZMod 19729970431567772785940905921)^9864985215783886392970452960 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 19729970431567772785940905921)^6576656810522590928646968640 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 19729970431567772785940905921)^3945994086313554557188181184 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 19729970431567772785940905921)^2818567204509681826562986560 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 19729970431567772785940905921)^1517690033197520983533915840 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 19729970431567772785940905921)^1160586495974574869761229760 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 19729970431567772785940905921)^203401757026471884391143360 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 19729970431567772785940905921)^102227826070299340859797440 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 19729970431567772785940905921)^81867097226422293717597120 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 19729970431567772785940905921)^29316449378258206219823040 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 19729970431567772785940905921)^301050863353033748660160 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨prime_22253377, (by change (22 : ZMod 19729970431567772785940905921)^886605679289384832960 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 := by
  apply lucas_factors 9864985215783886392970452961 22 [(2,5), (3,2), (5,1), (7,1), (13,1), (17,1), (97,1), (193,1), (241,1), (673,1), (65537,1), (22253377,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (22 : ZMod 9864985215783886392970452961)^4932492607891943196485226480 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 9864985215783886392970452961)^3288328405261295464323484320 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 9864985215783886392970452961)^1972997043156777278594090592 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 9864985215783886392970452961)^1409283602254840913281493280 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 9864985215783886392970452961)^758845016598760491766957920 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 9864985215783886392970452961)^580293247987287434880614880 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 9864985215783886392970452961)^101700878513235942195571680 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 9864985215783886392970452961)^51113913035149670429898720 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 9864985215783886392970452961)^40933548613211146858798560 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 9864985215783886392970452961)^14658224689129103109911520 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (22 : ZMod 9864985215783886392970452961)^150525431676516874330080 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨prime_22253377, (by change (22 : ZMod 9864985215783886392970452961)^443302839644692416480 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_286297736737 : Nat.Prime 286297736737 := by
  apply lucas_factors 286297736737 7 [(2,5), (3,1), (11,1), (79,2), (43441,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (7 : ZMod 286297736737)^143148868368 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (7 : ZMod 286297736737)^95432578912 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (7 : ZMod 286297736737)^26027066976 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (7 : ZMod 286297736737)^3624021984 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (7 : ZMod 286297736737)^6590496 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_2607359 : Nat.Prime 2607359 := by
  apply lucas_factors 2607359 29 [(2,1), (13,1), (17,2), (347,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (29 : ZMod 2607359)^1303679 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (29 : ZMod 2607359)^200566 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (29 : ZMod 2607359)^153374 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (29 : ZMod 2607359)^7514 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_15751691 : Nat.Prime 15751691 := by
  apply lucas_factors 15751691 2 [(2,1), (5,1), (17,1), (92657,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (2 : ZMod 15751691)^7875845 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (2 : ZMod 15751691)^3150338 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (2 : ZMod 15751691)^926570 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (2 : ZMod 15751691)^170 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_3508428556083287152033 : Nat.Prime 3508428556083287152033 := by
  apply lucas_factors 3508428556083287152033 5 [(2,5), (3,1), (71,1), (83,1), (151,1), (2607359,1), (15751691,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (5 : ZMod 3508428556083287152033)^1754214278041643576016 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (5 : ZMod 3508428556083287152033)^1169476185361095717344 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (5 : ZMod 3508428556083287152033)^49414486705398410592 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (5 : ZMod 3508428556083287152033)^42270223567268519904 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (5 : ZMod 3508428556083287152033)^23234626199227067232 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨prime_2607359, (by change (5 : ZMod 3508428556083287152033)^1345587069553248 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨prime_15751691, (by change (5 : ZMod 3508428556083287152033)^222733454845152 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_12062621 : Nat.Prime 12062621 := by
  apply lucas_factors 12062621 2 [(2,2), (5,1), (603131,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (2 : ZMod 12062621)^6031310 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (2 : ZMod 12062621)^2412524 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (2 : ZMod 12062621)^20 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_1489441 : Nat.Prime 1489441 := by
  apply lucas_factors 1489441 11 [(2,5), (3,1), (5,1), (29,1), (107,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (11 : ZMod 1489441)^744720 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (11 : ZMod 1489441)^496480 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (11 : ZMod 1489441)^297888 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (11 : ZMod 1489441)^51360 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (11 : ZMod 1489441)^13920 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_4443181 : Nat.Prime 4443181 := by
  apply lucas_factors 4443181 10 [(2,2), (3,1), (5,1), (7,1), (71,1), (149,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (10 : ZMod 4443181)^2221590 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (10 : ZMod 4443181)^1481060 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (10 : ZMod 4443181)^888636 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (10 : ZMod 4443181)^634740 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (10 : ZMod 4443181)^62580 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (10 : ZMod 4443181)^29820 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_33137243899 : Nat.Prime 33137243899 := by
  apply lucas_factors 33137243899 2 [(2,1), (3,1), (11,1), (113,1), (4443181,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (2 : ZMod 33137243899)^16568621949 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (2 : ZMod 33137243899)^11045747966 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (2 : ZMod 33137243899)^3012476718 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (2 : ZMod 33137243899)^293249946 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨prime_4443181, (by change (2 : ZMod 33137243899)^7458 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_17547835073985096343806660481 : Nat.Prime 17547835073985096343806660481 := by
  apply lucas_factors 17547835073985096343806660481 11 [(2,7), (3,2), (5,1), (109,1), (881,1), (2687,1), (356299,1), (33137243899,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (11 : ZMod 17547835073985096343806660481)^8773917536992548171903330240 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (11 : ZMod 17547835073985096343806660481)^5849278357995032114602220160 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (11 : ZMod 17547835073985096343806660481)^3509567014797019268761332096 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (11 : ZMod 17547835073985096343806660481)^160989312605367856365198720 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (11 : ZMod 17547835073985096343806660481)^19918087484659587223390080 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (11 : ZMod 17547835073985096343806660481)^6530642007437698676519040 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (11 : ZMod 17547835073985096343806660481)^49250306832141253115520 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨prime_33137243899, (by change (11 : ZMod 17547835073985096343806660481)^529550228361467520 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_17504303 : Nat.Prime 17504303 := by
  apply lucas_factors 17504303 5 [(2,1), (229,1), (38219,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (5 : ZMod 17504303)^8752151 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (5 : ZMod 17504303)^76438 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (5 : ZMod 17504303)^458 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_934309676929 : Nat.Prime 934309676929 := by
  apply lucas_factors 934309676929 11 [(2,7), (3,1), (139,1), (17504303,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (11 : ZMod 934309676929)^467154838464 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (11 : ZMod 934309676929)^311436558976 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (11 : ZMod 934309676929)^6721652352 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨prime_17504303, (by change (11 : ZMod 934309676929)^53376 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_286314449 : Nat.Prime 286314449 := by
  apply lucas_factors 286314449 3 [(2,4), (7,4), (29,1), (257,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (3 : ZMod 286314449)^143157224 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (3 : ZMod 286314449)^40902064 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (3 : ZMod 286314449)^9872912 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (3 : ZMod 286314449)^1114064 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_17599749180031 : Nat.Prime 17599749180031 := by
  apply lucas_factors 17599749180031 3 [(2,1), (3,2), (5,1), (683,1), (286314449,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (3 : ZMod 17599749180031)^8799874590015 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (3 : ZMod 17599749180031)^5866583060010 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (3 : ZMod 17599749180031)^3519949836006 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (3 : ZMod 17599749180031)^25768300410 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨prime_286314449, (by change (3 : ZMod 17599749180031)^61470 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_255373980342366346612993 : Nat.Prime 255373980342366346612993 := by
  apply lucas_factors 255373980342366346612993 5 [(2,8), (3,3), (73,1), (149,1), (193,1), (17599749180031,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (5 : ZMod 255373980342366346612993)^127686990171183173306496 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (5 : ZMod 255373980342366346612993)^85124660114122115537664 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (5 : ZMod 255373980342366346612993)^3498273703320086939904 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (5 : ZMod 255373980342366346612993)^1713919331156821118208 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (5 : ZMod 255373980342366346612993)^1323181245297234956544 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨prime_17599749180031, (by change (5 : ZMod 255373980342366346612993)^14510092032 ≠ 1; reduce_mod_char; decide)⟩

private theorem prime_127686990171183173306497 : Nat.Prime 127686990171183173306497 := by
  apply lucas_factors 127686990171183173306497 5 [(2,7), (3,3), (73,1), (149,1), (193,1), (17599749180031,1)] (by decide) (by reduce_mod_char)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), (by change (5 : ZMod 127686990171183173306497)^63843495085591586653248 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (5 : ZMod 127686990171183173306497)^42562330057061057768832 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (5 : ZMod 127686990171183173306497)^1749136851660043469952 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (5 : ZMod 127686990171183173306497)^856959665578410559104 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨(by norm_num), (by change (5 : ZMod 127686990171183173306497)^661590622648617478272 ≠ 1; reduce_mod_char; decide)⟩
  · exact ⟨prime_17599749180031, (by change (5 : ZMod 127686990171183173306497)^7255046016 ≠ 1; reduce_mod_char; decide)⟩

set_option maxHeartbeats 1600000 in
private theorem dyadic_sieve {e : ℕ} {P : Finset ℕ} (period : e % 32 = 0)
    (oddSeed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 1+257^e → q ∈ P)
    (edge : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (gap : ∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q) :
    e % 2048 = 1024 ∨ 524288 ∣ e := by
  have root (r t : ℕ) (pr : r.Prime) (h2 : r ≠ 2) (hz : r ≠ 257)
      (div : r ∣ 1+257^t) (level : e % (2*t) = t) :=
    oddSeed r pr h2 hz (div.trans (one_add_pow_dvd_of_odd_mul (z := 257) level))

  have level5 : e % 64 ≠ 32 := by
    intro lvl
    have cert : 65537 ∣ 1+257^32 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char
    have h0 := root 65537 32 (by norm_num) (by decide) (by decide) cert lvl

    have h1 := edge 11 (by norm_num) (by decide) (by decide) 65537 h0 (by decide)

    exact (by decide : ¬3529 ≤ 11) (gap _ h1 (by decide))

  have level6 : e % 128 ≠ 64 := by
    intro lvl
    have cert : 769 ∣ 1+257^64 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char
    have h0 := root 769 64 (by norm_num) (by decide) (by decide) cert lvl

    exact (by decide : ¬3529 ≤ 769) (gap _ h0 (by decide))

  have level7 : e % 256 ≠ 128 := by
    intro lvl
    have cert : 7681 ∣ 1+257^128 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char
    have h0 := root 7681 128 (by norm_num) (by decide) (by decide) cert lvl

    have h1 := edge 23 (by norm_num) (by decide) (by decide) 7681 h0 (by decide)

    exact (by decide : ¬3529 ≤ 23) (gap _ h1 (by decide))

  have level8 : e % 512 ≠ 256 := by
    intro lvl
    have cert : 25601 ∣ 1+257^256 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char
    have h0 := root 25601 256 (by norm_num) (by decide) (by decide) cert lvl

    have h1 := edge 17 (by norm_num) (by decide) (by decide) 25601 h0 (by decide)

    exact (by decide : ¬3529 ≤ 17) (gap _ h1 (by decide))

  have level9 : e % 1024 ≠ 512 := by
    intro lvl
    have cert : 40961 ∣ 1+257^512 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char
    have h0 := root 40961 512 (by norm_num) (by decide) (by decide) cert lvl

    have h1 := edge 6827 (by norm_num) (by decide) (by decide) 40961 h0 (by decide)

    have h2 := edge 569 (by norm_num) (by decide) (by decide) 6827 h1 (by decide)

    exact (by decide : ¬3529 ≤ 569) (gap _ h2 (by decide))

  have level11 : e % 4096 ≠ 2048 := by
    intro lvl
    have cert : 417793 ∣ 1+257^2048 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char
    have h0 := root 417793 2048 (by norm_num) (by decide) (by decide) cert lvl

    have h1 := edge 13 (by norm_num) (by decide) (by decide) 417793 h0 (by decide)

    exact (by decide : ¬3529 ≤ 13) (gap _ h1 (by decide))

  have level12 : e % 8192 ≠ 4096 := by
    intro lvl
    have cert : 319489 ∣ 1+257^4096 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char
    have h0 := root 319489 4096 (by norm_num) (by decide) (by decide) cert lvl

    have h1 := edge 43 (by norm_num) (by decide) (by decide) 319489 h0 (by decide)

    exact (by decide : ¬3529 ≤ 43) (gap _ h1 (by decide))

  have level13 : e % 16384 ≠ 8192 := by
    intro lvl
    have cert : 124665857 ∣ 1+257^8192 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char
    have h0 := root 124665857 8192 prime_124665857 (by decide) (by decide) cert lvl

    have h1 := edge 1013 (by norm_num) (by decide) (by decide) 124665857 h0 (by decide)

    exact (by decide : ¬3529 ≤ 1013) (gap _ h1 (by decide))

  have level14 : e % 32768 ≠ 16384 := by
    intro lvl
    have cert : 163841 ∣ 1+257^16384 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char
    have h0 := root 163841 16384 (by norm_num) (by decide) (by decide) cert lvl

    have h1 := edge 47 (by norm_num) (by decide) (by decide) 163841 h0 (by decide)

    exact (by decide : ¬3529 ≤ 47) (gap _ h1 (by decide))

  have level15 : e % 65536 ≠ 32768 := by
    intro lvl
    have cert : 11272193 ∣ 1+257^32768 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char
    have h0 := root 11272193 32768 prime_11272193 (by decide) (by decide) cert lvl

    have h1 := edge 79 (by norm_num) (by decide) (by decide) 11272193 h0 (by decide)

    exact (by decide : ¬3529 ≤ 79) (gap _ h1 (by decide))

  have level16 : e % 131072 ≠ 65536 := by
    intro lvl
    have cert : 786433 ∣ 1+257^65536 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char
    have h0 := root 786433 65536 (by norm_num) (by decide) (by decide) cert lvl

    have h1 := edge 11 (by norm_num) (by decide) (by decide) 786433 h0 (by decide)

    exact (by decide : ¬3529 ≤ 11) (gap _ h1 (by decide))

  have level17 : e % 262144 ≠ 131072 := by
    intro lvl
    have cert : 409993217 ∣ 1+257^131072 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char
    have h0 := root 409993217 131072 prime_409993217 (by decide) (by decide) cert lvl

    have h1 := edge 317 (by norm_num) (by decide) (by decide) 409993217 h0 (by decide)

    exact (by decide : ¬3529 ≤ 317) (gap _ h1 (by decide))

  have level18 : e % 524288 ≠ 262144 := by
    intro lvl
    have cert : 26214401 ∣ 1+257^262144 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char
    have h0 := root 26214401 262144 prime_26214401 (by decide) (by decide) cert lvl

    have h1 := edge 137 (by norm_num) (by decide) (by decide) 26214401 h0 (by decide)

    exact (by decide : ¬3529 ≤ 137) (gap _ h1 (by decide))

  by_cases special : e % 2048 = 1024
  · exact Or.inl special
  right

  have v6 : 64 ∣ e := by clear * - period level5; omega

  have v7 : 128 ∣ e := by clear * - v6 level6; omega

  have v8 : 256 ∣ e := by clear * - v7 level7; omega

  have v9 : 512 ∣ e := by clear * - v8 level8; omega

  have v10 : 1024 ∣ e := by clear * - v9 level9; omega

  have v11 : 2048 ∣ e := by clear * - v10 special; omega

  have v12 : 4096 ∣ e := by clear * - v11 level11; omega

  have v13 : 8192 ∣ e := by clear * - v12 level12; omega

  have v14 : 16384 ∣ e := by clear * - v13 level13; omega

  have v15 : 32768 ∣ e := by clear * - v14 level14; omega

  have v16 : 65536 ∣ e := by clear * - v15 level15; omega

  have v17 : 131072 ∣ e := by clear * - v16 level16; omega

  have v18 : 262144 ∣ e := by clear * - v17 level17; omega

  have v19 : 524288 ∣ e := by clear * - v18 level18; omega

  exact v19

set_option maxHeartbeats 2400000 in
private theorem missing_small {a : ℕ} {P : Finset ℕ} (period : a % 16 = 8)
    (binary : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 2^a+1 → q ∈ P)
    (edge : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (gap : ∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q) :
    ∀ d ∈ ({5,11,13,17,19,79,83,101,107,109,139,149} : Finset ℕ), ¬ d ∣ a := by
  intro d hd dv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · have eqm : a % (2*40) = 40 := by omega
    have sd := one_add_pow_dvd_of_odd_mul (z := 2) eqm
    rw [Nat.add_comm 1, Nat.add_comm 1] at sd
    have h0 := binary 4278255361 prime_4278255361 (by decide) (by decide) ((by decide +kernel : 4278255361 ∣ 2^40+1).trans sd)

    have h1 := edge 2139127681 prime_2139127681 (by decide) (by decide) 4278255361 h0 (by decide)

    have h2 := edge 101 (by norm_num) (by decide) (by decide) 2139127681 h1 (by decide)

    exact (by decide : ¬3529 ≤ 101) (gap _ h2 (by decide))

  · have eqm : a % (2*88) = 88 := by omega
    have sd := one_add_pow_dvd_of_odd_mul (z := 2) eqm
    rw [Nat.add_comm 1, Nat.add_comm 1] at sd
    have h0 := binary 229153 (by norm_num) (by decide) (by decide) ((by decide +kernel : 229153 ∣ 2^88+1).trans sd)

    have h1 := edge 114577 (by norm_num) (by decide) (by decide) 229153 h0 (by decide)

    have h2 := edge 59 (by norm_num) (by decide) (by decide) 114577 h1 (by decide)

    exact (by decide : ¬3529 ≤ 59) (gap _ h2 (by decide))

  · have eqm : a % (2*104) = 104 := by omega
    have sd := one_add_pow_dvd_of_odd_mul (z := 2) eqm
    rw [Nat.add_comm 1, Nat.add_comm 1] at sd
    have h0 := binary 78919881726271091143763623681 prime_78919881726271091143763623681 (by decide) (by decide) ((by decide +kernel : 78919881726271091143763623681 ∣ 2^104+1).trans sd)

    have h1 := edge 39459940863135545571881811841 prime_39459940863135545571881811841 (by decide) (by decide) 78919881726271091143763623681 h0 (by decide)

    have h2 := edge 19729970431567772785940905921 prime_19729970431567772785940905921 (by decide) (by decide) 39459940863135545571881811841 h1 (by decide)

    have h3 := edge 9864985215783886392970452961 prime_9864985215783886392970452961 (by decide) (by decide) 19729970431567772785940905921 h2 (by decide)

    have h4 := edge 11 (by norm_num) (by decide) (by decide) 9864985215783886392970452961 h3 (by decide)

    exact (by decide : ¬3529 ≤ 11) (gap _ h4 (by decide))

  · have eqm : a % (2*136) = 136 := by omega
    have sd := one_add_pow_dvd_of_odd_mul (z := 2) eqm
    rw [Nat.add_comm 1, Nat.add_comm 1] at sd
    have h0 := binary 383521 (by norm_num) (by decide) (by decide) ((by decide +kernel : 383521 ∣ 2^136+1).trans sd)

    have h1 := edge 113 (by norm_num) (by decide) (by decide) 383521 h0 (by decide)

    exact (by decide : ¬3529 ≤ 113) (gap _ h1 (by decide))

  · have eqm : a % (2*152) = 152 := by omega
    have sd := one_add_pow_dvd_of_odd_mul (z := 2) eqm
    rw [Nat.add_comm 1, Nat.add_comm 1] at sd
    have h0 := binary 27361 (by norm_num) (by decide) (by decide) ((by decide +kernel : 27361 ∣ 2^152+1).trans sd)

    have h1 := edge 13681 (by norm_num) (by decide) (by decide) 27361 h0 (by decide)

    have h2 := edge 6841 (by norm_num) (by decide) (by decide) 13681 h1 (by decide)

    have h3 := edge 11 (by norm_num) (by decide) (by decide) 6841 h2 (by decide)

    exact (by decide : ¬3529 ≤ 11) (gap _ h3 (by decide))

  · have eqm : a % (2*632) = 632 := by omega
    have sd := one_add_pow_dvd_of_odd_mul (z := 2) eqm
    rw [Nat.add_comm 1, Nat.add_comm 1] at sd
    have h0 := binary 286297736737 prime_286297736737 (by decide) (by decide) ((by decide +kernel : 286297736737 ∣ 2^632+1).trans sd)

    have h1 := edge 13 (by norm_num) (by decide) (by decide) 286297736737 h0 (by decide)

    exact (by decide : ¬3529 ≤ 13) (gap _ h1 (by decide))

  · have eqm : a % (2*664) = 664 := by omega
    have sd := one_add_pow_dvd_of_odd_mul (z := 2) eqm
    rw [Nat.add_comm 1, Nat.add_comm 1] at sd
    have h0 := binary 3508428556083287152033 prime_3508428556083287152033 (by decide) (by decide) ((by decide +kernel : 3508428556083287152033 ∣ 2^664+1).trans sd)

    have h1 := edge 12062621 prime_12062621 (by decide) (by decide) 3508428556083287152033 h0 (by decide)

    have h2 := edge 11 (by norm_num) (by decide) (by decide) 12062621 h1 (by decide)

    exact (by decide : ¬3529 ≤ 11) (gap _ h2 (by decide))

  · have eqm : a % (2*808) = 808 := by omega
    have sd := one_add_pow_dvd_of_odd_mul (z := 2) eqm
    rw [Nat.add_comm 1, Nat.add_comm 1] at sd
    have h0 := binary 203617 (by norm_num) (by decide) (by decide) ((by decide +kernel : 203617 ∣ 2^808+1).trans sd)

    have h1 := edge 61 (by norm_num) (by decide) (by decide) 203617 h0 (by decide)

    exact (by decide : ¬3529 ≤ 61) (gap _ h1 (by decide))

  · have eqm : a % (2*856) = 856 := by omega
    have sd := one_add_pow_dvd_of_odd_mul (z := 2) eqm
    rw [Nat.add_comm 1, Nat.add_comm 1] at sd
    have h0 := binary 1489441 prime_1489441 (by decide) (by decide) ((by decide +kernel : 1489441 ∣ 2^856+1).trans sd)

    have h1 := edge 744721 (by norm_num) (by decide) (by decide) 1489441 h0 (by decide)

    have h2 := edge 11 (by norm_num) (by decide) (by decide) 744721 h1 (by decide)

    exact (by decide : ¬3529 ≤ 11) (gap _ h2 (by decide))

  · have eqm : a % (2*872) = 872 := by omega
    have sd := one_add_pow_dvd_of_odd_mul (z := 2) eqm
    rw [Nat.add_comm 1, Nat.add_comm 1] at sd
    have h0 := binary 17547835073985096343806660481 prime_17547835073985096343806660481 (by decide) (by decide) ((by decide +kernel : 17547835073985096343806660481 ∣ 2^872+1).trans sd)

    have h1 := edge 11 (by norm_num) (by decide) (by decide) 17547835073985096343806660481 h0 (by decide)

    exact (by decide : ¬3529 ≤ 11) (gap _ h1 (by decide))

  · have eqm : a % (2*1112) = 1112 := by omega
    have sd := one_add_pow_dvd_of_odd_mul (z := 2) eqm
    rw [Nat.add_comm 1, Nat.add_comm 1] at sd
    have h0 := binary 934309676929 prime_934309676929 (by decide) (by decide) ((by decide +kernel : 934309676929 ∣ 2^1112+1).trans sd)

    have h1 := edge 37 (by norm_num) (by decide) (by decide) 934309676929 h0 (by decide)

    exact (by decide : ¬3529 ≤ 37) (gap _ h1 (by decide))

  · have eqm : a % (2*1192) = 1192 := by omega
    have sd := one_add_pow_dvd_of_odd_mul (z := 2) eqm
    rw [Nat.add_comm 1, Nat.add_comm 1] at sd
    have h0 := binary 255373980342366346612993 prime_255373980342366346612993 (by decide) (by decide) ((by decide +kernel : 255373980342366346612993 ∣ 2^1192+1).trans sd)

    have h1 := edge 127686990171183173306497 prime_127686990171183173306497 (by decide) (by decide) 255373980342366346612993 h0 (by decide)

    have h2 := edge 13 (by norm_num) (by decide) (by decide) 127686990171183173306497 h1 (by decide)

    exact (by decide : ¬3529 ≤ 13) (gap _ h2 (by decide))

private theorem prime_factor_two_mod_three (a : ℕ) :
    a % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p % 3 = 2 := by
  induction a using Nat.recOnMul with
  | zero => intro h; omega
  | one => intro h; omega
  | prime p hp => exact fun h => ⟨p, hp, dvd_refl _, h⟩
  | mul a b ha hb =>
    intro h
    by_cases h1 : a % 3 = 2
    · obtain ⟨p, hp, hd, hm⟩ := ha h1
      exact ⟨p, hp, hd.trans (dvd_mul_right _ _), hm⟩
    · have h2 : b % 3 = 2 := by
        rw [Nat.mul_mod] at h
        have aa : a % 3 = 0 ∨ a % 3 = 1 := by omega
        rcases aa with e|e
        · simp [e] at h
        · simpa [e] using h
      obtain ⟨p, hp, hd, hm⟩ := hb h2
      exact ⟨p, hp, hd.trans (dvd_mul_left _ _), hm⟩



/- A divisor two modulo three supplies a second predecessor of 3 after 5.
The divisor can be composite. The binary seed divisors were located using
the Cunningham tables and all the divisions are checked below. -/
set_option maxHeartbeats 1400000 in
private theorem missing_residues {a : ℕ} {P : Finset ℕ} (period : a % 16 = 8)
    (five : 5 ∈ P)
    (binary : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 2^a+1 → q ∈ P)
    (unique : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ∀ r ∈ P,
      c ∣ p+1 → c ∣ r+1 → p=r) :
    ∀ d ∈ ({23,41,47,59,61,71,73,89,97,127,131,137,257} : Finset ℕ), ¬d ∣ a := by
  have kill (t b : ℕ) (hm : a%(2*(8*t))=8*t) (hd : b ∣ 2^(8*t)+1)
      (cl : b%3=2) (odd : ¬2 ∣ b) (nz : ¬257 ∣ b) (nf : ¬5 ∣ b) : False := by
    obtain ⟨p,pp,pb,pm⟩ := prime_factor_two_mod_three b cl
    have ne2 : p ≠ 2 := fun eq => odd (eq ▸ pb)
    have ne257 : p ≠ 257 := fun eq => nz (eq ▸ pb)
    have ne5 : p ≠ 5 := fun eq => nf (eq ▸ pb)
    have sd := one_add_pow_dvd_of_odd_mul (z := 2) hm
    rw [Nat.add_comm 1,Nat.add_comm 1] at sd
    have mem := binary p pp ne2 ne257 (pb.trans (hd.trans sd))
    exact ne5 (unique 3 Nat.prime_three (by decide) (by decide) p mem 5 five (by omega) (by decide))
  intro d hd dv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact kill 23 549675408461419937 (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  · exact kill 41 18093927039368350337 (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  · exact kill 47 3308801 (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  · exact kill 59 25342605037666235678081 (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  · exact kill 61 1035817877926014488587133818491976759389034764353 (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  · exact kill 71 80377573236449 (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  · exact kill 73 32871186029052837857 (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  · exact kill 89 59170049 (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  · exact kill 97 2125457487809 (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  · exact kill 127 131101681409 (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  · exact kill 131 1211489 (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  · exact kill 137 1188755858465841569 (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

  · exact kill 257 ((2^2056+1)/66049) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem rough {a : ℕ}
    (given : ∀ d ∈ ({3,7,29,31,37,43,53,67,103,113} : Finset ℕ), ¬d ∣ a)
    (walk : ∀ d ∈ ({5,11,13,17,19,79,83,101,107,109,139,149} : Finset ℕ), ¬d ∣ a)
    (modular : ∀ d ∈ ({23,41,47,59,61,71,73,89,97,127,131,137,257} : Finset ℕ), ¬d ∣ a) :
    ∀ p : ℕ, p.Prime → p ∣ a → p=2 ∨ 151 ≤ p := by
  have tab : ∀ r : Fin 151, r.val.Prime → r.val=2 ∨ r.val ∈ ({3,7,29,31,37,43,53,67,103,113} : Finset ℕ) ∨
      r.val ∈ ({5,11,13,17,19,79,83,101,107,109,139,149} : Finset ℕ) ∨ r.val ∈ ({23,41,47,59,61,71,73,89,97,127,131,137,257} : Finset ℕ) := by decide +kernel
  intro p pp dv
  by_cases hi : 151 ≤ p
  · exact Or.inr hi
  rcases tab ⟨p,by omega⟩ pp with eq|h|h|h
  · exact Or.inl eq
  · exact (given p h dv).elim
  · exact (walk p h dv).elim
  · exact (modular p h dv).elim

private theorem recover_labels {F : Multiset ℕ} {P : Finset ℕ} {a e : ℕ}
    (h2 : 2 ∉ P) (hz : 257 ∉ P)
    (eqn : F = (a+1) • ({2}:Multiset ℕ) + e • ({257}:Multiset ℕ) + P.val) :
    (F.toFinset.erase 2).erase 257 = P := by
  subst F
  ext q
  by_cases q2 : q = 2
  · subst q; simp [h2]
  by_cases qz : q = 257
  · subst q; simp [hz]
  simp [Finset.mem_erase,q2,qz,Multiset.mem_nsmul]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n h rep period ha low d5 d19 d7 d31 d223 no607 d991 d1783 d4111 bound sieve
  have z : Nat.Prime 257 := by norm_num
  obtain ⟨dz, simple⟩ := simple_of_unique_repeated h.2.ne' rep
  obtain ⟨pr, bal⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨z,dz,h.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({257} : Finset ℕ))
  let e := n.factorization 257
  let a := padicValNat 2 n
  change (2^a+1)*(1+257^e)*(∏ p ∈ P,(p+1)) = 2^(a+1)*257^e*∏ p ∈ P,p at bal
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at pr
  have noZ : 257 ∉ P := by simp [P]
  have noT : 2 ∉ P := by simp [P]
  have dv {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have inc {p : ℕ} (hp : p.Prime) (p2 : p ≠ 2) (pz : p ≠ 257) (d : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨hp,d,h.2.ne'⟩⟩,by simpa using pz⟩
  have onlyCore : ∀ c : ℕ, c.Prime → c ∣ 257^e → c ∈ ({257} : Finset ℕ) := by
    intro c pc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pc z).mp (pc.dvd_of_dvd_pow hd))
  obtain ⟨step,seed,unique,_,_,_,kernel,_⟩ := facts pr onlyCore bal
  simp only [Finset.mem_singleton] at step seed kernel unique
  have gap : ∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q := by
    intro q hq outside
    rcases bound q (pr q hq).1 (dv hq) with mem|large
    · rcases Finset.mem_insert.mp mem with eq|mem
      · exact False.elim ((pr q hq).2 eq)
      rcases Finset.mem_insert.mp mem with eq|mem
      · exact False.elim (noZ (eq ▸ hq))
      exact False.elim (outside mem)
    · exact large
  have s5 := inc (by norm_num) (by decide) (by decide) d5
  have req : ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) ⊆ P := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨step 3 Nat.prime_three (by decide) (by decide) 5 s5 (by decide),s5,
      inc (by norm_num) (by decide) (by decide) d7,inc (by norm_num) (by decide) (by decide) d19,
      inc (by norm_num) (by decide) (by decide) d31,inc (by norm_num) (by decide) (by decide) d223,
      inc (by norm_num) (by decide) (by decide) d991,inc (by norm_num) (by decide) (by decide) d1783,
      inc (by norm_num) (by decide) (by decide) d4111⟩
  have epos : 0 < e := z.factorization_pos_of_dvd h.2.ne' dz
  have no607P : 607 ∉ P := fun hp => no607 (dv hp)
  have eqn := forest_balance (fun p hp => ⟨(pr p hp).1,(pr p hp).2,fun eq => noZ (eq ▸ hp)⟩) bal
  have labs := recover_labels noT noZ eqn
  have walk := missing_small ha seed step gap
  have modular := missing_residues ha s5 seed unique
  have roughA := rough sieve walk modular
  have no257 := modular 257 (by decide)
  have sigs := signatures (fun p hp => ⟨(pr p hp).1,(pr p hp).2,fun eq => noZ (eq ▸ hp)⟩) bal
  rcases dyadic_sieve period kernel step gap with lev | lev
  · have v := hA a e ha low epos lev roughA no257
    dsimp only at v
    rw [labs] at v
    exact (v req no607P gap sigs eqn).trans (le_max_left ..)
  · have v := hB a e ha low epos lev roughA no257
    dsimp only at v
    rw [labs] at v
    exact (v req no607P gap sigs eqn).trans (le_max_right ..)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R2
