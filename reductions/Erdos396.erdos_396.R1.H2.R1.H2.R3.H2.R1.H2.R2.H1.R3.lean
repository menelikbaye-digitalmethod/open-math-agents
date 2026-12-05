import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2
import Mathlib

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2.H1.R3 of step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2.H1
-- Credit: @petecurran

/-!
For Y^4 ≤ n < 2Y^4, two distinct primes between 2Y and Y² dividing a row n-i
force its remaining cofactor below Y². The row therefore passes the square
test at every prime. At most three primes from the band divide any row.
Counting 36 distinct prime choices for the 18 rows thus overcounts each
successful endpoint by at most 3^36.

A related two-band prime-pair construction appears in the merged reduction
Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R2.H1.R2. Here both
primes can lie anywhere in one wider band, with a uniform multiplicity bound
and the square threshold tied to the actual endpoint n.

The first hypothesis is a one-variable prime harmonic sum. For example,
Mertens' theorem on fixed logarithmic subintervals of (2Y,Y²] gives 36
disjoint sets with uniformly positive reciprocal mass. The second asks for a
positive fraction of the expected total count of simultaneous congruences,
summed over all distinct prime tuples. Each tuple specifies just one residue
class modulo its product by the Chinese remainder theorem.

The positive certificates in the second hypothesis give the required lower
bound on the number of smooth windows. Its correlation estimate remains open.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R3
open Finset
open scoped Classical

/-- One-variable prime harmonic mass in the band, divided among 36 disjoint sets. -/
def H1 : Prop :=
  ∃ M N : ℕ, 0 < M ∧ ∀ Y ≥ N,
    let P := (Ioc (2*Y) (Y^2)).filter Nat.Prime
    ∃ S : (Fin 18 × Bool) → Finset ℕ,
      (∀ j, S j ⊆ P) ∧ (Pairwise fun i j => Disjoint (S i) (S j)) ∧
      ∀ j, (1:ℚ) ≤ M * ∑ q ∈ S j, 1/(q:ℚ)

/-- On arbitrarily large intervals the total count of the 36 simultaneous divisibilities
attains a fixed fraction of its expected count from the reciprocal moduli. -/
def H2 : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ L : ℕ, ∃ Y ≥ L,
    let P := (Ioc (2*Y) (Y^2)).filter Nat.Prime
    let T := (Fintype.piFinset (fun _ : Fin 18 × Bool => P)).filter Function.Injective
    let I := Ico (Y^4) (2*Y^4)
    let H := ∑ t ∈ T, (I.filter (fun n => ∀ j : Fin 18 × Bool, t j ∣ n-j.1.val)).card
    (Y:ℚ)^4 * (∑ t ∈ T, ∏ j, (1/(t j:ℚ))) ≤ D * (H:ℚ)

theorem certified {Y m n a b : ℕ} (hY : 0 < Y) (lo : Y^4≤n) (hi : n < 2*Y^4)
    (pos : 0 < m) (mn : m≤n) (pa : a.Prime) (pb : b.Prime) (ne : a≠b)
    (al : 2*Y < a) (bl : 2*Y < b) (au : a≤Y^2) (bu : b≤Y^2) (da : a∣m) (db : b∣m) :
    ∀ q : ℕ, q.Prime → q∣m → q^2≤2*n := by
  intro q prime hit
  have prod := ((Nat.coprime_primes pa pb).mpr ne).mul_dvd_of_dvd_of_dvd da db
  obtain ⟨t,eq⟩ := prod
  have ab : 2*Y^2 ≤ a*b := by
    have b := Nat.mul_le_mul al.le bl.le
    nlinarith [Nat.zero_le (Y^2)]
  have small : t ≤ Y^2 := by
    by_contra! large
    have lb := Nat.mul_le_mul_right t ab
    have strict := Nat.mul_lt_mul_of_pos_left large (show 0 < 2*Y^2 by positivity)
    nlinarith
  have fac := prime.dvd_mul.mp (eq ▸ hit)
  have bound : q≤Y^2 := by
    rcases fac with f | f
    · rcases prime.dvd_mul.mp f with f | f
      · rwa [(Nat.prime_dvd_prime_iff_eq prime pa).mp f]
      · rwa [(Nat.prime_dvd_prime_iff_eq prime pb).mp f]
    · have tp : 0 < t := by
        by_contra! no
        rw [show t=0 by omega,mul_zero] at eq
        omega
      exact (Nat.le_of_dvd tp f).trans small
  have pow := Nat.pow_le_pow_left bound 2
  rw [←pow_mul] at pow
  change q^2 ≤ Y^4 at pow
  omega

theorem three_choices {m Y : ℕ} (hY : 0 < Y) (pos : 0 < m) (hi : m < 2*Y^4)
    (S : Finset ℕ) (props : ∀ q ∈ S, q.Prime ∧ 2*Y < q ∧ q∣m) : S.card ≤ 3 := by
  have sub : S⊆m.primeFactors := by
    intro q h
    obtain ⟨prime,_,dvd⟩ := props q h
    exact Nat.mem_primeFactors.mpr ⟨prime,dvd,pos.ne'⟩
  have dv := (prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd m)
  have size := Nat.le_of_dvd pos dv
  have bound : (2*Y)^S.card ≤ ∏p∈S,p := by
    rw [←Finset.prod_const]
    exact prod_le_prod' fun q h => (props q h).2.1.le
  by_contra! large
  have pow := Nat.pow_le_pow_right (show 0 < 2*Y by omega) (show 4 ≤ S.card by omega)
  have := pow.trans (bound.trans size)
  nlinarith [show 0 < Y^4 by positivity]

/-- Sum-of-fibers count with the endpoint and the tuple exchanged. -/
theorem incidences {α : Type*} [DecidableEq α] (I : Finset ℕ) (T : Finset α)
    (R : ℕ → α → Prop) [∀ n, DecidablePred (R n)] [∀ a, DecidablePred (fun n => R n a)] :
    (∑ t ∈ T,(I.filter (fun n => R n t)).card) = ∑ n ∈ I,(T.filter (R n)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

theorem local_count {Y n : ℕ} (hY : 18≤Y) (lo : Y^4≤n) (hi : n < 2*Y^4)
    (P : Finset ℕ) (band : ∀ q ∈ P, q.Prime ∧ 2*Y < q ∧ q≤Y^2)
    (T : Finset ((Fin 18 × Bool) → ℕ))
    (good : ∀ t ∈ T, Function.Injective t ∧ ∀ j, t j ∈ P) :
    let choices := T.filter (fun t => ∀ j : Fin 18 × Bool, t j ∣ n-j.1.val)
    choices.card ≤ 3^(36:ℕ) ∧
      (choices.Nonempty → 18≤n ∧ ∀ i < 18, ∀ q : ℕ, q.Prime → 34 < q → q∣n-i → q^2≤2*n) := by
  intro choices
  have nlo : 18≤n := by
    have h := Nat.pow_le_pow_left hY 4
    omega
  let K := fun j : Fin 18 × Bool => P.filter (fun p => p∣n-j.1.val)
  have bound (j) : (K j).card ≤ 3 := by
    have m := j.1.isLt
    apply three_choices (Y:=Y) (m:=n-j.1.val) (by omega) (by omega) (by omega)
    intro p hp
    obtain ⟨pp,h⟩ := mem_filter.mp hp
    exact ⟨(band p pp).1,(band p pp).2.1,h⟩
  have sub : choices ⊆ Fintype.piFinset K := by
    intro t mt
    obtain ⟨tt,dvd⟩ := mem_filter.mp mt
    exact Fintype.mem_piFinset.mpr fun j => mem_filter.mpr ⟨(good t tt).2 j,dvd j⟩
  constructor
  · have b := Finset.card_le_card sub
    rw [Fintype.card_piFinset] at b
    have high := Finset.prod_le_prod' (s:=Finset.univ) (fun j _ => bound j)
    exact b.trans (by simpa using high)
  · rintro ⟨t,mt⟩
    obtain ⟨tt,dvd⟩ := mem_filter.mp mt
    obtain ⟨inj,member⟩ := good t tt
    refine ⟨nlo,?_⟩
    intro i i18 q prime _ hit
    let a : Fin 18 × Bool := (⟨i,i18⟩,false)
    let b : Fin 18 × Bool := (⟨i,i18⟩,true)
    obtain ⟨ap,al,au⟩ := band _ (member a)
    obtain ⟨bp,bl,bu⟩ := band _ (member b)
    exact certified (by omega) lo hi (by omega : 0 < n-i) (by omega) ap bp
      (fun e => Bool.false_ne_true (congrArg Prod.snd (inj e))) al bl au bu (dvd a) (dvd b) q prime hit


theorem harmonic_lower (P : Finset ℕ) (S : (Fin 18 × Bool) → Finset ℕ) (M : ℕ)
    (sub : ∀ i, S i ⊆ P) (apart : Pairwise fun i j => Disjoint (S i) (S j))
    (mass : ∀ i, (1:ℚ) ≤ M * ∑ q ∈ S i, 1/(q:ℚ)) :
    let T := (Fintype.piFinset (fun _ : Fin 18 × Bool => P)).filter Function.Injective
    1 ≤ (M:ℚ)^36 * ∑ t ∈ T, ∏ j, (1/(t j:ℚ)) := by
  classical
  intro T
  have subset : Fintype.piFinset S ⊆ T := by
    intro t ht
    have mem := Fintype.mem_piFinset.mp ht
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => sub i (mem i)),?_⟩
    intro i j eq
    by_contra ne
    exact Finset.disjoint_left.mp (apart ne) (mem i) (eq.symm ▸ mem j)
  have lower := Finset.prod_le_prod (s:=univ) (fun _ _ => (by norm_num : (0:ℚ)≤1)) (fun i _ => mass i)
  rw [prod_mul_distrib, prod_const, Finset.prod_univ_sum] at lower
  simp only [Finset.prod_const, one_pow, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at lower
  apply lower.trans
  have grow : (∑ t ∈ Fintype.piFinset S, ∏ j, (1/(t j:ℚ))) ≤
      ∑ t ∈ T, ∏ j, (1/(t j:ℚ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg subset (fun t _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  exact mul_le_mul_of_nonneg_left grow (by positivity)

theorem shell_upper {Y : ℕ} (large : 18≤Y) (P : Finset ℕ)
    (band : ∀ q ∈ P, q.Prime ∧ 2*Y < q ∧ q≤Y^2) (T : Finset ((Fin 18 × Bool) → ℕ))
    (good : ∀ t ∈ T, Function.Injective t ∧ ∀ j, t j ∈ P) :
    let I := Ico (Y^4) (2*Y^4)
    let G := (range (2*Y^4)).filter (fun n => 18≤n ∧
      ∀ i < 18, ∀ q : ℕ, q.Prime → 34 < q → q∣n-i → q^2≤2*n)
    (∑ t ∈ T,(I.filter (fun n => ∀ j : Fin 18 × Bool, t j ∣ n-j.1.val)).card) ≤ 3^36 * G.card := by
  classical
  intro I G
  rw [incidences]
  have per (n : ℕ) (inside : n∈I) :
      (T.filter (fun t => ∀ j : Fin 18 × Bool, t j ∣ n-j.1.val)).card ≤
      if n∈G then 3^36 else 0 := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp inside
    obtain ⟨cap,cert⟩ := local_count large lo hi P band T good
    split_ifs with belongs
    · exact cap
    · by_contra! positive
      exact belongs (mem_filter.mpr ⟨mem_range.mpr hi,cert (card_pos.mp positive)⟩)
  have cover := Finset.sum_le_sum per
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at cover
  exact cover.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (card_le_card (fun n hn => (mem_filter.mp hn).2)))

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2.H1 := by
  rintro ⟨M,Z,Mpos,mass⟩ ⟨D,Dpos,hits⟩
  let C := M^36*D*3^36
  refine ⟨3*C+1,by omega,?_⟩
  intro L
  obtain ⟨Y,big,mean⟩ := hits (max (max Z 18) L)
  have large : 18≤Y := (le_max_right Z 18).trans ((le_max_left _ _).trans big)
  let P := (Ioc (2*Y) (Y^2)).filter Nat.Prime
  let T := (Fintype.piFinset (fun _ : Fin 18 × Bool => P)).filter Function.Injective
  let I := Ico (Y^4) (2*Y^4)
  let G := (range (2*Y^4)).filter (fun n => 18≤n ∧
    ∀ i < 18, ∀ q : ℕ, q.Prime → 34 < q → q∣n-i → q^2≤2*n)
  let H := ∑ t ∈ T,(I.filter (fun n => ∀ j : Fin 18 × Bool, t j ∣ n-j.1.val)).card
  let V : ℚ := ∑ t ∈ T, ∏ j, 1/(t j:ℚ)
  have sub : ∀ t ∈ T, Function.Injective t ∧ ∀ j, t j ∈ P := by
    intro t ht
    obtain ⟨mem,inj⟩ := mem_filter.mp ht
    exact ⟨inj,Fintype.mem_piFinset.mp mem⟩
  obtain ⟨S,inside,apart,weights⟩ := mass Y ((le_max_left Z 18).trans ((le_max_left _ _).trans big))
  have weight := harmonic_lower P S M inside apart weights
  change (1:ℚ) ≤ (M:ℚ)^36*V at weight
  change (Y:ℚ)^4*V ≤ (D:ℚ)*H at mean
  have upper : H ≤ 3^36*G.card := shell_upper large P (fun q qm => by
    obtain ⟨range,prime⟩ := mem_filter.mp qm
    exact ⟨prime,(mem_Ioc.mp range).1,(mem_Ioc.mp range).2⟩) T sub
  have scaled : (Y:ℚ)^4 ≤ (M:ℚ)^36*D*H := calc
    _ ≤ (Y:ℚ)^4*((M:ℚ)^36*V) := by simpa using mul_le_mul_of_nonneg_left weight (show 0≤(Y:ℚ)^4 by positivity)
    _ = (M:ℚ)^36*((Y:ℚ)^4*V) := by ring
    _ ≤ (M:ℚ)^36*((D:ℚ)*H) := mul_le_mul_of_nonneg_left mean (by positivity)
    _ = (M:ℚ)^36*D*H := by ring
  have lower : Y^4 ≤ C*G.card := calc
    _ ≤ M^36*D*H := by exact_mod_cast scaled
    _ ≤ M^36*D*(3^36*G.card) := Nat.mul_le_mul_left _ upper
    _ = _ := by dsimp [C]; ring
  have yp : 0 < Y^4 := pow_pos (by omega) _
  have y_le_power : Y ≤ Y^4 := Nat.le_self_pow (by decide) Y
  refine ⟨2*Y^4,by have := (le_max_right (max Z 18) L).trans big; omega,?_⟩
  change 2*Y^4 < (3*C+1)*G.card
  nlinarith

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R3
