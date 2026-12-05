import FormalConjectures.Paper.PartitionParity
import Mathlib

/-! Ahlgren's quantitative partition parity bound via a base case modulo
sixteen and one-prime refinements. The counting argument uses Euler's
pentagonal shifts. If the dilated Euler series times the partition series
has a zero in each block of m consecutive progression indices, a K by K
array forces at least K/(2m+3) distinct even partition values up to
(2d(m+1)K)^2, where d is the dilation.

For d = 16 Jacobi's identity gives triangular support for the Euler cube.
The convolution can only be supported at T_i + 4 T_j, which cannot equal
2 modulo 9. The short base certificate H1 is independently checked from
the merged Jacobi proof by @timlantin (A355870) and the merged partition
series inverse by @LordMike (Kolberg). The modular refinement H2 is left
for further work. -/

namespace OMA.R_PartitionParity_ahlgren_even_R3
open PowerSeries Finset Filter Asymptotics


private lemma pentagonWindow (k j : ℕ) (hj : j ≤ k) (z : ℤ) :
    pentagonal z ≤ pentagonal (-(k:ℤ))+j ↔ -(k:ℤ) ≤ z ∧ z ≤ (k:ℤ) := by
  have hk : 0 ≤ (k:ℤ) := by positivity
  have e := two_mul_natCast_pentagonal_neg (k:ℤ)
  have f := two_mul_natCast_pentagonal ((k:ℤ)+1)
  have gap : pentagonal (-(k:ℤ))+j < pentagonal ((k:ℤ)+1) := by
    zify [Nat.cast_add] at hj ⊢
    nlinarith
  have direct : pentagonal (k:ℤ) ≤ pentagonal (-(k:ℤ)) := by
    rcases hk.eq_or_lt with h | h
    · simp [← h]
    · exact (pentagonal_lt_pentagonal_neg h).le
  constructor
  · intro h
    constructor
    · by_contra! hl
      have step : z ≤ -((k:ℤ)+1) := by omega
      have anti := pentagonal_strictAntiOn.antitoneOn (show z ∈ Set.Iic 0 by simpa using (by omega : z ≤ 0))
        (show -((k:ℤ)+1) ∈ Set.Iic 0 by simp) step
      have g := pentagonal_lt_pentagonal_neg (show 0 < (k:ℤ)+1 by omega)
      omega
    · by_contra! hh
      have step : (k:ℤ)+1 ≤ z := by omega
      have inc := pentagonal_strictMonoOn.monotoneOn (show (k:ℤ)+1 ∈ Set.Ici 0 by change 0 ≤ (k:ℤ)+1; omega)
        (show z ∈ Set.Ici 0 by simpa using (by omega : 0 ≤ z)) step
      omega
  · rintro ⟨h1,h2⟩
    by_cases hz : 0 ≤ z
    · have inc := pentagonal_strictMonoOn.monotoneOn hz hk h2
      omega
    · have dec := pentagonal_strictAntiOn.antitoneOn (show -(k:ℤ) ≤ 0 by omega)
        (show z ≤ 0 by omega) h1
      omega

private lemma pentOne (z : ℤ) :
    coeff (pentagonal z) (pentagonalSeries (ZMod 2)) = 1 := by
  have nz : coeff (pentagonal z) (pentagonalSeries (ZMod 2)) ≠ 0 := by simp
  exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ nz

set_option maxHeartbeats 1400000 in
private lemma witnessAt (d r k j : ℕ) (hd : 0 < d) (hr : r < d) (hj : j ≤ k)
    (hn : coeff (d*(pentagonal (-(k:ℤ))+j)+r)
      (expand d hd.ne' (pentagonalSeries (ZMod 2)) *
      (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2))) = 0) :
    ∃ z ∈ Finset.Icc (-(k:ℤ)) (k:ℤ),
      Even (Nat.partitionNumber (d*(pentagonal (-(k:ℤ))+j)+r-d*pentagonal z)) := by
  classical
  let N := d*(pentagonal (-(k:ℤ))+j)+r
  let D := expand d hd.ne' (pentagonalSeries (ZMod 2))
  let S := (Finset.Icc (-(k:ℤ)) (k:ℤ)).image (fun z => d*pentagonal z)
  have sub : S ⊆ Finset.range (N+1) := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    have h := (pentagonWindow k j hj z).mpr (Finset.mem_Icc.mp hz)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.mul_le_mul_left d h).trans (Nat.le_add_right _ _)))
  have inS : ∀ a ∈ S, coeff a D = 1 := by
    intro a ha
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ha
    simp [D]
  have outS : ∀ a ∈ Finset.range (N+1), a ∉ S → coeff a D = 0 := by
    intro a ha hnot
    change coeff a (expand d _ _) = 0
    rw [coeff_expand]
    split_ifs with hd
    · apply coeff_pentagonalSeries_eq_zero (ZMod 2)
      rintro ⟨z,hz⟩
      apply hnot
      have hx := Nat.mul_div_cancel' hd
      have bound := Finset.mem_range.mp ha
      dsimp [N] at bound
      have eq : d*pentagonal z = a := by rw [hz]; exact hx
      have ple : pentagonal z ≤ pentagonal (-(k:ℤ))+j := by
        by_contra! h
        have lb := Nat.mul_le_mul_left d h
        rw [Nat.mul_succ] at lb
        omega
      exact Finset.mem_image.mpr ⟨z,Finset.mem_Icc.mpr ((pentagonWindow k j hj z).mp ple),eq⟩
    · rfl
  have count : S.card = 2*k+1 := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ (fun _ _ h => pentagonal_injective (Nat.eq_of_mul_eq_mul_left hd h)), Int.card_Icc]
    omega
  have identity := hn
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at identity
  simp only [PowerSeries.coeff_mk] at identity
  change ∑ a ∈ Finset.range (N+1), coeff a D * (Nat.partitionNumber (N-a) : ZMod 2) = 0 at identity
  rw [← Finset.sum_subset sub (fun a ha hnot => by rw [outS a ha hnot,zero_mul])] at identity
  by_contra! bad
  have all : ∀ a ∈ S, coeff a D * (Nat.partitionNumber (N-a) : ZMod 2) = 1 := by
    intro a ha
    rw [inS a ha,one_mul]
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    have odd := bad z hz
    apply (ZMod.natCast_eq_natCast_iff _ 1 2).mpr
    change _ % 2 = 1 % 2
    simpa [Nat.odd_iff, N] using (Nat.not_even_iff_odd.mp odd)
  rw [Finset.sum_congr rfl all,Finset.sum_const,nsmul_one,count] at identity
  have divides : 2 ∣ 2*k+1 := (ZMod.natCast_eq_zero_iff _ _).mp identity
  omega

private lemma genericLayerBound (d m K k j r : ℕ) (hd : 0 < d)
    (hk : k < (m+1)*K) (hj : j ≤ k) (hr : r < d) :
    d*(pentagonal (-(k:ℤ))+j)+r < (2*d*(m+1)*K)^2 := by
  have gp : pentagonal (-(k:ℤ))+j+1 ≤ 4*(k+1)^2 := by
    have g := two_mul_natCast_pentagonal_neg (k:ℤ)
    zify [Nat.cast_mul,Nat.cast_add,Nat.cast_pow] at hj ⊢
    nlinarith [sq_nonneg (k:ℤ)]
  have d2 : d ≤ d*d := Nat.le_mul_of_pos_left d hd
  have sq := Nat.pow_le_pow_left (show k+1 ≤ (m+1)*K by omega) 2
  calc
    d*(pentagonal (-(k:ℤ))+j)+r < d*(pentagonal (-(k:ℤ))+j+1) := by rw [Nat.mul_succ]; omega
    _ ≤ d*(4*(k+1)^2) := Nat.mul_le_mul_left _ gp
    _ ≤ (d*d)*(4*(((m+1)*K)^2)) := Nat.mul_le_mul d2 (Nat.mul_le_mul_left 4 sq)
    _ = (2*d*(m+1)*K)^2 := by ring

/-- Bounded gaps between zero coefficients in one progression imply a square-root
lower count of even partition values in that progression. -/
theorem boundedGapCount (d r m K : ℕ) (hd : 0 < d) (hr : r < d) (hm : 0 < m) (hK : 0 < K)
    (cover : ∀ B : ℕ, ∃ s < m, coeff (d*(B+s)+r)
      (expand d hd.ne' (pentagonalSeries (ZMod 2)) *
        (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2))) = 0) :
    K ≤ (2*(m+1)+1) * ((Finset.range ((2*d*(m+1)*K)^2)).filter
      (fun u => u%d = r ∧ Even u.partitionNumber)).card := by
  classical
  choose s hs hz using cover
  let k (a : ℕ) := m*K+a
  let base (a b : ℕ) := pentagonal (-(↑(k a):ℤ))+m*b
  let j (a b : ℕ) := m*b+s (base a b)
  let f (p : ℕ × ℕ) := d*(pentagonal (-(↑(k p.1):ℤ))+j p.1 p.2)+r
  let E := (Finset.range ((2*d*(m+1)*K)^2)).filter (fun u => u%d=r ∧ Even u.partitionNumber)
  let Z := Finset.Icc (-(↑((m+1)*K):ℤ)) (↑((m+1)*K):ℤ)
  let domain := (Finset.range K).product (Finset.range K)
  let grid := domain.image f
  let pairs := (E.product Z).image (fun p : ℕ × ℤ => p.1+d*pentagonal p.2)
  have jl (a b : ℕ) (hb : b < K) : j a b ≤ k a := by
    have h := Nat.mul_le_mul_left m (show b+1 ≤ K by omega)
    rw [Nat.mul_succ] at h
    have h0 := hs (base a b)
    dsimp [k,j]; omega
  have kl (a : ℕ) (ha : a < K) : k a < (m+1)*K := by dsimp [k]; rw [Nat.succ_mul]; omega
  have getB (a b : ℕ) : j a b / m = b := by
    dsimp [j]
    rw [add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (hs _),zero_add]
  have inject : Set.InjOn f (domain : Set (ℕ × ℕ)) := by
    rintro ⟨a,b⟩ hab ⟨c,e⟩ hce eq
    obtain ⟨_,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨_,he⟩ := Finset.mem_product.mp hce
    have jb := jl a b (Finset.mem_range.mp hb)
    have je := jl c e (Finset.mem_range.mp he)
    change d*(_+j a b)+r = d*(_+j c e)+r at eq
    have eq' : pentagonal (-(↑(k a):ℤ))+j a b = pentagonal (-(↑(k c):ℤ))+j c e :=
      Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel eq)
    have h₁ := ((pentagonWindow (k a) (j a b) jb (-(↑(k c):ℤ))).mp (by omega)).1
    have h₂ := ((pentagonWindow (k c) (j c e) je (-(↑(k a):ℤ))).mp (by omega)).1
    have kk : k a = k c := by omega
    have ac : a = c := by dsimp [k] at kk; omega
    subst c
    have jj : j a b = j a e := by omega
    exact Prod.ext rfl (by rw [← getB a b,← getB a e,jj])
  have sub : grid ⊆ pairs := by
    intro u hu
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    have kval := kl a (Finset.mem_range.mp ha)
    have jval := jl a b (Finset.mem_range.mp hb)
    have h0 := hz (base a b)
    have hzero : coeff (d*(pentagonal (-(↑(k a):ℤ))+j a b)+r)
        (expand d hd.ne' (pentagonalSeries (ZMod 2)) *
        (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2))) = 0 := by
      simpa [base,j,add_assoc] using h0
    obtain ⟨z,hz',he⟩ := witnessAt d r (k a) (j a b) hd hr jval hzero
    let v := f (a,b) - d*pentagonal z
    have bound := genericLayerBound d m K (k a) (j a b) r hd kval jval hr
    have pw := (pentagonWindow (k a) (j a b) jval z).mpr (Finset.mem_Icc.mp hz')
    have diff : v + d*pentagonal z = f (a,b) := by
      exact Nat.sub_add_cancel ((Nat.mul_le_mul_left d pw).trans (Nat.le_add_right _ r))
    have vm : v%d = r := by
      have e := congrArg (fun u : ℕ => u%d) diff
      simpa [f, Nat.mul_add_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr] using e
    have vE : v ∈ E := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) bound),vm,he⟩
    have zZ : z ∈ Z := by
      obtain ⟨lb,ub⟩ := Finset.mem_Icc.mp hz'
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact Finset.mem_image.mpr ⟨(v,z),Finset.mem_product.mpr ⟨vE,zZ⟩,diff⟩
  have gridcard : grid.card = K*K := (Finset.card_image_of_injOn inject).trans
    ((Finset.card_product (Finset.range K) (Finset.range K)).trans (by simp))
  have zcard : Z.card = 2*((m+1)*K)+1 := by dsimp only [Z]; rw [Int.card_Icc]; omega
  have pc : pairs.card ≤ E.card*(2*((m+1)*K)+1) := Finset.card_image_le.trans_eq
    ((Finset.card_product E Z).trans (by rw [zcard]))
  have total := (Finset.card_le_card sub).trans pc
  rw [gridcard] at total
  have inz : 2*((m+1)*K)+1 ≤ (2*(m+1)+1)*K := by
    calc 2*((m+1)*K)+1 ≤ 2*((m+1)*K)+K := Nat.add_le_add_left hK _
         _ = (2*(m+1)+1)*K := by ring
  have mul := total.trans (Nat.mul_le_mul_left E.card inz)
  rw [show E.card*((2*(m+1)+1)*K) = K*((2*(m+1)+1)*E.card) by ring] at mul
  exact Nat.le_of_mul_le_mul_left mul hK

open Real Asymptotics in
private lemma squareToReal (r d C Q : ℕ) (hC : 0 < C)
    (count : ∀ K : ℕ, 0 < K → K ≤ Q * ((Finset.range ((C*K)^2)).filter
       (fun u => u%d = r%d ∧ Even u.partitionNumber)).card) :
    (fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD d] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)) := by
  classical
  have cpos : 0 < (C:ℝ) := by exact_mod_cast hC
  refine Asymptotics.IsBigO.of_bound (2*(C:ℝ)*Q) ?_
  filter_upwards [eventually_ge_atTop ((C:ℝ)^2)] with X hX
  let K := ⌊Real.sqrt X / C⌋₊
  have hs0 := Real.sqrt_nonneg X
  have hs := Real.sq_sqrt (show 0 ≤ X by nlinarith [sq_nonneg (C:ℝ)])
  have hsc : (C:ℝ) ≤ Real.sqrt X := by simpa [abs_of_pos cpos] using Real.sqrt_le_sqrt hX
  have hK : 0 < K := by
    apply (show 1 ≤ K → 0 < K from id)
    apply Nat.le_floor
    rw [Nat.cast_one,le_div_iff₀ cpos,one_mul]
    exact hsc
  have hk1 : (K:ℝ) ≤ Real.sqrt X / C := Nat.floor_le (by positivity)
  have hk2 : Real.sqrt X / C < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have b := (le_div_iff₀ cpos).mp hk1
  have upper := (div_lt_iff₀ cpos).mp hk2
  have bound : ((C:ℝ)*K)^2 ≤ X := by
    have hmul := mul_self_le_mul_self (show 0 ≤ (K:ℝ)*C by positivity) b
    nlinarith
  let S : Set ℕ := {n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD d] ∧ Even (Nat.partitionNumber n)}
  let A := (Finset.range ((C*K)^2)).filter (fun u => u%d = r%d ∧ Even u.partitionNumber)
  have fin : S.Finite := (Set.finite_Iic ⌊X⌋₊).subset (fun u hu => Nat.le_floor hu.1)
  have hcount : A.card ≤ S.ncard := by
    rw [Set.ncard_eq_toFinset_card S fin]
    apply Finset.card_le_card
    intro u hu
    obtain ⟨hl,hm,he⟩ := Finset.mem_filter.mp hu
    have hu' : u ≤ (C*K)^2 := le_of_lt (Finset.mem_range.mp hl)
    have hur : (u:ℝ) ≤ ((C:ℝ)*K)^2 := by exact_mod_cast hu'
    exact fin.mem_toFinset.mpr ⟨hur.trans bound,hm,he⟩
  have hkn := (count K hK).trans (Nat.mul_le_mul_left Q hcount)
  have hkr : (K:ℝ) ≤ (Q:ℝ)*(S.ncard:ℝ) := by exact_mod_cast hkn
  have one : (1:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  change ‖Real.sqrt X‖ ≤ 2*(C:ℝ)*Q * ‖(S.ncard:ℝ)‖
  rw [Real.norm_of_nonneg hs0,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  nlinarith [mul_le_mul_of_nonneg_left hkr (by positivity : 0 ≤ 2*(C:ℝ)),
    mul_le_mul_of_nonneg_right one cpos.le]

open Asymptotics in
theorem boundedGapReal (d r m : ℕ) (hd : 0 < d) (hr : r < d) (hm : 0 < m)
    (cover : ∀ B : ℕ, ∃ s < m, coeff (d*(B+s)+r)
      (expand d hd.ne' (pentagonalSeries (ZMod 2)) *
        (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2))) = 0) :
    (fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD d] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)) := by
  apply squareToReal r d (2*d*(m+1)) (2*(m+1)+1) (by positivity)
  rw [Nat.mod_eq_of_lt hr]
  exact fun K hK => boundedGapCount d r m K hd hr hm hK cover


/-- One certified missing residue of the sixteenth Euler convolution. -/
def H1 : Prop :=
  ∀ n : ℕ, n%9 = 2 →
    coeff n (expand 16 (by decide) (pentagonalSeries (ZMod 2)) *
      (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2))) = 0

/-- Refinement of one already established progression by one prime.
Only moduli divisible by sixteen occur as the starting modulus. -/
def H2 : Prop :=
  ∀ t p r : ℕ, 0 < t → 16 ∣ t → p.Prime →
    ((fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD t] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ))) →
    ((fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD t*p] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)))
open Asymptotics in
theorem sixteen_of_certificate (h : H1) (r : ℕ) :
    (fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD 16] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)) := by
  have key := boundedGapReal 16 (r%16) 9 (by decide) (Nat.mod_lt _ (by decide)) (by decide) (by
    intro B
    refine ⟨(4*(11-((16*B+r%16)%9)))%9,Nat.mod_lt _ (by decide),h _ ?_⟩
    omega)
  simpa [Nat.ModEq] using key


private lemma restrictModulus (r d M : ℕ) (hd : d ∣ M)
    (h : (fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD M] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ))) :
    (fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD d] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)) := by
  apply h.trans
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun X => ?_)
  let S (t : ℕ) : Set ℕ := {n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD t] ∧ Even (Nat.partitionNumber n)}
  have fs : (S d).Finite := (Set.finite_Iic ⌊X⌋₊).subset (fun u hu => Nat.le_floor hu.1)
  have hsub : S M ⊆ S d := fun _ a => ⟨a.1,a.2.1.of_dvd hd,a.2.2⟩
  change ‖((S M).ncard:ℝ)‖ ≤ 1*‖((S d).ncard:ℝ)‖
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Set.ncard_le_ncard hsub fs

theorem main : H1 → H2 → type_of% @PartitionParity.ahlgren.even := by
  intro cert refinePrime r t ht
  have lift : ∀ m : ℕ, 0 < m → (fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD 16*m] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases h1 : m = 1
      · simpa [h1] using sixteen_of_certificate cert r
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have h2 := hp.two_le
      obtain ⟨a,ha⟩ := Nat.minFac_dvd m
      change m = p*a at ha
      have hapos : 0 < a := by
        by_contra! hh
        have az : a = 0 := by omega
        rw [az, Nat.mul_zero] at ha
        omega
      have halt : a < m := by
        rw [ha]
        have h := Nat.mul_le_mul_right a h2
        omega
      have z := refinePrime (16*a) p r (by positivity) (dvd_mul_right _ _) hp (ih a halt hapos)
      rwa [show 16*a*p = 16*m by rw [ha]; ring] at z
  exact restrictModulus r t (16*t) (dvd_mul_left _ _) (lift t ht)

/-- Given the base certificate, prime refinement is equivalent to the full claim. -/
theorem prime_refinement_iff (h : H1) : H2 ↔ type_of% @PartitionParity.ahlgren.even := by
  refine ⟨main h,?_⟩
  intro full t p r ht _ hp _
  exact full r (t*p) (Nat.mul_pos ht hp.pos)
end OMA.R_PartitionParity_ahlgren_even_R3
