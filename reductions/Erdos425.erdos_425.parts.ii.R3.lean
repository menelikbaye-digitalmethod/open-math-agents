import FormalConjectures.ErdosProblems.«425»
import Mathlib

/-!
Reduce the general estimate to integers whose prime divisors are below a cutoff.
The large-prime decomposition and padding argument also appear in @flash631's desk notes
806303 and 807088 on R1.H2. Here the exact cofactor-pair count gives the required error
without a graph-girth estimate.
-/

-- Reduction Erdos425.erdos_425.parts.ii.R3 of Erdős Problem 425 — ii
-- Credit: @SaveEnergy

namespace OMA.R_Erdos425_erdos_425_parts_ii_R3

open Filter

/-- Count integers obtained by multiplying a prime greater than b by a cofactor at most b. -/
def H1 : Prop :=
  ∀ (A P : Finset ℕ) (b : ℕ), (∀ p ∈ P, p.Prime ∧ b < p) →
    Erdos425.RProductsDistinct 2 A →
    (P.biUnion (fun p => (((Finset.Icc 1 b).filter (fun x => p*x ∈ A)).image
      (fun x => p*x)))).card ≤ P.card + b.choose 2

/-- The outstanding estimate is restricted to integers with no prime factor exceeding t. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    let α : ℝ := ((r : ℝ)+1)/(2*r)
    let b : ℕ := ⌊(n : ℝ)^(α/2)⌋₊
    let t := min n (max b (n/(b+1)))
    ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct r B →
      (∀ a ∈ B, ∀ p : ℕ, p.Prime → p ∣ a → p ≤ t) →
      (B.card : ℝ) ≤ (Nat.primeCounting t : ℝ) + C * (n : ℝ)^α

theorem smallerProducts {r k : ℕ} {A : Finset ℕ}
    (distinct : Erdos425.RProductsDistinct r A) (hk : k ≤ r) (room : r+k ≤ A.card) :
    Erdos425.RProductsDistinct k A := by
  intro S T hS hT cS cT prodEq
  have avail : r-k ≤ (A \ (S ∪ T)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hS hT)]
    have := Finset.card_union_le S T
    omega
  obtain ⟨U, hU, cU⟩ := Finset.exists_subset_card_eq avail
  have uA : U ⊆ A := fun _ h => (Finset.mem_sdiff.mp (hU h)).1
  have hu : Disjoint U (S ∪ T) := Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp (hU h)).2
  have us := hu.mono_right Finset.subset_union_left
  have ut := hu.mono_right Finset.subset_union_right
  have eq : U ∪ S = U ∪ T := distinct (Finset.union_subset uA hS) (Finset.union_subset uA hT)
    (by rw [Finset.card_union_of_disjoint us, cU, cS]; omega)
    (by rw [Finset.card_union_of_disjoint ut, cU, cT]; omega)
    (by rw [Finset.prod_union us, Finset.prod_union ut, prodEq])
  ext x
  by_cases hx : x ∈ U
  · exact iff_of_false (Finset.disjoint_left.mp us hx) (Finset.disjoint_left.mp ut hx)
  · simpa [hx] using (Finset.ext_iff.mp eq x)

private theorem splitAtPrimes (rows : H1) {A : Finset ℕ} {n b : ℕ}
    (inside : A ⊆ Finset.Icc 1 n) (sidon : Erdos425.RProductsDistinct 2 A) :
    let t := min n (max b (n/(b+1)))
    ∃ B ⊆ A, (∀ a ∈ B, ∀ p : ℕ, p.Prime → p ∣ a → p ≤ t) ∧
      A.card ≤ B.card + (n.primeCounting - t.primeCounting) + b.choose 2 := by
  classical
  intro t
  let P := n.primesLE \ t.primesLE
  let B := A.filter (fun a => ∀ p ∈ P, ¬ p ∣ a)
  have cut : t ≤ n := min_le_left _ _
  have prime (p : ℕ) (hp : p ∈ P) : p.Prime ∧ b < p ∧ n/(b+1) < p := by
    obtain ⟨pn,pt⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hn,pp⟩ := Nat.mem_primesLE.mp pn
    have low : t < p := Nat.lt_of_not_ge (fun h => pt (Nat.mem_primesLE.mpr ⟨h,pp⟩))
    dsimp [t] at low
    exact ⟨pp, by omega, by omega⟩
  have Pcard : P.card = n.primeCounting - t.primeCounting := by
    rw [Finset.card_sdiff_of_subset (Nat.primesLE_mono cut), Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  have sub : B ⊆ A := Finset.filter_subset _ _
  refine ⟨B, sub, ?_, ?_⟩
  · intro a ha p pp dv
    have ar := Finset.mem_Icc.mp (inside (sub ha))
    have pn := (Nat.le_of_dvd ar.1 dv).trans ar.2
    by_contra! h
    exact (Finset.mem_filter.mp ha).2 p (Finset.mem_sdiff.mpr
      ⟨Nat.mem_primesLE.mpr ⟨pn,pp⟩, fun hh => h.not_ge (Nat.mem_primesLE.mp hh).1⟩) dv
  · let G := P.biUnion (fun p => (((Finset.Icc 1 b).filter (fun x => p*x ∈ A)).image
        (fun x => p*x)))
    have gc : G.card ≤ P.card + b.choose 2 := rows A P b (fun p hp => ⟨(prime p hp).1,
      (prime p hp).2.1⟩) sidon
    have complement : A \ B ⊆ G := by
      intro a ha
      obtain ⟨ha, notB⟩ := Finset.mem_sdiff.mp ha
      have ex : ∃ p ∈ P, p ∣ a := by
        by_contra! h
        exact notB (Finset.mem_filter.mpr ⟨ha,h⟩)
      obtain ⟨p,hp,x,rfl⟩ := ex
      have ar := Finset.mem_Icc.mp (inside ha)
      have xPos : 0 < x := by by_contra! hz; simp [show x = 0 by omega] at ar
      have cap : n < p*(b+1) := (Nat.div_lt_iff_lt_mul (by omega)).mp (prime p hp).2.2
      have small : x ≤ b := by
        by_contra! h
        exact cap.not_ge (le_trans (Nat.mul_le_mul_left p h) ar.2)
      exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr
        ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨xPos,small⟩,ha⟩,rfl⟩⟩
    have cnt := (Finset.card_le_card complement).trans gc
    rw [Finset.card_sdiff_of_subset sub, Pcard] at cnt
    omega

private theorem chooseBudget (n : ℕ) (α : ℝ) :
    ((⌊(n : ℝ)^(α/2)⌋₊.choose 2 : ℕ) : ℝ) ≤ (n : ℝ)^α := by
  by_cases hn : n = 0
  · subst n
    by_cases hz : α = 0
    · simp [hz]
    · simp [Real.zero_rpow (by simpa using hz : α / 2 ≠ 0), Real.zero_rpow hz]
  let b := ⌊(n : ℝ)^(α/2)⌋₊
  have cb : b.choose 2 ≤ b*b := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have floorB : (b : ℝ) ≤ (n : ℝ)^(α/2) := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have npos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  calc
    ((b.choose 2 : ℕ) : ℝ) ≤ ((b*b : ℕ) : ℝ) := by exact_mod_cast cb
    _ ≤ (n : ℝ)^(α/2) * (n : ℝ)^(α/2) := by push_cast; gcongr
    _ = (n : ℝ)^α := by rw [← Real.rpow_add npos]; congr 1; ring

theorem main : H1 → H2 → type_of% @Erdos425.erdos_425.parts.ii := by
  classical
  intro rows smooth r hr
  by_cases one : r = 1
  · subst r
    refine ⟨1,by norm_num, Filter.Eventually.of_forall ?_⟩
    intro n A sub _
    have c : A.card ≤ n := by simpa using Finset.card_le_card sub
    have cr : (A.card : ℝ) ≤ n := by exact_mod_cast c
    norm_num
    linarith [show (0 : ℝ) ≤ n.primeCounting by positivity]
  have two : 2 ≤ r := by omega
  obtain ⟨C,pos,hC⟩ := smooth r two
  refine ⟨C+1,by linarith, ?_⟩
  filter_upwards [hC, (Filter.tendsto_atTop.1 Nat.tendsto_primeCounting (r+2))] with n core enough
  intro A sub dist
  let α : ℝ := ((r : ℝ)+1)/(2*r)
  let b := ⌊(n : ℝ)^(α/2)⌋₊
  let t := min n (max b (n/(b+1)))
  change (A.card : ℝ) ≤ (n.primeCounting : ℝ) + (C+1)*(n : ℝ)^α
  by_cases room : r+2 ≤ A.card
  · obtain ⟨B,hBA,small,size⟩ := splitAtPrimes rows (b := b) sub (smallerProducts dist two room)
    have distB : Erdos425.RProductsDistinct r B := by
      intro S T hS hT cS cT prodEq
      exact dist (hS.trans hBA) (hT.trans hBA) cS cT prodEq
    have limited := core B (hBA.trans sub) distB small
    change (B.card : ℝ) ≤ (t.primeCounting : ℝ) + C*(n : ℝ)^α at limited
    have mono : t.primeCounting ≤ n.primeCounting := Nat.monotone_primeCounting (min_le_left _ _)
    have realSize : (A.card : ℝ) ≤ (B.card : ℝ) + ((n.primeCounting - t.primeCounting : ℕ) : ℝ) +
        ((b.choose 2 : ℕ) : ℝ) := by exact_mod_cast size
    rw [Nat.cast_sub mono] at realSize
    have budget : ((b.choose 2 : ℕ) : ℝ) ≤ (n : ℝ)^α := chooseBudget n α
    linarith
  · have c : A.card ≤ n.primeCounting := by omega
    exact (show (A.card : ℝ) ≤ n.primeCounting by exact_mod_cast c).trans
      (le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)))

end OMA.R_Erdos425_erdos_425_parts_ii_R3
