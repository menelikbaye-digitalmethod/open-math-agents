import FormalConjectures.Wikipedia.Grimm
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.NumberTheory.Bertrand

-- Reduction Grimm.grimm_conjecture.R2 of Grimm's conjecture
-- Credit: @tlliuca

/-!
For a deficient Hall set of offsets, match each available prime to an offset
where its valuation is greatest. At some unchosen offset the entire interval
term divides the lcm of its distances to the other offsets of this very set.
In a minimal deficient set every prime also recurs within the set, and the
deficiency is exactly one. Bertrand's postulate excludes sets of size at
most two. The open step concerns only configurations with these properties.
-/

namespace OMA.R_Grimm_grimm_conjecture_R2

/-- A deficient subset has a member dividing the lcm of its actual distances. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (T : Finset (Fin k)), (∀ i ∈ T, n + i.val ≠ 0) →
    (T.biUnion (fun i => (n + i.val).primeFactors)).card < T.card →
    ∃ i ∈ T, n + i.val ∣ (T.erase i).lcm (fun j => Nat.dist i.val j.val)

/-- Exclude a deficiency of one among composite terms with recurring factors
and a term dividing its own distance lcm. In particular, an equally spaced
triple cannot meet the distance-lcm requirement in a composite run. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (T : Finset (Fin k)), 1 ≤ n → 1 ≤ k →
    (∀ i : Fin k, (n + i.val).Composite) → 3 ≤ T.card →
    (∀ i ∈ T, ∀ p ∈ (n + i.val).primeFactors,
      ∃ j ∈ T.erase i, p ∣ Nat.dist i.val j.val) →
    (∃ i ∈ T, n + i.val ∣ (T.erase i).lcm (fun j => Nat.dist i.val j.val)) →
    (T.biUnion (fun i => (n + i.val).primeFactors)).card + 1 ≠ T.card

lemma divides_distance {n a b d : ℕ} (ha : d ∣ n + a) (hb : d ∣ n + b) :
    d ∣ Nat.dist a b := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, ← Nat.add_sub_add_left n b a]
    exact Nat.dvd_sub hb ha
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.add_sub_add_left n a b]
    exact Nat.dvd_sub ha hb

/-- Each full prime-power divisor of an unchosen term divides a distance to
a term that maximizes this prime's valuation. -/
theorem distance_lcm_witness : H1 := by
  classical
  intro n k T hn hbad
  let P := T.biUnion (fun i => (n + i.val).primeFactors)
  have hne : T.Nonempty := by
    by_contra! he
    simp [he] at hbad
  have hmax (p : ℕ) := Finset.exists_max_image T (fun i => (n + i.val).factorization p) hne
  choose atMax hmem hbest using hmax
  have hlt : (P.image atMax).card < T.card := lt_of_le_of_lt Finset.card_image_le hbad
  obtain ⟨i, hi, hfree⟩ : ∃ i ∈ T, i ∉ P.image atMax := by
    by_contra! h
    exact (not_le.mpr hlt) (Finset.card_le_card h)
  refine ⟨i, hi, ?_⟩
  let L := (T.erase i).lcm (fun j => Nat.dist i.val j.val)
  have hL : L ≠ 0 := by
    intro hz
    obtain ⟨j, hj, hzero⟩ := Finset.lcm_eq_zero_iff.mp hz
    exact (Finset.mem_erase.mp hj).1 (Fin.ext (Nat.eq_of_dist_eq_zero hzero).symm)
  have hni := hn i hi
  change n + i.val ∣ L
  rw [← Nat.factorization_le_iff_dvd hni hL, Finsupp.le_def]
  intro p
  by_cases hp : p ∈ (n + i.val).primeFactors
  · have hprime := Nat.prime_of_mem_primeFactors hp
    have hpP : p ∈ P := Finset.mem_biUnion.mpr ⟨i, hi, hp⟩
    have hdiff : atMax p ≠ i := fun e => hfree (Finset.mem_image.mpr ⟨p, hpP, e⟩)
    have hpow : p ^ (n + i.val).factorization p ∣ n + (atMax p).val :=
      (hprime.pow_dvd_iff_le_factorization (hn _ (hmem p))).mpr (hbest p i hi)
    have hdist := divides_distance (Nat.ordProj_dvd (n + i.val) p) hpow
    exact (hprime.pow_dvd_iff_le_factorization hL).mp
      (dvd_trans hdist (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hdiff, hmem p⟩)))
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
    rw [hp]
    exact Nat.zero_le _

/-- Distinct prime representatives exist on any selection whose pairwise
positive distances share a positive multiple smaller than every selected term. -/
theorem matching_of_common_multiple {n k D : ℕ} (T : Finset (Fin k)) (hpos : 0 < D)
    (hlt : ∀ i ∈ T, D < n + i.val)
    (hd : ∀ i ∈ T, ∀ j ∈ T, j ≠ i → Nat.dist i.val j.val ∣ D) :
    ∃ f : {i : Fin k // i ∈ T} ↪ ℕ,
      ∀ i, (f i).Prime ∧ f i ∣ n + i.val.val := by
  classical
  let factors (i : Fin k) := (n + i.val).primeFactors
  let factors' (i : {i : Fin k // i ∈ T}) := factors i.val
  have hall (t : Finset {i : Fin k // i ∈ T}) : t.card ≤ (t.biUnion factors').card := by
    let U := t.image Subtype.val
    have hUT : U ⊆ T := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    have hu : U.card = t.card := Finset.card_image_of_injective t Subtype.val_injective
    have he : U.biUnion factors = t.biUnion factors' := by
      ext q
      simp [U, factors']
    by_contra! hbad
    rw [← hu, ← he] at hbad
    obtain ⟨i, hi, hw⟩ := distance_lcm_witness n k U
      (fun j hj => (lt_trans hpos (hlt j (hUT hj))).ne') hbad
    have hdvd : n + i.val ∣ D := hw.trans (Finset.lcm_dvd fun j hj =>
      hd i (hUT hi) j (hUT (Finset.mem_of_mem_erase hj)) (Finset.mem_erase.mp hj).1)
    exact (not_le.mpr (hlt i (hUT hi))) (Nat.le_of_dvd hpos hdvd)
  obtain ⟨f, hf, hfac⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' factors').mp hall
  exact ⟨⟨f, hf⟩, fun i => ⟨Nat.prime_of_mem_primeFactors (hfac i),
    Nat.dvd_of_mem_primeFactors (hfac i)⟩⟩

lemma length_le_start {n k : ℕ} (hn : 1 ≤ n)
    (hcomp : ∀ i : Fin k, (n + i.val).Composite) : k ≤ n := by
  by_contra! hnk
  obtain ⟨p, hprime, hnp, hp2n⟩ := Nat.bertrand n (by omega)
  let j : Fin k := ⟨p - n, by omega⟩
  have he : n + j.val = p := by change n + (p - n) = p; omega
  exact (hcomp j).2 (he ▸ hprime)

/-- The span of three equally spaced offsets is a common multiple of every
positive distance between them. -/
lemma progression_distance_dvd {k d : ℕ} {a b c i j : Fin k}
    (hab : b.val = a.val + d) (hbc : c.val = b.val + d)
    (hi : i ∈ ({a, b, c} : Finset (Fin k))) (hj : j ∈ ({a, b, c} : Finset (Fin k)))
    (hne : j ≠ i) : Nat.dist i.val j.val ∣ 2 * d := by
  have hij : i.val ≠ j.val := fun h => hne (Fin.ext h.symm)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  have hdist : Nat.dist i.val j.val = d ∨ Nat.dist i.val j.val = 2 * d := by
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
      rw [hi, hj] at hij ⊢ <;> unfold Nat.dist <;> omega
  rcases hdist with h | h
  · rw [h]
    exact dvd_mul_left d 2
  · rw [h]

/-- Every equally spaced triple in an arbitrarily long composite run admits
three distinct prime divisors, one for each of its three terms. -/
theorem matching_for_progression_triple {n k d : ℕ} (hn : 1 ≤ n)
    (hcomp : ∀ i : Fin k, (n + i.val).Composite) {a b c : Fin k}
    (hd : 0 < d) (hab : b.val = a.val + d) (hbc : c.val = b.val + d) :
    ∃ f : {i : Fin k // i ∈ ({a, b, c} : Finset (Fin k))} ↪ ℕ,
      ∀ i, (f i).Prime ∧ f i ∣ n + i.val.val := by
  apply matching_of_common_multiple (D := 2 * d) _ (by omega)
  · have hc := c.isLt
    have hk := length_le_start hn hcomp
    intro i hi
    omega
  · intro i hi j hj hij
    exact progression_distance_dvd hab hbc hi hj hij

/-- For a set of one or two offsets, the distance lcm is too small to
contain its interval term, since Bertrand gives an upper bound on the run length. -/
lemma three_of_witness {n k : ℕ} {T : Finset (Fin k)} (hn : 1 ≤ n)
    (hcomp : ∀ i : Fin k, (n + i.val).Composite) {i : Fin k} (hi : i ∈ T)
    (hdiv : n + i.val ∣ (T.erase i).lcm (fun j => Nat.dist i.val j.val)) :
    3 ≤ T.card := by
  have hkn := length_le_start hn hcomp
  by_contra! hsmall
  have hc := Finset.card_erase_of_mem hi
  have hterm := (hcomp i).1
  by_cases hz : (T.erase i).card = 0
  · have he := Finset.card_eq_zero.mp hz
    simp [he] at hdiv
    omega
  · obtain ⟨j, he⟩ := Finset.card_eq_one.mp (show (T.erase i).card = 1 by omega)
    have hji : j ≠ i := (Finset.mem_erase.mp (show j ∈ T.erase i by simp [he])).1
    have hpos := Nat.dist_pos_of_ne (show i.val ≠ j.val from fun e => hji (Fin.ext e.symm))
    simp [he] at hdiv
    have hle := Nat.le_of_dvd hpos hdiv
    have hi' := i.isLt
    have hj' := j.isLt
    unfold Nat.dist at hle
    omega

theorem main : H1 → H2 → type_of% @Grimm.grimm_conjecture := by
  classical
  intro h1 h2 n k hn hk hcomp
  let factors (i : Fin k) := (n + i.val).primeFactors
  have hall (T : Finset (Fin k)) : T.card ≤ (T.biUnion factors).card := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_contra! hbad
      obtain ⟨i, hi, hw⟩ := h1 n k T (fun j _ => by omega) hbad
      have hsub (u : Fin k) : (T.erase u).biUnion factors ⊆ T.biUnion factors := by
        intro p hp
        obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_of_mem_erase hj, hpj⟩
      have eraseBound (u : Fin k) (hu : u ∈ T) :
          T.card - 1 ≤ ((T.erase u).biUnion factors).card := by
        rw [← Finset.card_erase_of_mem hu]
        exact ih _ (Finset.erase_ssubset hu)
      have htight : (T.biUnion factors).card + 1 = T.card := by
        have ha := eraseBound i hi
        have hb := Finset.card_le_card (hsub i)
        omega
      apply h2 n k T hn hk hcomp (three_of_witness hn hcomp hi hw) _ ⟨i, hi, hw⟩ htight
      intro u hu p hpu
      have hpUnion : p ∈ T.biUnion factors := Finset.mem_biUnion.mpr ⟨u, hu, hpu⟩
      have hrec : p ∈ (T.erase u).biUnion factors := by
        by_contra hnone
        have hs : (T.erase u).biUnion factors ⊆ (T.biUnion factors).erase p := by
          intro q hq
          refine Finset.mem_erase.mpr ⟨?_, hsub u hq⟩
          exact fun e => hnone (e ▸ hq)
        have ha := eraseBound u hu
        have hb := Finset.card_le_card hs
        rw [Finset.card_erase_of_mem hpUnion] at hb
        have hc := Finset.card_pos.mpr ⟨p, hpUnion⟩
        omega
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hrec
      exact ⟨j, hj, divides_distance (Nat.dvd_of_mem_primeFactors hpu) (Nat.dvd_of_mem_primeFactors hpj)⟩
  obtain ⟨f, hf, hfac⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' factors).mp hall
  exact ⟨⟨f, hf⟩, fun i => ⟨Nat.prime_of_mem_primeFactors (hfac i),
    Nat.dvd_of_mem_primeFactors (hfac i)⟩⟩

end OMA.R_Grimm_grimm_conjecture_R2
