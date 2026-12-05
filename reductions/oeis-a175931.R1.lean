import OMAStatements.S_oeis_a175931
import Mathlib.Tactic

/-!
# Twin-prime partitions from sums of twin-prime centers

For fixed m the three adjacent partition counts come from the same set of
unordered center pairs summing to m. Unequal center pairs contribute twice to
the middle count and once to either neighbor. The only extra peripheral pair
can come from the twin-prime member 3. Thus two distinct unequal pairs exclude
each of the three possible plateaus touching the middle count.
-/
namespace OMA.R_oeis_a175931_R1
open OMA.S_oeis_a175931 Finset

/-- The initial interval through the last observed single-representation center sum. -/
def H1 : Prop := ∀ n : ℕ, n < 12269 →
  (n ∈ S ↔ n ∈ ({8,9,48,54,198,201,258,348,393,453,558,573,633,678,1623,2103} : Set ℕ))

/-- Every center sum from 4090 onward has two different representations by unequal centers. -/
def H2 : Prop := ∀ m : ℕ, 4090 ≤ m →
  ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧
    (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧
    (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

/-- Exact counts at the three adjacent indices, including the contribution from 3. -/
theorem threeCounts (m : ℕ) (hm : 2 ≤ m) :
  let center (u : ℕ) := 1 ≤ u ∧ (6*u-1).Prime ∧ (6*u+1).Prime
  let p := (range (m+1)).filter fun u => 2*u ≤ m ∧ center u ∧ center (m-u)
  let d := p.filter fun u => 2*u < m
  A129363 (3*m-1) = p.card + (if center (m-1) then 1 else 0) ∧
  A129363 (3*m) = p.card + d.card ∧
  A129363 (3*m+1) = p.card + (if center m then 1 else 0) := by
  let Center (u : ℕ) : Prop := 1 ≤ u ∧ (6*u-1).Prime ∧ (6*u+1).Prime
  letI (u : ℕ) : Decidable (Center u) := by dsimp [Center]; infer_instance

  have small_prime_dvd {q : ℕ} (hq : q.Prime) {p : ℕ} (hp : p ≠ 1) (h : p ∣ q) : q = p :=
    ((Nat.dvd_prime hq).mp h |>.resolve_left hp).symm

  have classify_pair {p : ℕ} (hp : p.Prime) (hq : (p+2).Prime) :
      p = 3 ∨ ∃ u, Center u ∧ p = 6*u-1 := by
    by_cases he : p = 3
    · exact Or.inl he
    right
    have h₁ : ¬ 2 ∣ p := by
      intro h
      have := small_prime_dvd hp (by decide : 2≠1) h
      subst p
      exact (by decide : ¬ Nat.Prime (2+2)) hq
    have h₂ : ¬ 3 ∣ p := fun h => he (small_prime_dvd hp (by decide) h)
    have h₃ : ¬ 3 ∣ p+2 := by
      intro h
      have := small_prime_dvd hq (by decide : 3≠1) h
      have := hp.two_le
      omega
    have hh : p % 6 = 5 := by
      have eq := Nat.mod_add_div p 6
      have bound := Nat.mod_lt p (by decide : 0 < 6)
      interval_cases h : p%6 <;> omega
    refine ⟨p/6+1,⟨by omega,?_,?_⟩,by omega⟩
    · convert hp using 1; omega
    · convert hq using 1; omega

  have classify {p : ℕ} (hp : IsTwinPrimeMember p) :
      p=3 ∨ ∃ u, Center u ∧ (p=6*u-1 ∨ p=6*u+1) := by
    obtain ⟨hp,h|⟨h₂,h⟩⟩ := hp
    · rcases classify_pair hp h with he|⟨u,hu,e⟩
      · exact Or.inl he
      · exact Or.inr ⟨u,hu,Or.inl e⟩
    · have hp' : (p-2+2).Prime := by simpa [Nat.sub_add_cancel h₂] using hp
      rcases classify_pair h hp' with he|⟨u,hu,e⟩
      · exact Or.inr ⟨1,by decide,Or.inl (by omega)⟩
      · have := hu.1
        exact Or.inr ⟨u,hu,Or.inr (by omega)⟩

  have lower_member {u : ℕ} (hu : Center u) : IsTwinPrimeMember (6*u-1) := by
    refine ⟨hu.2.1,Or.inl ?_⟩
    have := hu.1
    convert hu.2.2 using 1; omega

  have upper_member {u : ℕ} (hu : Center u) : IsTwinPrimeMember (6*u+1) := by
    refine ⟨hu.2.2,Or.inr ⟨by have := hu.1; omega,?_⟩⟩
    have := hu.1
    convert hu.2.1 using 1; omega

  let parts (n : ℕ) : Finset ℕ := (range (n+1)).filter fun p =>
    (p.Prime ∧ ((p+2).Prime ∨ (2≤p ∧ (p-2).Prime))) ∧
    ((2*n-p).Prime ∧ ((2*n-p+2).Prime ∨ (2≤2*n-p ∧ (2*n-p-2).Prime)))

  have mem_parts {n p : ℕ} : p ∈ parts n ↔
      p ≤ n ∧ IsTwinPrimeMember p ∧ IsTwinPrimeMember (2*n-p) := by
    simp [parts,IsTwinPrimeMember]

  have parts_card (n : ℕ) : A129363 n = (parts n).card := by
    classical
    dsimp only [A129363, parts, IsTwinPrimeMember]
    congr

  let pairs (m : ℕ) : Finset ℕ := (range (m+1)).filter fun u =>
    2*u ≤ m ∧ Center u ∧ Center (m-u)

  let strict (m : ℕ) : Finset ℕ := (pairs m).filter fun u => 2*u < m

  have mem_pairs {m u : ℕ} :
      u ∈ pairs m ↔ 2*u ≤ m ∧ Center u ∧ Center (m-u) := by
    simp only [pairs, mem_filter, mem_range]
    exact ⟨And.right, fun h => ⟨by have := h.1; omega,h⟩⟩

  have mem_strict {m u : ℕ} :
      u ∈ strict m ↔ 2*u < m ∧ Center u ∧ Center (m-u) := by
    simp only [strict, mem_filter, mem_pairs]
    constructor
    · rintro ⟨⟨_,ha,hb⟩,h⟩
      exact ⟨h,ha,hb⟩
    · rintro ⟨h,ha,hb⟩
      exact ⟨⟨h.le,ha,hb⟩,h⟩

  have three : IsTwinPrimeMember 3 := by unfold IsTwinPrimeMember; decide +kernel

  -- The three residue classes

  have minus_parts (m : ℕ) (hm : 2 ≤ m) :
      parts (3*m-1) = ((pairs m).image fun u => 6*u-1) ∪ (if Center (m-1) then {3} else ∅) := by
    ext p
    rw [mem_parts,mem_union]
    constructor
    · rintro ⟨hle,hp,hq⟩
      let q := 2*(3*m-1)-p
      change IsTwinPrimeMember q at hq
      have he : p+q=2*(3*m-1) := by dsimp [q]; omega
      have hpq : p ≤ q := by omega
      rcases classify hp with hp|⟨u,hu,eu⟩
      · rcases classify hq with hq|⟨v,hv,ev⟩
        · omega
        · have hv₀ := hv.1
          have heq : v=m-1 := by rcases ev with ev|ev <;> omega
          subst v
          right
          simpa [hv] using hp
      · rcases classify hq with hq|⟨v,hv,ev⟩
        · omega
        · have hu₀ := hu.1
          have hv₀ := hv.1
          rcases eu with eu|eu <;> rcases ev with ev|ev
          · left
            apply mem_image.mpr
            refine ⟨u,mem_pairs.mpr ⟨by omega, hu,?_⟩,eu.symm⟩
            convert hv using 1; omega
          · omega
          · omega
          · omega
    · rintro (hp|hp)
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
        obtain ⟨h,hu,hv⟩ := mem_pairs.mp hu
        have hu₀ := hu.1
        have hv₀ := hv.1
        refine ⟨by omega,lower_member hu,?_⟩
        convert lower_member hv using 1; omega
      · by_cases hc : Center (m-1)
        · simp [hc] at hp
          subst p
          refine ⟨by omega,three,?_⟩
          convert upper_member hc using 1; omega
        · simp [hc] at hp

  have middle_parts (m : ℕ) (hm : 2 ≤ m) :
      parts (3*m) = ((pairs m).image fun u => 6*u-1) ∪ ((strict m).image fun u => 6*u+1) := by
    ext p
    rw [mem_parts,mem_union]
    constructor
    · rintro ⟨hle,hp,hq⟩
      let q := 2*(3*m)-p
      change IsTwinPrimeMember q at hq
      have he : p+q=2*(3*m) := by dsimp [q]; omega
      have hpq : p ≤ q := by omega
      rcases classify hp with hp|⟨u,hu,eu⟩
      · rcases classify hq with hq|⟨v,hv,ev⟩
        · omega
        · have hv₀ := hv.1
          rcases ev with ev|ev <;> omega
      · rcases classify hq with hq|⟨v,hv,ev⟩
        · omega
        · have hu₀ := hu.1
          have hv₀ := hv.1
          rcases eu with eu|eu <;> rcases ev with ev|ev
          · omega
          · left
            apply mem_image.mpr
            refine ⟨u,mem_pairs.mpr ⟨by omega, hu,?_⟩,eu.symm⟩
            convert hv using 1; omega
          · right
            apply mem_image.mpr
            refine ⟨u,mem_strict.mpr ⟨by omega, hu,?_⟩,eu.symm⟩
            convert hv using 1; omega
          · omega
    · rintro (hp|hp)
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
        obtain ⟨h,hu,hv⟩ := mem_pairs.mp hu
        have hu₀ := hu.1
        have hv₀ := hv.1
        refine ⟨by omega,lower_member hu,?_⟩
        convert upper_member hv using 1; omega
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
        obtain ⟨h,hu,hv⟩ := mem_strict.mp hu
        have hu₀ := hu.1
        have hv₀ := hv.1
        refine ⟨by omega,upper_member hu,?_⟩
        convert lower_member hv using 1; omega

  have plus_parts (m : ℕ) (hm : 2 ≤ m) :
      parts (3*m+1) = ((pairs m).image fun u => 6*u+1) ∪ (if Center (m) then {3} else ∅) := by
    ext p
    rw [mem_parts,mem_union]
    constructor
    · rintro ⟨hle,hp,hq⟩
      let q := 2*(3*m+1)-p
      change IsTwinPrimeMember q at hq
      have he : p+q=2*(3*m+1) := by dsimp [q]; omega
      have hpq : p ≤ q := by omega
      rcases classify hp with hp|⟨u,hu,eu⟩
      · rcases classify hq with hq|⟨v,hv,ev⟩
        · omega
        · have hv₀ := hv.1
          have heq : v=m := by rcases ev with ev|ev <;> omega
          subst v
          right
          simpa [hv] using hp
      · rcases classify hq with hq|⟨v,hv,ev⟩
        · omega
        · have hu₀ := hu.1
          have hv₀ := hv.1
          rcases eu with eu|eu <;> rcases ev with ev|ev
          · omega
          · omega
          · omega
          · left
            apply mem_image.mpr
            refine ⟨u,mem_pairs.mpr ⟨by omega, hu,?_⟩,eu.symm⟩
            convert hv using 1; omega
    · rintro (hp|hp)
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
        obtain ⟨h,hu,hv⟩ := mem_pairs.mp hu
        have hu₀ := hu.1
        have hv₀ := hv.1
        refine ⟨by omega,upper_member hu,?_⟩
        convert upper_member hv using 1; omega
      · by_cases hc : Center (m)
        · simp [hc] at hp
          subst p
          refine ⟨by omega,three,?_⟩
          convert lower_member hc using 1; omega
        · simp [hc] at hp

  have imLow (f : Finset ℕ) : (f.image fun u => 6*u-1).card = f.card :=
    card_image_of_injOn (by intro a ha b hb h; dsimp at h; omega)
  have imHigh (f : Finset ℕ) : (f.image fun u => 6*u+1).card = f.card :=
    card_image_of_injOn (by intro a ha b hb h; dsimp at h; omega)

  have leftCount (m : ℕ) (hm : 2 ≤ m) :
      A129363 (3*m-1) = (pairs m).card + (if Center (m-1) then 1 else 0) := by
    rw [parts_card,minus_parts m hm,card_union_of_disjoint,imLow]
    · split <;> simp_all
    · apply Finset.disjoint_left.mpr
      intro x hx h
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      split at h <;> simp_all <;> omega

  have centerCount (m : ℕ) (hm : 2 ≤ m) :
      A129363 (3*m) = (pairs m).card + (strict m).card := by
    rw [parts_card,middle_parts m hm,card_union_of_disjoint,imLow,imHigh]
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,hv⟩ := mem_image.mp h
    omega

  have rightCount (m : ℕ) (hm : 2 ≤ m) :
      A129363 (3*m+1) = (pairs m).card + (if Center m then 1 else 0) := by
    rw [parts_card,plus_parts m hm,card_union_of_disjoint,imHigh]
    · split <;> simp_all
    · apply Finset.disjoint_left.mpr
      intro x hx h
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      split at h <;> simp_all <;> omega

  exact ⟨leftCount m hm,centerCount m hm,rightCount m hm⟩

theorem excludes {m n : ℕ} (hm : 2 ≤ m) (hl : 3*m-1 ≤ n) (hh : n ≤ 3*m+1)
    (h : ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧
    (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧
    (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime) : n ∉ S := by
  let center (u : ℕ) := 1 ≤ u ∧ (6*u-1).Prime ∧ (6*u+1).Prime
  let p := (range (m+1)).filter fun u => 2*u ≤ m ∧ center u ∧ center (m-u)
  let d := p.filter fun u => 2*u < m
  obtain ⟨lo,mid,hi⟩ := threeCounts m hm
  change A129363 (3*m-1) = p.card + (if center (m-1) then 1 else 0) at lo
  change A129363 (3*m) = p.card + d.card at mid
  change A129363 (3*m+1) = p.card + (if center m then 1 else 0) at hi
  obtain ⟨u,v,hd,hu,hv,h₁,h₂u,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  have pos (w : ℕ) (h : (6*w+1).Prime) : 1 ≤ w := by have := h.two_le; omega
  have iu : u ∈ d := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
    hu.le,⟨pos u h₂u,h₁,h₂u⟩,⟨by omega,h₃,h₄⟩⟩,hu⟩
  have iv : v ∈ d := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
    hv.le,⟨pos v h₆,h₅,h₆⟩,⟨by omega,h₇,h₈⟩⟩,hv⟩
  have hc : 2 ≤ d.card := by
    have sub : ({u,v} : Finset ℕ) ⊆ d := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption
    simpa [hd] using card_le_card sub
  have a : A129363 (3*m-1) < A129363 (3*m) := by split at lo <;> omega
  have b : A129363 (3*m+1) < A129363 (3*m) := by split at hi <;> omega
  rintro ⟨_,h,k⟩
  rcases (by omega : n = 3*m-1 ∨ n = 3*m ∨ n = 3*m+1) with e|e|e
  · have t : n+1=3*m := by omega
    rw [t,e] at k
    omega
  · subst n
    omega
  · have t : n-1=3*m := by omega
    rw [t,e] at h
    omega

private lemma tail (h₂ : H2) {n : ℕ} (hn : 12269 ≤ n) : n ∉ S := by
  let m := (n+1)/3
  have h : 4090 ≤ m := by dsimp [m]; omega
  exact excludes (by omega : 2 ≤ m) (by dsimp [m]; omega) (by dsimp [m]; omega) (h₂ m h)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a175931.main := by
  intro h₁ h₂
  ext n
  by_cases hn : n < 12269
  · exact h₁ n hn
  · have h := tail h₂ (by omega : 12269 ≤ n)
    constructor
    · exact fun b => False.elim (h b)
    · intro b
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at b
      omega

end OMA.R_oeis_a175931_R1
