import OMAReductions.R_oeis_a335226_R1

namespace OMA.R_oeis_a335226_R1_H2_R1
open OMA.S_oeis_a335226

private def ordered (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ (n-p).Prime ∧ n-p ≠ 2)

private def unordered (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ (n-p).Prime ∧ n-p ≠ 2 ∧ p ≤ n-p)

private def oriented (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ (n-p).Prime ∧ n-p ≠ 2 ∧ p % 4 = 1)

private theorem in_ordered {n p : ℕ} :
    p ∈ ordered n ↔ p ≤ n ∧ p.Prime ∧ p ≠ 2 ∧ (n-p).Prime ∧ n-p ≠ 2 := by
  simp [ordered, Nat.lt_succ_iff]

private theorem in_unordered {n p : ℕ} :
    p ∈ unordered n ↔ p ∈ ordered n ∧ p ≤ n-p := by
  simp [unordered, in_ordered, Nat.lt_succ_iff, and_assoc]

private theorem in_oriented {n p : ℕ} :
    p ∈ oriented n ↔ p ∈ ordered n ∧ p % 4 = 1 := by
  simp [oriented, in_ordered, Nat.lt_succ_iff, and_assoc]

private theorem flip_mem {n p : ℕ} (h : p ∈ ordered n) : n-p ∈ ordered n := by
  obtain ⟨hn,hp,hp2,hq,hq2⟩ := in_ordered.mp h
  exact in_ordered.mpr ⟨by omega,hq,hq2,by rwa [Nat.sub_sub_self hn],by rwa [Nat.sub_sub_self hn]⟩

/-- Counting both orders doubles the count, except for the single possible diagonal. -/
private theorem ordered_count (m : ℕ) :
    (ordered (2*m)).card + (if m.Prime ∧ m ≠ 2 then 1 else 0) = 2 * G (2*m) := by
  let n := 2*m
  let u := unordered n
  let v := u.image (fun p => n-p)
  have huv : u ∪ v = ordered n := by
    ext p
    rw [Finset.mem_union,Finset.mem_image]
    constructor
    · rintro (hp | ⟨q,hq,rfl⟩)
      · exact (in_unordered.mp hp).1
      · exact flip_mem (in_unordered.mp hq).1
    · intro hp
      have hn := (in_ordered.mp hp).1
      by_cases he : p ≤ n-p
      · exact Or.inl (in_unordered.mpr ⟨hp,he⟩)
      · exact Or.inr ⟨n-p,in_unordered.mpr ⟨flip_mem hp,by omega⟩,Nat.sub_sub_self hn⟩
  have hv : v.card = u.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    have hp' := (in_ordered.mp (in_unordered.mp hp).1).1
    have hq' := (in_ordered.mp (in_unordered.mp hq).1).1
    change n-p = n-q at he
    omega
  have hdiag (p : ℕ) : p ∈ u ∩ v ↔ p = m ∧ m.Prime ∧ m ≠ 2 := by
    rw [Finset.mem_inter,Finset.mem_image]
    constructor
    · rintro ⟨hp,q,hq,he⟩
      obtain ⟨hp,hle⟩ := in_unordered.mp hp
      obtain ⟨hq,hge⟩ := in_unordered.mp hq
      obtain ⟨hp0,hpp,hp2,_,_⟩ := in_ordered.mp hp
      have hq0 := (in_ordered.mp hq).1
      have hpm : p = m := by dsimp [n] at *; omega
      exact ⟨hpm,hpm ▸ hpp,hpm ▸ hp2⟩
    · rintro ⟨he,hp,hp2⟩
      subst p
      have hn : n-m = m := by dsimp [n]; omega
      have hm : m ∈ u := in_unordered.mpr
        ⟨in_ordered.mpr ⟨by dsimp [n]; omega,hp,hp2,by rwa [hn],by rwa [hn]⟩,by omega⟩
      exact ⟨hm,m,hm,hn⟩
  have hcard : (u ∩ v).card = if m.Prime ∧ m ≠ 2 then 1 else 0 := by
    by_cases h : m.Prime ∧ m ≠ 2
    · have he : u ∩ v = {m} := by ext p; simp [hdiag,h]
      simp [he,h]
    · have he : u ∩ v = ∅ := by ext p; simp [hdiag,h]
      simp [he,h]
  have h := Finset.card_union_add_card_inter u v
  rw [huv,hv,hcard] at h
  change (ordered n).card + _ = 2 * u.card
  omega

/-- A sum divisible by four has one and only one summand congruent to one modulo four. -/
private theorem oriented_count (m : ℕ) : G (4*m) = (oriented (4*m)).card := by
  let n := 4*m
  have residues (p : ℕ) (hp : p ∈ ordered n) :
      p % 4 = 1 ∧ (n-p) % 4 = 3 ∨ p % 4 = 3 ∧ (n-p) % 4 = 1 := by
    obtain ⟨hn,hp,hp2,hq,hq2⟩ := in_ordered.mp hp
    have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hqo := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    dsimp [n] at *
    omega
  change (unordered n).card = (oriented n).card
  refine Finset.card_bij' (fun p _ => if p % 4 = 1 then p else n-p)
    (fun q _ => min q (n-q)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨ho,_⟩ := in_unordered.mp hp
    rcases residues p ho with ⟨h1,_⟩ | ⟨h3,h1⟩
    · simp only [h1, if_true]
      exact in_oriented.mpr ⟨ho,h1⟩
    · rw [if_neg (by omega)]
      exact in_oriented.mpr ⟨flip_mem ho,h1⟩
  · intro q hq
    obtain ⟨ho,_⟩ := in_oriented.mp hq
    have hn := (in_ordered.mp ho).1
    by_cases hle : q ≤ n-q
    · rw [min_eq_left hle]
      exact in_unordered.mpr ⟨ho,hle⟩
    · rw [min_eq_right (by omega : n-q ≤ q)]
      exact in_unordered.mpr ⟨flip_mem ho,by omega⟩
  · intro p hp
    obtain ⟨ho,hle⟩ := in_unordered.mp hp
    have hn := (in_ordered.mp ho).1
    split
    · exact min_eq_left hle
    · rw [Nat.sub_sub_self hn,min_eq_right hle]
  · intro q hq
    obtain ⟨ho,h1⟩ := in_oriented.mp hq
    have hn := (in_ordered.mp ho).1
    by_cases hle : q ≤ n-q
    · rw [min_eq_left hle,if_pos h1]
    · have h3 : (n-q) % 4 = 3 := by rcases residues q ho with h | h <;> omega
      rw [min_eq_right (by omega : n-q ≤ q),if_neg (by omega),Nat.sub_sub_self hn]

/-- For prime m the diagonal (m,m) adds one to the ordered count. -/
def H1 : Prop := ∀ m : ℕ, 22564 < m → m.Prime →
    ((Finset.range (4*m+1)).filter
        (fun p => p.Prime ∧ p ≠ 2 ∧ (4*m-p).Prime ∧ 4*m-p ≠ 2 ∧ p % 4 = 1)).card
      ≤ ((Finset.range (2*m+1)).filter
        (fun p => p.Prime ∧ p ≠ 2 ∧ (2*m-p).Prime ∧ 2*m-p ≠ 2)).card + 1

/-- Composite m have no diagonal correction. -/
def H2 : Prop := ∀ m : ℕ, 22564 < m → ¬ m.Prime →
    ((Finset.range (4*m+1)).filter
        (fun p => p.Prime ∧ p ≠ 2 ∧ (4*m-p).Prime ∧ 4*m-p ≠ 2 ∧ p % 4 = 1)).card
      ≤ ((Finset.range (2*m+1)).filter
        (fun p => p.Prime ∧ p ≠ 2 ∧ (2*m-p).Prime ∧ 2*m-p ≠ 2)).card

theorem main : H1 → H2 → OMA.R_oeis_a335226_R1.H2 := by
  intro h1 h2 m hm
  by_contra hh
  have hlarge : 22564 < m := by omega
  have h := hm.2
  rw [oriented_count, ← ordered_count] at h
  by_cases hp : m.Prime
  · have hb := h1 m hlarge hp
    change (oriented (4*m)).card ≤ (ordered (2*m)).card + 1 at hb
    simp [hp,show m ≠ 2 by omega] at h
    omega
  · have hb := h2 m hlarge hp
    change (oriented (4*m)).card ≤ (ordered (2*m)).card at hb
    simp [hp] at h
    omega

end OMA.R_oeis_a335226_R1_H2_R1

