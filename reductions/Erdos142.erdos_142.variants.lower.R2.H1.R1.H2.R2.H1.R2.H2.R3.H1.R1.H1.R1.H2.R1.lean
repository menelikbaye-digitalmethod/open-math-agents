import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H1_R1
import Mathlib

/-!
# A short cyclic correlation test for extracting a three-free subset

For each residue mask, double-count the vertices and progressions retained by its translations.
The squared second moment of the slice sizes is an additive-collision statistic. Cauchy--Schwarz
and relative hypergraph alteration control this statistic by the square of the largest three-free
subset. The mask may itself contain progressions: their exact correlations are charged to the
numerical test. Every successful test with period at most the square root of the interval size
therefore pays for the original extraction bound.

In the residual problem every short mask fails. One case has an explicit short modulus at which
two samples from S collide more than twice as often as for a uniform residue; the other has the
uniform upper bound at every such modulus.

The translation argument extends the progression-free-mask construction in the R4 reduction
of lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2.H2. Relative alteration specializes the existing
Cross142.triple_alteration argument, as in lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R1.
-/

open Finset
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H1_R1_H2_R1
namespace CyclicSlice

theorem total_slice {m : ℕ} [NeZero m] (S : Finset ℕ) (D : Finset (ZMod m)) :
  let slice {m : ℕ} (A : Finset ℕ) (D : Finset (ZMod m)) (t : ZMod m) :=
    A.filter fun a : ℕ => (a : ZMod m) + t ∈ D
  ∑ t : ZMod m, (slice S D t).card = S.card * D.card := by
  intro slice
  classical
  have expand (t : ZMod m) : (slice S D t).card =
      ∑ a ∈ S, if (a : ZMod m)+t ∈ D then 1 else 0 :=
    (Finset.sum_boole (R := ℕ) _ _).symm
  simp_rw [expand]
  rw [sum_comm]
  have count (a : ℕ) :
      (∑ t : ZMod m, if (a : ZMod m)+t ∈ D then 1 else 0) = D.card := by
    calc _ = ∑ t : ZMod m, if t ∈ D then 1 else 0 := by
               apply Fintype.sum_equiv (Equiv.addLeft (a : ZMod m))
               intro t
               rfl
         _ = _ := by simp
  simp [count]

theorem total_triples {m : ℕ} [NeZero m] (N : ℕ) (S : Finset ℕ) (D : Finset (ZMod m)) :
  let triples (N : ℕ) (A : Finset ℕ) :=
    (A ×ˢ Icc 1 N).filter fun p => p.1 + p.2 ∈ A ∧ p.1 + 2*p.2 ∈ A
  let slice {m : ℕ} (A : Finset ℕ) (D : Finset (ZMod m)) (t : ZMod m) :=
    A.filter fun a : ℕ => (a : ZMod m) + t ∈ D
  let kernel {m : ℕ} (D : Finset (ZMod m)) (d : ZMod m) :=
    (D.filter fun x => x+d ∈ D ∧ x+2*d ∈ D).card
  ∑ t : ZMod m, (triples N (slice S D t)).card =
    ∑ p ∈ triples N S, kernel D (p.2 : ZMod m) := by
  intro triples slice kernel
  classical
  let keep (p : ℕ × ℕ) (y : ZMod m) :=
    y ∈ D ∧ y+(p.2 : ZMod m) ∈ D ∧ y+2*(p.2 : ZMod m) ∈ D
  have restrict (t : ZMod m) : triples N (slice S D t) = (triples N S).filter
      (fun p => keep p ((p.1 : ZMod m) + t)) := by
    ext ⟨a,d⟩
    simp only [triples, slice, mem_filter, mem_product, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, keep]
    simp only [add_right_comm (a : ZMod m) _ t]
    tauto
  have expand (t : ZMod m) : (triples N (slice S D t)).card =
      ∑ p ∈ triples N S, if keep p ((p.1 : ZMod m)+t) then 1 else 0 := by
    rw [restrict]
    exact (Finset.sum_boole (R := ℕ) _ _).symm
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  calc _ = ∑ t : ZMod m, if keep p t then 1 else 0 := by
             apply Fintype.sum_equiv (Equiv.addLeft (p.1 : ZMod m))
             intro t
             rfl
       _ = _ := by
         rw [sum_boole]
         change ((univ : Finset (ZMod m)).filter (keep p)).card = (D.filter _).card
         apply congrArg Finset.card
         ext x
         simp [keep]

/-- The one-colour relative form of Cross142.triple_alteration.
Deleting the starts of surviving triples gives a three-free subset of S.
The relative deletion argument also appears in Erdos142 lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R1. -/
theorem relative (N : ℕ) (S X : Finset ℕ) (hX : X ⊆ S) (hs : S ⊆ Icc 1 N) :
  let triples (N : ℕ) (A : Finset ℕ) :=
    (A ×ˢ Icc 1 N).filter fun p => p.1 + p.2 ∈ A ∧ p.1 + 2*p.2 ∈ A
  X.card^3 ≤ 64*(addRothNumber S)^2*(X.card+(triples N X).card) := by
  intro triples
  classical
  let edge (p : ℕ × ℕ) : Finset ℕ := {p.1,p.1+p.2,p.1+2*p.2}
  have unpack {a d : ℕ} (h : (a,d) ∈ triples N X) :
      a ∈ X ∧ d ∈ Icc 1 N ∧ a+d ∈ X ∧ a+2*d ∈ X := by
    simpa only [triples, mem_filter, mem_product, and_assoc] using h
  apply Cross142.triple_alteration X (triples N X) edge (addRothNumber S)
  · rintro ⟨a,d⟩ h x hx
    obtain ⟨ha,hd,hm,he⟩ := unpack h
    simp only [edge, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  · rintro ⟨a,d⟩ h
    obtain ⟨_,hd,_,_⟩ := unpack h
    have hd0 := (mem_Icc.mp hd).1
    change ({a,a+d,a+2*d} : Finset ℕ).card = 3
    rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
        card_insert_of_notMem (by simp only [mem_singleton]; omega), card_singleton]
  · intro V hV
    let bad := (triples N X).filter fun p => edge p ⊆ V
    let U := V \ bad.image Prod.fst
    have free : ThreeAPFree (U : Set ℕ) := by
      have avoid {a d : ℕ} (hd : 0 < d) (ha : a ∈ U) (hb : a+d ∈ U) (hc : a+2*d ∈ U) : False := by
        have va := (mem_sdiff.mp ha).1
        have vb := (mem_sdiff.mp hb).1
        have vc := (mem_sdiff.mp hc).1
        have bound := (mem_Icc.mp (hs (hX (hV vc)))).2
        have inside : (a,d) ∈ triples N X := by
          simp only [triples, mem_filter, mem_product, mem_Icc]
          exact ⟨⟨hV va,hd,by omega⟩,hV vb,hV vc⟩
        have e : (a,d) ∈ bad := mem_filter.mpr ⟨inside, by
          intro x hx
          simp only [edge,mem_insert,mem_singleton] at hx
          rcases hx with rfl|rfl|rfl <;> assumption⟩
        exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨(a,d),e,rfl⟩)
      intro x hx y hy z hz he
      change x ∈ U at hx
      change y ∈ U at hy
      change z ∈ U at hz
      rcases lt_trichotomy x y with h|h|h
      · exact False.elim (avoid (a:=x) (d:=y-x) (by omega) hx (by simpa [show x+(y-x)=y by omega] using hy)
          (by simpa [show x+2*(y-x)=z by omega] using hz))
      · exact h
      · exact False.elim (avoid (a:=z) (d:=y-z) (by omega) hz (by simpa [show z+(y-z)=y by omega] using hy)
          (by simpa [show z+2*(y-z)=x by omega] using hx))
    have ub : U.card ≤ addRothNumber S := free.le_addRothNumber ((sdiff_subset : U ⊆ V).trans (hV.trans hX))
    exact (card_le_card_sdiff_add_card (s:=V) (t:=bad.image Prod.fst)).trans
      (Nat.add_le_add ub card_image_le)

theorem mask_extraction {m : ℕ} [NeZero m] (N : ℕ) (S : Finset ℕ) (D : Finset (ZMod m))
    (hs : S ⊆ Icc 1 N) :
  let triples (N : ℕ) (A : Finset ℕ) :=
    (A ×ˢ Icc 1 N).filter fun p => p.1 + p.2 ∈ A ∧ p.1 + 2*p.2 ∈ A
  let slice {m : ℕ} (A : Finset ℕ) (D : Finset (ZMod m)) (t : ZMod m) :=
    A.filter fun a : ℕ => (a : ZMod m) + t ∈ D
  let kernel {m : ℕ} (D : Finset (ZMod m)) (d : ZMod m) :=
    (D.filter fun x => x+d ∈ D ∧ x+2*d ∈ D).card
  (∑ t : ZMod m, (slice S D t).card^2)^2 ≤
    64 * (addRothNumber S)^2 * (S.card*D.card) *
      (S.card*D.card + ∑ p ∈ triples N S, kernel D (p.2 : ZMod m)) := by
  intro triples slice kernel
  classical
  let T := slice S D
  have all := Finset.sum_le_sum (s:= (univ : Finset (ZMod m)))
    (fun t _ => relative N S (T t) (filter_subset _ _) hs)
  rw [← mul_sum, sum_add_distrib, total_triples, total_slice] at all
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (ZMod m))
    (r:=fun t => (T t).card^2) (f:=fun t => (T t).card) (g:=fun t => (T t).card^3)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun _ _ => le_of_eq (by ring))
  change _ ≤ (∑ t : ZMod m, (slice S D t).card) * _ at cs
  rw [total_slice] at cs
  exact cs.trans ((Nat.mul_le_mul_left _ all).trans_eq (by ring))

theorem extract_of_mask {N : ℕ} {A S : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hs : S ⊆ A) (ne : S.Nonempty) :
  let triples (N : ℕ) (A : Finset ℕ) :=
    (A ×ˢ Icc 1 N).filter fun p => p.1 + p.2 ∈ A ∧ p.1 + 2*p.2 ∈ A
  let slice {m : ℕ} (A : Finset ℕ) (D : Finset (ZMod m)) (t : ZMod m) :=
    A.filter fun a : ℕ => (a : ZMod m) + t ∈ D
  let kernel {m : ℕ} (D : Finset (ZMod m)) (d : ZMod m) :=
    (D.filter fun x => x+d ∈ D ∧ x+2*d ∈ D).card
  let volume {m : ℕ} (N : ℕ) (S : Finset ℕ) (D : Finset (ZMod m)) :=
    S.card*D.card * (S.card*D.card + ∑ e ∈ triples N S, kernel D (e.2 : ZMod m))
  let collisions {m : ℕ} [NeZero m] (S : Finset ℕ) (D : Finset (ZMod m)) :=
    ∑ t : ZMod m, (slice S D t).card^2
  let hasMask (N : ℕ) (A S : Finset ℕ) : Prop :=
    ∃ k : ℕ, (k+1)^2 ≤ N ∧ ∃ D : Finset (ZMod (k+1)), D.Nonempty ∧
      A.card^3 * volume N S D ≤ N * (collisions S D)^2
  hasMask N A S →
  ∃ U ⊆ S, U.Nonempty ∧ ThreeAPFree (U : Set ℕ) ∧ A.card^3 ≤ 64*N*U.card^2 := by
  intro triples slice kernel volume collisions hasMask test
  obtain ⟨k, _, D, dpos, h⟩ := test
  have vp : 0 < volume N S D := by
    have sd := Nat.mul_pos (card_pos.mpr ne) (card_pos.mpr dpos)
    exact Nat.mul_pos sd (Nat.add_pos_left sd _)
  have hb : (collisions S D)^2 ≤ 64*(addRothNumber S)^2*volume N S D := by
    simpa only [collisions, volume, Nat.mul_assoc] using mask_extraction N S D (hs.trans hA)
  have cap : A.card^3 ≤ 64*N*(addRothNumber S)^2 := by
    apply Nat.le_of_mul_le_mul_right (c:=volume N S D) _ vp
    exact h.trans ((Nat.mul_le_mul_left N hb).trans_eq (by ring))
  obtain ⟨U,hUS,hu,free⟩ := addRothNumber_spec S
  rw [← hu] at cap
  refine ⟨U,hUS,?_,free,cap⟩
  apply card_pos.mp
  by_contra! hempty
  have zero : U.card = 0 := by omega
  have impossible : A.card^3 ≤ 0 := cap.trans_eq (by simp [zero])
  exact (Nat.not_le_of_lt (pow_pos (card_pos.mpr (ne.mono hs)) 3)) impossible

end CyclicSlice

open CyclicSlice

/-- Short-period concentration with every mask test failing. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    N ^ 2 ≤ 4 * A.card ^ 3 →
    (rothNumberNat N)^2 < A.card*N →
    (N : ℝ) * Real.exp (-8*Real.sqrt (Real.log N)) < (A.card : ℝ) →
    let P (U : Finset ℕ) := (U ×ˢ Finset.Icc 1 N).filter (fun w => w.1+w.2 ∈ U ∧ w.1+2*w.2 ∈ U)
    ∀ S ⊆ A, S.Nonempty →
      (∀ T ⊆ A, T.Nonempty → (S.card+(P S).card)*T.card^3 ≤ (T.card+(P T).card)*S.card^3) →
      (∀ x ∈ S, S.card*((P S).filter (fun w => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2)).card
        ≤ 3*(P S).card+2*S.card) →
      ((S ×ˢ S).image (fun w => w.1+w.2)).card^2 ≤ N*S.card →
      (¬ (∃ X ⊆ S, X.Nonempty ∧
        ((X ×ˢ S).image (fun w => w.1+w.2)).card^9 ≤ N*S.card^2*X.card^6)) →
      let C (k : ℕ) (D : Finset (ZMod (k+1))) :=
        ∑ t : ZMod (k+1), (S.filter (fun x : ℕ => (x : ZMod (k+1))+t ∈ D)).card^2
      let V (k : ℕ) (D : Finset (ZMod (k+1))) := S.card*D.card*(S.card*D.card+
        ∑ e ∈ P S, (D.filter (fun x => x+(e.2 : ZMod (k+1)) ∈ D ∧ x+2*(e.2 : ZMod (k+1)) ∈ D)).card)
      (¬ ∃ k : ℕ, (k+1)^2 ≤ N ∧ ∃ D : Finset (ZMod (k+1)), D.Nonempty ∧
        A.card^3*V k D ≤ N*(C k D)^2) → (∃ k : ℕ, 2 ≤ k+1 ∧ (k+1)^2 ≤ N ∧ 2*S.card^2 < (k+1)*C k {0}) →
      ∃ U ⊆ S, U.Nonempty ∧ ThreeAPFree (U : Set ℕ) ∧ A.card^3 ≤ K*N*U.card^2

/-- All short residue collision counts are bounded by twice the uniform level. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    N ^ 2 ≤ 4 * A.card ^ 3 →
    (rothNumberNat N)^2 < A.card*N →
    (N : ℝ) * Real.exp (-8*Real.sqrt (Real.log N)) < (A.card : ℝ) →
    let P (U : Finset ℕ) := (U ×ˢ Finset.Icc 1 N).filter (fun w => w.1+w.2 ∈ U ∧ w.1+2*w.2 ∈ U)
    ∀ S ⊆ A, S.Nonempty →
      (∀ T ⊆ A, T.Nonempty → (S.card+(P S).card)*T.card^3 ≤ (T.card+(P T).card)*S.card^3) →
      (∀ x ∈ S, S.card*((P S).filter (fun w => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2)).card
        ≤ 3*(P S).card+2*S.card) →
      ((S ×ˢ S).image (fun w => w.1+w.2)).card^2 ≤ N*S.card →
      (¬ (∃ X ⊆ S, X.Nonempty ∧
        ((X ×ˢ S).image (fun w => w.1+w.2)).card^9 ≤ N*S.card^2*X.card^6)) →
      let C (k : ℕ) (D : Finset (ZMod (k+1))) :=
        ∑ t : ZMod (k+1), (S.filter (fun x : ℕ => (x : ZMod (k+1))+t ∈ D)).card^2
      let V (k : ℕ) (D : Finset (ZMod (k+1))) := S.card*D.card*(S.card*D.card+
        ∑ e ∈ P S, (D.filter (fun x => x+(e.2 : ZMod (k+1)) ∈ D ∧ x+2*(e.2 : ZMod (k+1)) ∈ D)).card)
      (¬ ∃ k : ℕ, (k+1)^2 ≤ N ∧ ∃ D : Finset (ZMod (k+1)), D.Nonempty ∧
        A.card^3*V k D ≤ N*(C k D)^2) → (¬ ∃ k : ℕ, 2 ≤ k+1 ∧ (k+1)^2 ≤ N ∧ 2*S.card^2 < (k+1)*C k {0}) →
      ∃ U ⊆ S, U.Nonempty ∧ ThreeAPFree (U : Set ℕ) ∧ A.card^3 ≤ K*N*U.card^2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H1_R1.H2 := by
  let triples (N : ℕ) (A : Finset ℕ) :=
    (A ×ˢ Icc 1 N).filter fun p => p.1 + p.2 ∈ A ∧ p.1 + 2*p.2 ∈ A
  let slice {m : ℕ} (A : Finset ℕ) (D : Finset (ZMod m)) (t : ZMod m) :=
    A.filter fun a : ℕ => (a : ZMod m) + t ∈ D
  let kernel {m : ℕ} (D : Finset (ZMod m)) (d : ZMod m) :=
    (D.filter fun x => x+d ∈ D ∧ x+2*d ∈ D).card
  let volume {m : ℕ} (N : ℕ) (S : Finset ℕ) (D : Finset (ZMod m)) :=
    S.card*D.card * (S.card*D.card + ∑ e ∈ triples N S, kernel D (e.2 : ZMod m))
  let collisions {m : ℕ} [NeZero m] (S : Finset ℕ) (D : Finset (ZMod m)) :=
    ∑ t : ZMod m, (slice S D t).card^2
  let hasMask (N : ℕ) (A S : Finset ℕ) : Prop :=
    ∃ k : ℕ, (k+1)^2 ≤ N ∧ ∃ D : Finset (ZMod (k+1)), D.Nonempty ∧
      A.card^3 * volume N S D ≤ N * (collisions S D)^2
  let concentrated (N : ℕ) (S : Finset ℕ) : Prop :=
    ∃ k : ℕ, 2 ≤ k+1 ∧ (k+1)^2 ≤ N ∧
      2*S.card^2 < (k+1) * collisions S ({0} : Finset (ZMod (k+1)))
  rintro ⟨K₁,h₁⟩ ⟨K₂,h₂⟩
  let K := max 64 (max K₁ K₂)
  refine ⟨K, ?_⟩
  intro N A hn hA hf hi hcard ht hsum hd hroth hlog
  dsimp only
  intro S hs sne hmin hdeg hsmall hanchor
  have lift {j : ℕ} (hj : j ≤ K)
      (ex : ∃ U ⊆ S, U.Nonempty ∧ ThreeAPFree (U : Set ℕ) ∧ A.card^3 ≤ j*N*U.card^2) :
      ∃ U ⊆ S, U.Nonempty ∧ ThreeAPFree (U : Set ℕ) ∧ A.card^3 ≤ K*N*U.card^2 := by
    obtain ⟨U,u,n,f,e⟩ := ex
    exact ⟨U,u,n,f,e.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj))⟩
  by_cases hit : hasMask N A S
  · exact lift (le_max_left ..) (extract_of_mask hA hs sne hit)
  by_cases bias : concentrated N S
  · exact lift ((le_max_left ..).trans (le_max_right ..))
      (h₁ N A hn hA hf hi hcard ht hsum hd hroth hlog S hs sne hmin hdeg hsmall hanchor hit bias)
  · exact lift ((le_max_right ..).trans (le_max_right ..))
      (h₂ N A hn hA hf hi hcard ht hsum hd hroth hlog S hs sne hmin hdeg hsmall hanchor hit bias)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H1_R1_H2_R1
