import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R2
import Mathlib

/-! Thin the three pencils simultaneously. Each selected point removes at most six other points, so the retained density is at least one seventh of the original density. -/
namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R2_H2_R1


theorem pack {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (refl : ∀ a, r a a) (W : Finset α) (k : ℕ)
    (sym : ∀ x ∈ W, ∀ y ∈ W, r x y → r y x)
    (bound : ∀ a ∈ W, (W.filter (r a)).card ≤ k) :
    ∃ T ⊆ W, T.card * k ≥ W.card ∧ (T : Set α).Pairwise (fun a b => ¬ r a b) := by
  classical
  revert bound sym
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro sym bound
    by_cases h : W.Nonempty
    · obtain ⟨a, ha⟩ := h
      let V := W.filter (fun b => ¬ r a b)
      have sub : V ⊆ W := Finset.filter_subset _ _
      have miss : a ∉ V := by simp [V, refl]
      have strict : V ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun eq => miss (eq ▸ ha)⟩
      obtain ⟨T,hT,hs,hp⟩ := ih V strict
        (fun x hx y hy => sym x (sub hx) y (sub hy))
        (fun b hb => (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (bound b (sub hb)))
      have hnot : a ∉ T := fun ht => miss (hT ht)
      refine ⟨insert a T, Finset.insert_subset ha (hT.trans sub), ?_, ?_⟩
      · have part := Finset.card_filter_add_card_filter_not (s := W) (p := r a)
        have hb := bound a ha
        rw [Finset.card_insert_of_notMem hnot, Nat.succ_mul]
        dsimp [V] at hs
        omega
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with ex | tx
        · subst x
          rcases Finset.mem_insert.mp hy with ey | ty
          · exact (hxy ey.symm).elim
          · exact (Finset.mem_filter.mp (hT ty)).2
        · rcases Finset.mem_insert.mp hy with ey | ty
          · subst y
            exact fun hr => (Finset.mem_filter.mp (hT tx)).2 (sym x (sub (hT tx)) a ha hr)
          · exact hp tx ty hxy
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅, by simp, by simp, by simp⟩



theorem three {α β : Type*} [DecidableEq β] (W : Finset α)
    (f g h : α → β)
    (bf : ∀ a ∈ W, (W.filter (fun b => f a = f b)).card ≤ 3)
    (bg : ∀ a ∈ W, (W.filter (fun b => g a = g b)).card ≤ 3)
    (bh : ∀ a ∈ W, (W.filter (fun b => h a = h b)).card ≤ 3) :
    ∃ T ⊆ W, W.card ≤ T.card * 7 ∧
      Set.InjOn f T ∧ Set.InjOn g T ∧ Set.InjOn h T := by
  classical
  let r := fun a b => f a = f b ∨ g a = g b ∨ h a = h b
  have bound (a) (ha : a ∈ W) : (W.filter (r a)).card ≤ 7 := by
    let F := fun (u : α → β) => W.filter (fun b => u a = u b)
    have small (u : α → β) (hu : (F u).card ≤ 3) : ((F u).erase a).card ≤ 2 := by
      have mem : a ∈ F u := by simp [F, ha]
      have := Finset.card_erase_add_one mem
      omega
    let U := ((F f).erase a ∪ (F g).erase a) ∪ (F h).erase a
    have sub : W.filter (r a) ⊆ insert a U := by
      intro b hb
      by_cases e : b = a
      · simp [e]
      · obtain ⟨bw,br⟩ := Finset.mem_filter.mp hb
        simpa [U,F,e,bw,r,or_assoc] using br
    have hu := Finset.card_union_le ((F f).erase a ∪ (F g).erase a) ((F h).erase a)
    have huv := Finset.card_union_le ((F f).erase a) ((F g).erase a)
    have hi := Finset.card_insert_le a U
    have hx := Finset.card_le_card sub
    have hf := small f (bf a ha)
    have hg := small g (bg a ha)
    have hh := small h (bh a ha)
    dsimp [U] at hi hx
    omega
  obtain ⟨T,sub,sz,pair⟩ := pack r (fun _ => Or.inl rfl) W 7
    (by intro x _ y _; simp [r, eq_comm]) bound
  refine ⟨T,sub,sz,?_,?_,?_⟩
  · intro a ha b hb he; by_contra hn; exact pair ha hb hn (Or.inl he)
  · intro a ha b hb he; by_contra hn; exact pair ha hb hn (Or.inr (Or.inl he))
  · intro a ha b hb he; by_contra hn; exact pair ha hb hn (Or.inr (Or.inr he))
open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- With the focus excluded, each rich ray has at most three remaining points. -/
def H1 : Prop := ∀ (S W : Finset ℝ²) (q : ℝ²), W ⊆ S → q ∈ S →
    q ∉ W → NonCollinearFor 5 (S : Set ℝ²) →
    (∀ p ∈ W, line[ℝ,q,p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ a ∈ W, (W.filter (fun b => line[ℝ,q,a] = line[ℝ,q,b])).card ≤ 3

/-- Bounded-degree concentration in the case of three injective focal maps. -/
def H2 : Prop :=
  (∀ (S : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * D.card ≤ S.card * (S.card - 1)) →
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W.card →
      ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S → ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        Set.InjOn (fun p => line[ℝ, q1, p]) W →
        Set.InjOn (fun p => line[ℝ, q2, p]) W →
        Set.InjOn (fun p => line[ℝ, q3, p]) W →
        ∀ A0 : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A0, q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
          (η * (S.card : ℝ) - 3) * (W.card : ℝ) ≤ 4 * (A0.card : ℝ) →
        ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card


theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R2.H2 := by
  intro fibers inverse count η hη hη3
  obtain ⟨d,c,hc,N,hinv⟩ := inverse count (η/7) (by positivity) (by linarith)
  refine ⟨d,c,hc,N,?_⟩
  intro S W hn hws hnc hw q1 q2 q3 h1 h2 h3 htri rays stars
  dsimp only
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ A0 avoid mass t proj
  have ex1 : q1 ∉ W := fun h => (rays q1 h).1 (left_mem_affineSpan_pair ℝ _ _)
  have ex2 : q2 ∉ W := fun h => (rays q2 h).2.1 (left_mem_affineSpan_pair ℝ _ _)
  have ex3 : q3 ∉ W := fun h => (rays q3 h).2.2.1 (left_mem_affineSpan_pair ℝ _ _)
  obtain ⟨T,hT,hs,i1,i2,i3⟩ := three W (fun p => line[ℝ,q1,p]) (fun p => line[ℝ,q2,p])
    (fun p => line[ℝ,q3,p]) (fibers S W q1 hws h1 ex1 hnc (fun p hp => (rays p hp).2.2.2.1))
    (fibers S W q2 hws h2 ex2 hnc (fun p hp => (rays p hp).2.2.2.2.1))
    (fibers S W q3 hws h3 ex3 hnc (fun p hp => (rays p hp).2.2.2.2.2))
  have hsR : (W.card : ℝ) ≤ T.card * 7 := by exact_mod_cast hs
  have htW : (T.card : ℝ) ≤ W.card := by exact_mod_cast Finset.card_le_card hT
  have scale : η/7*(S.card:ℝ) ≤ η*S.card :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hm : (η/7*(S.card:ℝ)-3)*T.card ≤ 4*(A0.card:ℝ) := by
    by_cases hpos : 0 ≤ η*(S.card:ℝ)-3
    · exact (mul_le_mul (by linarith) htW (by positivity) hpos).trans mass
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by positivity)
  obtain ⟨F,hF,hd,hits⟩ := hinv S T hn (hT.trans hws) hnc (by linarith) q1 q2 q3 h1 h2 h3 htri
    (fun p hp => rays p (hT hp)) (fun p hp => by
      obtain ⟨A,hA,allA⟩ := stars p (hT hp)
      exact ⟨A,scale.trans hA,allA⟩) i1 i2 i3 A0 avoid hm t proj
  exact ⟨F,hF,hd,hits.trans (by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter (fun p : ℝ² => eval (fun i => p i) F = 0) hT)))⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R2_H2_R1
