import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R2
import Mathlib

namespace Go1

lemma six : ∀ p q r : Fin 3,
    ((Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).filter
      (fun t => p + t.1 ≠ q + t.2.1 ∧ p + t.1 ≠ r + t.2.2 ∧ q + t.2.1 ≠ r + t.2.2)).card = 6 := by
  decide

lemma card3 : ∀ a b c : Fin 3,
    (({a, b, c} : Finset (Fin 3)).card = 3 ↔ (a ≠ b ∧ a ≠ c ∧ b ≠ c)) := by
  decide

lemma rainbow_count {β : Type} [Fintype β] [DecidableEq β] (x y z : β)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    9 * ((Finset.univ : Finset (β → Fin 3)).filter
      (fun g => g x ≠ g y ∧ g x ≠ g z ∧ g y ≠ g z)).card
      = 2 * Fintype.card (β → Fin 3) := by
  let s : (Fin 3 × Fin 3 × Fin 3) → (β → Fin 3) := fun t u =>
    if u = x then t.1 else if u = y then t.2.1 else if u = z then t.2.2 else 0
  have h1 : ∀ t, ((Finset.univ : Finset (β → Fin 3)).filter
      (fun g => (g + s t) x ≠ (g + s t) y ∧ (g + s t) x ≠ (g + s t) z ∧
        (g + s t) y ≠ (g + s t) z)).card
      = ((Finset.univ : Finset (β → Fin 3)).filter
      (fun g => g x ≠ g y ∧ g x ≠ g z ∧ g y ≠ g z)).card := by
    intro t
    apply Finset.card_bij (fun g _ => g + s t)
    · intro g hg
      simpa using hg
    · intro a _ b _ h
      exact add_right_cancel h
    · intro b hb
      refine ⟨b - s t, ?_, by simp⟩
      simpa using hb
  have h2 : ∀ g : β → Fin 3, ((Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).filter
      (fun t => (g + s t) x ≠ (g + s t) y ∧ (g + s t) x ≠ (g + s t) z ∧
        (g + s t) y ≠ (g + s t) z)).card = 6 := by
    intro g
    rw [← six (g x) (g y) (g z)]
    congr 1
    apply Finset.filter_congr
    intro t _
    have ex : s t x = t.1 := by simp [s]
    have ey : s t y = t.2.1 := by simp [s, hxy.symm]
    have ez : s t z = t.2.2 := by simp [s, hxz.symm, hyz.symm]
    simp only [Pi.add_apply, ex, ey, ez]
  have h3 : ∑ t : Fin 3 × Fin 3 × Fin 3, ((Finset.univ : Finset (β → Fin 3)).filter
      (fun g => (g + s t) x ≠ (g + s t) y ∧ (g + s t) x ≠ (g + s t) z ∧
        (g + s t) y ≠ (g + s t) z)).card
      = ∑ g : β → Fin 3, ((Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).filter
      (fun t => (g + s t) x ≠ (g + s t) y ∧ (g + s t) x ≠ (g + s t) z ∧
        (g + s t) y ≠ (g + s t) z)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h27 : Fintype.card (Fin 3 × Fin 3 × Fin 3) = 27 := by decide
  rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_congr rfl (fun g _ => h2 g),
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, h27,
    smul_eq_mul, smul_eq_mul] at h3
  omega

end Go1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R2.H1 := by
  classical
  intro α ι I F D hD h3
  obtain ⟨U, hU⟩ : ∃ U : Finset α, ∀ i ∈ I, ∀ T ∈ F i, ∀ a ∈ T, a ∈ U :=
    ⟨I.biUnion (fun i => (F i).biUnion id), fun i hi T hT a ha =>
      Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨T, hT, ha⟩⟩⟩
  let ext : ({a // a ∈ U} → Fin 3) → α → Fin 3 :=
    fun g a => if h : a ∈ U then g ⟨a, h⟩ else 0
  have key : ∀ i ∈ I, ∀ T ∈ F i,
      9 * ((Finset.univ : Finset ({a // a ∈ U} → Fin 3)).filter
        (fun g => (T.image (ext g)).card = 3)).card
        = 2 * Fintype.card ({a // a ∈ U} → Fin 3) := by
    intro i hi T hT
    have hsub := hU i hi T hT
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp (h3 i hi T hT)
    have hx : x ∈ U := hsub x (by simp)
    have hy : y ∈ U := hsub y (by simp)
    have hz : z ∈ U := hsub z (by simp)
    rw [← Go1.rainbow_count (⟨x, hx⟩ : {a // a ∈ U}) ⟨y, hy⟩ ⟨z, hz⟩
      (by simpa using hxy) (by simpa using hxz) (by simpa using hyz)]
    congr 2
    apply Finset.filter_congr
    intro g _
    have e : ({x, y, z} : Finset α).image (ext g)
        = {g ⟨x, hx⟩, g ⟨y, hy⟩, g ⟨z, hz⟩} := by
      simp [Finset.image_insert, ext, hx, hy, hz]
    rw [e]
    exact Go1.card3 _ _ _
  have hsum : ∑ g : {a // a ∈ U} → Fin 3,
      9 * ∑ i ∈ I, ((F i).filter (fun T => (T.image (ext g)).card = 3)).card
      = ∑ i ∈ I, ∑ T ∈ F i, 2 * Fintype.card ({a // a ∈ U} → Fin 3) := by
    simp only [Finset.card_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    rw [← key i hi T hT, Finset.card_filter, Finset.mul_sum]
  have hex : ∃ g ∈ (Finset.univ : Finset ({a // a ∈ U} → Fin 3)),
      2 * (I.card * D) ≤
        9 * ∑ i ∈ I, ((F i).filter (fun T => (T.image (ext g)).card = 3)).card := by
    apply Finset.exists_le_of_sum_le Finset.univ_nonempty
    rw [hsum]
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    calc Fintype.card ({a // a ∈ U} → Fin 3) * (2 * (I.card * D))
        = ∑ i ∈ I, D * (2 * Fintype.card ({a // a ∈ U} → Fin 3)) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum (fun i hi => Nat.mul_le_mul_right _ (hD i hi))
  obtain ⟨g, _, hg⟩ := hex
  exact ⟨ext g, hg⟩
