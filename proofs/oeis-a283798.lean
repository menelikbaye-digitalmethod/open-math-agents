import OMAStatements.S_oeis_a283798
import Mathlib

open OMA.S_oeis_a283798
namespace A283798Proof

abbrev Mat := Fin 15 → Fin 15 → Bool

def anti (s : Finset ℕ) : Mat := fun i j => decide ((i.val + j.val) % 15 ∈ s)

def special : Mat := fun i j => decide ((j.val + 15 - (4 * i.val) % 15) % 15 ∈ ({0,1,11} : Finset ℕ))

def validM (M : Mat) : Prop :=
  (∀ i j, M i j = M j i) ∧
  (∀ i, (Finset.univ.filter fun j => M i j = true).card = 3) ∧
  (∀ j, (Finset.univ.filter fun i => M i j = true).card = 3) ∧
  (Finset.univ.filter fun i => M i i = true).card = 3

instance (M : Mat) : Decidable (validM M) := by
  unfold validM
  infer_instance

lemma anti_circ (s : Finset ℕ) (i j i' j' : Fin 15)
    (hi : i'.val = (i.val + 1) % 15) (hj : j'.val = (j.val + 14) % 15) :
    anti s i' j' = anti s i j := by
  unfold anti
  have h : (i'.val + j'.val) % 15 = (i.val + j.val) % 15 := by
    rw [hi, hj]
    omega
  rw [h]

lemma special_cond : validM special := by decide +kernel

lemma count_shift (s : Finset ℕ) (hs : s ⊆ Finset.range 15) (i : Fin 15) :
    (Finset.univ.filter fun j : Fin 15 => (i.val + j.val) % 15 ∈ s).card = s.card := by
  apply Finset.card_bij (fun j _ => (i.val + j.val) % 15)
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro j hj k hk h
    apply Fin.ext
    have hj' := j.isLt
    have hk' := k.isLt
    omega
  · intro x hx
    have hx15 : x < 15 := Finset.mem_range.mp (hs hx)
    let j : Fin 15 := ⟨(x + 15 - i.val) % 15, Nat.mod_lt _ (by omega)⟩
    have h : (i.val + j.val) % 15 = x := by dsimp [j]; have := i.isLt; omega
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h⟩
    rw [h]; exact hx

lemma count_double (s : Finset ℕ) (hs : s ⊆ Finset.range 15) :
    (Finset.univ.filter fun j : Fin 15 => (j.val + j.val) % 15 ∈ s).card = s.card := by
  apply Finset.card_bij (fun j _ => (j.val + j.val) % 15)
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro j hj k hk h
    apply Fin.ext
    have hj' := j.isLt
    have hk' := k.isLt
    omega
  · intro x hx
    have hx15 : x < 15 := Finset.mem_range.mp (hs hx)
    let j : Fin 15 := ⟨(8 * x) % 15, Nat.mod_lt _ (by omega)⟩
    have h : (j.val + j.val) % 15 = x := by dsimp [j]; omega
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h⟩
    rw [h]; exact hx

lemma anti_valid (s : Finset ℕ) (hs : s ⊆ Finset.range 15) (hc : s.card = 3) : validM (anti s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; simp [anti, Nat.add_comm]
  · intro i; simpa [anti, hc] using count_shift s hs i
  · intro j; simpa [anti, Nat.add_comm, hc] using count_shift s hs j
  · simpa [anti, hc] using count_double s hs

lemma special_circ (i j i' j' : Fin 15)
    (hi : i'.val = (i.val + 1) % 15) (hj : j'.val = (j.val + 4) % 15) :
    special i' j' = special i j := by
  unfold special
  have h : (j'.val + 15 - (4 * i'.val) % 15) % 15 =
      (j.val + 15 - (4 * i.val) % 15) % 15 := by
    rw [hi, hj]
    have := i.isLt
    have := j.isLt
    omega
  rw [h]

lemma anti_injective : Set.InjOn anti ((Finset.range 15).powersetCard 3 : Finset (Finset ℕ)) := by
  intro s hs t ht h
  have hs' : s ⊆ Finset.range 15 := (Finset.mem_powersetCard.mp hs).1
  have ht' : t ⊆ Finset.range 15 := (Finset.mem_powersetCard.mp ht).1
  ext x
  by_cases hx : x < 15
  · have hh := congrFun (congrFun h ⟨0, by omega⟩) ⟨x, hx⟩
    simpa [anti, Nat.mod_eq_of_lt hx] using hh
  · have hsx : x ∉ s := by intro h; exact hx (Finset.mem_range.mp (hs' h))
    have htx : x ∉ t := by intro h; exact hx (Finset.mem_range.mp (ht' h))
    simp [hsx, htx]

lemma special_not_anti (s : Finset ℕ) : special ≠ anti s := by
  intro h
  have h1 := congrFun (congrFun h ⟨1, by omega⟩) ⟨4, by omega⟩
  have h2 := congrFun (congrFun h ⟨0, by omega⟩) ⟨5, by omega⟩
  norm_num [special, anti] at h1 h2
  exact h2 h1


lemma many : 456 ≤ (good 15 3).ncard := by
  classical
  let F := (Finset.range 15).powersetCard 3
  let A : Finset Mat := F.image anti
  have hnot : special ∉ A := by
    intro h
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp h
    exact special_not_anti s hs.symm
  have hcard : A.card = 455 := by
    dsimp [A, F]
    rw [Finset.card_image_iff.mpr anti_injective, Finset.card_powersetCard]
    norm_num [Nat.choose]
  have hsub : ((insert special A : Finset Mat) : Set Mat) ⊆ good 15 3 := by
    intro M hM
    simp only [Finset.mem_coe, Finset.mem_insert] at hM
    rcases hM with h | h
    · subst M
      exact ⟨⟨4, special_circ⟩, special_cond⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      have hs' := Finset.mem_powersetCard.mp hs
      exact ⟨⟨14, anti_circ s⟩, anti_valid s hs'.1 hs'.2⟩
  have hle := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hnot, hcard] at hle
  exact hle

end A283798Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283798.main) := by
  intro h
  have hh := h 15 3 (by decide) (by decide)
  have hn : (good 15 3).ncard = 455 := by simpa [T, Nat.choose] using hh
  have hm := A283798Proof.many
  omega