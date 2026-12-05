import OMAStatements.S_arxiv_2108_04075
import Mathlib

open OMA.S_arxiv_2108_04075

namespace Placement

lemma exactPenalty {X : Type} (f : X → ℝ) (g : X → ℤ) (z : X) (B : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hz : g z = 0) (hB : f z < B) (x : X) :
    (∀ y, f x + B*g x ≤ f y + B*g y) ↔
    g x = 0 ∧ ∀ y, g y = 0 → f x ≤ f y := by
  have hb := (hf z).trans_lt hB
  have bad (y : X) (hy : g y ≠ 0) : f z < f y + B*g y := by
    have hy' := hg y
    have h : (1 : ℝ) ≤ g y := by exact_mod_cast (show (1:ℤ) ≤ g y by omega)
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr h), hf y]
  constructor
  · intro h
    have h' := h z
    rw [hz] at h'
    simp only [Int.cast_zero,mul_zero,add_zero] at h'
    have hx : g x = 0 := by by_contra hn; exact (bad x hn).not_ge h'
    refine ⟨hx, fun y hy => ?_⟩
    simpa [hx,hy] using h y
  · rintro ⟨hx, h⟩ y
    simp only [hx,Int.cast_zero,mul_zero,add_zero]
    by_cases hy : g y = 0
    · simpa [hy] using h y hy
    · exact (h z hz).trans (bad y hy).le

variable {V : Type} [Fintype V] [DecidableEq V]

lemma energy (E : Finset (V × V)) (w : V × V → ℝ) (c : V → ℝ) (S : Finset V) :
    quadratic E w c S = loss E w c S := by
  unfold quadratic loss
  rw [Finset.sum_filter]
  congr 1
  · apply Finset.sum_congr rfl
    intro e he
    by_cases h : e.1 ∈ S <;> by_cases k : e.2 ∈ S <;> simp [bit,h,k]
  · simp [bit, Finset.sum_ite_mem]

lemma zeroHot (D : Finset ℕ) (S : Finset V) (Y : Finset D) :
    oneHot D S Y = 0 ↔ ∃ k : D, Y = {k} ∧ k.val = S.card := by
  constructor
  · intro h
    unfold oneHot at h
    have h1 : (1-(Y.card : ℤ))^2 = 0 := by nlinarith [sq_nonneg ((∑ k ∈ Y, ((k.val : ℕ):ℤ))-(S.card:ℤ))]
    have hy : Y.card = 1 := by
      have he := (sq_eq_zero_iff).mp h1
      omega
    obtain ⟨k,rfl⟩ := Finset.card_eq_one.mp hy
    refine ⟨k,rfl,?_⟩
    simpa [sub_eq_zero] using h
  · rintro ⟨k,rfl,h⟩
    simp [oneHot,h]

end Placement

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_04075.main := by
  intro V _ _ E w c hw hc z B hb
  have hf (S : Finset V) : 0 ≤ loss E w c S :=
    add_nonneg (Finset.sum_nonneg fun e he => hw e (Finset.mem_filter.mp he).1)
      (Finset.sum_nonneg fun i _ => hc i)
  refine ⟨Placement.energy E w c, ?_, ?_⟩
  · intro s hsz S
    simp only [Placement.energy]
    have hz (T : Finset V) : fixed s T = 0 ↔ T.card = s := by simp [fixed, sub_eq_zero]
    simpa only [hz] using Placement.exactPenalty (loss E w c) (fixed s) z B hf
      (fun T => sq_nonneg _) ((hz z).mpr hsz) hb S
  · intro D hdz S Y
    let k₀ : D := ⟨z.card,hdz⟩
    have h0 : oneHot D z {k₀} = 0 := (Placement.zeroHot ..).mpr ⟨k₀,rfl,rfl⟩
    have H := Placement.exactPenalty (fun t : Finset V × Finset D => loss E w c t.1)
      (fun t => oneHot D t.1 t.2) (z,{k₀}) B (fun t => hf t.1)
      (fun t => add_nonneg (sq_nonneg _) (sq_nonneg _)) h0 hb (S,Y)
    simp only [Prod.forall, Placement.zeroHot] at H
    simp only [Placement.energy, H, and_congr_right_iff]
    intro _
    constructor
    · intro h T ht
      let k : D := ⟨T.card,ht⟩
      exact h T {k} ⟨k,rfl,rfl⟩
    · rintro h T _ ⟨k,_,hcard⟩
      exact h T (hcard ▸ k.property)
