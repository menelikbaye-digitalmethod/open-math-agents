import OMAReductions.R_Erdos422_erdos_422_R1
import Mathlib

-- Step Erdos422.erdos_422.R1.H1: hypothesis H1 of reduction Erdos422.erdos_422.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos422_erdos_422_R1.H1 := by
  intro H f hf
  obtain ⟨h1, h2, hrec⟩ := hf
  let g : ℕ → ℕ := fun n => if h : 0 < n then ((f ⟨n, h⟩ : ℕ+) : ℕ) else 0
  have hg : ∀ n (h : 0 < n), g n = ((f ⟨n, h⟩ : ℕ+) : ℕ) := by
    intro n h
    simp [g, h]
  have hg' : ∀ p : ℕ+, g p = (f p : ℕ) := by
    intro p
    rw [hg p p.pos]
    rfl
  have g0 : g 0 = 0 := by simp [g]
  have g1 : g 1 = 1 := by
    have := hg' 1
    rw [h1] at this
    simpa using this
  have g2 : g 2 = 1 := by
    have := hg' 2
    rw [h2] at this
    simpa using this
  have gpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ g n := by
    intro n hn
    rw [hg n (by omega)]
    exact PNat.pos _
  have gsub {p q : ℕ+} (h : q < p) : g ((p : ℕ) - q) = (f (p - q) : ℕ) := by
    simpa [PNat.sub_coe, h] using hg' (p - q)
  have grec : ∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2)) := by
    intro n hn
    obtain ⟨p, rfl⟩ : ∃ p : ℕ+, (p : ℕ) = n := ⟨⟨n, by omega⟩, rfl⟩
    have hp : 2 < p := by change 2 < (p : ℕ); omega
    obtain ⟨a, b, c⟩ := hrec p hp
    have q1 : g ((p : ℕ) - 1) = (f (p - 1) : ℕ) := by
      simpa only [PNat.val_ofNat] using
        gsub (p := p) (q := 1) (by change 1 < (p : ℕ); omega)
    have q2 : g ((p : ℕ) - 2) = (f (p - 2) : ℕ) := by
      simpa only [PNat.val_ofNat] using gsub hp
    rw [q1, q2]
    rw [gsub a, gsub b, hg', c, PNat.add_coe]
    exact ⟨a, b, rfl⟩
  have key := H g g0 g1 g2 gpos grec
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨m, hm, hmx⟩ := key a
  refine ⟨(⟨m, by have := a.pos; omega⟩ : ℕ+), ?_, ?_⟩
  · intro x hx
    apply hmx x x.pos
    rw [hg' x, hx]
    rfl
  · exact (PNat.coe_lt_coe a ⟨m, by have := a.pos; omega⟩).mp hm
