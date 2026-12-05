import OMAReductions.R_Erdos488_erdos_488_R1

/-! The least divisor of a given number that belongs to the set is primitive. -/

theorem OMA.solution : OMA.R_Erdos488_erdos_488_R1.H1 := by
  intro h A hA h0 h1 n m hnm hmax
  let P := A.filter fun a => ∀ b ∈ A, b ∣ a → b = a
  have sub : P ⊆ A := Finset.filter_subset _ _
  have cover (k : ℕ) : (∃ a ∈ A, a ∣ k) ↔ ∃ p ∈ P, p ∣ k := by
    refine ⟨fun hex => ?_, fun ⟨p,hp,hd⟩ => ⟨p, sub hp, hd⟩⟩
    obtain ⟨ha, hd⟩ := Nat.find_spec hex
    have pos : 0 < Nat.find hex := Nat.pos_of_ne_zero (fun e => h0 (e ▸ ha))
    refine ⟨Nat.find hex, Finset.mem_filter.2 ⟨ha, fun b hb dv => ?_⟩, hd⟩
    exact le_antisymm (Nat.le_of_dvd pos dv) (Nat.find_min' hex ⟨hb, dv.trans hd⟩)
  obtain ⟨a,ha⟩ := hA
  obtain ⟨p,hp,-⟩ := (cover a).1 ⟨a, ha, dvd_rfl⟩
  have lower (x) (hx : x ∈ P) : 2 ≤ x := by
    have := sub hx
    by_contra! he
    interval_cases x <;> contradiction
  have upper (x) (hx : x ∈ P) : x ≤ n :=
    WithBot.coe_le_coe.1 ((Finset.le_max (sub hx)).trans hmax)
  have key := h P ⟨p,hp⟩ lower (fun x hx y hy => (Finset.mem_filter.1 hy).2 x (sub hx)) n m hnm upper
  have same (t : ℕ) : (Finset.Icc 1 t).filter (· ∈ {k : ℕ | k ≥ 1 ∧ ∃ a ∈ A, a ∣ k}) =
      (Finset.Icc 1 t).filter (fun k => ∃ p ∈ P, p ∣ k) := by
    apply Finset.filter_congr
    intro k hk
    exact (and_iff_right (Finset.mem_Icc.1 hk).1).trans (cover k)
  have hn : 0 < n := lt_of_lt_of_le (by have := lower p hp; omega) (upper p hp)
  have hm : 0 < m := hn.trans hnm
  rw [same m, same n, div_lt_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hn)]
  exact_mod_cast (by simpa only [mul_assoc, mul_comm, mul_left_comm] using key :
    _ * n < 2 * _ * m)
