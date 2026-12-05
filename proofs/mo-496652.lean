import OMAStatements.S_mo_496652
import Mathlib

open OMA.S_mo_496652

private def feasible (t : ℕ) (L R : List ℕ) (z : ℕ) : Prop :=
  z = 0 ∨ ∃ x ∈ L, ∃ y ∈ R, z = x*y ∧ z ≤ t

private theorem scan_spec (t : ℕ) (L R : List ℕ)
    (hL : L.Pairwise (· ≤ ·)) (hR : R.Pairwise (· ≥ ·)) :
    IsGreatest {z | feasible t L R z} (scan t L R).1 ∧
      (scan t L R).2 ≤ L.length + R.length := by
  induction L generalizing R with
  | nil => simp [scan, feasible, IsGreatest, upperBounds]
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp hL
    induction R with
    | nil => simp [scan, feasible, IsGreatest, upperBounds]
    | cons y ys ih' =>
      obtain ⟨hy,ht⟩ := List.pairwise_cons.mp hR
      rw [scan]
      split
      next fit =>
        obtain ⟨⟨mem,bound⟩,count⟩ := ih (y::ys) hs hR
        let v := (scan t xs (y::ys)).1
        have inc (q : ℕ) (hq : feasible t xs (y::ys) q) :
            feasible t (x::xs) (y::ys) q := by
          rcases hq with h|⟨a,ha,b,hb,eq,le⟩
          · exact Or.inl h
          · exact Or.inr ⟨a,List.mem_cons_of_mem _ ha,b,hb,eq,le⟩
        constructor
        · constructor
          · change feasible _ _ _ (max (x*y) v)
            rcases le_total (x*y) v with h|h
            · rw [max_eq_right h]; exact inc _ mem
            · rw [max_eq_left h]; exact Or.inr ⟨x,by simp,y,by simp,rfl,fit⟩
          · intro q hq
            change q ≤ max (x*y) v
            rcases hq with rfl|⟨a,ha,b,hb,rfl,le⟩
            · exact Nat.zero_le _
            rcases List.mem_cons.mp ha with rfl|ha
            · have hby : b ≤ y := (List.mem_cons.mp hb).elim (fun h => h.le) (hy b)
              exact (Nat.mul_le_mul_left _ hby).trans (le_max_left ..)
            · exact (bound (Or.inr ⟨a,ha,b,hb,rfl,le⟩)).trans (le_max_right ..)
        · simp only [List.length_cons] at count ⊢; omega
      next fail =>
        obtain ⟨⟨mem,bound⟩,count⟩ := ih' ht
        constructor
        · constructor
          · rcases mem with h|⟨a,ha,b,hb,eq,le⟩
            · exact Or.inl h
            · exact Or.inr ⟨a,ha,b,List.mem_cons_of_mem _ hb,eq,le⟩
          · intro q hq
            apply bound
            rcases hq with h|⟨a,ha,b,hb,rfl,le⟩
            · exact Or.inl h
            rcases List.mem_cons.mp hb with rfl|hb
            · have hxa : x ≤ a := (List.mem_cons.mp ha).elim (fun h => h.ge) (hx a)
              exact (fail ((Nat.mul_le_mul_right _ hxa).trans le)).elim
            · exact Or.inr ⟨a,ha,b,hb,rfl,le⟩
        · simp only [List.length_cons] at count ⊢; omega

theorem OMA.solution : type_of% @OMA.S_mo_496652.main := by
  intro A B L R hA hB hL hR dL dR
  dsimp only
  let N := A*B
  let lo := (scan N.sqrt L R).1
  have pos : 0 < N := Nat.mul_pos hA hB
  obtain ⟨⟨mem,bound⟩,count⟩ := scan_spec N.sqrt L R hL hR
  have lower (d : ℕ) (hd : d ∣ N) (hs : d^2 ≤ N) : d ≤ lo := by
    obtain ⟨a,b,ha,hb,eq⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    exact bound (Or.inr ⟨a,(dL a).2 ha,b,(dR b).2 hb,eq,Nat.le_sqrt'.2 hs⟩)
  have hp : 0 < lo := lower 1 (one_dvd _) (by simpa using (show 1 ≤ N by omega))
  rcases mem with h|⟨a,ha,b,hb,he,hs⟩
  · change lo = 0 at h
    omega
  · change lo = a*b at he
    change lo ≤ N.sqrt at hs
    have hd : lo ∣ N := he ▸ Nat.mul_dvd_mul ((dL _).1 ha) ((dR _).1 hb)
    let hi := N / lo
    have eq : lo*hi = N := Nat.mul_div_cancel' hd
    have hhi : hi ∣ N := ⟨lo, by rw [← eq, Nat.mul_comm]⟩
    have loSq := Nat.le_sqrt'.mp hs
    have le : lo ≤ hi := by nlinarith
    have hiSq : N ≤ hi^2 := by nlinarith [Nat.mul_le_mul_right hi le]
    refine ⟨hd,hhi,eq,loSq,hiSq,?_,count⟩
    intro d dd
    by_cases h : d^2 ≤ N
    · exact Or.inl (lower d dd h)
    · right
      let e := N / d
      have de : d*e = N := Nat.mul_div_cancel' dd
      have ed : e ∣ N := ⟨d,by rw [← de, Nat.mul_comm]⟩
      have eld : e ≤ d := by
        by_contra! H
        have := Nat.mul_le_mul_left d H.le
        nlinarith
      have eSq : e^2 ≤ N := by nlinarith [Nat.mul_le_mul_right e eld]
      have ee := lower e ed eSq
      change hi ≤ d
      by_contra! H
      have := Nat.mul_lt_mul_of_pos_left H hp
      nlinarith [Nat.mul_le_mul_right d ee]
