import OMAStatements.S_mo_287282
import Mathlib

/- Every undistorted cyclic subgroup of a finitely generated group is a coarse retract.
   Finite order: retract everything to the identity. Infinite order with undistortion
   constant K: McShane extension Phi h = min over m of (m + K * dist h (g ^ m)) is
   K-Lipschitz and satisfies n - K <= Phi (g ^ n) <= n; retract h to g ^ (Phi h). -/

theorem OMA.mo_finite {G : Type*} [Group G] (Γ : SimpleGraph G) (g : G) (ho : orderOf g ≠ 0) :
    OMA.S_mo_287282.coarseRetract Γ g := by
  refine ⟨fun _ => 1, ∑ j ∈ Finset.range (orderOf g), Γ.dist 1 (g ^ j), ?_, ?_⟩
  · intro n
    have hpos : (0 : ℤ) < (orderOf g : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero ho
    have h1 : g ^ n = g ^ (n % (orderOf g : ℤ)).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'), zpow_mod_orderOf]
    have h2 : (n % (orderOf g : ℤ)).toNat < orderOf g := by
      have := Int.emod_lt_of_pos n hpos
      omega
    simp only [OneMemClass.coe_one]
    rw [h1]
    exact Finset.single_le_sum (f := fun j => Γ.dist 1 (g ^ j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr h2)
  · intro h k
    simp

theorem OMA.mo_mcshane {G : Type*} [Group G] (Γ : SimpleGraph G) (hΓ : Γ.Connected) (g : G)
    (K : ℕ) (hK : ∀ m n : ℤ,
      (m - n).natAbs ≤ K * Γ.dist (g ^ m) (g ^ n) + K ∧
      Γ.dist (g ^ m) (g ^ n) ≤ K * (m - n).natAbs + K) :
    OMA.S_mo_287282.coarseRetract Γ g := by
  let S : G → Set ℤ := fun h => {z | ∃ m : ℤ, z = m + (K : ℤ) * (Γ.dist h (g ^ m) : ℤ)}
  have hne : ∀ h, (S h).Nonempty := fun h => ⟨_, 0, rfl⟩
  have hbdd : ∀ h, BddBelow (S h) := by
    intro h
    refine ⟨-(K : ℤ) - (K : ℤ) * (Γ.dist 1 h : ℤ), ?_⟩
    rintro z ⟨m, rfl⟩
    have h1 := (hK m 0).1
    simp only [sub_zero, zpow_zero] at h1
    have h2 : Γ.dist (g ^ m) 1 ≤ Γ.dist (g ^ m) h + Γ.dist h 1 := hΓ.dist_triangle
    have h3 : Γ.dist (g ^ m) h = Γ.dist h (g ^ m) := SimpleGraph.dist_comm
    have h4 : Γ.dist h 1 = Γ.dist 1 h := SimpleGraph.dist_comm
    have h5 : m.natAbs ≤ K * Γ.dist h (g ^ m) + K * Γ.dist 1 h + K := by
      calc m.natAbs ≤ K * Γ.dist (g ^ m) 1 + K := h1
        _ ≤ K * (Γ.dist h (g ^ m) + Γ.dist 1 h) + K := by
            rw [← h3, ← h4]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _
        _ = K * Γ.dist h (g ^ m) + K * Γ.dist 1 h + K := by ring
    have h6 : ((m.natAbs : ℕ) : ℤ) ≤ (K : ℤ) * (Γ.dist h (g ^ m) : ℤ) + (K : ℤ) * (Γ.dist 1 h : ℤ) + K := by
      exact_mod_cast h5
    have h7 : -(m : ℤ) ≤ (m.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact neg_le_abs m
    linarith
  let Φ : G → ℤ := fun h => sInf (S h)
  have hmem : ∀ h, ∃ m : ℤ, Φ h = m + (K : ℤ) * (Γ.dist h (g ^ m) : ℤ) :=
    fun h => Int.csInf_mem (hne h) (hbdd h)
  have hle : ∀ h (m : ℤ), Φ h ≤ m + (K : ℤ) * (Γ.dist h (g ^ m) : ℤ) :=
    fun h m => csInf_le (hbdd h) ⟨m, rfl⟩
  have hlip : ∀ h k, Φ h ≤ Φ k + (K : ℤ) * (Γ.dist h k : ℤ) := by
    intro h k
    obtain ⟨m, hm⟩ := hmem k
    have h1 := hle h m
    have tri : Γ.dist h (g ^ m) ≤ Γ.dist h k + Γ.dist k (g ^ m) := hΓ.dist_triangle
    have tri' : (Γ.dist h (g ^ m) : ℤ) ≤ (Γ.dist h k : ℤ) + (Γ.dist k (g ^ m) : ℤ) := by
      exact_mod_cast tri
    have hK0 : (0 : ℤ) ≤ K := by positivity
    nlinarith
  have habs : ∀ h k, (Φ h - Φ k).natAbs ≤ K * Γ.dist h k := by
    intro h k
    have a1 := hlip h k
    have a2 := hlip k h
    rw [SimpleGraph.dist_comm] at a2
    have : ((Φ h - Φ k).natAbs : ℤ) ≤ (K : ℤ) * (Γ.dist h k : ℤ) := by
      rw [Int.natCast_natAbs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact_mod_cast this
  refine ⟨fun h => ⟨g ^ Φ h, Subgroup.zpow_mem_zpowers g _⟩, K * K + K, ?_, ?_⟩
  · intro n
    show Γ.dist (g ^ Φ (g ^ n)) (g ^ n) ≤ K * K + K
    have hup : Φ (g ^ n) ≤ n := by
      have := hle (g ^ n) n
      simp only [SimpleGraph.dist_self, Nat.cast_zero, mul_zero, add_zero] at this
      exact this
    have hdown : n - K ≤ Φ (g ^ n) := by
      obtain ⟨m, hm⟩ := hmem (g ^ n)
      have h1 := (hK n m).1
      have h1' : (((n - m).natAbs : ℕ) : ℤ) ≤ (K : ℤ) * (Γ.dist (g ^ n) (g ^ m) : ℤ) + K := by
        exact_mod_cast h1
      have h2 : n - m ≤ (((n - m).natAbs : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]; exact le_abs_self _
      linarith
    have hab : (Φ (g ^ n) - n).natAbs ≤ K := by omega
    have h2 := (hK (Φ (g ^ n)) n).2
    calc Γ.dist (g ^ Φ (g ^ n)) (g ^ n) ≤ K * (Φ (g ^ n) - n).natAbs + K := h2
      _ ≤ K * K + K := Nat.add_le_add_right (Nat.mul_le_mul_left _ hab) _
  · intro h k
    show Γ.dist (g ^ Φ h) (g ^ Φ k) ≤ (K * K + K) * Γ.dist h k + (K * K + K)
    have h2 := (hK (Φ h) (Φ k)).2
    have h3 := habs h k
    have h4 : K * (Φ h - Φ k).natAbs ≤ K * (K * Γ.dist h k) := Nat.mul_le_mul_left _ h3
    nlinarith

theorem OMA.mo_key {G : Type*} [Group G] (Γ : SimpleGraph G) (hΓ : Γ.Connected) (g : G) :
    OMA.S_mo_287282.coarseRetract Γ g ∨ ¬ OMA.S_mo_287282.undistorted Γ g := by
  by_cases ho : orderOf g ≠ 0
  · exact Or.inl (OMA.mo_finite Γ g ho)
  · by_cases hu : OMA.S_mo_287282.undistorted Γ g
    · left
      rcases hu with h | ⟨K, _, hK⟩
      · exact absurd h ho
      · exact OMA.mo_mcshane Γ hΓ g K hK
    · exact Or.inr hu

theorem OMA.solution : type_of% @OMA.S_mo_287282.main := by
  rintro ⟨n, rels, s, Γ, hconn, _hadj, hnot⟩
  exact hnot (fun g => OMA.mo_key Γ hconn g)
