import OMAStatements.S_mo_344252

-- Problem: Strong approximation, Chinese remainder theorem and surjectivity of reduction
-- Upstream: formal-conjectures statements/mo-344252.lean:0 (declaration OMA.S_mo_344252.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo344252

lemma prime_not_dvd_prod {p : ℕ} (hp : Nat.Prime p) (s : Finset ℕ)
    (hs : ∀ q ∈ s, ¬ p ∣ q) : ¬ p ∣ ∏ q ∈ s, q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul]
    push Not
    exact ⟨hs a (Finset.mem_insert_self a s),
      ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))⟩

lemma exists_coprime_lift (m : ℕ+) (a₀ b₀ c₀ d₀ : ℤ)
    (hdet : ((a₀ * d₀ - b₀ * c₀ : ℤ) : ZMod (m : ℕ)) = 1) :
    ∃ a₁ c₁ : ℤ,
      (a₁ : ZMod (m : ℕ)) = (a₀ : ZMod (m : ℕ)) ∧
      (c₁ : ZMod (m : ℕ)) = (c₀ : ZMod (m : ℕ)) ∧
      Int.gcd a₁ c₁ = 1 := by
  classical
  let a₁ : ℤ := if a₀ = 0 then (m : ℤ) else a₀
  have ha₁_ne : a₁ ≠ 0 := by
    by_cases h0 : a₀ = 0
    · simp only [a₁, if_pos h0]
      exact Int.natCast_ne_zero.mpr m.ne_zero
    · simp only [a₁, if_neg h0]
      exact h0
  have ha₁_mod : (a₁ : ZMod (m : ℕ)) = (a₀ : ZMod (m : ℕ)) := by
    by_cases h0 : a₀ = 0
    · subst h0
      simp only [a₁, if_pos rfl, Int.cast_natCast, ZMod.natCast_self, Int.cast_zero]
    · simp only [a₁, if_neg h0]
  have hdet1 : ((a₁ * d₀ - b₀ * c₀ - 1 : ℤ) : ZMod (m : ℕ)) = 0 := by
    push_cast
    rw [ha₁_mod]
    have h := hdet
    push_cast at h
    rw [h, sub_self]
  obtain ⟨q₀, hq₀⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (m : ℕ)).mp hdet1
  have hno_common : ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ a₁ → (p : ℤ) ∣ c₀ → ¬ (p : ℤ) ∣ (m : ℤ) := by
    intro p hp hpa hpc hpm
    have h1 : (p : ℤ) ∣ a₁ * d₀ - b₀ * c₀ - (m : ℤ) * q₀ :=
      dvd_sub (dvd_sub (dvd_mul_of_dvd_left hpa d₀) (dvd_mul_of_dvd_right hpc b₀))
        (dvd_mul_of_dvd_left hpm q₀)
    have h2 : a₁ * d₀ - b₀ * c₀ - (m : ℤ) * q₀ = 1 := by linarith
    rw [h2] at h1
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using h1))
  let S : Finset ℕ := a₁.natAbs.primeFactors.filter (fun p => ¬ (p : ℤ) ∣ c₀)
  let k : ℕ := ∏ p ∈ S, p
  let c₁ : ℤ := c₀ + (k : ℤ) * (m : ℤ)
  refine ⟨a₁, c₁, ha₁_mod, ?_, ?_⟩
  · simp only [c₁, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      add_zero]
  · by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpa_nat : p ∣ a₁.natAbs := dvd_trans hpg (Nat.gcd_dvd_left a₁.natAbs c₁.natAbs)
    have hpc1_nat : p ∣ c₁.natAbs := dvd_trans hpg (Nat.gcd_dvd_right a₁.natAbs c₁.natAbs)
    have hpa : (p : ℤ) ∣ a₁ := Int.natCast_dvd.mpr hpa_nat
    have hpc1 : (p : ℤ) ∣ c₁ := Int.natCast_dvd.mpr hpc1_nat
    have hp_mem : p ∈ a₁.natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpa_nat, Int.natAbs_ne_zero.mpr ha₁_ne⟩
    by_cases hpc0 : (p : ℤ) ∣ c₀
    · have hpkm : (p : ℤ) ∣ (k : ℤ) * (m : ℤ) := by
        have hsub : (p : ℤ) ∣ c₁ - c₀ := dvd_sub hpc1 hpc0
        simpa [c₁] using hsub
      have hpkm_nat : p ∣ k * (m : ℕ) := by
        have hcast : ((k * (m : ℕ) : ℕ) : ℤ) = (k : ℤ) * (m : ℤ) := by push_cast; rfl
        rw [← hcast] at hpkm
        exact Int.natCast_dvd_natCast.mp hpkm
      rcases hp.dvd_mul.mp hpkm_nat with hpk | hpm
      · refine prime_not_dvd_prod hp S ?_ hpk
        intro q hq hpq
        have hq_mem : q ∈ a₁.natAbs.primeFactors := (Finset.mem_filter.mp hq).1
        have hq_not : ¬ (q : ℤ) ∣ c₀ := (Finset.mem_filter.mp hq).2
        have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
        exact hq_not (heq ▸ hpc0)
      · exact hno_common p hp hpa hpc0 (Int.natCast_dvd_natCast.mpr hpm)
    · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp_mem, hpc0⟩
      have hpk : p ∣ k := Finset.dvd_prod_of_mem (fun q => q) hpS
      have hpkm : (p : ℤ) ∣ (k : ℤ) * (m : ℤ) :=
        dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpk) (m : ℤ)
      have hpc0' : (p : ℤ) ∣ c₀ := by
        have hsub : (p : ℤ) ∣ c₁ - (k : ℤ) * (m : ℤ) := dvd_sub hpc1 hpkm
        simpa [c₁] using hsub
      exact hpc0 hpc0'

lemma reduce_surjective (m : ℕ+) : Function.Surjective (OMA.S_mo_344252.reduce m) := by
  intro B
  obtain ⟨a₀, ha₀⟩ := ZMod.intCast_surjective (n := (m : ℕ)) (B.1 0 0)
  obtain ⟨b₀, hb₀⟩ := ZMod.intCast_surjective (n := (m : ℕ)) (B.1 0 1)
  obtain ⟨c₀, hc₀⟩ := ZMod.intCast_surjective (n := (m : ℕ)) (B.1 1 0)
  obtain ⟨d₀, hd₀⟩ := ZMod.intCast_surjective (n := (m : ℕ)) (B.1 1 1)
  have hdetB : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact B.2
  have hdet₀ : ((a₀ * d₀ - b₀ * c₀ : ℤ) : ZMod (m : ℕ)) = 1 := by
    push_cast
    rw [ha₀, hb₀, hc₀, hd₀, hdetB]
  obtain ⟨a₁, c₁, ha₁, hc₁, hgcd⟩ := exists_coprime_lift m a₀ b₀ c₀ d₀ hdet₀
  have hdet₁ : ((a₁ * d₀ - b₀ * c₁ - 1 : ℤ) : ZMod (m : ℕ)) = 0 := by
    push_cast
    rw [ha₁, hc₁, ha₀, hb₀, hc₀, hd₀, hdetB, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (m : ℕ)).mp hdet₁
  have hbez : a₁ * a₁.gcdA c₁ + c₁ * a₁.gcdB c₁ = 1 := by
    rw [← Int.gcd_eq_gcd_ab, hgcd]
    rfl
  let x : ℤ := a₁.gcdA c₁
  let y : ℤ := -a₁.gcdB c₁
  let b₁ : ℤ := b₀ - q * y * (m : ℤ)
  let d₁ : ℤ := d₀ - q * x * (m : ℤ)
  have hdetA : a₁ * d₁ - b₁ * c₁ = 1 := by
    dsimp only [b₁, d₁, x, y]
    linear_combination hq - (m : ℤ) * q * hbez
  let A : OMA.S_mo_344252.SL ℤ :=
    ⟨!![a₁, b₁; c₁, d₁], by
      rw [Matrix.det_fin_two]
      simpa using hdetA⟩
  refine ⟨A, ?_⟩
  ext i j
  change ((A.1 i j : ℤ) : ZMod (m : ℕ)) = B.1 i j
  fin_cases i <;> fin_cases j
  · exact ha₁.trans ha₀
  · simp [A, b₁, hb₀]
  · exact hc₁.trans hc₀
  · simp [A, d₁, hd₀]

lemma denseRange_of_surjective
    (hsurj : ∀ m : ℕ+, Function.Surjective (OMA.S_mo_344252.reduce m)) :
    DenseRange OMA.S_mo_344252.embed := by
  rw [denseRange_iff_closure_range]
  ext x
  simp only [Set.mem_univ, iff_true]
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hIfin, t, ht, hpi⟩ := hV
  let s : Finset ℕ+ := hIfin.toFinset
  let M : ℕ+ := ⟨∏ k ∈ s, (k : ℕ), Finset.prod_pos (fun k _ => k.pos)⟩
  obtain ⟨A, hA⟩ := hsurj M (x.1 M)
  refine ⟨OMA.S_mo_344252.embed A, ?_, ⟨A, rfl⟩⟩
  apply hVU
  apply hpi
  intro k hk
  have hk_mem : k ∈ s := hIfin.mem_toFinset.mpr hk
  have hdvd : (k : ℕ) ∣ (M : ℕ) := Finset.dvd_prod_of_mem (fun n : ℕ+ => (n : ℕ)) hk_mem
  have heq : (OMA.S_mo_344252.embed A).1 k = x.1 k := by
    ext i j
    have hcompat := x.2 k M hdvd i j
    have hMA : ((OMA.S_mo_344252.reduce M A).1 i j) = (x.1 M).1 i j := by
      rw [hA]
    calc
      (((OMA.S_mo_344252.embed A).1 k).1 i j)
          = ((A.1 i j : ℤ) : ZMod (k : ℕ)) := rfl
      _ = ZMod.castHom hdvd (ZMod (k : ℕ)) ((A.1 i j : ℤ) : ZMod (M : ℕ)) := by
            rw [map_intCast]
      _ = ZMod.castHom hdvd (ZMod (k : ℕ)) ((OMA.S_mo_344252.reduce M A).1 i j) := rfl
      _ = ZMod.castHom hdvd (ZMod (k : ℕ)) ((x.1 M).1 i j) := by rw [hMA]
      _ = (x.1 k).1 i j := hcompat
  rw [heq]
  exact mem_of_mem_nhds (ht k)

end OMA.Mo344252

theorem OMA.solution : type_of% @OMA.S_mo_344252.main :=
  ⟨fun _ => OMA.Mo344252.reduce_surjective, OMA.Mo344252.denseRange_of_surjective⟩
